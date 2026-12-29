/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# From the covariance of the observations to that of the estimate

* `lsGain J`: the matrix `(Jᵀ J)⁻¹ Jᵀ` of least squares; `lsGain_mul`: it is a left inverse.
* `integral_error_mul`: noise with second moments `Σ` gives errors with `G Σ Gᵀ`;
  `cov_of_white_noise`: for equal independent noise of variance `s` this is `s (Jᵀ J)⁻¹`.
* `inv_antitone`, `cov_with_prior_le`: further information reduces the covariance, in
  the order of matrices.
-/

namespace GeometricEstimation

open Matrix MeasureTheory

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Least squares as a matrix. -/
noncomputable def lsGain (J : Matrix m n ℝ) : Matrix n m ℝ := (Jᵀ * J)⁻¹ * Jᵀ

theorem lsGain_mul {J : Matrix m n ℝ} (hJ : IsUnit (Jᵀ * J).det) : lsGain J * J = 1 := by
  rw [lsGain, Matrix.mul_assoc, nonsing_inv_mul _ hJ]

omit [Fintype n] [DecidableEq n] in
/-- **Propagation of the noise**: the second moments of the error `G n`. -/
theorem integral_error_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : m → Ω → ℝ}
    (hN : ∀ i, MemLp (N i) 2 P) {S : Matrix m m ℝ} (hS : ∀ i j, ∫ ω, N i ω * N j ω ∂P = S i j)
    (G : Matrix n m ℝ) (a b : n) :
    ∫ ω, (∑ i, G a i * N i ω) * (∑ j, G b j * N j ω) ∂P = (G * S * Gᵀ) a b := by
  have hi : ∀ i j, Integrable (fun ω => G a i * N i ω * (G b j * N j ω)) P := fun i j =>
    (((hN i).integrable_mul (hN j)).const_mul (G a i * G b j)).congr
      (.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hS, ← integral_const_mul, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun ω => by ring)

/-- **White noise of variance `s`** gives the covariance `s (Jᵀ J)⁻¹`. -/
theorem cov_of_white_noise [DecidableEq m] {J : Matrix m n ℝ} (hJ : IsUnit (Jᵀ * J).det) (s : ℝ) :
    lsGain J * (s • (1 : Matrix m m ℝ)) * (lsGain J)ᵀ = s • (Jᵀ * J)⁻¹ := by
  have h : ((Jᵀ * J)⁻¹)ᵀ = (Jᵀ * J)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  congr 1
  calc _ = lsGain J * J * (Jᵀ * J)⁻¹ := by
        rw [show (lsGain J)ᵀ = J * (Jᵀ * J)⁻¹ by rw [lsGain, transpose_mul, transpose_transpose, h],
          ← Matrix.mul_assoc]
    _ = _ := by rw [lsGain_mul hJ, Matrix.one_mul]

/-- **The inverse reverses the order** of positive definite matrices. -/
theorem inv_antitone {A M : Matrix n n ℝ} (hA : A.PosDef) (hM : M.PosSemidef) :
    (A⁻¹ - (A + M)⁻¹).PosSemidef := by
  have hB : (A + M).PosDef := hA.add_posSemidef hM
  have uA : IsUnit A.det := (isUnit_iff_isUnit_det _).mp hA.isUnit
  have uB : IsUnit (A + M).det := (isUnit_iff_isUnit_det _).mp hB.isUnit
  have hBt := hB.inv.isHermitian.eq
  have hMt := hM.isHermitian.eq
  have key : A⁻¹ - (A + M)⁻¹ =
      (A + M)⁻¹ * M * ((A + M)⁻¹)ᴴ + ((A + M)⁻¹ * M) * A⁻¹ * ((A + M)⁻¹ * M)ᴴ := by
    rw [conjTranspose_mul, hBt, hMt]
    have e1 : (A + M)⁻¹ * M * A⁻¹ = A⁻¹ - (A + M)⁻¹ := by
      calc _ = (A + M)⁻¹ * ((A + M) - A) * A⁻¹ := by rw [add_sub_cancel_left]
        _ = _ := by
          rw [Matrix.mul_sub, nonsing_inv_mul _ uB, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_assoc, mul_nonsing_inv _ uA, Matrix.mul_one]
    calc A⁻¹ - (A + M)⁻¹ = (A + M)⁻¹ * M * A⁻¹ * ((A + M) * (A + M)⁻¹) := by
          rw [mul_nonsing_inv _ uB, Matrix.mul_one, e1]
      _ = (A + M)⁻¹ * M * (A⁻¹ * A) * (A + M)⁻¹ + (A + M)⁻¹ * M * A⁻¹ * (M * (A + M)⁻¹) := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = _ := by rw [nonsing_inv_mul _ uA, Matrix.mul_one]
  rw [key]
  exact (hM.mul_mul_conjTranspose_same _).add (hA.inv.posSemidef.mul_mul_conjTranspose_same _)

/-- **More information, smaller covariance**: `K` is a second set of observations, scaled to the
same noise as the first. -/
theorem cov_with_prior_le {k : Type*} [Fintype k] {J : Matrix m n ℝ} (hJ : (Jᵀ * J).PosDef)
    (K : Matrix k n ℝ) : ((Jᵀ * J)⁻¹ - (Jᵀ * J + Kᵀ * K)⁻¹).PosSemidef :=
  inv_antitone hJ (by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self K)

end GeometricEstimation
