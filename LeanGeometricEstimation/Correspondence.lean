/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanGeometricEstimation.Symmetry
import LeanGeometricEstimation.Conditioning

/-!
# A perfect fit to the wrong points

* `size_confusion`: **corners of the outer frame taken for those of the opening** fit without any
  residual, for every camera and every attitude: the estimated camera is `a / b` times as far from the
  centre. `size_confusion_frames`: over many pictures the estimates agree with each other, with all
  movements smaller by the same factor.
* `relabel_fits`: a symmetry of the object does the same with a permutation of its corners.
* `mount_confusion`: a turn of the camera on the vehicle and one of the vehicle cannot be told apart.
* `repeat_injective_iff`: repeating an observation does not make anything observable.
* `difference_quotient_error`, `difference_quotient_unbounded`: the error of a Jacobian from finite
  differences, and that it exceeds every bound near the plane of the camera.
-/

open Matrix ComputationalGeometry.Camera

namespace GeometricEstimation

variable {R : Mat3}

/-- **The wrong square.** `O` is the common centre, `u` the direction of a corner; the point at `b • u`
is taken for the one at `a • u`. -/
theorem size_confusion {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (O C u : Vec3)
    (h : 0 < camCoords R C (O + b • u) 2) :
    SameImage (camCoords R C (O + b • u)) (camCoords R (O + (a / b) • (C - O)) (O + a • u)) := by
  have e : camCoords R (O + (a / b) • (C - O)) (O + a • u) =
      (a / b) • camCoords R C (O + b • u) := by
    rw [camCoords, camCoords, ← mulVec_smul]
    congr 1
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact sameImage_smul h (div_pos ha hb)

/-- **All pictures agree**: between any two of them the estimated movement is `a / b` times the true. -/
theorem size_confusion_frames (s : ℝ) (O : Vec3) (C : ℕ → Vec3) (i j : ℕ) :
    (O + s • (C i - O)) - (O + s • (C j - O)) = s • (C i - C j) := by
  ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **A permutation of the corners by a symmetry fits as well as the right order.** -/
theorem relabel_fits {κ : Type*} {S : Mat3} (hS : IsRot S) {X : κ → Vec3} {σ : κ → κ}
    (h : ∀ i, S *ᵥ X i = X (σ i)) (R : Mat3) (C : Vec3) (i : κ) :
    camCoords (R * Sᵀ) (S *ᵥ C) (X (σ i)) = camCoords R C (X i) := by
  rw [← h, camCoords_turn hS]

/-- **The mounting `M` and the attitude `B`** enter by their product only. -/
theorem mount_confusion {Q : Mat3} (hQ : IsRot Q) (M B : Mat3) (C X : Vec3) :
    camCoords ((M * Q) * (Qᵀ * B)) C X = camCoords (M * B) C X := by
  have h : Q * Qᵀ = 1 := by simpa using hQ.transpose.transpose_mul
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, h, Matrix.one_mul]

/-- **The same picture `n` times** determines no more than once. -/
theorem repeat_injective_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (J : E →L[ℝ] F) {n : ℕ} (hn : 0 < n) :
    Function.Injective (ContinuousLinearMap.pi fun _ : Fin n => J) ↔ Function.Injective J := by
  constructor
  · intro h x y e
    exact h (funext fun _ => e)
  · intro h x y e
    exact h (congrFun e ⟨0, hn⟩)

/-- **The Jacobian by finite differences**, for the image `x / z` and a step `h` in depth. -/
theorem difference_quotient_error {x z h : ℝ} (hz : z ≠ 0) (hh : h ≠ 0) (hzh : z + h ≠ 0) :
    (x / (z + h) - x / z) / h - -x / z ^ 2 = x * h / (z ^ 2 * (z + h)) := by
  field_simp; ring

/-- **For every step it is wrong by as much as one likes**, near enough to the camera. -/
theorem difference_quotient_unbounded {h : ℝ} (hh : 0 < h) (M : ℝ) :
    ∃ z > 0, M < |(1 / (z + h) - 1 / z) / h - -1 / z ^ 2| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 0 + 1)
  have hn0 : (0 : ℝ) < n := by linarith [le_max_right M 0]
  have hn1 : (1 : ℝ) < n := by linarith [le_max_right M 0]
  refine ⟨h / (n * (1 + h) ^ 2), by positivity, ?_⟩
  have h1 : 0 < h / (n * (1 + h) ^ 2) := by positivity
  set z := h / (n * (1 + h) ^ 2) with hz
  rw [difference_quotient_error h1.ne' hh.ne' (by positivity), abs_of_pos (by positivity),
    lt_div_iff₀ (by positivity)]
  -- `z ≤ h` and `z ≤ 1`, hence `M z² (z + h) ≤ n z · 2 h ... `
  have h2 : n * (1 + h) ^ 2 * z = h := by rw [hz]; field_simp
  have h3 : M < n := by linarith [le_max_left M 0]
  have h4 : z * (1 + h) ^ 2 ≤ h := by nlinarith [mul_pos h1 (by positivity : 0 < (1 + h) ^ 2)]
  have h5 : z ≤ 1 / 2 := by nlinarith [sq_nonneg (1 - h)]
  have h6 : z ≤ h := by nlinarith [mul_pos h1 hh, mul_pos h1 (mul_pos hh hh)]
  have h7 : M * (z ^ 2 * (z + h)) ≤ n * (z ^ 2 * (z + h)) :=
    mul_le_mul_of_nonneg_right h3.le (by positivity)
  have h8 : n * z ≤ h := by
    have : (n * z) * 1 ≤ (n * z) * (1 + h) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have h9 : z * (z + h) < 1 := by
    have k : z * (1 + h) ≤ 1 := by
      refine le_of_mul_le_mul_right (a := 1 + h) ?_ (by positivity)
      linarith
    linarith [mul_lt_mul_of_pos_left (show z + h < 1 + h by linarith) h1]
  calc M * (z ^ 2 * (z + h)) ≤ (n * z) * (z * (z + h)) := by linarith
    _ ≤ h * (z * (z + h)) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ < h * 1 := mul_lt_mul_of_pos_left h9 hh
    _ = 1 * h := by ring

end GeometricEstimation
