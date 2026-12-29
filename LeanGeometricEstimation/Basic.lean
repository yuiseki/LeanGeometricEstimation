/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanComputationalGeometry.Space3D.Pinhole
import Mathlib

/-!
# Poses and what a camera sees of known points

A pose is a rotation `R` (world to camera) and the position `C` of the camera; the point `X`
has the camera coordinates `R (X - C)` (`camCoords`).

* `SameImage Y Y'`: both points are in front of the camera and have the same image.
* `SameImage.exists_smul`: then they lie on one ray, `Y' = l Y` with `l > 0`.
* `eq_of_agree`: two rotations that agree on two independent vectors are equal.
-/

namespace GeometricEstimation

open Matrix ComputationalGeometry.Camera

/-- Rotation matrices. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- `R` is a proper rotation. -/
def IsRot (R : Mat3) : Prop := R ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ R.det = 1

/-- Both points are in front of the camera and have the same image. -/
def SameImage (Y Y' : Vec3) : Prop := 0 < Y 2 ∧ 0 < Y' 2 ∧ image Y = image Y'

theorem SameImage.exists_smul {Y Y' : Vec3} (h : SameImage Y Y') : ∃ l : ℝ, 0 < l ∧ Y' = l • Y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Y' 2 / Y 2, div_pos h2 h1, ?_⟩
  rw [← depth_smul_image h2.ne', ← h3, image, smul_smul, div_eq_mul_inv]
  simp [h1.ne']

theorem sameImage_smul {Y : Vec3} (h : 0 < Y 2) {l : ℝ} (hl : 0 < l) : SameImage Y (l • Y) := by
  refine ⟨h, by simpa using mul_pos hl h, ?_⟩
  simp only [image, Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  field_simp

theorem IsRot.transpose_mul {R : Mat3} (hR : IsRot R) : Rᵀ * R = 1 :=
  transpose_mul_of_orthogonal hR.1

theorem IsRot.injective {R : Mat3} (hR : IsRot R) {u v : Vec3} (h : R *ᵥ u = R *ᵥ v) : u = v := by
  have := congrArg (Rᵀ *ᵥ ·) h
  simpa [mulVec_mulVec, hR.transpose_mul] using this

theorem IsRot.mul {R S : Mat3} (hR : IsRot R) (hS : IsRot S) : IsRot (R * S) :=
  ⟨mul_mem hR.1 hS.1, by rw [det_mul, hR.2, hS.2, mul_one]⟩

theorem IsRot.transpose {R : Mat3} (hR : IsRot R) : IsRot Rᵀ :=
  ⟨by simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.star_mem hR.1, by rw [det_transpose, hR.2]⟩

/-- Rotations preserve the cross product. -/
theorem IsRot.mulVec_cross {R : Mat3} (hR : IsRot R) (u v : Vec3) :
    R *ᵥ (u ⨯₃ v) = (R *ᵥ u) ⨯₃ (R *ᵥ v) := by
  have h : ∀ w : Vec3, w ⬝ᵥ (Rᵀ *ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v))) = w ⬝ᵥ (u ⨯₃ v) := fun w => by
    have h1 := orient3d_linear R w u v
    rw [hR.2, one_mul] at h1
    rw [← h1, dotProduct_mulVec, vecMul_transpose]
  have h2 : Rᵀ *ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v)) = u ⨯₃ v := dotProduct_eq _ _ fun w => by
    rw [dotProduct_comm, h w, dotProduct_comm]
  rw [← h2, mulVec_mulVec, mul_eq_one_comm.mp hR.transpose_mul, one_mulVec]

/-- If a combination of three independent vectors vanishes, its coefficients do. -/
theorem coeffs_eq_zero {a b c : Vec3} (h : a ⬝ᵥ (b ⨯₃ c) ≠ 0) {x y z : ℝ}
    (h0 : x • a + y • b + z • c = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have e : ∀ i, x * a i + y * b i + z * c i = 0 := fun i => by simpa using congrFun h0 i
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons] at h
  refine ⟨(mul_eq_zero.mp ?_).resolve_right h, (mul_eq_zero.mp ?_).resolve_right h,
    (mul_eq_zero.mp ?_).resolve_right h⟩
  · linear_combination (b 1 * c 2 - b 2 * c 1) * e0 + (b 2 * c 0 - b 0 * c 2) * e1 +
      (b 0 * c 1 - b 1 * c 0) * e2
  · linear_combination (c 1 * a 2 - c 2 * a 1) * e0 + (c 2 * a 0 - c 0 * a 2) * e1 +
      (c 0 * a 1 - c 1 * a 0) * e2
  · linear_combination (a 1 * b 2 - a 2 * b 1) * e0 + (a 2 * b 0 - a 0 * b 2) * e1 +
      (a 0 * b 1 - a 1 * b 0) * e2

/-- **Two rotations that agree on two independent vectors are equal.** -/
theorem eq_of_agree {R S : Mat3} (hR : IsRot R) (hS : IsRot S) {u v : Vec3} (h : u ⨯₃ v ≠ 0)
    (hu : R *ᵥ u = S *ᵥ u) (hv : R *ᵥ v = S *ᵥ v) : R = S := by
  have hw : R *ᵥ (u ⨯₃ v) = S *ᵥ (u ⨯₃ v) := by rw [hR.mulVec_cross, hS.mulVec_cross, hu, hv]
  have hd : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) ≠ 0 := fun h0 => h (dotProduct_self_eq_zero.mp h0)
  have key : ∀ i, (fun j => R i j - S i j) = 0 := fun i => by
    set r : Vec3 := fun j => R i j - S i j with hr
    have e : ∀ x : Vec3, R *ᵥ x = S *ᵥ x → r ⬝ᵥ x = 0 := fun x hx => by
      have := congrFun hx i
      simp only [mulVec] at this
      rw [show r = R i - S i from rfl, sub_dotProduct, this, sub_self]
    have e1 := e u hu
    have e2 := e v hv
    have e3 := e _ hw
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
      cons_val_two, tail_cons, head_cons] at e1 e2 e3 hd
    have m : ∀ k, r k = 0 := by
      intro k
      refine (mul_eq_zero.mp ?_).resolve_right hd
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination (v 1 * (u 0 * v 1 - u 1 * v 0) - v 2 * (u 2 * v 0 - u 0 * v 2)) * e1 +
          (u 2 * (u 2 * v 0 - u 0 * v 2) - u 1 * (u 0 * v 1 - u 1 * v 0)) * e2 +
          (u 1 * v 2 - u 2 * v 1) * e3
      · linear_combination (v 2 * (u 1 * v 2 - u 2 * v 1) - v 0 * (u 0 * v 1 - u 1 * v 0)) * e1 +
          (u 0 * (u 0 * v 1 - u 1 * v 0) - u 2 * (u 1 * v 2 - u 2 * v 1)) * e2 +
          (u 2 * v 0 - u 0 * v 2) * e3
      · linear_combination (v 0 * (u 2 * v 0 - u 0 * v 2) - v 1 * (u 1 * v 2 - u 2 * v 1)) * e1 +
          (u 1 * (u 1 * v 2 - u 2 * v 1) - u 0 * (u 2 * v 0 - u 0 * v 2)) * e2 +
          (u 0 * v 1 - u 1 * v 0) * e3
    exact funext m
  ext i j
  exact sub_eq_zero.mp (congrFun (key i) j)

end GeometricEstimation
