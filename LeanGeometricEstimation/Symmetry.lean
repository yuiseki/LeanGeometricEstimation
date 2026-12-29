/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanGeometricEstimation.Basic

/-!
# Ambiguities from the symmetry of what is seen

* `symmetry_ambiguity`: if a rotation `S` maps a set of points to itself, a camera and its image
  under `S` see the same set of image points. Only labels that are fixed to the object can
  tell them apart.
* `halfTurn_square`: a flat square frame is mapped to itself by half a turn about its vertical
  axis, so from behind it looks as from in front (`front_back_ambiguity`).
* `mirror_twin`: from far away, where the image is a scaled parallel projection, a plane tilted
  one way and its mirror twin have the same image, point by point.
-/

namespace GeometricEstimation

open Matrix ComputationalGeometry.Camera

/-- Turning camera and points together changes nothing. -/
theorem camCoords_turn {S : Mat3} (hS : IsRot S) (R : Mat3) (C X : Vec3) :
    camCoords (R * Sᵀ) (S *ᵥ C) (S *ᵥ X) = camCoords R C X := by
  rw [camCoords, ← mulVec_sub, mulVec_mulVec, Matrix.mul_assoc, hS.transpose_mul, Matrix.mul_one,
    camCoords]

/-- **A symmetric object looks the same from symmetric places.** -/
theorem symmetry_ambiguity {S : Mat3} (hS : IsRot S) {F : Set Vec3} (hF : (S *ᵥ ·) '' F = F)
    (R : Mat3) (C : Vec3) :
    (fun X => image (camCoords (R * Sᵀ) (S *ᵥ C) X)) '' F =
      (fun X => image (camCoords R C X)) '' F := by
  conv_lhs => rw [← hF]
  rw [Set.image_image]
  simp only [camCoords_turn hS]

/-- Half a turn about the vertical (third) axis. -/
def halfTurn : Mat3 := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem halfTurn_isRot : IsRot halfTurn := by
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [halfTurn, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [halfTurn, det_fin_three]

theorem halfTurn_mulVec (v : Vec3) : halfTurn *ᵥ v = ![-v 0, -v 1, v 2] := by
  ext i; fin_cases i <;> simp [halfTurn, mulVec, dotProduct, Fin.sum_univ_three]

/-- The corners of a flat square of half width `a`, in the plane where the first coordinate is
zero. -/
def square (a : ℝ) : Set Vec3 := {![0, -a, -a], ![0, a, -a], ![0, a, a], ![0, -a, a]}

theorem halfTurn_square (a : ℝ) : (halfTurn *ᵥ ·) '' square a = square a := by
  simp only [square, Set.image_insert_eq, Set.image_singleton, halfTurn_mulVec, cons_val_zero,
    cons_val_one, cons_val_two, tail_cons, head_cons, neg_zero, neg_neg]
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **In front or behind?** From `C` and from the place half a turn round the frame the corners of
a square have the same images. -/
theorem front_back_ambiguity (a : ℝ) (R : Mat3) (C : Vec3) :
    (fun X => image (camCoords (R * halfTurnᵀ) (halfTurn *ᵥ C) X)) '' square a =
      (fun X => image (camCoords R C X)) '' square a :=
  symmetry_ambiguity halfTurn_isRot (halfTurn_square a) R C

/-- The reflection in the image plane. -/
def flip : Mat3 := !![1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- **The mirror twin of a flat object**: `flip * R * flip` is again a rotation, and moves the
points of the plane `x₂ = 0` to the same place in a parallel projection. -/
theorem mirror_twin {R : Mat3} (hR : IsRot R) : IsRot (flip * R * flip) ∧
    ∀ X : Vec3, X 2 = 0 → ((flip * R * flip) *ᵥ X) 0 = (R *ᵥ X) 0 ∧
      ((flip * R * flip) *ᵥ X) 1 = (R *ᵥ X) 1 := by
  have hf : flip ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [flip, Matrix.mul_apply, Fin.sum_univ_three]
  have hd : flip.det = -1 := by simp [flip, det_fin_three]
  refine ⟨⟨mul_mem (mul_mem hf hR.1) hf, by rw [det_mul, det_mul, hR.2, hd]; norm_num⟩,
    fun X hX => ?_⟩
  constructor <;>
    simp [flip, mulVec, vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, hX]

/-- The twin is a different rotation unless the plane is seen face on or edge on. -/
theorem mirror_twin_ne {R : Mat3} (h : R 2 0 ≠ 0 ∨ R 2 1 ≠ 0) : flip * R * flip ≠ R := by
  intro e
  have h0 := congrFun (congrFun e 2) 0
  have h1 := congrFun (congrFun e 2) 1
  simp [flip, vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] at h0 h1
  rcases h with h | h
  · exact h (by linarith)
  · exact h (by linarith)

end GeometricEstimation
