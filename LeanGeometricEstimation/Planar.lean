/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanGeometricEstimation.Basic

/-!
# The pose of a camera from four points of a plane

* `pose_unique_of_quad`: **four points of a plane, no three on a line, determine the pose** of a
  camera that is not in that plane. Nothing else has to be known.
* `pose_unique_of_parallelogram`: in particular the corners of a rectangle.
* `three_points_ambiguous`: three points do not: an explicit triangle and two different poses,
  both in front of it, with the same three images.

The points are labelled: it is known which image belongs to which point.
-/

namespace GeometricEstimation

open Matrix ComputationalGeometry.Camera

variable {R R' : Mat3} {C C' : Vec3} {X₀ X₁ X₂ X₃ : Vec3}

/-- **The pose from four coplanar points.** The fourth point is `X₀ + α (X₁ - X₀) + β (X₂ - X₀)`;
that no three points are on a line means `α ≠ 0`, `β ≠ 0`, `α + β ≠ 1`, and that the
camera is not in the plane is `hC`. -/
theorem pose_unique_of_quad (hR : IsRot R) (hR' : IsRot R') {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : α + β ≠ 1) (hX : X₃ - X₀ = α • (X₁ - X₀) + β • (X₂ - X₀))
    (hC : (X₀ - C) ⬝ᵥ ((X₁ - C) ⨯₃ (X₂ - C)) ≠ 0)
    (h₀ : SameImage (camCoords R C X₀) (camCoords R' C' X₀))
    (h₁ : SameImage (camCoords R C X₁) (camCoords R' C' X₁))
    (h₂ : SameImage (camCoords R C X₂) (camCoords R' C' X₂))
    (h₃ : SameImage (camCoords R C X₃) (camCoords R' C' X₃)) : R = R' ∧ C = C' := by
  obtain ⟨l₀, p₀, e₀⟩ := h₀.exists_smul
  obtain ⟨l₁, -, e₁⟩ := h₁.exists_smul
  obtain ⟨l₂, -, e₂⟩ := h₂.exists_smul
  obtain ⟨l₃, -, e₃⟩ := h₃.exists_smul
  -- the fourth point is the same affine combination in both cameras
  have comb : ∀ (S : Mat3) (D : Vec3), camCoords S D X₃ =
      (1 - α - β) • camCoords S D X₀ + α • camCoords S D X₁ + β • camCoords S D X₂ := by
    intro S D
    have : X₃ - D = (1 - α - β) • (X₀ - D) + α • (X₁ - D) + β • (X₂ - D) := by
      rw [show X₃ - D = (X₃ - X₀) + (X₀ - D) by abel, hX]; module
    simp only [camCoords, this, mulVec_add, mulVec_smul]
  have hY : camCoords R C X₀ ⬝ᵥ (camCoords R C X₁ ⨯₃ camCoords R C X₂) ≠ 0 := by
    simp only [camCoords]; rwa [orient3d_linear, hR.2, one_mul]
  -- hence all four scales are equal
  have hz : ((1 - α - β) * (l₀ - l₃)) • camCoords R C X₀ + (α * (l₁ - l₃)) • camCoords R C X₁ +
      (β * (l₂ - l₃)) • camCoords R C X₂ = 0 := by
    have h1 := comb R' C'
    rw [e₀, e₁, e₂, e₃, comb R C] at h1
    have h2 := sub_eq_zero.mpr h1.symm
    rw [← h2]; module
  obtain ⟨z₀, z₁, z₂⟩ := coeffs_eq_zero hY hz
  have q₀ : l₀ = l₃ := sub_eq_zero.mp ((mul_eq_zero.mp z₀).resolve_left
    fun h => hαβ (by linarith))
  have q₁ : l₁ = l₃ := sub_eq_zero.mp ((mul_eq_zero.mp z₁).resolve_left hα)
  have q₂ : l₂ = l₃ := sub_eq_zero.mp ((mul_eq_zero.mp z₂).resolve_left hβ)
  rw [← q₀] at q₁ q₂
  subst q₁ q₂
  -- and the scale is one, because distances are the same
  have d₁ : R' *ᵥ (X₁ - X₀) = l₂ • R *ᵥ (X₁ - X₀) := by
    have : R' *ᵥ (X₁ - X₀) = camCoords R' C' X₁ - camCoords R' C' X₀ := by
      simp only [camCoords, ← mulVec_sub]; congr 1; abel
    rw [this, e₀, e₁, ← smul_sub]
    simp only [camCoords, ← mulVec_sub]; congr 2; abel
  have d₂ : R' *ᵥ (X₂ - X₀) = l₂ • R *ᵥ (X₂ - X₀) := by
    have : R' *ᵥ (X₂ - X₀) = camCoords R' C' X₂ - camCoords R' C' X₀ := by
      simp only [camCoords, ← mulVec_sub]; congr 1; abel
    rw [this, e₀, e₂, ← smul_sub]
    simp only [camCoords, ← mulVec_sub]; congr 2; abel
  have hcr : (X₁ - X₀) ⨯₃ (X₂ - X₀) ≠ 0 := by
    intro h0
    apply hC
    have : (X₀ - C) ⬝ᵥ ((X₁ - C) ⨯₃ (X₂ - C)) = (X₀ - C) ⬝ᵥ ((X₁ - X₀) ⨯₃ (X₂ - X₀)) := by
      simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply, cons_val_zero,
        cons_val_one, cons_val_two, tail_cons, head_cons]
      ring
    rw [this, h0, dotProduct_zero]
  have hne : (X₁ - X₀) ⬝ᵥ (X₁ - X₀) ≠ 0 := fun h0 => hcr (by
    rw [dotProduct_self_eq_zero.mp h0]; simp)
  have one : l₂ = 1 := by
    have h1 := dot_orthogonal hR'.1 (X₁ - X₀) (X₁ - X₀)
    rw [d₁, smul_dotProduct, dotProduct_smul, dot_orthogonal hR.1, smul_smul, smul_eq_mul] at h1
    have h2 : l₂ * l₂ = 1 := mul_right_cancel₀ hne (by rw [h1, one_mul])
    nlinarith
  rw [one, one_smul] at d₁ d₂
  have hRR : R = R' := (eq_of_agree hR' hR hcr d₁ d₂).symm
  subst hRR
  refine ⟨rfl, ?_⟩
  rw [one, one_smul] at e₀
  exact (sub_right_injective (hR.injective e₀)).symm

/-- **The pose from the corners of a rectangle** or any other parallelogram. -/
theorem pose_unique_of_parallelogram (hR : IsRot R) (hR' : IsRot R')
    (hX : X₃ - X₀ = (X₁ - X₀) + (X₂ - X₀))
    (hC : (X₀ - C) ⬝ᵥ ((X₁ - C) ⨯₃ (X₂ - C)) ≠ 0)
    (h₀ : SameImage (camCoords R C X₀) (camCoords R' C' X₀))
    (h₁ : SameImage (camCoords R C X₁) (camCoords R' C' X₁))
    (h₂ : SameImage (camCoords R C X₂) (camCoords R' C' X₂))
    (h₃ : SameImage (camCoords R C X₃) (camCoords R' C' X₃)) : R = R' ∧ C = C' :=
  pose_unique_of_quad hR hR' one_ne_zero one_ne_zero (by norm_num)
    (by rw [hX, one_smul, one_smul]) hC h₀ h₁ h₂ h₃

/-- The second rotation of the counterexample. -/
noncomputable def twinRot : Mat3 :=
  !![7 / 9, 4 / 9, 4 / 9; -4 / 9, 8 / 9, -1 / 9; -4 / 9, -1 / 9, 8 / 9]

theorem twinRot_isRot : IsRot twinRot := by
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [twinRot, Matrix.mul_apply, Fin.sum_univ_three, star_eq_conjTranspose]
  · norm_num [twinRot, det_fin_three]

/-- **Three points are not enough**, even if they are not on a line and the camera is not in
their plane. -/
theorem three_points_ambiguous :
    ∃ (X : Fin 3 → Vec3) (R R' : Mat3) (C C' : Vec3), IsRot R ∧ IsRot R' ∧
      (X 0 - C) ⬝ᵥ ((X 1 - C) ⨯₃ (X 2 - C)) ≠ 0 ∧ C ≠ C' ∧ R ≠ R' ∧
      ∀ i, SameImage (camCoords R C (X i)) (camCoords R' C' (X i)) := by
  refine ⟨![![1, 1, 2], ![1, 2, 1], ![2, 1, 1]], 1, twinRot, 0, ![14 / 9, -1 / 9, -1 / 9],
    ⟨one_mem _, det_one⟩, twinRot_isRot, ?_, ?_, ?_, ?_⟩
  · norm_num [cross_apply, dotProduct, Fin.sum_univ_three]
  · intro h; have := congrFun h 0; norm_num at this
  · intro h; have := congrFun (congrFun h 0) 0; norm_num [twinRot] at this
  · intro i
    have key : ∀ l : ℝ, 0 < l → ∀ Y Y' : Vec3, 0 < Y 2 → Y' = l • Y → SameImage Y Y' :=
      fun l hl Y Y' hY e => e ▸ sameImage_smul hY hl
    fin_cases i
    · refine key 1 one_pos _ _ (by simp [camCoords]) ?_
      ext j; fin_cases j <;>
        norm_num [camCoords, twinRot, mulVec, dotProduct, Fin.sum_univ_three]
    · refine key 1 one_pos _ _ (by simp [camCoords]) ?_
      ext j; fin_cases j <;>
        norm_num [camCoords, twinRot, mulVec, dotProduct, Fin.sum_univ_three]
    · refine key (2 / 3) (by norm_num) _ _ (by simp [camCoords]) ?_
      ext j; fin_cases j <;>
        norm_num [camCoords, twinRot, mulVec, dotProduct, Fin.sum_univ_three]

end GeometricEstimation
