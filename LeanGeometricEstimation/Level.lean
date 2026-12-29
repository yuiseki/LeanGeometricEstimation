/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanGeometricEstimation.Basic

/-!
# The pose when roll and pitch are known

The third axis of the world is vertical. The orientation is `A * rotZ φ` with a known
rotation `A` (roll, pitch and the mounting of the camera) and an unknown heading `φ`.

* `position_unique`: with a known orientation **two points** determine the position, unless the
  camera is on the line through them.
* `pose_unique_of_level_edge`: with an unknown heading, still **two points are enough if they
  have the same height and the camera has another one**.
* `level_edge_ambiguous`: at the height of the camera they are not.
* `vertical_edge_ambiguous`: two points above each other never are: every heading fits.
* `pose_unique_of_vertical_edge_and_point`: a third point, not at the camera's height and not on
  the same vertical, settles it.
* `gate_pose_unique`: **the four corners of an upright rectangle always determine heading and
  position**, wherever the camera is.
-/

namespace GeometricEstimation

open Matrix ComputationalGeometry.Camera

variable {A : Mat3} {C C' X₁ X₂ : Vec3} {φ φ' : ℝ}

theorem rotZ_isRot (φ : ℝ) : IsRot (rotZ φ) := by
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq φ]
  · simp [rotZ, det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq φ]

theorem rotZ_mulVec (φ : ℝ) (v : Vec3) : rotZ φ *ᵥ v =
    ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1, v 2] := by
  ext i; fin_cases i <;> simp [rotZ, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Seen from both poses in the same direction: the known rotation `A` drops out. -/
theorem level_smul (hA : IsRot A) {X : Vec3}
    (h : SameImage (camCoords (A * rotZ φ) C X) (camCoords (A * rotZ φ') C' X)) :
    ∃ l : ℝ, 0 < l ∧ rotZ φ' *ᵥ (X - C') = l • rotZ φ *ᵥ (X - C) := by
  obtain ⟨l, hl, e⟩ := h.exists_smul
  refine ⟨l, hl, hA.injective ?_⟩
  simpa [camCoords, mulVec_smul, mulVec_mulVec] using e

/-- A heading is determined by the image of one vector that is not vertical. -/
theorem rotZ_eq {v : Vec3} (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) (h : rotZ φ' *ᵥ v = rotZ φ *ᵥ v) :
    rotZ φ' = rotZ φ := by
  have hn : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by rcases hv with h | h <;> positivity
  rw [rotZ_mulVec, rotZ_mulVec] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  have hc : Real.cos φ' = Real.cos φ := mul_right_cancel₀ hn (by
    linear_combination v 0 * h0 + v 1 * h1)
  have hs : Real.sin φ' = Real.sin φ := mul_right_cancel₀ hn (by
    linear_combination v 0 * h1 - v 1 * h0)
  rw [rotZ, rotZ, hc, hs]

/-- **Known orientation: two points give the position**, unless the camera is on their line. -/
theorem position_unique {R : Mat3} (hR : IsRot R) (hC : (X₁ - C) ⨯₃ (X₂ - C) ≠ 0)
    (h₁ : SameImage (camCoords R C X₁) (camCoords R C' X₁))
    (h₂ : SameImage (camCoords R C X₂) (camCoords R C' X₂)) : C = C' := by
  obtain ⟨l₁, -, e₁⟩ := h₁.exists_smul
  obtain ⟨l₂, -, e₂⟩ := h₂.exists_smul
  simp only [camCoords, ← mulVec_smul] at e₁ e₂
  have f₁ := hR.injective e₁
  have f₂ := hR.injective e₂
  have : (l₁ - 1) • (X₁ - C) = (l₂ - 1) • (X₂ - C) := by
    rw [sub_smul, sub_smul, ← f₁, ← f₂, one_smul, one_smul]; abel
  have h1 := (eq_zero_of_smul_eq hC this).1
  rw [sub_eq_zero.mp h1, one_smul] at f₁
  exact (sub_right_injective f₁).symm

/-- One point is not enough: the camera may be anywhere on the ray. -/
theorem one_point_ambiguous {R : Mat3} {X C : Vec3} (h : 0 < camCoords R C X 2) {l : ℝ}
    (hl : 0 < l) : SameImage (camCoords R C X) (camCoords R (X - l • (X - C)) X) := by
  have : camCoords R (X - l • (X - C)) X = l • camCoords R C X := by
    rw [camCoords, sub_sub_cancel, mulVec_smul, camCoords]
  rw [this]
  exact sameImage_smul h hl

/-- **Two points of equal height determine heading and position** if the camera has another
height. -/
theorem pose_unique_of_level_edge (hA : IsRot A) (hne : X₁ ≠ X₂) (hw : X₁ 2 = X₂ 2)
    (hC : C 2 ≠ X₁ 2)
    (h₁ : SameImage (camCoords (A * rotZ φ) C X₁) (camCoords (A * rotZ φ') C' X₁))
    (h₂ : SameImage (camCoords (A * rotZ φ) C X₂) (camCoords (A * rotZ φ') C' X₂)) :
    rotZ φ = rotZ φ' ∧ C = C' := by
  obtain ⟨l₁, p₁, e₁⟩ := level_smul hA h₁
  obtain ⟨l₂, -, e₂⟩ := level_smul hA h₂
  have z₁ : X₁ 2 - C' 2 = l₁ * (X₁ 2 - C 2) := by
    have := congrFun e₁ 2; simpa [rotZ_mulVec] using this
  have z₂ : X₁ 2 - C' 2 = l₂ * (X₁ 2 - C 2) := by
    have := congrFun e₂ 2; simpa [rotZ_mulVec, ← hw] using this
  have hl : l₁ = l₂ := mul_right_cancel₀ (sub_ne_zero.mpr hC.symm) (z₁.symm.trans z₂)
  subst hl
  have hd : rotZ φ' *ᵥ (X₁ - X₂) = l₁ • rotZ φ *ᵥ (X₁ - X₂) := by
    rw [show X₁ - X₂ = (X₁ - C') - (X₂ - C') by abel, mulVec_sub, e₁, e₂, ← smul_sub, ← mulVec_sub]
    congr 2; abel
  have hn : (X₁ - X₂) ⬝ᵥ (X₁ - X₂) ≠ 0 := fun h0 =>
    hne (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0))
  have one : l₁ = 1 := by
    have h1 := dot_orthogonal (rotZ_isRot φ').1 (X₁ - X₂) (X₁ - X₂)
    rw [hd, smul_dotProduct, dotProduct_smul, dot_orthogonal (rotZ_isRot φ).1, smul_smul,
      smul_eq_mul] at h1
    have h2 : l₁ * l₁ = 1 := mul_right_cancel₀ hn (by rw [h1, one_mul])
    nlinarith
  rw [one, one_smul] at hd e₁
  have hv : (X₁ - X₂) 0 ≠ 0 ∨ (X₁ - X₂) 1 ≠ 0 := by
    by_contra h
    push Not at h
    refine hne (sub_eq_zero.mp (funext fun i => ?_))
    fin_cases i
    · exact h.1
    · exact h.2
    · simp [hw]
  have hφ := rotZ_eq hv hd
  rw [hφ] at e₁
  exact ⟨hφ.symm, (sub_right_injective ((rotZ_isRot φ).injective e₁)).symm⟩

/-- **At its own height a level edge does not tell a camera where it is**: these two points are
seen alike from two places on a circle through them. -/
theorem level_edge_ambiguous :
    ∃ (X₁ X₂ C C' : Vec3) (φ φ' : ℝ), X₁ ≠ X₂ ∧ X₁ 2 = X₂ 2 ∧ C ≠ C' ∧
      ∀ A : Mat3, 0 < (A *ᵥ (rotZ φ *ᵥ (X₁ - C))) 2 → 0 < (A *ᵥ (rotZ φ *ᵥ (X₂ - C))) 2 →
        SameImage (camCoords (A * rotZ φ) C X₁) (camCoords (A * rotZ φ') C' X₁) ∧
        SameImage (camCoords (A * rotZ φ) C X₂) (camCoords (A * rotZ φ') C' X₂) := by
  have hc : Real.cos (-Real.arcsin (3 / 5)) = 4 / 5 := by
    rw [Real.cos_neg, Real.cos_arcsin, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs : Real.sin (-Real.arcsin (3 / 5)) = -(3 / 5) := by
    rw [Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)]
  refine ⟨![0, 1, 0], ![0, -1, 0], ![-1, 0, 0], ![-7 / 25, -24 / 25, 0], 0,
    -Real.arcsin (3 / 5), ?_, rfl, ?_, fun A h1 h2 => ⟨?_, ?_⟩⟩
  · intro h; have := congrFun h 1; norm_num at this
  · intro h; have := congrFun h 0; norm_num at this
  · have : camCoords (A * rotZ (-Real.arcsin (3 / 5))) ![-7 / 25, -24 / 25, 0] ![0, 1, 0] =
        (7 / 5 : ℝ) • camCoords (A * rotZ 0) ![-1, 0, 0] ![0, 1, 0] := by
      simp only [camCoords, ← mulVec_mulVec, ← mulVec_smul]
      congr 1
      rw [rotZ_mulVec, rotZ_mulVec, hc, hs]
      ext i; fin_cases i <;> norm_num
    rw [this]
    exact sameImage_smul (by simpa only [camCoords, ← mulVec_mulVec] using h1) (by norm_num)
  · have : camCoords (A * rotZ (-Real.arcsin (3 / 5))) ![-7 / 25, -24 / 25, 0] ![0, -1, 0] =
        (1 / 5 : ℝ) • camCoords (A * rotZ 0) ![-1, 0, 0] ![0, -1, 0] := by
      simp only [camCoords, ← mulVec_mulVec, ← mulVec_smul]
      congr 1
      rw [rotZ_mulVec, rotZ_mulVec, hc, hs]
      ext i; fin_cases i <;> norm_num
    rw [this]
    exact sameImage_smul (by simpa only [camCoords, ← mulVec_mulVec] using h2) (by norm_num)

/-- **Two points above each other never determine the heading**: turning the camera round their
vertical line changes nothing, whatever the angle `δ`. -/
theorem vertical_edge_ambiguous {X₁ X₂ : Vec3} (h0 : X₁ 0 = X₂ 0) (h1 : X₁ 1 = X₂ 1) (A : Mat3)
    (φ δ : ℝ) (C : Vec3) :
    ∃ C', camCoords (A * rotZ (φ + δ)) C' X₁ = camCoords (A * rotZ φ) C X₁ ∧
      camCoords (A * rotZ (φ + δ)) C' X₂ = camCoords (A * rotZ φ) C X₂ := by
  refine ⟨X₁ - rotZ (-δ) *ᵥ (X₁ - C), ?_, ?_⟩
  · have h : rotZ (φ + δ) * rotZ (-δ) = rotZ φ := by rw [rotZ_mul, add_neg_cancel_right]
    rw [camCoords, sub_sub_cancel, mulVec_mulVec, Matrix.mul_assoc, h, camCoords]
  · have h : rotZ (φ + δ) * rotZ (-δ) = rotZ φ := by rw [rotZ_mul, add_neg_cancel_right]
    have hv : X₂ - (X₁ - rotZ (-δ) *ᵥ (X₁ - C)) = rotZ (-δ) *ᵥ (X₂ - C) := by
      simp only [rotZ_mulVec]
      ext i; fin_cases i <;> simp [h0, h1, vecHead, vecTail]
    rw [camCoords, hv, mulVec_mulVec, Matrix.mul_assoc, h, camCoords]

/-- **Two points above each other and a third one** determine heading and position, if the
third is neither on their vertical nor at the height of the camera, and the camera is not on
their vertical. -/
theorem pose_unique_of_vertical_edge_and_point {X₃ : Vec3} (hA : IsRot A)
    (h0 : X₁ 0 = X₂ 0) (h1 : X₁ 1 = X₂ 1) (hne : X₁ 2 ≠ X₂ 2)
    (hC : (X₁ - C) 0 ≠ 0 ∨ (X₁ - C) 1 ≠ 0) (h3 : (X₃ - X₁) 0 ≠ 0 ∨ (X₃ - X₁) 1 ≠ 0)
    (hC3 : C 2 ≠ X₃ 2)
    (h₁ : SameImage (camCoords (A * rotZ φ) C X₁) (camCoords (A * rotZ φ') C' X₁))
    (h₂ : SameImage (camCoords (A * rotZ φ) C X₂) (camCoords (A * rotZ φ') C' X₂))
    (h₃ : SameImage (camCoords (A * rotZ φ) C X₃) (camCoords (A * rotZ φ') C' X₃)) :
    rotZ φ = rotZ φ' ∧ C = C' := by
  obtain ⟨l₁, -, e₁⟩ := level_smul hA h₁
  obtain ⟨l₂, -, e₂⟩ := level_smul hA h₂
  obtain ⟨l₃, -, e₃⟩ := level_smul hA h₃
  -- the horizontal parts of the first two are the same vector, which is not zero
  have hl : l₁ = l₂ := by
    have a0 := (congrFun e₁ 0).symm.trans (by simp [rotZ_mulVec, h0, h1] :
      (rotZ φ' *ᵥ (X₁ - C')) 0 = (rotZ φ' *ᵥ (X₂ - C')) 0) |>.trans (congrFun e₂ 0)
    have a1 := (congrFun e₁ 1).symm.trans (by simp [rotZ_mulVec, h0, h1] :
      (rotZ φ' *ᵥ (X₁ - C')) 1 = (rotZ φ' *ᵥ (X₂ - C')) 1) |>.trans (congrFun e₂ 1)
    simp only [rotZ_mulVec, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← h0, ← h1, cons_val_zero,
      cons_val_one] at a0 a1
    have hn : (X₁ 0 - C 0) ^ 2 + (X₁ 1 - C 1) ^ 2 ≠ 0 := by
      rcases hC with h | h <;> simp only [Pi.sub_apply] at h <;> positivity
    refine mul_right_cancel₀ hn ?_
    have t := Real.sin_sq_add_cos_sq φ
    set u := X₁ 0 - C 0
    set v := X₁ 1 - C 1
    linear_combination (Real.cos φ * u - Real.sin φ * v) * a0 +
      (Real.sin φ * u + Real.cos φ * v) * a1 - (l₁ - l₂) * (u ^ 2 + v ^ 2) * t
  subst hl
  have z₁ : X₁ 2 - C' 2 = l₁ * (X₁ 2 - C 2) := by
    have := congrFun e₁ 2; simpa [rotZ_mulVec] using this
  have z₂ : X₂ 2 - C' 2 = l₁ * (X₂ 2 - C 2) := by
    have := congrFun e₂ 2; simpa [rotZ_mulVec] using this
  have z₃ : X₃ 2 - C' 2 = l₃ * (X₃ 2 - C 2) := by
    have := congrFun e₃ 2; simpa [rotZ_mulVec] using this
  have one : l₁ = 1 := mul_right_cancel₀ (sub_ne_zero.mpr hne) (by linarith)
  rw [one] at z₁ e₁
  have hc : C' 2 = C 2 := by linarith
  have one3 : l₃ = 1 := mul_right_cancel₀ (sub_ne_zero.mpr hC3.symm) (by
    rw [← z₃, hc, one_mul])
  rw [one3, one_smul] at e₃
  rw [one_smul] at e₁
  have hd : rotZ φ' *ᵥ (X₃ - X₁) = rotZ φ *ᵥ (X₃ - X₁) := by
    rw [show X₃ - X₁ = (X₃ - C') - (X₁ - C') by abel, mulVec_sub, e₁, e₃, ← mulVec_sub]
    congr 1; abel
  have hφ := rotZ_eq h3 hd
  rw [hφ] at e₁
  exact ⟨hφ.symm, (sub_right_injective ((rotZ_isRot φ).injective e₁)).symm⟩

/-- **An upright rectangle always determines heading and position** when roll and pitch are
known. `T₁, T₂` are the upper corners and `B₁, B₂` the lower ones; the camera cannot be at the
height of both edges. -/
theorem gate_pose_unique {T₁ T₂ B₁ B₂ : Vec3} (hA : IsRot A) (hT : T₁ ≠ T₂) (hB : B₁ ≠ B₂)
    (hTw : T₁ 2 = T₂ 2) (hBw : B₁ 2 = B₂ 2) (hw : T₁ 2 ≠ B₁ 2)
    (h : ∀ X ∈ ({T₁, T₂, B₁, B₂} : Set Vec3),
      SameImage (camCoords (A * rotZ φ) C X) (camCoords (A * rotZ φ') C' X)) :
    rotZ φ = rotZ φ' ∧ C = C' := by
  by_cases hC : C 2 = T₁ 2
  · exact pose_unique_of_level_edge hA hB hBw (hC ▸ hw) (h _ (by simp)) (h _ (by simp))
  · exact pose_unique_of_level_edge hA hT hTw hC (h _ (by simp)) (h _ (by simp))

end GeometricEstimation
