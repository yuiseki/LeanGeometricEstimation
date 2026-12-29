/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Radial lens distortion

The distorted image point is `(1 + k₁ r² + k₂ r⁴) v` for `v` at distance `r` from the centre.

* `radial_strictMonoOn`: the distorted radius grows with `r` as long as
  `1 + 3 k₁ r² + 5 k₂ r⁴ > 0`.
* `distort_injOn`: **inside that radius the distortion can be undone**.
* `distort_folds_back`: outside it two different points can fall together.
-/

namespace GeometricEstimation

/-- The distorted radius. -/
def radial (k₁ k₂ r : ℝ) : ℝ := (1 + k₁ * r ^ 2 + k₂ * r ^ 4) * r

/-- Radial distortion of a point of the image plane. -/
noncomputable def distort (k₁ k₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 + k₁ * ‖v‖ ^ 2 + k₂ * ‖v‖ ^ 4) • v

theorem radial_strictMonoOn {k₁ k₂ ρ : ℝ}
    (h : ∀ r, 0 < r → r < ρ → 0 < 1 + 3 * k₁ * r ^ 2 + 5 * k₂ * r ^ 4) :
    StrictMonoOn (radial k₁ k₂) (Set.Icc 0 ρ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 ρ)
    (Continuous.continuousOn (by unfold radial; fun_prop)) fun r hr => ?_
  rw [interior_Icc] at hr
  have hd : HasDerivAt (radial k₁ k₂) (1 + 3 * k₁ * r ^ 2 + 5 * k₂ * r ^ 4) r := by
    have h1 := (((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_pow 2 r).const_mul k₁)).add
      ((hasDerivAt_pow 4 r).const_mul k₂)).mul (hasDerivAt_id r)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · simp; ring
    · simp [radial]
  rw [hd.deriv]
  exact h r hr.1 hr.2

/-- **The distortion can be undone** within the radius up to which it is monotone. -/
theorem distort_injOn {k₁ k₂ ρ : ℝ}
    (h : ∀ r, 0 < r → r < ρ → 0 < 1 + 3 * k₁ * r ^ 2 + 5 * k₂ * r ^ 4) :
    Set.InjOn (distort k₁ k₂) (Metric.closedBall 0 ρ) := by
  have hm := radial_strictMonoOn h
  have hb : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ, ‖v‖ ∈ Set.Icc 0 ρ :=
    fun v hv => ⟨norm_nonneg v, by simpa using hv⟩
  have hpos : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ, v ≠ 0 →
      0 < 1 + k₁ * ‖v‖ ^ 2 + k₂ * ‖v‖ ^ 4 := fun v hv h0 => by
    have hv0 := norm_pos_iff.mpr h0
    have h1 := hm ⟨le_rfl, (hb v hv).1.trans (hb v hv).2⟩ (hb v hv) hv0
    simp only [radial, mul_zero] at h1
    exact pos_of_mul_pos_left h1 hv0.le
  have hn : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ,
      ‖distort k₁ k₂ v‖ = radial k₁ k₂ ‖v‖ := fun v hv => by
    by_cases h0 : v = 0
    · simp [h0, distort, radial]
    · rw [distort, norm_smul, Real.norm_of_nonneg (hpos v hv h0).le, radial]
  intro v hv w hw e
  have hvw : ‖v‖ = ‖w‖ := hm.injOn (hb v hv) (hb w hw) (by rw [← hn v hv, ← hn w hw, e])
  by_cases h0 : v = 0
  · rw [h0, norm_zero] at hvw
    rw [h0, norm_eq_zero.mp hvw.symm]
  · simp only [distort, ← hvw] at e
    exact smul_right_injective _ (hpos v hv h0).ne' e

/-- **Farther out it folds back**: with `k₁ = -1` the points at distance `3/7` and `5/7` in one
direction have the same distorted image. -/
theorem distort_folds_back : ∃ v w : EuclideanSpace ℝ (Fin 2), v ≠ w ∧
    distort (-1) 0 v = distort (-1) 0 w := by
  have hn : ∀ c : ℝ, 0 ≤ c → ‖c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = c := fun c hc => by
    rw [norm_smul, Real.norm_of_nonneg hc]; simp
  refine ⟨(3 / 7 : ℝ) • EuclideanSpace.single 0 1, (5 / 7 : ℝ) • EuclideanSpace.single 0 1,
    fun h => ?_, ?_⟩
  · have := congrArg norm h
    rw [hn _ (by norm_num), hn _ (by norm_num)] at this
    norm_num at this
  · rw [distort, distort, hn _ (by norm_num), hn _ (by norm_num), smul_smul, smul_smul]
    norm_num

end GeometricEstimation
