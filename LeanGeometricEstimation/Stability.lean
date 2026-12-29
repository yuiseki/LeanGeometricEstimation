/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanGeometricEstimation.Conditioning

/-!
# Local stability of a nonlinear estimation problem

* `locally_stable`: if the derivative of the observation map is injective, then near that point
  different parameters give observations that differ by a proportional amount.
* `estimate_error_le`: any estimate in that neighbourhood that explains the observations as well
  as the truth is wrong by at most twice the noise over `c`. A minimiser of the reprojection error is
  such an estimate. That a solver ends in the neighbourhood is not claimed.
-/

namespace GeometricEstimation

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `c` is any number below the least singular value of the derivative. -/
theorem locally_stable_of_lt {f : E → F} {J : E →L[ℝ] F} {x₀ : E} (hf : HasStrictFDerivAt f J x₀)
    {c : ℝ} (hc : c < minStretch J) :
    ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ y ∈ U, c * ‖x - y‖ ≤ ‖f x - f y‖ := by
  have h := hf.isLittleO.bound (sub_pos.mpr hc)
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, h⟩ := mem_prod_self_iff.mp h
  refine ⟨U, hU, fun x hx y hy => ?_⟩
  have h1 : ‖f x - f y - J (x - y)‖ ≤ (minStretch J - c) * ‖x - y‖ := h (Set.mk_mem_prod hx hy)
  have h2 := minStretch_mul_le J (x - y)
  have h3 := norm_sub_norm_le (J (x - y)) (J (x - y) - (f x - f y))
  rw [sub_sub_cancel, norm_sub_rev (J (x - y))] at h3
  linarith

/-- **Local stability.** -/
theorem locally_stable [FiniteDimensional ℝ E] {f : E → F} {J : E →L[ℝ] F} {x₀ : E}
    (hf : HasStrictFDerivAt f J x₀) (hJ : Function.Injective J) :
    ∃ c > 0, ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ y ∈ U, c * ‖x - y‖ ≤ ‖f x - f y‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, Set.univ, univ_mem, fun x _ y _ => by simp [Subsingleton.elim x y]⟩
  · have h := (minStretch_pos_iff J).mpr hJ
    exact ⟨minStretch J / 2, half_pos h, locally_stable_of_lt hf (half_lt_self h)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- **From the error of the observation to that of the estimate.** `x` is the truth, `z` the
observation, and `y` an estimate that fits `z` at least as well as `x`. -/
theorem estimate_error_le {f : E → F} {c : ℝ} {U : Set E}
    (hU : ∀ x ∈ U, ∀ y ∈ U, c * ‖x - y‖ ≤ ‖f x - f y‖) {x y : E} (hx : x ∈ U) (hy : y ∈ U) {z : F}
    (h : ‖f y - z‖ ≤ ‖f x - z‖) : c * ‖y - x‖ ≤ 2 * ‖f x - z‖ := by
  calc _ ≤ ‖f y - f x‖ := hU y hy x hx
    _ = ‖(f y - z) - (f x - z)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖f y - z‖ + ‖f x - z‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

end GeometricEstimation
