/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Conditioning of a linear estimation problem

A linear map `J` takes a small change of the parameters to the change of the observations.

* `minStretch J`: the least singular value, `min ‖J v‖` over unit vectors `v`
  (`exists_minStretch`, `minStretch_mul_le`); positive iff `J` is injective
  (`minStretch_pos_iff`).
* `IsLeastSquares.error_le`: least squares turns noise `n` into an error of at most
  `‖n‖ / minStretch J`; `exists_worst_noise`: and that much for the worst noise.
* `relative_error_le`: relative errors grow at most by the condition number.
* `minStretch_le_add`: `minStretch` changes by at most `‖J - K‖`, so
  `error_near_degenerate`: **at a distance `η` from a degenerate problem the worst error is at
  least `‖n‖ / η`**, and `minStretch_tendsto_zero`.
* `fuse J K`: a second sensor `K` is added. `minStretch_le_fuse`: never worse;
  `fuse_injective_iff`: determined iff no direction is invisible to both;
  `minStretch_lt_fuse_iff`: **better iff the second sensor sees every weakest direction of the
  first.**
-/

namespace GeometricEstimation

open Metric

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The least singular value: the smallest `‖J v‖` for a unit vector `v`. -/
noncomputable def minStretch (J : E →L[ℝ] F) : ℝ := sInf ((fun v => ‖J v‖) '' sphere 0 1)

theorem minStretch_mul_le (J : E →L[ℝ] F) (v : E) : minStretch J * ‖v‖ ≤ ‖J v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hn := norm_pos_iff.mpr hv
  have h : minStretch J ≤ ‖J (‖v‖⁻¹ • v)‖ :=
    csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact norm_nonneg _⟩
      ⟨_, by simp [norm_smul, hn.ne'], rfl⟩
  rwa [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hn] at h

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- The least singular value is attained: there is a weakest direction. -/
theorem exists_minStretch (J : E →L[ℝ] F) : ∃ v, ‖v‖ = 1 ∧ ‖J v‖ = minStretch J := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨v, hv, h⟩ := (isCompact_sphere (0 : E) 1).exists_sInf_image_eq
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (f := fun v => ‖J v‖)
    (by fun_prop)
  exact ⟨v, by simpa using hv, h.symm⟩

theorem minStretch_nonneg (J : E →L[ℝ] F) : 0 ≤ minStretch J := by
  obtain ⟨v, -, h⟩ := exists_minStretch J
  exact h ▸ norm_nonneg _

theorem le_minStretch {J : E →L[ℝ] F} {c : ℝ} (h : ∀ v, c * ‖v‖ ≤ ‖J v‖) : c ≤ minStretch J := by
  obtain ⟨v, hv, e⟩ := exists_minStretch J
  simpa [hv, e] using h v

theorem minStretch_pos_iff (J : E →L[ℝ] F) : 0 < minStretch J ↔ Function.Injective J := by
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro v hv
    have := minStretch_mul_le J v
    rw [hv, norm_zero] at this
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this h)
  · intro h
    obtain ⟨v, hv, e⟩ := exists_minStretch J
    rw [← e, norm_pos_iff]
    intro h0
    rw [h (h0.trans (map_zero J).symm), norm_zero] at hv
    exact zero_ne_one hv

theorem minStretch_le_opNorm (J : E →L[ℝ] F) : minStretch J ≤ ‖J‖ := by
  obtain ⟨v, hv, e⟩ := exists_minStretch J
  simpa [hv, e] using J.le_opNorm v

/-! ## Near a degenerate problem -/

/-- **The least singular value is a Lipschitz function of the problem.** -/
theorem minStretch_le_add (J K : E →L[ℝ] F) : minStretch J ≤ minStretch K + ‖J - K‖ := by
  obtain ⟨v, hv, e⟩ := exists_minStretch K
  have h1 := minStretch_mul_le J v
  have h2 := (J - K).le_opNorm v
  rw [hv, mul_one] at h1 h2
  calc _ ≤ ‖J v‖ := h1
    _ = ‖K v + (J - K) v‖ := by simp
    _ ≤ _ := (norm_add_le _ _).trans (by rw [e]; gcongr)

theorem minStretch_le_of_degenerate {J K : E →L[ℝ] F} (hK : ¬ Function.Injective K) :
    minStretch J ≤ ‖J - K‖ := by
  have h0 : minStretch K = 0 := le_antisymm
    (not_lt.mp fun h => hK ((minStretch_pos_iff K).mp h)) (minStretch_nonneg K)
  simpa [h0] using minStretch_le_add J K

open Filter Topology in
/-- Approaching a degenerate problem the least singular value goes to zero. -/
theorem minStretch_tendsto_zero {α : Type*} {l : Filter α} {J : α → E →L[ℝ] F} {K : E →L[ℝ] F}
    (hK : ¬ Function.Injective K) (h : Tendsto J l (𝓝 K)) :
    Tendsto (fun a => minStretch (J a)) l (𝓝 0) :=
  squeeze_zero (fun _ => minStretch_nonneg _) (fun _ => minStretch_le_of_degenerate hK)
    (tendsto_iff_norm_sub_tendsto_zero.mp h)

/-! ## Least squares -/

/-- `x` minimises `‖J x - z‖`. -/
def IsLeastSquares (J : E →L[ℝ] F) (z : F) (x : E) : Prop := ∀ y, ‖J x - z‖ ≤ ‖J y - z‖

/-- **For the worst noise the error is `‖n‖ / minStretch J`**, at every size of the noise. -/
theorem exists_worst_noise (J : E →L[ℝ] F) (x : E) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (n : F) (y : E), ‖n‖ = ε * minStretch J ∧ IsLeastSquares J (J x + n) y ∧ ‖y - x‖ = ε := by
  obtain ⟨v, hv, e⟩ := exists_minStretch J
  refine ⟨J (ε • v), x + ε • v, ?_, fun w => ?_, ?_⟩
  · rw [map_smul, norm_smul, Real.norm_of_nonneg hε, e]
  · simp
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε, hv, mul_one]

/-- **Close to a degenerate problem small noise makes large errors**: at a distance `η` an error
of size `ε` needs noise of at most `ε η`. -/
theorem error_near_degenerate {J K : E →L[ℝ] F} (hK : ¬ Function.Injective K) (x : E) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ (n : F) (y : E), ‖n‖ ≤ ε * ‖J - K‖ ∧ IsLeastSquares J (J x + n) y ∧ ‖y - x‖ = ε := by
  obtain ⟨n, y, h1, h2, h3⟩ := exists_worst_noise J x hε
  exact ⟨n, y, h1.trans_le (by gcongr; exact minStretch_le_of_degenerate hK), h2, h3⟩

end GeometricEstimation

namespace GeometricEstimation

open Metric

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Only the part of the noise in the range of `J` matters. -/
theorem IsLeastSquares.norm_map_le {J : E →L[ℝ] F} {x y : E} {n : F}
    (h : IsLeastSquares J (J x + n) y) : ‖J (y - x)‖ ≤ ‖n‖ := by
  set a := J (y - x) with ha
  have key : ∀ s : ℝ, ‖a‖ ^ 2 - 2 * inner ℝ a n ≤ s ^ 2 * ‖a‖ ^ 2 - 2 * s * inner ℝ a n := by
    intro s
    have h1 := h (x + s • (y - x))
    rw [show J y - (J x + n) = a - n by rw [ha, map_sub]; abel,
      show J (x + s • (y - x)) - (J x + n) = s • a - n by rw [map_add, map_smul]; abel] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_left, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at h2
    simp only [conj_trivial] at h2
    linarith
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg n
  have h1 := key (inner ℝ a n / ‖a‖ ^ 2)
  have h2 : ‖a‖ ^ 2 = inner ℝ a n := by
    have e : (inner ℝ a n / ‖a‖ ^ 2) ^ 2 * ‖a‖ ^ 2 -
        2 * (inner ℝ a n / ‖a‖ ^ 2) * inner ℝ a n = -(inner ℝ a n) ^ 2 / ‖a‖ ^ 2 := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)] at h1
    nlinarith [sq_nonneg (‖a‖ ^ 2 - inner ℝ a n)]
  have h3 := real_inner_le_norm a n
  rw [← h2, sq] at h3
  exact le_of_mul_le_mul_left h3 h0

/-- **The error of least squares** is at most the noise over the least singular value. -/
theorem IsLeastSquares.error_le {J : E →L[ℝ] F} {x y : E} {n : F}
    (h : IsLeastSquares J (J x + n) y) : minStretch J * ‖y - x‖ ≤ ‖n‖ :=
  (minStretch_mul_le J _).trans h.norm_map_le

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- **The condition number** `‖J‖ / minStretch J` bounds how much relative errors grow. -/
theorem relative_error_le {J : E →L[ℝ] F} (hJ : Function.Injective J) {x y : E} {n : F}
    (hx : x ≠ 0) (h : IsLeastSquares J (J x + n) y) :
    ‖y - x‖ / ‖x‖ ≤ ‖J‖ / minStretch J * (‖n‖ / ‖J x‖) := by
  have h1 := (minStretch_pos_iff J).mpr hJ
  have h2 := norm_pos_iff.mpr hx
  have h3 : 0 < ‖J x‖ := norm_pos_iff.mpr fun h0 => hx (hJ (h0.trans (map_zero J).symm))
  rw [div_mul_div_comm, div_le_div_iff₀ h2 (mul_pos h1 h3)]
  calc ‖y - x‖ * (minStretch J * ‖J x‖) = (minStretch J * ‖y - x‖) * ‖J x‖ := by ring
    _ ≤ ‖n‖ * (‖J‖ * ‖x‖) := by gcongr; exacts [h.error_le, J.le_opNorm x]
    _ = _ := by ring

/-! ## A second sensor -/

/-- Both observations together. -/
noncomputable def fuse (J : E →L[ℝ] F) (K : E →L[ℝ] G) : E →L[ℝ] WithLp 2 (F × G) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F G).symm.toContinuousLinearMap ∘L J.prod K

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem norm_fuse_sq (J : E →L[ℝ] F) (K : E →L[ℝ] G) (v : E) :
    ‖fuse J K v‖ ^ 2 = ‖J v‖ ^ 2 + ‖K v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- **A second sensor never hurts.** -/
theorem minStretch_le_fuse (J : E →L[ℝ] F) (K : E →L[ℝ] G) :
    minStretch J ≤ minStretch (fuse J K) := by
  refine le_minStretch fun v => (minStretch_mul_le J v).trans ?_
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_fuse_sq]
  linarith [sq_nonneg ‖K v‖]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Together they determine everything iff no direction is invisible to both. -/
theorem fuse_injective_iff (J : E →L[ℝ] F) (K : E →L[ℝ] G) :
    Function.Injective (fuse J K) ↔ ∀ v, J v = 0 → K v = 0 → v = 0 := by
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun v => ?_
  have : fuse J K v = 0 ↔ J v = 0 ∧ K v = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_fuse_sq,
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
    simp
  rw [this, and_imp]

/-- **When a second sensor improves the worst case**: iff it sees every weakest direction of
the first. -/
theorem minStretch_lt_fuse_iff (J : E →L[ℝ] F) (K : E →L[ℝ] G) :
    minStretch J < minStretch (fuse J K) ↔ ∀ v, ‖v‖ = 1 → ‖J v‖ = minStretch J → K v ≠ 0 := by
  constructor
  · intro h v hv e h0
    have h1 := minStretch_mul_le (fuse J K) v
    have h2 := norm_fuse_sq J K v
    rw [h0, norm_zero, e, zero_pow two_ne_zero, add_zero,
      sq_eq_sq₀ (norm_nonneg _) (minStretch_nonneg J)] at h2
    rw [hv, mul_one, h2] at h1
    exact h1.not_gt h
  · intro h
    refine lt_of_le_of_ne (minStretch_le_fuse J K) fun e => ?_
    obtain ⟨v, hv, h1⟩ := exists_minStretch (fuse J K)
    have h2 := norm_fuse_sq J K v
    have h3 := minStretch_mul_le J v
    rw [hv, mul_one] at h3
    rw [h1, ← e] at h2
    have h4 := pow_le_pow_left₀ (minStretch_nonneg J) h3 2
    have h5 : ‖K v‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    refine h v hv ?_ (norm_eq_zero.mp (sq_eq_zero_iff.mp h5))
    rw [h5, add_zero, sq_eq_sq₀ (minStretch_nonneg J) (norm_nonneg _)] at h2
    exact h2.symm

end GeometricEstimation
