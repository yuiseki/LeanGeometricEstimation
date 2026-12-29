/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanGeometricEstimation.Jacobian

/-!
# How well a rectangular gate shows the pose

The camera looks straight at the middle of a rectangle of half width `b` and half height `a`
from the distance `d`. Camera coordinates are right, down, forward. A small motion consists of
`u`, the velocity of the gate relative to the camera, and the rotation `ω`: pitch `ω 0`, yaw `ω 1`,
roll `ω 2`. (`u = -c` for a camera that moves with `c`.)

* `gate_energy`: **the squared change of the eight image coordinates, exactly.** Sideways motion
  and yaw appear only in one sum, up-down motion and pitch only in another.
* `gate_determined`: all six are determined to first order.
* `range_error_le`, `roll_error_le`, `angle_error_le`: errors for a given change of the image. The
  distance and the angles of yaw and pitch get worse with the square of the distance.
* `yaw_weak`, `pitch_weak`: the bounds for the angles are attained, by moving sideways or up while
  turning back.
* `height_error_le_of_known_pitch`, `lateral_error_le_of_known_yaw`: with the angle known, the
  position is much better: the error grows with `d`, not with `d (d² + a²) / (a b)`
  (`height_error_of_unknown_pitch`).
* `level_edge_weak`: two corners at the height `h` relative to the camera: the image change for a
  yaw error `δ` is only `√2 |h| b |δ| / d²`, so the error grows like `1 / |h|`.
* `gate_locally_stable`: for the true nonlinear projection: with roll and pitch known, position
  and yaw near the head-on view depend on the image in a Lipschitz way.
-/

namespace GeometricEstimation

open Matrix ComputationalGeometry.Camera

/-- The corners in camera coordinates: right, down, forward. -/
def gateCorner (a b d : ℝ) : Fin 4 → Vec3 :=
  ![![-b, -a, d], ![b, -a, d], ![b, a, d], ![-b, a, d]]

/-- The squared change of all image coordinates under a small motion. -/
noncomputable def gateEnergy (a b d : ℝ) (u ω : Vec3) : ℝ :=
  ∑ i, ∑ k, imageRate (gateCorner a b d i) u ω k ^ 2

variable {a b d : ℝ}

/-- **The information of a gate seen head on**, in closed form. -/
theorem gate_energy (hd : d ≠ 0) (u ω : Vec3) :
    gateEnergy a b d u ω = 4 * ((u 0 / d + ω 1 * (1 + b ^ 2 / d ^ 2)) ^ 2 +
      (u 1 / d - ω 0 * (1 + a ^ 2 / d ^ 2)) ^ 2 + ω 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 2 +
      u 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 4 + (ω 0 ^ 2 + ω 1 ^ 2) * (a * b) ^ 2 / d ^ 4) := by
  simp only [gateEnergy, imageRate, projJac_mulVec, Fin.sum_univ_four, Fin.sum_univ_two, gateCorner]
  simp [cross_apply]
  field_simp
  ring

/-- Each part alone is at most the whole. -/
theorem gate_parts_le (hd : d ≠ 0) (u ω : Vec3) :
    4 * (ω 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 2) ≤ gateEnergy a b d u ω ∧
      4 * (u 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 4) ≤ gateEnergy a b d u ω ∧
      4 * ((ω 0 ^ 2 + ω 1 ^ 2) * (a * b) ^ 2 / d ^ 4) ≤ gateEnergy a b d u ω := by
  rw [gate_energy hd]
  have h1 : 0 ≤ (u 0 / d + ω 1 * (1 + b ^ 2 / d ^ 2)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (u 1 / d - ω 0 * (1 + a ^ 2 / d ^ 2)) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ω 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 2 := by positivity
  have h4 : 0 ≤ u 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 4 := by positivity
  have h5 : 0 ≤ (ω 0 ^ 2 + ω 1 ^ 2) * (a * b) ^ 2 / d ^ 4 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **The error of the distance**: `|u₂| ≤ d² ε / (2 √(a² + b²))`. -/
theorem range_error_le (hd : d ≠ 0) (u ω : Vec3) :
    4 * (a ^ 2 + b ^ 2) * u 2 ^ 2 ≤ d ^ 4 * gateEnergy a b d u ω := by
  have h := (gate_parts_le (a := a) (b := b) hd u ω).2.1
  have : 0 < d ^ 4 := by positivity
  calc _ = d ^ 4 * (4 * (u 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 4)) := by field_simp
    _ ≤ _ := by gcongr

/-- **The error of the roll angle**: `|ω₂| ≤ d ε / (2 √(a² + b²))`. -/
theorem roll_error_le (hd : d ≠ 0) (u ω : Vec3) :
    4 * (a ^ 2 + b ^ 2) * ω 2 ^ 2 ≤ d ^ 2 * gateEnergy a b d u ω := by
  have h := (gate_parts_le (a := a) (b := b) hd u ω).1
  have : 0 < d ^ 2 := by positivity
  calc _ = d ^ 2 * (4 * (ω 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 2)) := by field_simp
    _ ≤ _ := by gcongr

/-- **The error of pitch and yaw**: at most `d² ε / (2 a b)`. -/
theorem angle_error_le (hd : d ≠ 0) (u ω : Vec3) :
    4 * (a * b) ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2) ≤ d ^ 4 * gateEnergy a b d u ω := by
  have h := (gate_parts_le (a := a) (b := b) hd u ω).2.2
  have : 0 < d ^ 4 := by positivity
  calc _ = d ^ 4 * (4 * ((ω 0 ^ 2 + ω 1 ^ 2) * (a * b) ^ 2 / d ^ 4)) := by field_simp
    _ ≤ _ := by gcongr

/-- **Four corners determine all six degrees of freedom** to first order. -/
theorem gate_determined (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) {u ω : Vec3}
    (h : ∀ i, imageRate (gateCorner a b d i) u ω = 0) : u = 0 ∧ ω = 0 := by
  have h0 : gateEnergy a b d u ω = 0 := by simp [gateEnergy, h]
  have h1 := range_error_le (a := a) (b := b) hd u ω
  have h2 := roll_error_le (a := a) (b := b) hd u ω
  have h3 := angle_error_le (a := a) (b := b) hd u ω
  rw [h0, mul_zero] at h1 h2 h3
  have pab : 0 < 4 * (a ^ 2 + b ^ 2) := by positivity
  have pm : 0 < 4 * (a * b) ^ 2 := by positivity
  have e1 := nonpos_of_mul_nonpos_right h1 pab
  have e2 := nonpos_of_mul_nonpos_right h2 pab
  have e3 := nonpos_of_mul_nonpos_right h3 pm
  have z2 : u 2 = 0 := by nlinarith
  have w2 : ω 2 = 0 := by nlinarith
  have w0 : ω 0 = 0 := by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]
  have w1 : ω 1 = 0 := by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]
  rw [gate_energy hd, z2, w2, w0, w1] at h0
  have s0 : (u 0 / d) ^ 2 = 0 := by
    have := sq_nonneg (u 0 / d); have := sq_nonneg (u 1 / d); simp at h0; linarith
  have s1 : (u 1 / d) ^ 2 = 0 := by
    have := sq_nonneg (u 0 / d); have := sq_nonneg (u 1 / d); simp at h0; linarith
  have z0 : u 0 = 0 := by simpa [hd] using s0
  have z1 : u 1 = 0 := by simpa [hd] using s1
  constructor <;> ext i <;> fin_cases i <;> assumption

/-- **The weakest motion of a distant gate**: turn by `δ` and move sideways so that the middle stays
where it is. The bound `angle_error_le` is attained. -/
theorem yaw_weak (hd : d ≠ 0) (δ : ℝ) :
    d ^ 4 * gateEnergy a b d ![-(δ * (d + b ^ 2 / d)), 0, 0] ![0, δ, 0] =
      4 * (a * b) ^ 2 * δ ^ 2 := by
  rw [gate_energy hd]
  simp
  field_simp
  ring

/-- The same with pitch and height. -/
theorem pitch_weak (hd : d ≠ 0) (θ : ℝ) :
    d ^ 4 * gateEnergy a b d ![0, θ * (d + a ^ 2 / d), 0] ![θ, 0, 0] =
      4 * (a * b) ^ 2 * θ ^ 2 := by
  rw [gate_energy hd]
  simp
  field_simp
  ring

/-! ## What a known angle is worth -/

/-- **With the pitch known** (from an IMU) the error of the height is at most `d ε / 2`. -/
theorem height_error_le_of_known_pitch (hd : d ≠ 0) (u ω : Vec3) (h : ω 0 = 0) :
    4 * u 1 ^ 2 ≤ d ^ 2 * gateEnergy a b d u ω := by
  rw [gate_energy hd, h]
  have h1 : 0 ≤ (u 0 / d + ω 1 * (1 + b ^ 2 / d ^ 2)) ^ 2 + ω 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 2 +
      u 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 4 + (0 ^ 2 + ω 1 ^ 2) * (a * b) ^ 2 / d ^ 4 := by positivity
  have h2 : 0 < d ^ 2 := by positivity
  calc 4 * u 1 ^ 2 = d ^ 2 * (4 * (u 1 / d) ^ 2) := by field_simp
    _ ≤ _ := by gcongr; rw [zero_mul, sub_zero]; linarith

/-- **With the yaw known** the sideways error is at most `d ε / 2`. -/
theorem lateral_error_le_of_known_yaw (hd : d ≠ 0) (u ω : Vec3) (h : ω 1 = 0) :
    4 * u 0 ^ 2 ≤ d ^ 2 * gateEnergy a b d u ω := by
  rw [gate_energy hd, h]
  have h1 : 0 ≤ (u 1 / d - ω 0 * (1 + a ^ 2 / d ^ 2)) ^ 2 + ω 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 2 +
      u 2 ^ 2 * (a ^ 2 + b ^ 2) / d ^ 4 + (ω 0 ^ 2 + 0 ^ 2) * (a * b) ^ 2 / d ^ 4 := by positivity
  have h2 : 0 < d ^ 2 := by positivity
  calc 4 * u 0 ^ 2 = d ^ 2 * (4 * (u 0 / d) ^ 2) := by field_simp
    _ ≤ _ := by gcongr; rw [zero_mul, add_zero]; linarith

/-- **With the pitch unknown** the same change of the image can hide an error of the height that is
`(d² + a²) / (a b)` times as large. -/
theorem height_error_of_unknown_pitch (hd : d ≠ 0) (hab : a * b ≠ 0) (e : ℝ) :
    ∃ u ω : Vec3, u 1 = e ∧
      4 * u 1 ^ 2 = ((d ^ 2 + a ^ 2) / (a * b)) ^ 2 * (d ^ 2 * gateEnergy a b d u ω) := by
  have h1 : d ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h := pitch_weak (a := a) (b := b) hd (e * d / (d ^ 2 + a ^ 2))
  have e1 : e * d / (d ^ 2 + a ^ 2) * (d + a ^ 2 / d) = e := by field_simp
  rw [e1] at h
  refine ⟨![0, e, 0], ![e * d / (d ^ 2 + a ^ 2), 0, 0], rfl, ?_⟩
  have h2 : gateEnergy a b d ![0, e, 0] ![e * d / (d ^ 2 + a ^ 2), 0, 0] =
      4 * (a * b) ^ 2 * (e * d / (d ^ 2 + a ^ 2)) ^ 2 / d ^ 4 := by
    rw [← h]; field_simp
  rw [h2]
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  simp
  field_simp

/-! ## Near the degenerate view of a level edge -/

/-- **Two corners at nearly the height of the camera**: turning by `δ` while moving sideways changes
the image only by `√2 |h| b |δ| / d²`; at `h = 0` not at all (compare `level_edge_ambiguous`). -/
theorem level_edge_weak (hd : d ≠ 0) (h δ : ℝ) :
    ∑ k, imageRate ![-b, h, d] ![-(δ * (d + b ^ 2 / d)), 0, 0] ![0, δ, 0] k ^ 2 +
      ∑ k, imageRate ![b, h, d] ![-(δ * (d + b ^ 2 / d)), 0, 0] ![0, δ, 0] k ^ 2 =
      2 * (h * b * δ / d ^ 2) ^ 2 := by
  simp only [imageRate, projJac_mulVec, Fin.sum_univ_two]
  simp [cross_apply]
  field_simp
  ring

/-! ## The nonlinear problem -/

/-- The images of the corners from the camera position `p.1` and the yaw `p.2`, relative to the
head-on view. -/
noncomputable def gateView (a b d : ℝ) (p : Vec3 × ℝ) : Fin 4 → Fin 2 → ℝ :=
  fun i => proj (camCoords (rotY p.2) p.1 (gateCorner a b d i))

theorem gateCorner_depth (a b d : ℝ) (i : Fin 4) : gateCorner a b d i 2 = d := by
  fin_cases i <;> rfl

theorem rotY_zero : rotY 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotY]

theorem camCoords_zero (X : Vec3) : camCoords (rotY 0) 0 X = X := by
  rw [camCoords, rotY_zero, one_mulVec, sub_zero]

theorem hasDerivAt_rotY (φ : ℝ) :
    HasDerivAt (fun t : ℝ => rotY (t * φ)) !![0, 0, φ; 0, 0, 0; -φ, 0, 0] 0 := by
  have h : HasDerivAt (fun t : ℝ => t * φ) φ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const φ
  have hs := h.sin
  have hc := h.cos
  simp at hs hc
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [rotY]
  all_goals first | exact hasDerivAt_const _ _ | exact hs | exact hc | exact hs.fun_neg

/-- The change of the view along a straight line of parameters. -/
theorem hasDerivAt_gateView (hd : d ≠ 0) (v : Vec3 × ℝ) :
    HasDerivAt (fun t : ℝ => gateView a b d (t • v))
      (fun i => imageRate (gateCorner a b d i) (-v.1) ![0, v.2, 0]) 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have hC : HasDerivAt (fun t : ℝ => t • v.1) v.1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v.1
  have h := hasDerivAt_image_of_pose (hasDerivAt_rotY v.2) (ω := ![0, v.2, 0]) (fun w => ?_) hC
    (X := gateCorner a b d i) (by
      simp only [zero_mul, zero_smul, camCoords_zero, gateCorner_depth]; exact hd)
  · simp only [zero_mul, zero_smul, camCoords_zero] at h
    rw [rotY_zero, one_mulVec] at h
    exact h
  · rw [zero_mul, rotY_zero, one_mulVec]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, cross_apply]

theorem contDiffAt_gateView (hd : d ≠ 0) : ContDiffAt ℝ 1 (gateView a b d) 0 := by
  refine contDiffAt_pi.mpr fun i => ?_
  have h : ∀ k, ContDiff ℝ 1 fun p : Vec3 × ℝ => camCoords (rotY p.2) p.1 (gateCorner a b d i) k := by
    have hp : ∀ j, ContDiff ℝ 1 fun p : Vec3 × ℝ => p.1 j := fun j => by fun_prop
    intro k
    fin_cases k <;>
      simp only [camCoords, rotY, mulVec, dotProduct, Fin.sum_univ_three] <;> simp <;> fun_prop
  have h0 : camCoords (rotY (0 : Vec3 × ℝ).2) (0 : Vec3 × ℝ).1 (gateCorner a b d i) 2 ≠ 0 := by
    simpa only [Prod.snd_zero, Prod.fst_zero, camCoords_zero, gateCorner_depth] using hd
  refine contDiffAt_pi.mpr fun k => ?_
  fin_cases k
  · exact (h 0).contDiffAt.div (h 2).contDiffAt h0
  · exact (h 1).contDiffAt.div (h 2).contDiffAt h0

/-- **Position and yaw depend stably on the image of the gate** near the head-on view, for the true
projection: errors of the image enter with a fixed factor. -/
theorem gate_locally_stable (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    ∃ c > 0, ∃ U ∈ nhds (0 : Vec3 × ℝ), ∀ x ∈ U, ∀ y ∈ U,
      c * ‖x - y‖ ≤ ‖gateView a b d x - gateView a b d y‖ := by
  have hs := (contDiffAt_gateView (a := a) (b := b) hd).hasStrictFDerivAt one_ne_zero
  refine locally_stable hs ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h0 : HasFDerivAt (gateView a b d) (fderiv ℝ (gateView a b d) 0) ((0 : ℝ) • v) := by
    rw [zero_smul]; exact hs.hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => gateView a b d (t • v)) (fderiv ℝ (gateView a b d) 0 v) 0 := by
    have h0' : HasFDerivAt (gateView a b d) (fderiv ℝ (gateView a b d) 0)
        ((fun t : ℝ => t • v) 0) := h0
    have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) h0' hl
    exact this
  have h1 := hc.unique (hasDerivAt_gateView hd v)
  rw [hv] at h1
  obtain ⟨e1, e2⟩ := gate_determined ha hb hd fun i => (congrFun h1 i).symm
  exact Prod.ext (neg_eq_zero.mp e1) (by simpa using congrFun e2 1)

end GeometricEstimation
