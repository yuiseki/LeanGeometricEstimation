/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanGeometricEstimation.Level
import LeanGeometricEstimation.Stability

/-!
# The derivative of the camera projection

* `proj Y = (Y₀ / Y₂, Y₁ / Y₂)`, `projJac Y`: its Jacobian (`hasStrictFDerivAt_proj`).
* `projJac_mulVec_eq_zero_iff`: the image does not react to a motion along the ray, and to that
  only.
* `imageRate Y u ω`: the velocity of the image when the point moves relative to the camera with
  `u + ω × Y`; `imageRate_eq` is the interaction matrix of visual servoing written out, and
  `hasDerivAt_image_of_pose` its derivation from a moving camera.
* `reprojection`: the sum of the squared reprojection errors; zero iff every image fits, and
  `hasDerivAt_reprojection`: its derivative.
-/

namespace GeometricEstimation

open Matrix ComputationalGeometry.Camera

/-- The projection to the image plane. -/
noncomputable def proj (Y : Vec3) : Fin 2 → ℝ := ![Y 0 / Y 2, Y 1 / Y 2]

/-- The Jacobian of the projection. -/
noncomputable def projJac (Y : Vec3) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1 / Y 2, 0, -Y 0 / Y 2 ^ 2; 0, 1 / Y 2, -Y 1 / Y 2 ^ 2]

theorem projJac_mulVec (Y v : Vec3) : projJac Y *ᵥ v =
    ![v 0 / Y 2 - Y 0 * v 2 / Y 2 ^ 2, v 1 / Y 2 - Y 1 * v 2 / Y 2 ^ 2] := by
  ext i; fin_cases i <;> simp [projJac, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem hasStrictFDerivAt_proj {Y : Vec3} (h : Y 2 ≠ 0) :
    HasStrictFDerivAt proj (LinearMap.toContinuousLinearMap (projJac Y).mulVecLin) Y := by
  have p : ∀ i, HasStrictFDerivAt (fun Y : Vec3 => Y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) Y := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasStrictFDerivAt
  rw [hasStrictFDerivAt_pi']
  intro i
  have q := fun j => (p j).mul ((hasStrictDerivAt_inv h).comp_hasStrictFDerivAt Y (p 2))
  fin_cases i
  · refine ((q 0).congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [proj, div_eq_mul_inv]
    · ext v
      simp [projJac_mulVec]
      field_simp
      ring
  · refine ((q 1).congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [proj, div_eq_mul_inv]
    · ext v
      simp [projJac_mulVec]
      field_simp
      ring

/-- **Depth is what a single image does not show**, to first order: the image does not move iff the
point moves along its ray. -/
theorem projJac_mulVec_eq_zero_iff {Y : Vec3} (h : Y 2 ≠ 0) (v : Vec3) :
    projJac Y *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • Y := by
  rw [projJac_mulVec]
  constructor
  · intro e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp at e0 e1
    field_simp at e0 e1
    refine ⟨v 2 / Y 2, ?_⟩
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith
  · rintro ⟨t, rfl⟩
    ext i; fin_cases i <;> simp <;> field_simp <;> ring

/-- The velocity of the image of `Y` if `Y` moves with `u + ω × Y`. -/
noncomputable def imageRate (Y u ω : Vec3) : Fin 2 → ℝ := projJac Y *ᵥ (u + ω ⨯₃ Y)

/-- **The interaction matrix**, written out for the image point `(x, y)` at depth `Z`. -/
theorem imageRate_eq {x y Z : ℝ} (hZ : Z ≠ 0) (u ω : Vec3) :
    imageRate ![x * Z, y * Z, Z] u ω =
      ![(u 0 - x * u 2) / Z - x * y * ω 0 + (1 + x ^ 2) * ω 1 - y * ω 2,
        (u 1 - y * u 2) / Z - (1 + y ^ 2) * ω 0 + x * y * ω 1 + x * ω 2] := by
  rw [imageRate, projJac_mulVec]
  ext i; fin_cases i <;> simp [cross_apply] <;> field_simp <;> ring

theorem hasDerivAt_proj_comp {Y : ℝ → Vec3} {Y' : Vec3} {t : ℝ} (h : Y t 2 ≠ 0)
    (hY : HasDerivAt Y Y' t) : HasDerivAt (fun s => proj (Y s)) (projJac (Y t) *ᵥ Y') t :=
  (hasStrictFDerivAt_proj h).hasFDerivAt.comp_hasDerivAt t hY

/-- **The image of a fixed point in a moving camera.** The camera is at `C` with velocity `c`,
and its orientation (world to camera) turns with `ω`, measured in the camera: `R' v = ω × R v`. -/
theorem hasDerivAt_image_of_pose {R : ℝ → Mat3} {C : ℝ → Vec3} {R' : Mat3} {c ω : Vec3} {t : ℝ}
    (hR : HasDerivAt R R' t) (hω : ∀ v, R' *ᵥ v = ω ⨯₃ (R t *ᵥ v)) (hC : HasDerivAt C c t)
    {X : Vec3} (h : camCoords (R t) (C t) X 2 ≠ 0) :
    HasDerivAt (fun s => proj (camCoords (R s) (C s) X))
      (imageRate (camCoords (R t) (C t) X) (-(R t *ᵥ c)) ω) t := by
  refine hasDerivAt_proj_comp h (Y := fun s => camCoords (R s) (C s) X) ?_
  rw [hasDerivAt_pi] at hC ⊢
  have hR' : ∀ i j, HasDerivAt (fun s => R s i j) (R' i j) t := fun i j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hR i) j
  intro i
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hR' i j).mul ((hC j).const_sub (X j))
  refine h1.congr_deriv ?_
  have h2 := congrFun (hω (X - C t)) i
  rw [Pi.add_apply, camCoords, ← h2]
  simp only [mulVec, dotProduct, Pi.neg_apply, Pi.sub_apply, Finset.sum_add_distrib, mul_neg,
    Finset.sum_neg_distrib]
  ring

variable {ι : Type*} [Fintype ι]

/-- The sum of the squared reprojection errors of the camera coordinates `Y` against the
observed image points `z`. -/
noncomputable def reprojection (z : ι → Fin 2 → ℝ) (Y : ι → Vec3) : ℝ :=
  ∑ i, ∑ k, (proj (Y i) k - z i k) ^ 2

theorem reprojection_nonneg (z : ι → Fin 2 → ℝ) (Y : ι → Vec3) : 0 ≤ reprojection z Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem reprojection_eq_zero_iff (z : ι → Fin 2 → ℝ) (Y : ι → Vec3) :
    reprojection z Y = 0 ↔ ∀ i, proj (Y i) = z i := by
  rw [reprojection, Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _]
  simp only [Finset.mem_univ, true_implies, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [sub_eq_zero]

/-- **The derivative of the reprojection error**: twice the residuals times the image rates. It
vanishes where all residuals do. -/
theorem hasDerivAt_reprojection (z : ι → Fin 2 → ℝ) {Y : ℝ → ι → Vec3} {Y' : ι → Vec3} {t : ℝ}
    (h : ∀ i, Y t i 2 ≠ 0) (hY : ∀ i, HasDerivAt (fun s => Y s i) (Y' i) t) :
    HasDerivAt (fun s => reprojection z (Y s))
      (∑ i, ∑ k, 2 * (proj (Y t i) k - z i k) * (projJac (Y t i) *ᵥ Y' i) k) t := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k _ => ?_
  have h1 := hasDerivAt_pi.mp (hasDerivAt_proj_comp (h i) (hY i)) k
  refine ((h1.sub_const (z i k)).pow 2).congr_deriv ?_
  simp

end GeometricEstimation
