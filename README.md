# LeanGeometricEstimation

What the image of known points tells about the pose of a camera, in Lean 4 with
Mathlib. How many points are needed, what changes when roll and pitch are
known, which ambiguities remain, how errors of the image become errors of the
pose, and where lens distortion can be undone.

Cameras, rotations and projection come from
[LeanComputationalGeometry](https://github.com/yuiseki/LeanComputationalGeometry).

## What is proved

A pose is a rotation (world to camera) and a position. Points are in front of
the camera and labelled: it is known which image belongs to which point.

| Known beforehand | Points seen | Pose |
|---|---|---|
| nothing | three | not determined: `three_points_ambiguous` |
| nothing | four in a plane, no three on a line, camera not in the plane | determined: `pose_unique_of_quad`, `pose_unique_of_parallelogram` |
| full orientation | one | not determined: `one_point_ambiguous` |
| full orientation | two, camera not on their line | determined: `position_unique` |
| roll and pitch | two above each other | never determined: `vertical_edge_ambiguous` |
| roll and pitch | two at equal height, camera at another height | determined: `pose_unique_of_level_edge` |
| roll and pitch | two at the camera's own height | not determined in general: `level_edge_ambiguous` |
| roll and pitch | two above each other and a third | determined, with conditions: `pose_unique_of_vertical_edge_and_point` |
| roll and pitch | the four corners of an upright rectangle | always determined: `gate_pose_unique` |

- `Symmetry.lean`: an object that is symmetric under a rotation looks the same
  from symmetric places (`symmetry_ambiguity`); a flat square frame looks from
  behind as from in front (`front_back_ambiguity`); in a parallel projection,
  the limit of a distant object, a tilted plane has a mirror twin with the same
  image (`mirror_twin`).
- `Distortion.lean`: radial distortion `(1 + k₁ r² + k₂ r⁴) v` can be undone
  within the radius where `1 + 3 k₁ r² + 5 k₂ r⁴ > 0` (`distort_injOn`), and
  folds back farther out (`distort_folds_back`).

### Errors

- `Jacobian.lean`: the Jacobian of the projection, the interaction matrix of a
  moving camera (`imageRate_eq`, `hasDerivAt_image_of_pose`), the reprojection
  error and its derivative.
- `Conditioning.lean`: the least singular value `σ` of a linear problem. Least
  squares turns noise `n` into an error of at most `‖n‖ / σ`, attained for the
  worst noise; relative errors grow at most by the condition number. At a
  distance `η` from a degenerate problem `σ ≤ η` (`error_near_degenerate`).
  A second sensor never hurts, and improves the worst case iff it sees every
  weakest direction of the first (`minStretch_lt_fuse_iff`).
- `Stability.lean`: an injective derivative makes the nonlinear problem stable
  near that point, with an error bound for every estimate that fits at least as
  well as the truth.
- `Covariance.lean`: `G Σ Gᵀ` for the error of least squares, `s (Jᵀ J)⁻¹` for
  white noise, and more information makes it smaller.
- `Gate.lean`: a rectangle of half width `b` and half height `a`, seen head on
  from the distance `d`. For a change of all image coordinates of norm `ε`:

| Error of | at most | |
|---|---|---|
| distance | `d² ε / (2 √(a² + b²))` | `range_error_le` |
| roll | `d ε / (2 √(a² + b²))` | `roll_error_le` |
| pitch, yaw | `d² ε / (2 a b)` | `angle_error_le`, attained: `yaw_weak`, `pitch_weak` |
| height, pitch known | `d ε / 2` | `height_error_le_of_known_pitch` |
| height, pitch unknown | `(d² + a²) / (a b)` times that is possible | `height_error_of_unknown_pitch` |
| sideways, yaw known | `d ε / 2` | `lateral_error_le_of_known_yaw` |

  Two corners at the height `h` relative to the camera leave a yaw error that
  grows like `1 / |h|` (`level_edge_weak`). `gate_locally_stable` is the
  statement for the true, nonlinear projection.

### Wrong correspondences

`Correspondence.lean`: the corners of the outer frame taken for those of the opening fit without residual, in every picture, at the
wrong distance (`size_confusion`, `size_confusion_frames`); so does a permutation by a symmetry (`relabel_fits`); mounting and attitude
enter by their product (`mount_confusion`); repeating a picture determines nothing new (`repeat_injective_iff`); the error of
Jacobians by finite differences (`difference_quotient_error`, `difference_quotient_unbounded`).

`Association.lean`: landmarks taken for their neighbours in every view, by a camera that is off by the same `d` each time. It fits all views
exactly if a landmark stands at `l + d` for every landmark `l` that was seen (`shifted_fits_iff`). So only which landmarks were seen counts, not how
often (`repeated_view`); all of finitely many are enough (`all_seen_identifiable`), an even row without its end is not
(`row_ambiguous`). The attitude is taken as known, and images as exact.

## What is not claimed

- The table for the gate is to first order and for the head-on view.
  `gate_locally_stable` does not give the size of the neighbourhood.
- The tables of points are about exact images.
- Uniqueness is not an algorithm, and says nothing about the convergence of
  iterative solvers.
- `three_points_ambiguous` gives one example with two poses, not the bound of
  four poses for three points.
- A heading is determined as a rotation, that is up to full turns.

## Build

Lean v4.35.0, Mathlib v4.35.0.

    lake exe cache get
    lake build
    scripts/audit.sh

`lake build` also checks that every declaration depends only on `propext`,
`Classical.choice` and `Quot.sound` (`Axioms.lean`).

License: Apache-2.0.
