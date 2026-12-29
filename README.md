# LeanGeometricEstimation

What the image of known points tells about the pose of a camera, in Lean 4 with
Mathlib. How many points are needed, what changes when roll and pitch are
known, which ambiguities remain, and where lens distortion can be undone.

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

## What is not claimed

- The theorems are about exact images. They do not say how an error in the
  image points changes the pose; near the ambiguous cases it can be large.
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
