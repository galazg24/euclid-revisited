import EuclidModel.Basic
import EuclidModel.Neutral
import EuclidModel.Angle
import EuclidModel.Ordered
import EuclidModel.Congruence
import EuclidModel.EuclidInstance
import EuclidModel.Continuity
import EuclidModel.Area
import EuclidModel.Producers

/-!
# The model: ℂ is a Euclidean plane

Root module.  Everything is machine-checked; the theorems below are the headline results.

The model interprets the abstract base of `lean/Euclid/Axioms.lean` as follows:

* points — `ℂ` (the Gaussian plane, a 2-dimensional real inner product space);
* lines — affine spans of pairs of distinct points (`EuclidModel.L`);
* `On` — membership in the underlying affine subspace;
* `Len` — `ℝ≥0`, with `dist := nndist`;
* `Ang` — `ℝ≥0` (the abstract magnitude algebra, with *total* addition, per audit finding
  F2), with `angle A B C := (EuclideanGeometry.angle A B C).toNNReal`; realised angles are
  exactly the values in `[0, π]`;
* `Btw` — Mathlib's strict betweenness `Sbtw ℝ`.
-/

namespace EuclidModel

/--
**Consistency of the full point-geometry axiom base.**  No uniform proof of `False` from
`[NeutralPlane P] [OrderedPlane P] [CongruencePlane P] [EuclidPlane P] [ContinuityPlane P]`
can exist, because it would specialize to `ℂ`.

This is the theorem `lean/Euclid/Model.lean` could not provide with zero dependencies
(its `ordered_fragment_consistent` covers the order/metric fragment only, and nothing
inhabited guarded `EuclidPlane` or `ContinuityPlane` at all).
-/
theorem full_base_consistent :
    ¬ ∀ (P : Type) [Euclid.NeutralPlane P] [Euclid.OrderedPlane P]
        [Euclid.CongruencePlane P] [Euclid.EuclidPlane P] [Euclid.ContinuityPlane P],
        False :=
  fun h => h ℂ

/-- The model is not degenerate: it has the three noncollinear points demanded by Axiom 6 —
recorded here so nobody mistakes the instance for a vacuous one. -/
theorem model_inhabited : ∃ A B C : ℂ, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ¬ Euclid.Collinear A B C :=
  Euclid.EuclidPlane.three_noncollinear_points

/-- Betweenness in the model is inhabited. -/
theorem model_btw : Euclid.Btw (0 : ℂ) 1 2 := by
  show Sbtw ℝ (0 : ℂ) 1 2
  rw [sbtw_iff_param]
  refine ⟨by norm_num, 1 / 2, by norm_num, by norm_num, ?_⟩
  rw [Complex.real_smul]
  norm_num

/--
**Consistency including the area layer.**  The whole hierarchy — order, congruence, the
book's six axioms, elementary continuity, triangle areas and figure areas — has ℂ as a
common model.
-/
theorem full_base_with_area_consistent :
    ¬ ∀ (P : Type) [Euclid.NeutralPlane P] [Euclid.OrderedPlane P]
        [Euclid.CongruencePlane P] [Euclid.EuclidPlane P] [Euclid.ContinuityPlane P]
        [Euclid.EuclidAreaPlane P] [Euclid.FigurePlane P], False :=
  fun h => h ℂ

/--
**All five proposed area axioms of `lean/Euclid/Pythagoras.lean` hold in the model** (with
`Divides` read as area additivity): the four `Divides` producers and `NondegenerateAreas`.
This is the machine-checked evidence that adopting them as axioms preserves consistency.
-/
theorem proposed_axioms_hold :
    Euclid.DiagonalDivides ℂ ∧ Euclid.FlankDivides ℂ ∧ Euclid.CornerSquareDivides ℂ ∧
      Euclid.SquareTransversalDivides ℂ ∧ Euclid.NondegenerateAreas ℂ :=
  ⟨model_diagonalDivides, model_flankDivides, model_cornerSquareDivides,
    model_squareTransversalDivides, model_nondegenerateAreas⟩

/-! ## Audit: the instances use only Lean's own three axioms -/

/--
info: 'EuclidModel.full_base_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms full_base_consistent

/--
info: 'EuclidModel.full_base_with_area_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms full_base_with_area_consistent

/--
info: 'EuclidModel.proposed_axioms_hold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms proposed_axioms_hold

end EuclidModel
