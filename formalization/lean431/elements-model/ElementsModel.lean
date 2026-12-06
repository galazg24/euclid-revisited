import ElementsModel.Plane
import ElementsModel.Angles
import ElementsModel.Continuity
import ElementsModel.Parallel
import ElementsModel.Area
import ElementsModel.Hypotheses

/-!
# The model: ℂ is a plane of the *Elements* track

Root module.  **All twelve** type classes of `elements/Elements/Axioms.lean` are
instantiated over ℂ, the area layer (`ElemArea`, `ElemAreaCN5`, `ElemAreaHalves`) included —
see `docs/REPORT-EM2.md`.

Interpretation: points `ℂ`; lines affine spans of point pairs; `Btw` = `Sbtw ℝ`;
`SegCong A B C D` = `dist A B = dist C D`; `AngCong A B C D E F` = `∠ A B C = ∠ D E F`;
`FigEq F G` = equality of the absolute shoelace area of the vertex lists.

**The named-hypothesis layer is covered too** (`ElementsModel/Hypotheses.lean`, stage V4
WS-E4).  All **thirteen** named hypotheses of `elements/` — the `abbrev …Hyp` declarations
listed in `tools/named-hypotheses.baseline` — are proved at ℂ: nine by instantiating the
`P`-generic neutral discharges of `Elements/BookI_08_neutral.lean`, and four
(`SegNondegHyp`, `EquidistOffLineHyp`, `ApexHyp`, `SquareLtHyp`) analytically, because at the
time none of the four had a generic proof.  (Stage V6's WS-A6 has since supplied one for
`SquareLtHyp` — `Elements.squareLtHyp_neutral`, `Elements/BookI_SquareLt.lean` — so `ApexHyp`
is now the only one of the four still without a `P`-generic proof; the analytic proof of
`SquareLtHyp` at ℂ, `squareLtHyp_model`, is unchanged and kept as independent evidence.)  What
this establishes is **satisfiability**, not discharge: no binder is removed from any
proposition of `elements/` *by this module* — `Elements/BookI_48.lean`'s own binder for
`SquareLtHyp` was removed separately, by the generic proof, not by this one.  See that file's
header for the exact reading, and `docs/WS-E4-REPORT.md` for the audit consequence.
-/

namespace ElementsModel

open Complex EuclidModel
open scoped Real

/--
**Consistency of the whole `elements/` axiom base.**  No uniform proof of `False` from the
twelve classes below — the area layer included — can exist, because it would specialise to
ℂ.

This is what `elements/Elements/Model.lean` cannot provide with zero dependencies: its only
instances are the one-dimensional ruler (which refutes `ElemDim` and `ElemCircleCircle`) and
the one-point carrier (which is the negative guard, not a model).
-/
theorem elements_base_consistent :
    ¬ ∀ (P : Type) [Elements.ElemPlane P] [Elements.ElemDim P] [Elements.ElemSAS P]
        [Elements.ElemAngleArm P] [Elements.ElemAngles P] [Elements.ElemAngleCN5 P]
        [Elements.ElemCircleRay P] [Elements.ElemCircleCircle P] [Elements.ElemParallel P]
        [Elements.ElemArea P] [Elements.ElemAreaCN5 P] [Elements.ElemAreaHalves P],
        False :=
  fun h => h ℂ

/--
**Consistency of the nine non-area classes** — the statement `REPORT-EM1` proved, kept so that
the weaker claim is still machine-checked in its own right.
-/
theorem elements_base_consistent_nonarea :
    ¬ ∀ (P : Type) [Elements.ElemPlane P] [Elements.ElemDim P] [Elements.ElemSAS P]
        [Elements.ElemAngleArm P] [Elements.ElemAngles P] [Elements.ElemAngleCN5 P]
        [Elements.ElemCircleRay P] [Elements.ElemCircleCircle P] [Elements.ElemParallel P],
        False :=
  fun h => h ℂ

/-! ## Non-degeneracy: the interpretation collapses nothing -/

/-- The model is two-dimensional: it has the three non-collinear points that kill the
one-point reading. -/
theorem model_three_noncollinear :
    ∃ A B C : ℂ, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ¬ Elements.Collinear A B C :=
  Elements.ElemDim.three_noncollinear

/-- Betweenness is inhabited. -/
theorem model_btw : Elements.Btw (0 : ℂ) 1 2 := by
  show Sbtw ℝ (0 : ℂ) 1 2
  rw [sbtw_iff_param]
  refine ⟨by norm_num, 1 / 2, by norm_num, by norm_num, ?_⟩
  rw [Complex.real_smul]
  norm_num

/-- `SegCong` is **not** the all-true relation. -/
theorem model_segCong_nontrivial : ¬ Elements.SegCong (0 : ℂ) 1 0 2 := by
  show ¬ (dist (0 : ℂ) 1 = dist (0 : ℂ) 2)
  simp only [Complex.dist_eq]
  norm_num

/-- `AngCong` is **not** the all-true relation: a zero angle is not a straight angle. -/
theorem model_angCong_nontrivial : ¬ Elements.AngCong (1 : ℂ) 0 1 1 0 (-1) := by
  show ¬ (EuclideanGeometry.angle (1 : ℂ) 0 1 = EuclideanGeometry.angle (1 : ℂ) 0 (-1))
  have h1 : EuclideanGeometry.angle (1 : ℂ) 0 1 = 0 := by
    show InnerProductGeometry.angle ((1 : ℂ) - 0) ((1 : ℂ) - 0) = 0
    rw [sub_zero]
    exact InnerProductGeometry.angle_self one_ne_zero
  have h2 : EuclideanGeometry.angle (1 : ℂ) 0 (-1) = π := by
    show InnerProductGeometry.angle ((1 : ℂ) - 0) ((-1 : ℂ) - 0) = π
    rw [sub_zero, sub_zero]
    have he : (-1 : ℂ) = -(1 : ℂ) := by ring
    rw [he]
    exact InnerProductGeometry.angle_self_neg_of_nonzero one_ne_zero
  rw [h1, h2]
  exact fun h => Real.pi_ne_zero h.symm

/-! ### The area layer is not degenerate -/

/-- `FigEq` is **not** the all-true relation: two genuine triangles, of areas `1` and `4`. -/
theorem model_area_nontrivial :
    ¬ Elements.FigEq [(0 : ℂ), 1, Complex.I] [(0 : ℂ), 2, 2 * Complex.I] :=
  model_figEq_nontrivial

/-- **`Cut` is inhabited over ℂ**: the unit square is genuinely divided by its diagonal.
Without this the whole area layer would be non-vacuous only in the empty sense — `Dissect`
would have positive instances nowhere, and `cn5_fig` would say nothing (`PLAN-AREA` §0). -/
theorem model_area_cut :
    Elements.Cut [(0 : ℂ), 1, 1 + Complex.I, Complex.I] 0 (1 + Complex.I)
      [(0 : ℂ), 1, 1 + Complex.I] [(1 : ℂ) + Complex.I, Complex.I, 0] :=
  model_cut_witness

/-- **C.N. 5 has teeth**: the whole square is not equal to the half of it cut off by the
diagonal — a *derived* instance of `cn5_fig`, not an assumption. -/
theorem model_area_cn5_nonvacuous :
    ¬ Elements.FigEq [(0 : ℂ), 1, 1 + Complex.I, Complex.I] [(0 : ℂ), 1, 1 + Complex.I] :=
  model_cn5_witness

/-! ## Audit: only Lean's own three axioms are used -/

/--
info: 'ElementsModel.elements_base_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms elements_base_consistent

/--
info: 'ElementsModel.model_area_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms model_area_cut

/--
info: 'ElementsModel.model_area_cn5_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms model_area_cn5_nonvacuous

end ElementsModel
