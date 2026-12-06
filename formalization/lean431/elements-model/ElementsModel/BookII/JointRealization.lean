import ElementsModel
import Elements.BookII
import ElementsModel.BookII.Applications

/-!
# The joint final-base realization of Book II at ℂ (F005 / PR05, signed clause C13)

**Signed clause C13.**  *"At least one exhibited concrete semantic model jointly
instantiates every final base class and satisfies every named hypothesis reaching a
canonical theorem of Book II."*

**Controller scope (`HANDOFF_IDENTITY.md`, `BOOK_I_FREEZE_CONTROLLER_RULING = NO_EXCEPTION`).**
The whole of `elements-model/` as frozen with Book I — `ElementsModel.lean`, its six modules,
`lakefile.toml` — is protected, so C13 cannot be met by extending
`ElementsModel.elements_base_consistent` in place.  It is met here, **additively**: a new
module under the existing `ElementsModel` library root, at a path no freeze row names
(`elements-model/ElementsModel/BookII/`), built by the explicit target

    cd elements-model && lake build ElementsModel.BookII.JointRealization

which the protected root does not import and a default `lake build` therefore does not
reach.  The protected declaration stays byte-identical
(`python3 tools/protected_guard.py --check` → 839 / 0).

## What the declaration is

`JointFinalBase P` is a **structure** — not a class, not a meta-level instance search —
whose fields are

1. the **twelve** base classes of `elements/Elements/Axioms.lean`, as instance fields, and
2. the **forty** named hypotheses that reach a Book II canonical, as propositional fields;

and `jointFinalBase_C : JointFinalBase ℂ` is a **kernel-checked term** of it, every class
field given by name as the protected `ElementsModel` instance that realizes it, every
hypothesis field by the theorem that proves it at ℂ.  The declaration is concrete: the
kernel has checked that the twelve instances and the forty proofs exist *together*, of one
carrier, in one term.  `#print axioms` closes it over `{propext, Classical.choice,
Quot.sound}`.

## Why these twelve classes and these forty hypotheses — measured, not copied

Both lists are **read off the compiled environment**, and
`books/book-ii/repair-v3/f005_joint_realization_check.sh` re-derives them at check time
and fails if this structure omits one:

* **Classes.**  The union, over `Elements.prop_II_1` … `Elements.prop_II_14`, of the
  instance-implicit binders of each canonical's *type* is exactly the twelve classes below —
  `ElemPlane`, `ElemDim`, `ElemCircleRay`, `ElemCircleCircle`, `ElemSAS`, `ElemAngleArm`,
  `ElemAngleCN5`, `ElemAngles`, `ElemParallel`, `ElemArea`, `ElemAreaCN5`, `ElemAreaHalves`.
  This is the whole of `Axioms.lean`'s class inventory: Book II adds **no** class
  (`tools/v7/source_scan.sh --book II`, zero project axiom; `CLAUDE.md`).  The
  per-canonical binder lists agree, row for row, with the class-change register
  `books/book-ii/repair-v2/RR02_BOUND_BASES.tsv` (the checker compares them), which is the
  book's record of every bound-base change and the commit that made it.
* **Named hypotheses.**  A named hypothesis is a declaration listed in the project's own
  detector baseline, `tools/named-hypotheses.baseline` (55 entries).  It *reaches* a
  canonical when its constant occurs in the transitive constant closure — types **and**
  proof terms — of that canonical.  Under this (the most inclusive) reading, **forty**
  reach some `prop_II_n`: five of Book I's `…Hyp` layer (`AngRayUniqueHyp`,
  `AngSumCongrHyp`, `I18Hyp`, `SSSHyp`, `TriIneqHyp` — through Props. 1.4–1.8, 1.18, 1.20)
  and thirty-five `Elements.I45Research.*` principles of the Prop. 1.45 spine
  (`elements/Elements/I45/`), reached through Prop. 1.45 by II.5's and II.14's
  demonstrations.  Every one has a `P`-generic discharge in `elements/`; the eight whose
  discharge is a *composition* of generic theorems are composed here explicitly.  None is
  assumed by any Book II canonical's statement.

The fifteen baseline entries that do **not** reach Book II are deliberately absent: the
declaration realizes the *final reaching* base, as PR05 asks, not the baseline wholesale.

## What accompanies it

`ElementsModel.BookII.all_fourteen_applications` (`Applications.lean`) is the required
**nondegenerate source-family application packet**: fourteen closed statements over ℂ, one
per canonical, each with its figures and carriers constructed and the canonical's
conclusion intact.

## What this does not claim

Nothing here proves a Book II proposition, changes an interface, or adds an assumption.
`elements_base_consistent` remains the consistency statement of record for the twelve
classes; this declaration is the Book II *joint final-base* realization the signed scope
requires in addition.  No `QUALIFIED_PASS` is claimed.
-/

namespace ElementsModel.BookII

/--
**The final base Book II reaches, as a structure.**  Twelve instance fields — the twelve
classes of `Elements/Axioms.lean`, in the order `Axioms.lean` and
`ElementsModel.elements_base_consistent` list them — and forty propositional fields, the
named hypotheses whose constants reach a Book II canonical (measured; see the module note).

A term of `JointFinalBase P` is a single kernel-checked witness that `P` carries *all* of
them at once.  It is a `structure`, not a `class`: nothing is synthesized when it is used,
and PR05's "no new global class" holds.
-/
structure JointFinalBase (P : Type) where
  /- ### The twelve base classes -/
  [plane        : Elements.ElemPlane P]
  [dim          : Elements.ElemDim P]
  [sas          : Elements.ElemSAS P]
  [angleArm     : Elements.ElemAngleArm P]
  [angles       : Elements.ElemAngles P]
  [angleCN5     : Elements.ElemAngleCN5 P]
  [circleRay    : Elements.ElemCircleRay P]
  [circleCircle : Elements.ElemCircleCircle P]
  [parallel     : Elements.ElemParallel P]
  [area         : Elements.ElemArea P]
  [areaCN5      : Elements.ElemAreaCN5 P]
  [areaHalves   : Elements.ElemAreaHalves P]
  /- ### Book I's named-hypothesis layer, the five members that reach Book II -/
  angRayUniqueHyp : Elements.AngRayUniqueHyp P
  angSumCongrHyp  : Elements.AngSumCongrHyp P
  i18Hyp          : Elements.I18Hyp P
  sssHyp          : Elements.SSSHyp P
  triIneqHyp      : Elements.TriIneqHyp P
  /- ### The Prop. 1.45 spine's research principles that reach Book II (35) -/
  accessibleEndpointToSideS8B           : Elements.I45Research.AccessibleEndpointToSideS8B P
  accessibleSideToEndpointsS8B          : Elements.I45Research.AccessibleSideToEndpointsS8B P
  blockedDiagonalInside                 : Elements.I45Research.BlockedDiagonalInside P
  boundaryExteriorNudgeS8B              : Elements.I45Research.BoundaryExteriorNudgeS8B P
  boundaryPointReachableS8B             : Elements.I45Research.BoundaryPointReachableS8B P
  commonExteriorPointForSplitS8B        : Elements.I45Research.CommonExteriorPointForSplitS8B P
  commonGenericRayForSplitS8B           : Elements.I45Research.CommonGenericRayForSplitS8B P
  emptyEarChordVisible                  : Elements.I45Research.EmptyEarChordVisible P
  emptyEarRadialClearance               : Elements.I45Research.EmptyEarRadialClearance P
  emptyExtremeEarInside                 : Elements.I45Research.EmptyExtremeEarInside P
  genericRayOffLineExists               : Elements.I45Research.GenericRayOffLineExists P
  geometricInternalDiagonalExists       : Elements.I45Research.GeometricInternalDiagonalExists P
  localSegmentInsideTransport           : Elements.I45Research.LocalSegmentInsideTransport P
  maximalLayerExists                    : Elements.I45Research.MaximalLayerExists P
  maximalLayerVisibility                : Elements.I45Research.MaximalLayerVisibility P
  noncollinearGenericRayParity          : Elements.I45Research.NoncollinearGenericRayParity P
  normalizedArcChildrenExists           : Elements.I45Research.NormalizedArcChildrenExists P
  normalizedBoundaryIntersectionS8B     : Elements.I45Research.NormalizedBoundaryIntersectionS8B P
  normalizedBoundaryUnionS8B            : Elements.I45Research.NormalizedBoundaryUnionS8B P
  normalizedInternalSplitSourceSoundS8B : Elements.I45Research.NormalizedInternalSplitSourceSoundS8B P
  normalizedSplitParityXorS8B           : Elements.I45Research.NormalizedSplitParityXorS8B P
  outsideAccessibilityS8B               : Elements.I45Research.OutsideAccessibilityS8B P
  parentOutsideChildrenOutsideS8B       : Elements.I45Research.ParentOutsideChildrenOutsideS8B P
  projectingSliceSeedPrincipleStrict    : Elements.I45Research.ProjectingSliceSeedPrincipleStrict P
  projectingVertexDataExists            : Elements.I45Research.ProjectingVertexDataExists P
  rayTruncationAtTwoCap                 : Elements.I45Research.RayTruncationAtTwoCap P
  sameAspectAccessibilityS8B            : Elements.I45Research.SameAspectAccessibilityS8B P
  segmentParityTransportS8B             : Elements.I45Research.SegmentParityTransportS8B P
  segmentTriangleCrossingParity         : Elements.I45Research.SegmentTriangleCrossingParity P
  simplePolygonRayParityCoherenceS8     : Elements.I45Research.SimplePolygonRayParityCoherenceS8 P
  triangleBoundaryParityPrinciple       : Elements.I45Research.TriangleBoundaryParityPrinciple P
  twoGateAccessibilityExistsS8B         : Elements.I45Research.TwoGateAccessibilityExistsS8B P
  twoRayFarCapExists                    : Elements.I45Research.TwoRayFarCapExists P
  vertexArcSplitExists                  : Elements.I45Research.VertexArcSplitExists P
  wayAspectTransportS8B                 : Elements.I45Research.WayAspectTransportS8B P

open Elements.I45Research in
/--
**ℂ jointly realizes the final base of Book II.**  Each class field is the protected
`ElementsModel` instance, named; each hypothesis field is its proof at ℂ — the five `…Hyp`
from the protected `ElementsModel/Hypotheses.lean`, the thirty-five research principles by
their `P`-generic discharges in `elements/Elements/I45/`, instantiated at `P := ℂ`.

This is the concrete declaration clause C13 asks for: one term, one carrier, every reaching
class and hypothesis, checked by the kernel.  It is not `Meta.synthInstance` at elaboration
time and it is not a list of separate instances.
-/
noncomputable def jointFinalBase_C : JointFinalBase ℂ where
  plane        := ElementsModel.instElemPlane
  dim          := ElementsModel.instElemDim
  sas          := ElementsModel.instElemSAS
  angleArm     := ElementsModel.instElemAngleArm
  angles       := ElementsModel.instElemAngles
  angleCN5     := ElementsModel.instElemAngleCN5
  circleRay    := ElementsModel.instElemCircleRay
  circleCircle := ElementsModel.instElemCircleCircle
  parallel     := ElementsModel.instElemParallel
  area         := ElementsModel.instElemArea
  areaCN5      := ElementsModel.instElemAreaCN5
  areaHalves   := ElementsModel.instElemAreaHalves
  angRayUniqueHyp := ElementsModel.angRayUniqueHyp_model
  angSumCongrHyp  := ElementsModel.angSumCongrHyp_model
  i18Hyp          := ElementsModel.i18Hyp_model
  sssHyp          := ElementsModel.sssHyp_model
  triIneqHyp      := ElementsModel.triIneqHyp_model
  accessibleEndpointToSideS8B           := accessibleEndpointToSideS8B
  accessibleSideToEndpointsS8B          := accessibleSideToEndpointsS8B
  blockedDiagonalInside                 :=
    blockedDiagonalInside_of_transport
      (localSegmentInsideTransport_of_local segmentTriangleCrossingParity)
  boundaryExteriorNudgeS8B              := boundaryExteriorNudgeS8B
  boundaryPointReachableS8B             := boundaryPointReachableS8B
  commonExteriorPointForSplitS8B        := commonExteriorPointForSplitS8B
  commonGenericRayForSplitS8B           := commonGenericRayForSplitS8B
  emptyEarChordVisible                  := emptyEarChordVisible
  emptyEarRadialClearance               := emptyEarRadialClearance
  emptyExtremeEarInside                 :=
    emptyExtremeEarInside_of_transport
      (localSegmentInsideTransport_of_local segmentTriangleCrossingParity)
  genericRayOffLineExists               := genericRayOffLineExists
  geometricInternalDiagonalExists       := geometricInternalDiagonalExists
  localSegmentInsideTransport           :=
    localSegmentInsideTransport_of_local segmentTriangleCrossingParity
  maximalLayerExists                    := maximalLayerExists
  maximalLayerVisibility                := maximalLayerVisibility
  noncollinearGenericRayParity          :=
    noncollinearGenericRayParity_of_triangleParity triangleBoundaryParityPrinciple
  normalizedArcChildrenExists           := normalizedArcChildrenExists
  normalizedBoundaryIntersectionS8B     := normalizedBoundaryIntersectionS8B
  normalizedBoundaryUnionS8B            := normalizedBoundaryUnionS8B
  normalizedInternalSplitSourceSoundS8B := normalizedInternalSplitSourceSoundS8B
  normalizedSplitParityXorS8B           := normalizedSplitParityXorS8B
  outsideAccessibilityS8B               :=
    outsideAccessibilityS8B_of_principles segmentTriangleCrossingParity
      twoGateAccessibilityExistsS8B
  parentOutsideChildrenOutsideS8B       := parentOutsideChildrenOutsideS8B
  projectingSliceSeedPrincipleStrict    := projectingSliceSeedPrincipleStrict
  projectingVertexDataExists            := projectingVertexDataExists
  rayTruncationAtTwoCap                 := rayTruncationAtTwoCap
  sameAspectAccessibilityS8B            :=
    sameAspectAccessibilityS8B_of_principles segmentTriangleCrossingParity
      twoGateAccessibilityExistsS8B
  segmentParityTransportS8B             :=
    segmentParityTransportS8B_of_local segmentTriangleCrossingParity
  segmentTriangleCrossingParity         := segmentTriangleCrossingParity
  simplePolygonRayParityCoherenceS8     := simplePolygonRayParityCoherence
  triangleBoundaryParityPrinciple       := triangleBoundaryParityPrinciple
  twoGateAccessibilityExistsS8B         := twoGateAccessibilityExistsS8B
  twoRayFarCapExists                    := twoRayFarCapExists
  vertexArcSplitExists                  := vertexArcSplitExists
  wayAspectTransportS8B                 :=
    wayAspectTransportS8B_of_local segmentTriangleCrossingParity

/-! ## Audit: only Lean's own three axioms

The declaration and the application packet each close over `{propext, Classical.choice,
Quot.sound}`; a `sorryAx` or a project axiom anywhere beneath them fails this module's
build. -/

/-- info: 'ElementsModel.BookII.jointFinalBase_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jointFinalBase_C

/-- info: 'ElementsModel.BookII.all_fourteen_applications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_fourteen_applications

end ElementsModel.BookII
