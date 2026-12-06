module

public import Elements.I45.ForderGates
public import Elements.I45.ForderReach
public import Elements.I45.ForderCorner
public import Elements.I45.NudgeEngine

@[expose] public section


/-!
# I.45 repair — the S8B accessibility chain, threaded  (WS-V7-B2)

The four accessibility rows of `Elements/I45/Accessibility.lean` and the two normalized-split
rows of `Elements/I45/NormalizedSplit.lean` are now linked by theorems only.  Reading the
chain off:

| row | statement | proved in |
|---|---|---|
| 27 | `AccessibleSideToEndpointsS8B` | `accessibleSideToEndpointsS8B` (`ForderAccess.lean`) |
| 28 | `AccessibleEndpointToSideS8B` | `accessibleEndpointToSideS8B` (`ForderCorner.lean`) |
| 29 | `BoundaryPointReachableS8B` | `…_of_endpointToSide` (`ForderReach.lean`) + row 28 |
| 30 | `TwoGateAccessibilityExistsS8B` | `…_of_reachable` (`ForderGates.lean`) + row 29 |
| 40 | `ParentOutsideChildrenOutsideS8B` | `…_of_gate` (`NormalizedSplit.lean` §10) + row 30 |
| 41 | `BoundaryExteriorNudgeS8B` | `boundaryExteriorNudgeS8B` (`NudgeEngine.lean`) |
| 42 | `NormalizedInternalSplitSourceSoundS8B` | `…_of_gate` (`NudgeEngine.lean`) + row 30 |

Every one of them is now a **theorem with no named input at all**.  This module states the
composites, so that the whole S8B accessibility and normalized-split layer is visibly
unconditional: no axiom, no class field, no ambient hypothesis, and in particular no
`StableInside`, supplied `TwoRegion`, supplied accessibility, Jordan axiom, triangulation or
I.45 premise occurs anywhere in it.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

section Chain

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/-- **Spine row 29 is proved outright** (finite Forder X.7). -/
theorem boundaryPointReachableS8B : BoundaryPointReachableS8B P :=
  boundaryPointReachableS8B_of_endpointToSide accessibleEndpointToSideS8B

/-- **Spine row 30 is proved outright** (finite Forder X.10, with the one-crossing parity
calculation).  Every field of `TwoGateDataS8B` is theorem-produced. -/
theorem twoGateAccessibilityExistsS8B : TwoGateAccessibilityExistsS8B P :=
  twoGateAccessibilityExistsS8B_of_reachable boundaryPointReachableS8B

variable [ElemParallel P]

/-- **Spine row 40 is proved outright** (L16, no leakage). -/
theorem parentOutsideChildrenOutsideS8B : ParentOutsideChildrenOutsideS8B P :=
  parentOutsideChildrenOutsideS8B_of_gate twoGateAccessibilityExistsS8B

/--
**Spine row 42 is proved outright.**

The source meaning of one recursive dissection step, with the entire S8B chain — rows 27–30,
40, 41 and the WS-V7-A triangle parity — discharged as theorems and nothing assumed.
-/
theorem normalizedInternalSplitSourceSoundS8B : NormalizedInternalSplitSourceSoundS8B P :=
  normalizedInternalSplitSourceSoundS8B_of_gate twoGateAccessibilityExistsS8B

end Chain

/-! ## Audit -/

/-- info: 'Elements.I45Research.boundaryPointReachableS8B' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundaryPointReachableS8B

/-- info: 'Elements.I45Research.twoGateAccessibilityExistsS8B' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoGateAccessibilityExistsS8B

/-- info: 'Elements.I45Research.parentOutsideChildrenOutsideS8B' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parentOutsideChildrenOutsideS8B

/-- info: 'Elements.I45Research.normalizedInternalSplitSourceSoundS8B' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalizedInternalSplitSourceSoundS8B

end I45Research
end Elements
