module

public import Elements.I45.GeneralPosition

@[expose] public section


/-!
# I.45 repair — S4 parity transport  (WS-V7-A, prerequisite P05)

Port of `handoff/book-i-v7-completion/i45-research/supporting/s4/I45_S4_ParityTransportSpec.lean`
per `PLAN-V7.md` §3.  `SegMeetsEdge`, `segCrossings`, `SegmentVertexGeneric` and
`TriangleVertexGeneric` were placed in `Elements/I45/Core.lean` (they are shared vocabulary);
this module carries the S4 principles themselves.

Spine prerequisite **P05**: `TriangleBoundaryParityPrinciple`, `FarCapExistence`,
`VisibleVertexRayParityTransport`, `chordInside_of_visible_transport_s4`
(consumers: rows 3, 4, 6, 9, 10, **20**, 31).

Following the research file, the deep finite lemmas are *named `Prop` specifications*, not
axioms and not hypotheses of any completed theorem here.  `S4_ASPECT_TRANSPORT_CHECKPOINT.md`
records the mathematics; the Lean discharge of `TriangleBoundaryParityPrinciple` is the one
outstanding S4 obligation, and `Elements/I45/SourceSoundness.lean` reduces the whole S8A
layer to exactly it.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. Elementary facts about `segCrossings` -/

theorem segMeetsEdge_symm {A B : P} {e : P × P} (h : SegMeetsEdge A B e) :
    SegMeetsEdge B A e := by
  obtain ⟨X, hX, he⟩ := h
  exact ⟨X, ElemPlane.btw_symm hX, he⟩

theorem segCrossings_symm (F : Fig P) (A B : P) :
    segCrossings F A B = segCrossings F B A := by
  classical
  refine List.countP_congr ?_
  intro e _
  by_cases h : SegMeetsEdge A B e
  · simp [decide_eq_true_eq, h, segMeetsEdge_symm h]
  · have h' : ¬ SegMeetsEdge B A e := fun hx => h (segMeetsEdge_symm hx)
    simp [decide_eq_true_eq, h, h']

/-! ## 2. S4-L5: the triangle boundary parity principle -/

/--
**S4-L5.**  A closed polygonal cycle meets the boundary of a generic nondegenerate triangle
an even number of times.

The mathematical proof (recorded in `S4_ASPECT_TRANSPORT_CHECKPOINT.md`) is finite: `InTri`
is convex, one edge crosses the triangle boundary with parity equal to the XOR of its two
endpoints' `InTri` labels, and the labels telescope around the cyclic vertex list.
-/
def TriangleBoundaryParityPrinciple (P : Type u) [ElemPlane P] : Prop :=
  ∀ (F : Fig P) (A B C : P), SimpleRectilinearFig F → ¬ Collinear A B C →
    TriangleVertexGeneric F A B C →
    (segCrossings F A B + segCrossings F B C + segCrossings F C A) % 2 = 0

/-! ## 3. S4-L3: a far cap beyond the whole polygon in one direction -/

/-- A cap line beyond the whole finite polygon in the direction of a given generic seed ray. -/
structure FarCap (F : Fig P) (J W : P) where
  chordLine : Line P
  rayLine : Line P
  capLine : Line P
  T : P
  Jray : On J rayLine
  Wray : On W rayLine
  Tcap : On T capLine
  Tray : OnRay J W T
  transverse : rayLine ≠ chordLine
  allNear : ∀ V ∈ F, SameSide capLine J V

/-- **S4-L3.**  Finite forward-cap existence. -/
def FarCapExistence (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B J W : P}, SimpleRectilinearFig F → A ∈ F → B ∈ F →
    Btw A J B → J ≠ W → RayGeneric F J W →
    ∃ cap : FarCap F J W, On A cap.chordLine ∧ On B cap.chordLine ∧
      Parallel cap.capLine cap.chordLine

/-! ## 4. The S4 transport statement and its immediate consequence -/

/--
The exact ray-parity transport statement S4 proves mathematically.  It is specialised to a
visible vertex chord, because membership of `A,B` is what excludes a seed ray collinear with
the chord.
-/
def VisibleVertexRayParityTransport (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B J Z W : P}, SimpleRectilinearFig F →
    VisibleVertexChord F A B → Btw A J B → Btw A Z B →
    J ≠ W → RayGeneric F J W →
    ∃ S : P, Z ≠ S ∧ RayGeneric F Z S ∧
      crossings F Z S % 2 = crossings F J W % 2

/-- Once parity transport is available, the parity-defined `ChordInside` clause follows
immediately from one inside seed. -/
theorem chordInside_of_visible_transport_s4
    (htransport : VisibleVertexRayParityTransport P)
    {F : Fig P} {A B : P} (hF : SimpleRectilinearFig F)
    (hch : VisibleVertexChord F A B)
    (hseed : ∃ J : P, Btw A J B ∧ Inside F J) : ChordInside F A B := by
  intro Z hAZB
  obtain ⟨J, hAJB, hJbd, W, hJW, hgen, hodd⟩ := hseed
  obtain ⟨S, hZS, hSgen, hpar⟩ :=
    htransport hF hch hAJB hAZB hJW hgen
  refine ⟨hch.avoid Z hAZB, S, hZS, hSgen, ?_⟩
  rw [hpar, hodd]

/-- The theorem that replaces S3's bare-order `VisibleChordInsidePrinciple` on the I.45
completion path. -/
def VisibleChordInsideAtI45Interface (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B : P}, SimpleRectilinearFig F → VisibleVertexChord F A B →
    (∃ J : P, Btw A J B ∧ Inside F J) → ChordInside F A B

/-- `VisibleVertexRayParityTransport` discharges it. -/
theorem visibleChordInsideAtI45Interface_of_transport
    (htransport : VisibleVertexRayParityTransport P) :
    VisibleChordInsideAtI45Interface P :=
  fun hF hch hseed => chordInside_of_visible_transport_s4 htransport hF hch hseed

end I45Research
end Elements
