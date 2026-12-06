module

public import Elements.Basic

@[expose] public section


/-!
# I.45 repair — foundational boundary/ray/parity vocabulary  (WS-V7-A)

`PLAN-V7.md` §3 (research-artifact porting policy) requires the S1–S8B research content to be
re-derived inside `elements/Elements/` proper.  The packaged research `.lean` files import
research modules (`Elements.I45Research.Triangulate`, `…Cevian`, `…Separation`,
`…OrderTools`) that are **not** part of the frozen V6 tree and are **not** shipped in
`handoff/book-i-v7-completion/`.  Concretely, the frozen tree has *no* polygon-interior
vocabulary at all — the packaged `R0_SOURCE_INVENTORY.md` says so in as many words:

> There is **no interior/inside predicate for a polygon anywhere in the development**.

This module therefore re-establishes that vocabulary, at the exact shapes the packaged
specifications destructure (see `i45-research/supporting/s4/I45_S4_ParityTransportSpec.lean`,
`…/s8a/I45_S8A_SourceSoundnessSpec.lean` and `i45-research/controlling/`).  Everything here
is a **definition**: no axiom, no class field, no `sorry`.

Placement note (`PLAN-V7.md` §4, WS-V7-F / root revision §6): this module was deliberately
kept to definitions whose only inputs are `ElemPlane` primitives plus `figEdges`/`OnSegment`
from `Elements/Axioms.lean`, so that the small certificate core could later be promoted below
`Dissect` without dragging any theorem-side machinery with it.

**That promotion has happened (WS-V7-F, checkpoint V7-6).**  `OnBoundary`, `OnRayFwd`,
`RayMeetsEdge`, `crossings`, `RayGeneric`, `Inside`, `BoundaryVisible`, `ChordInside`,
`VertAdj`, `arcFig` and `ArcSplit` now live in `Elements/Axioms.lean`, in the sub-section
"The I.45 certificate core" immediately above `Dissect`, under the *same* namespace
`Elements.I45Research`; nothing else moved, and no statement changed.  What remains here is
the rest of §§1–5 — `Outside`, `SegMeetsEdge`, `segCrossings`, `SegmentVertexGeneric`,
`NonAdjacentVertices`, `VisibleVertexChord`, and every theorem — because the certificate does
not mention any of it.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. The boundary of a figure -/

theorem onBoundary_of_mem_edge {F : Fig P} {e : P × P} {Z : P}
    (he : e ∈ figEdges F) (hZ : OnSegment e.1 e.2 Z) : OnBoundary F Z :=
  ⟨e, he, hZ⟩

/-- AUXILIARY (re-derived here so that this module needs nothing above `Elements.Basic`).
Every endpoint of an edge of `figEdgesAux first l` is a vertex of `l`, except that an edge's
second endpoint may be the closing vertex `first`. -/
theorem figEdgesAux_mem : ∀ {first : P} {l : List P} {e : P × P},
    e ∈ figEdgesAux first l → e.1 ∈ l ∧ (e.2 ∈ l ∨ e.2 = first)
  | _, [], _, he => by simp [figEdgesAux] at he
  | first, [a], e, he => by
      simp only [figEdgesAux, List.mem_singleton] at he
      subst he
      exact ⟨by simp, Or.inr rfl⟩
  | first, a :: b :: t, e, he => by
      simp only [figEdgesAux, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨by simp, Or.inl (by simp)⟩
      · obtain ⟨h₁, h₂⟩ := figEdgesAux_mem he
        exact ⟨by simp [h₁], by
          rcases h₂ with h | h
          · exact Or.inl (by simp [h])
          · exact Or.inr h⟩

/-- AUXILIARY.  Both endpoints of a boundary edge are vertices of the figure. -/
theorem figEdges_mem {F : Fig P} {e : P × P} (he : e ∈ figEdges F) : e.1 ∈ F ∧ e.2 ∈ F := by
  cases F with
  | nil => simp [figEdges] at he
  | cons a t =>
      obtain ⟨h₁, h₂⟩ := figEdgesAux_mem he
      refine ⟨h₁, ?_⟩
      rcases h₂ with h | h
      · exact h
      · rw [h]; simp

/-! ## 2. Forward rays, crossings, general position -/

theorem onRayFwd_self {Z W : P} (h : W ≠ Z) : OnRayFwd Z W W := ⟨h, onRay_self Z W⟩

/-- The edge `e` meets the open segment `AB` in the strict interior of both. -/
def SegMeetsEdge (A B : P) (e : P × P) : Prop :=
  ∃ X : P, Btw A X B ∧ Btw e.1 X e.2

open Classical in
/-- Number of boundary edges of `F` properly met by the open segment `AB`. -/
noncomputable def segCrossings (F : Fig P) (A B : P) : Nat :=
  (figEdges F).countP (fun e => decide (SegMeetsEdge A B e))

/-- No vertex of `F` lies on the open segment `AB`. -/
def SegmentVertexGeneric (F : Fig P) (A B : P) : Prop :=
  ∀ V ∈ F, ¬ Btw A V B

/-! ## 3. Parity-defined interior and exterior -/

/-- `Z` is **outside** `F`: off the boundary, with some generic forward ray crossing the
boundary an even number of times. -/
def Outside (F : Fig P) (Z : P) : Prop :=
  ¬ OnBoundary F Z ∧
    ∃ W : P, Z ≠ W ∧ RayGeneric F Z W ∧ crossings F Z W % 2 = 0

theorem Inside.not_onBoundary {F : Fig P} {Z : P} (h : Inside F Z) : ¬ OnBoundary F Z := h.1

theorem Outside.not_onBoundary {F : Fig P} {Z : P} (h : Outside F Z) : ¬ OnBoundary F Z := h.1

/-- `Inside` and `Outside` are the only two parities available off the boundary once *some*
generic ray exists. -/
theorem inside_or_outside_of_generic {F : Fig P} {Z W : P}
    (hZ : ¬ OnBoundary F Z) (hZW : Z ≠ W) (hgen : RayGeneric F Z W) :
    Inside F Z ∨ Outside F Z := by
  rcases Nat.mod_two_eq_zero_or_one (crossings F Z W) with h | h
  · exact Or.inr ⟨hZ, W, hZW, hgen, h⟩
  · exact Or.inl ⟨hZ, W, hZW, hgen, h⟩

/-! ## 4. Chords -/

theorem boundaryVisible_of_chordInside {F : Fig P} {A B : P}
    (h : ChordInside F A B) : BoundaryVisible F A B :=
  fun Z hZ => (h Z hZ).1

/-- Two distinct, non-consecutive vertices of `F`. -/
structure NonAdjacentVertices (F : Fig P) (A B : P) : Prop where
  memA : A ∈ F
  memB : B ∈ F
  ne : A ≠ B
  nonadj : ¬ VertAdj F A B

/-- A boundary-visible vertex-to-vertex chord. -/
structure VisibleVertexChord (F : Fig P) (A B : P) : Prop where
  memA : A ∈ F
  memB : B ∈ F
  ne : A ≠ B
  nonadj : ¬ VertAdj F A B
  avoid : BoundaryVisible F A B

/-! ## 5. Cyclic arcs -/

theorem rot_refl (F : Fig P) : Rot F F := ⟨[], F, by simp, by simp⟩

theorem rot_append (u v : List P) : Rot (u ++ v) (v ++ u) := ⟨u, v, rfl, rfl⟩

theorem rot_trans {F H K : Fig P} (h₁ : Rot F H) (h₂ : Rot H K) : Rot F K := by
  obtain ⟨p, s, hF, hH⟩ := h₁
  obtain ⟨q, t, hH', hK⟩ := h₂
  have hsp : s ++ p = q ++ t := by rw [← hH, hH']
  rcases List.append_eq_append_iff.mp hsp with ⟨w, hq, hp⟩ | ⟨w, hs, ht⟩
  · refine ⟨w, t ++ s, ?_, ?_⟩
    · rw [hF, hp]; simp
    · rw [hK, hq]; simp
  · refine ⟨p ++ q, w, ?_, ?_⟩
    · rw [hF, hs]; simp
    · rw [hK, ht]; simp

theorem arcSplit_symm {F : Fig P} {X Y : P} {α β : List P}
    (h : ArcSplit F X α Y β) : ArcSplit F Y β X α := by
  refine rot_trans h ?_
  have := rot_append (X :: α) (Y :: β)
  simpa using this

/-! ## 6. Closed triangles -/

/-- `Z` lies in the closed triangle `ABC` (the synthetic half-plane form used throughout the
packaged research; quoted verbatim in `audit-r4f-checkpoint/CHECKPOINT_AUDIT.md` §B). -/
def InTri (A B C Z : P) : Prop :=
  (∀ l : Line P, On A l → On B l → On Z l ∨ SameSide l C Z) ∧
  (∀ l : Line P, On B l → On C l → On Z l ∨ SameSide l A Z) ∧
  (∀ l : Line P, On C l → On A l → On Z l ∨ SameSide l B Z)

/-- General position needed for the finite triangle-parity lemma (S4). -/
def TriangleVertexGeneric (F : Fig P) (A B C : P) : Prop :=
  SegmentVertexGeneric F A B ∧
  SegmentVertexGeneric F B C ∧
  SegmentVertexGeneric F C A ∧
  ¬ OnBoundary F A ∧ ¬ OnBoundary F B ∧ ¬ OnBoundary F C

end I45Research
end Elements
