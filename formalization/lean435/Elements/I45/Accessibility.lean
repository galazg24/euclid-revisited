module

public import Elements.I45.TriangleParity

@[expose] public section


/-!
# I.45 repair — S8B finite polygonal accessibility  (WS-V7-B, spine rows 24–30)

Port of `handoff/book-i-v7-completion/i45-research/controlling/I45_S8B_SourceSoundnessSpec.lean`
§§1–2 per `PLAN-V7.md` §3.  The mathematics is `S8B_SOURCE_SOUNDNESS_CHECKPOINT.md` §§1–5;
the non-circular Forder source map is `S8B_FORDER_TRACE.md`.

The **path representation correction** of the S8B checkpoint §1.1 is carried verbatim: ways
use the *non-cyclic* consecutive edge operator `wayEdgesS8B w = w.zip w.tail`, never the
cyclic `figEdges`.  The checkpoint calls this correction "semantically essential", because
`figEdges` would silently add the closing segment from the last point of a way back to its
first, and outside accessibility does not imply that this extra segment misses the polygon.

Spine rows delivered here:

| row | declaration | status |
|---|---|---|
| 24 | `wayEdgesS8B`, `WayEndpointsS8B`, `BoundaryFreeWayS8B`, `AccessibleS8B` | definitions |
| 25 | `AccessibleEquivalenceS8B` (L1) | **proved** (`accessibleEquivalenceS8B`) |
| 26 | `EndTouchesBoundaryWayS8B` + L2 helpers | definition + **proved** helpers |
| 27 | `AccessibleSideToEndpointsS8B` (L3) | named `Prop` (Forder X.8) |
| 28 | `AccessibleEndpointToSideS8B` (L4) | named `Prop` (Forder X.9) |
| 29 | `BoundaryPointReachableS8B` (L5) | named `Prop` (Forder X.7) |
| 30 | `TwoGateSystemS8B`, `TwoGateAccessibilityExistsS8B` (L6/L7) | named `Prop` (Forder X.10) |

Rows 27–30 are the "genuinely new finite geometry" the checkpoint §14 isolates (L3–L7).
Following the research specification — and the established WS-V7-A/WS-V7-D practice — they
are written as *named `Prop` statements*, never as axioms and never as hypotheses of a
completed canonical theorem, so that each may be discharged independently.

**Lean repair recorded** (`PLAN-V7.md` §3.3, package finding 2).  The research file declares

```lean
structure TwoGateSystemS8B (F : Fig P) : Prop where
  D₀ D₁ : P
  …
```

which cannot elaborate: a `Prop`-valued structure admits no large elimination, so it may not
carry point *data*.  Repaired exactly as WS-V7-D repaired `MaximalCornerBlocker`: the two
gates are existentially quantified inside a genuine `Prop`, and every remaining research
field name (`off₀`, `off₁`, `every`, `oppositeParity`) survives as a real projection of
`TwoGateDataS8B`.  The row-30 statement `Nonempty (TwoGateSystemS8B F)` is preserved verbatim.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 0. List algebra for non-cyclic ways

`Elements` has **zero external dependencies** (`elements/lakefile.toml`), so the handful of
`List.head?`/`List.getLast?`/`zip` facts the way algebra needs are proved here rather than
imported.
-/

/-- The head of a nonempty list, as an existence statement. -/
theorem exists_cons_of_head? : ∀ {l : List P} {X : P}, l.head? = some X → ∃ v, l = X :: v
  | [], _, h => by simp [List.head?] at h
  | a :: t, X, h => by
      simp only [List.head?, Option.some.injEq] at h
      exact ⟨t, by rw [h]⟩

/-- The last entry of a nonempty list, as an existence statement. -/
theorem exists_concat_of_getLast? : ∀ {l : List P} {Y : P}, l.getLast? = some Y → ∃ u, l = u ++ [Y]
  | [], _, h => by simp [List.getLast?] at h
  | [a], Y, h => by
      simp only [List.getLast?, List.getLast, Option.some.injEq] at h
      exact ⟨[], by simp [h]⟩
  | a :: b :: t, Y, h => by
      have h' : (b :: t).getLast? = some Y := by
        simpa [List.getLast?, List.getLast] using h
      obtain ⟨u, hu⟩ := exists_concat_of_getLast? h'
      exact ⟨a :: u, by rw [hu]; simp⟩

theorem getLast?_concat : ∀ (u : List P) (Y : P), (u ++ [Y]).getLast? = some Y
  | [], Y => rfl
  | [a], Y => rfl
  | a :: b :: t, Y => by
      have := getLast?_concat (b :: t) Y
      simpa [List.getLast?, List.getLast] using this

theorem getLast?_append_cons : ∀ (u : List P) (Y : P) (v : List P),
    (u ++ Y :: v).getLast? = (Y :: v).getLast?
  | [], _, _ => rfl
  | [a], Y, v => rfl
  | a :: b :: t, Y, v => by
      have := getLast?_append_cons (b :: t) Y v
      simpa [List.getLast?, List.getLast] using this

theorem head?_append_cons : ∀ (u : List P) (Y : P) (v : List P),
    (u ++ Y :: v).head? = (u ++ [Y]).head?
  | [], _, _ => rfl
  | a :: t, Y, v => rfl

/-! ## 1. Genuine finite polygonal ways (spine row 24) -/

/-- Consecutive, **non-cyclic** edges of a finite way (S8B checkpoint §1.1). -/
def wayEdgesS8B (w : List P) : List (P × P) :=
  w.zip w.tail

@[simp] theorem wayEdgesS8B_nil : wayEdgesS8B ([] : List P) = [] := rfl

@[simp] theorem wayEdgesS8B_singleton (a : P) : wayEdgesS8B [a] = [] := rfl

@[simp] theorem wayEdgesS8B_cons_cons (a b : P) (t : List P) :
    wayEdgesS8B (a :: b :: t) = (a, b) :: wayEdgesS8B (b :: t) := rfl

/-- Membership in `wayEdgesS8B` is exactly consecutiveness in the list. -/
theorem mem_wayEdgesS8B_iff : ∀ {w : List P} {e : P × P},
    e ∈ wayEdgesS8B w ↔ ∃ pre suf : List P, w = pre ++ e.1 :: e.2 :: suf
  | [], e => by
      simp only [wayEdgesS8B_nil, List.not_mem_nil, false_iff, not_exists]
      intro pre suf h
      cases pre <;> simp at h
  | [a], e => by
      simp only [wayEdgesS8B_singleton, List.not_mem_nil, false_iff, not_exists]
      intro pre suf h
      cases pre with
      | nil => simp at h
      | cons c pre' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨-, h⟩ := h
          cases pre' <;> simp at h
  | a :: b :: t, e => by
      rw [wayEdgesS8B_cons_cons, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨[], t, rfl⟩
        · obtain ⟨pre, suf, hw⟩ := mem_wayEdgesS8B_iff.1 h
          exact ⟨a :: pre, suf, by rw [List.cons_append, ← hw]⟩
      · rintro ⟨pre, suf, hw⟩
        cases pre with
        | nil =>
            left
            simp only [List.nil_append, List.cons.injEq] at hw
            obtain ⟨h₁, h₂, -⟩ := hw
            exact Prod.ext h₁.symm h₂.symm
        | cons c pre' =>
            right
            simp only [List.cons_append, List.cons.injEq] at hw
            exact mem_wayEdgesS8B_iff.2 ⟨pre', suf, hw.2⟩

/-- Reversing a way swaps its edges. -/
theorem mem_wayEdgesS8B_reverse {w : List P} {e : P × P}
    (h : e ∈ wayEdgesS8B w.reverse) : (e.2, e.1) ∈ wayEdgesS8B w := by
  obtain ⟨pre, suf, hw⟩ := mem_wayEdgesS8B_iff.1 h
  refine mem_wayEdgesS8B_iff.2 ⟨suf.reverse, pre.reverse, ?_⟩
  have : w.reverse.reverse = (pre ++ e.1 :: e.2 :: suf).reverse := by rw [hw]
  rw [List.reverse_reverse] at this
  simpa using this

/-- Splitting a concatenated way at its junction. -/
theorem mem_wayEdgesS8B_append : ∀ (u : List P) {Y : P} {v : List P} {e : P × P},
    e ∈ wayEdgesS8B (u ++ Y :: v) →
    e ∈ wayEdgesS8B (u ++ [Y]) ∨ e ∈ wayEdgesS8B (Y :: v)
  | [], _, _, _, h => Or.inr h
  | [c], Y, v, e, h => by
      rw [List.singleton_append, wayEdgesS8B_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl (by simp)
      · exact Or.inr h
  | c :: d :: u', Y, v, e, h => by
      rw [List.cons_append, List.cons_append, wayEdgesS8B_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl (by rw [List.cons_append, List.cons_append, wayEdgesS8B_cons_cons]; simp)
      · rw [← List.cons_append] at h
        rcases mem_wayEdgesS8B_append (d :: u') h with h' | h'
        · refine Or.inl ?_
          rw [List.cons_append, List.cons_append, wayEdgesS8B_cons_cons, List.mem_cons]
          exact Or.inr (by rw [← List.cons_append]; exact h')
        · exact Or.inr h'

/-- Endpoints of a finite way. -/
def WayEndpointsS8B (X Y : P) (w : List P) : Prop :=
  w.head? = some X ∧ w.getLast? = some Y

/-- A finite polygonal way whose **closed** consecutive segments all avoid the polygon
boundary. -/
def BoundaryFreeWayS8B (F : Fig P) (X Y : P) : Prop :=
  ∃ w : List P,
    WayEndpointsS8B X Y w ∧
    ∀ e ∈ wayEdgesS8B w,
      ∀ Z : P, OnSegment e.1 e.2 Z → ¬ OnBoundary F Z

/-- Finite polygonal accessibility (spine row 24). -/
def AccessibleS8B (F : Fig P) (X Y : P) : Prop :=
  BoundaryFreeWayS8B F X Y

/-! ## 2. L1 — accessibility is an equivalence off the boundary (spine row 25) -/

theorem onSegment_symm {U V X : P} (h : OnSegment U V X) : OnSegment V U X := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (ElemPlane.btw_symm h))

/-- Reflexivity: the singleton way. -/
theorem accessibleS8B_refl (F : Fig P) (X : P) : AccessibleS8B F X X :=
  ⟨[X], ⟨rfl, rfl⟩, by intro e he; simp at he⟩

/-- Symmetry: reverse the list. -/
theorem accessibleS8B_symm {F : Fig P} {X Y : P}
    (h : AccessibleS8B F X Y) : AccessibleS8B F Y X := by
  obtain ⟨w, ⟨hhead, hlast⟩, hfree⟩ := h
  obtain ⟨u, rfl⟩ := exists_concat_of_getLast? hlast
  obtain ⟨v, hv⟩ := exists_cons_of_head? hhead
  refine ⟨(u ++ [Y]).reverse, ⟨?_, ?_⟩, ?_⟩
  · simp
  · rw [hv, List.reverse_cons]
    exact getLast?_concat _ _
  · intro e he Z hZ
    exact hfree _ (mem_wayEdgesS8B_reverse he) Z (onSegment_symm hZ)

/-- Transitivity: concatenate at the common endpoint. -/
theorem accessibleS8B_trans {F : Fig P} {X Y Z : P}
    (h₁ : AccessibleS8B F X Y) (h₂ : AccessibleS8B F Y Z) : AccessibleS8B F X Z := by
  obtain ⟨w₁, ⟨hhead₁, hlast₁⟩, hfree₁⟩ := h₁
  obtain ⟨w₂, ⟨hhead₂, hlast₂⟩, hfree₂⟩ := h₂
  obtain ⟨u, rfl⟩ := exists_concat_of_getLast? hlast₁
  obtain ⟨v, rfl⟩ := exists_cons_of_head? hhead₂
  refine ⟨u ++ Y :: v, ⟨?_, ?_⟩, ?_⟩
  · rw [head?_append_cons]; exact hhead₁
  · rw [getLast?_append_cons]; exact hlast₂
  · intro e he W hW
    rcases mem_wayEdgesS8B_append u he with h | h
    · exact hfree₁ _ h W hW
    · exact hfree₂ _ h W hW

/-- **S8B-L1** (spine row 25).  Boundary-free accessibility is an equivalence relation. -/
def AccessibleEquivalenceS8B (P : Type u) [ElemPlane P] : Prop :=
  (∀ {F : Fig P} {X : P}, ¬ OnBoundary F X → AccessibleS8B F X X) ∧
  (∀ {F : Fig P} {X Y : P}, AccessibleS8B F X Y → AccessibleS8B F Y X) ∧
  (∀ {F : Fig P} {X Y Z : P},
      AccessibleS8B F X Y → AccessibleS8B F Y Z → AccessibleS8B F X Z)

/-- **Spine row 25 is proved** — by finite list algebra alone. -/
theorem accessibleEquivalenceS8B : AccessibleEquivalenceS8B P :=
  ⟨fun {F} {X} _ => accessibleS8B_refl F X,
   fun h => accessibleS8B_symm h,
   fun h₁ h₂ => accessibleS8B_trans h₁ h₂⟩

/-! ## 3. L2 — the temporary "one boundary endpoint" relation (spine row 26) -/

/--
A way may reach one prescribed boundary point at its final endpoint while avoiding the
boundary everywhere else.  This is the temporary relation used in the Forder X.7 induction.
-/
def EndTouchesBoundaryWayS8B (F : Fig P) (X C : P) : Prop :=
  OnBoundary F C ∧ ¬ OnBoundary F X ∧
  ∃ w : List P,
    WayEndpointsS8B X C w ∧
    ∀ e ∈ wayEdgesS8B w,
      ∀ Z : P, OnSegment e.1 e.2 Z →
        (Z = C ∨ ¬ OnBoundary F Z)

/-- **L2 helper** (`IMPLEMENTATION_NAME_FLEXIBLE`).  The one-segment case: a point off the
boundary whose segment to a boundary point `C` meets the boundary only at `C`. -/
theorem endTouchesBoundaryWayS8B_of_segment {F : Fig P} {X C : P}
    (hC : OnBoundary F C) (hX : ¬ OnBoundary F X)
    (hseg : ∀ Z : P, OnSegment X C Z → Z = C ∨ ¬ OnBoundary F Z) :
    EndTouchesBoundaryWayS8B F X C := by
  refine ⟨hC, hX, [X, C], ⟨rfl, rfl⟩, ?_⟩
  intro e he Z hZ
  have : e = (X, C) := by simpa using he
  subst this
  exact hseg Z hZ

/-- **L2 helper** (`IMPLEMENTATION_NAME_FLEXIBLE`).  Prefixing a boundary-free way: this is
the composition move the Forder X.7/X.8/X.9 induction performs at every step. -/
theorem endTouchesBoundaryWayS8B_of_accessible {F : Fig P} {X X' C : P}
    (hacc : AccessibleS8B F X X') (hX : ¬ OnBoundary F X)
    (hend : EndTouchesBoundaryWayS8B F X' C) :
    EndTouchesBoundaryWayS8B F X C := by
  obtain ⟨hC, _, w₂, ⟨hhead₂, hlast₂⟩, hfree₂⟩ := hend
  obtain ⟨w₁, ⟨hhead₁, hlast₁⟩, hfree₁⟩ := hacc
  obtain ⟨u, rfl⟩ := exists_concat_of_getLast? hlast₁
  obtain ⟨v, rfl⟩ := exists_cons_of_head? hhead₂
  refine ⟨hC, hX, u ++ X' :: v, ⟨?_, ?_⟩, ?_⟩
  · rw [head?_append_cons]; exact hhead₁
  · rw [getLast?_append_cons]; exact hlast₂
  · intro e he W hW
    rcases mem_wayEdgesS8B_append u he with h | h
    · exact Or.inr (hfree₁ _ h W hW)
    · exact hfree₂ _ h W hW

/-- **L2 helper** (`IMPLEMENTATION_NAME_FLEXIBLE`).  The last move of the two-gate argument
(S8B checkpoint §2, step A2) is the converse composition: a way that ends *at* the boundary
point `C` is turned into a genuinely boundary-free way by re-targeting its final segment.
This helper records the residual obligation in isolation. -/
theorem accessibleS8B_of_endTouches_of_detour {F : Fig P} {X C D : P}
    (hend : EndTouchesBoundaryWayS8B F X C)
    (hdetour : ∀ w : List P, WayEndpointsS8B X C w →
      (∀ e ∈ wayEdgesS8B w, ∀ Z : P, OnSegment e.1 e.2 Z → (Z = C ∨ ¬ OnBoundary F Z)) →
      AccessibleS8B F X D) :
    AccessibleS8B F X D := by
  obtain ⟨-, -, w, hw, hfree⟩ := hend
  exact hdetour w hw hfree

/-! ## 4. Forder X.8, X.9, X.7 in finite list form (spine rows 27–29)

These are the genuinely new finite order geometry of the S8B programme (checkpoint §14:
"Only L3–L7 and L17 contain genuinely new finite geometry").  They are stated verbatim from
the controlling research specification, as named `Prop`s. -/

/-- **S8B-L3** (spine row 27; Forder X.8).  Side interior accessible ⟹ both endpoints
accessible. -/
def AccessibleSideToEndpointsS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {B A C D : P},
    SimpleRectilinearFig F →
    (A, D) ∈ figEdges F →
    Btw A C D →
    EndTouchesBoundaryWayS8B F B C →
    EndTouchesBoundaryWayS8B F B A ∧
    EndTouchesBoundaryWayS8B F B D

/-- **S8B-L4** (spine row 28; Forder X.9).  Accessible endpoint ⟹ any point of an adjacent
open side accessible. -/
def AccessibleEndpointToSideS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {B A C D : P},
    SimpleRectilinearFig F →
    (A, D) ∈ figEdges F →
    Btw A C D →
    EndTouchesBoundaryWayS8B F B A →
    EndTouchesBoundaryWayS8B F B C

/-- **S8B-L5** (spine row 29; finite Forder X.7).  Every off-boundary point reaches every
prescribed boundary point, meeting the boundary only there. -/
def BoundaryPointReachableS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {B C : P},
    SimpleRectilinearFig F →
    ¬ OnBoundary F B →
    OnBoundary F C →
    EndTouchesBoundaryWayS8B F B C

/-! ## 5. The two-gate system (spine row 30) -/

/--
The research fields of `TwoGateSystemS8B` **for named gates** `D₀`, `D₁`.

`oppositeParity` is a *derived output* of the chosen transversal, not an input: the segment
joining the two gates has exactly one proper side crossing (S8B checkpoint §4).
-/
structure TwoGateDataS8B (F : Fig P) (D₀ D₁ : P) : Prop where
  off₀ : ¬ OnBoundary F D₀
  off₁ : ¬ OnBoundary F D₁
  every : ∀ B : P, ¬ OnBoundary F B →
    AccessibleS8B F B D₀ ∨ AccessibleS8B F B D₁
  oppositeParity :
    ∃ W₀ W₁ : P,
      D₀ ≠ W₀ ∧ D₁ ≠ W₁ ∧
      RayGeneric F D₀ W₀ ∧ RayGeneric F D₁ W₁ ∧
      crossings F D₀ W₀ % 2 ≠ crossings F D₁ W₁ % 2

/-- A two-gate system for one simple polygon (spine row 30).  See the module header for the
recorded `Prop`-with-data repair: the two gate points are existentially quantified, every
other research field survives as a projection of `TwoGateDataS8B`. -/
def TwoGateSystemS8B (F : Fig P) : Prop :=
  ∃ D₀ D₁ : P, TwoGateDataS8B F D₀ D₁

/-- **S8B-L6/L7** (spine row 30; finite Forder X.10 plus the one-crossing parity
calculation). -/
def TwoGateAccessibilityExistsS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ F : Fig P, SimpleRectilinearFig F → Nonempty (TwoGateSystemS8B F)

end I45Research
end Elements
