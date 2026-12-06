module

public import Elements.I45.WayTransport
public import Elements.I45.NormalizedTriangulation

@[expose] public section


/-!
# I.45 repair — finite cyclic edge algebra of a chord split  (WS-V7-C, spine rows 34–42)

Support module for `Elements/I45/NormalizedSplit.lean` (S8B L11–L18).  Everything here is
finite list/edge bookkeeping about `figEdges`, `Rot` and `arcFig`; no geometry beyond the
definition of `OnSegment` occurs.

The one organising identity is

```text
figEdges (a :: t) = wayEdgesS8B (a :: t) ++ [(figLast a t, a)]
```

— the cyclic edge list of a figure is its **non-cyclic** consecutive chain (spine row 24's
`wayEdgesS8B`, already proved in `Elements/I45/Accessibility.lean`) followed by the single
closing edge.  Everything else follows by list surgery on that.

`PLAN-V7.md` §3 porting policy: the packaged research imports an `Elements.I45Research.Triangulate`
module which ships nowhere in `handoff/`; these facts are its cyclic-list content, re-derived.

No axiom, no `sorry`, no `partial`, no `unsafe`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  The last vertex of a nonempty list -/

/-- The last entry of the nonempty list `a :: t`. -/
def figLast : P → List P → P
  | a, [] => a
  | _, b :: t => figLast b t

omit [ElemPlane P] in
@[simp] theorem figLast_nil (a : P) : figLast a ([] : List P) = a := rfl

omit [ElemPlane P] in
@[simp] theorem figLast_cons (a b : P) (t : List P) : figLast a (b :: t) = figLast b t := rfl

omit [ElemPlane P] in
theorem figLast_concat : ∀ (a : P) (l : List P) (d : P), figLast a (l ++ [d]) = d
  | _, [], _ => rfl
  | _, b :: t, d => by rw [List.cons_append, figLast_cons, figLast_concat b t d]

omit [ElemPlane P] in
theorem figLast_eq_of_concat {a : P} {t δ : List P} {d : P} (h : a :: t = δ ++ [d]) :
    figLast a t = d := by
  cases δ with
  | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      rw [h.2, figLast_nil, h.1]
  | cons c δ' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rw [h.2, figLast_concat]

omit [ElemPlane P] in
theorem figLast_append_cons : ∀ (a : P) (u : List P) (b : P) (v : List P),
    figLast a (u ++ b :: v) = figLast b v
  | _, [], _, _ => rfl
  | _, c :: u', b, v => by
      rw [List.cons_append, figLast_cons, figLast_append_cons c u' b v]

/-! ## §2  The cyclic edge list is the chain plus one closing edge -/

theorem figEdgesAux_eq_chain : ∀ (first a : P) (t : List P),
    figEdgesAux first (a :: t) = wayEdgesS8B (a :: t) ++ [(figLast a t, first)]
  | _, _, [] => rfl
  | first, a, b :: t => by
      rw [figEdgesAux, figEdgesAux_eq_chain first b t, wayEdgesS8B_cons_cons,
        figLast_cons, List.cons_append]

/-- **The organising identity.**  The cyclic edge list of `a :: t` is its non-cyclic
consecutive chain followed by the closing edge. -/
theorem figEdges_cons_eq (a : P) (t : List P) :
    figEdges (a :: t) = wayEdgesS8B (a :: t) ++ [(figLast a t, a)] :=
  figEdgesAux_eq_chain a a t

/-! ## §3  Chains of concatenations -/

theorem wayEdgesS8B_append_cons : ∀ (a : P) (u : List P) (b : P) (v : List P),
    wayEdgesS8B ((a :: u) ++ (b :: v))
      = wayEdgesS8B (a :: u) ++ (figLast a u, b) :: wayEdgesS8B (b :: v)
  | _, [], _, _ => rfl
  | a, c :: u', b, v => by
      rw [List.cons_append, List.cons_append, wayEdgesS8B_cons_cons,
        ← List.cons_append, wayEdgesS8B_append_cons c u' b v,
        wayEdgesS8B_cons_cons, figLast_cons, List.cons_append]

/-- Appending to a way only adds edges. -/
theorem mem_wayEdgesS8B_of_append {u v : List P} {e : P × P}
    (h : e ∈ wayEdgesS8B u) : e ∈ wayEdgesS8B (u ++ v) := by
  obtain ⟨pre, suf, hu⟩ := mem_wayEdgesS8B_iff.1 h
  refine mem_wayEdgesS8B_iff.2 ⟨pre, suf ++ v, ?_⟩
  rw [hu]; simp

/-- Both endpoints of a chain edge are entries of the list. -/
theorem mem_of_mem_wayEdgesS8B {w : List P} {e : P × P} (h : e ∈ wayEdgesS8B w) :
    e.1 ∈ w ∧ e.2 ∈ w := by
  obtain ⟨pre, suf, hw⟩ := mem_wayEdgesS8B_iff.1 h
  subst hw
  exact ⟨by simp, by simp⟩

/-! ## §4  Rotation invariance -/

theorem countP_figEdges_append_comm (p : P × P → Bool) (u v : List P) :
    (figEdges (u ++ v)).countP p = (figEdges (v ++ u)).countP p := by
  match u, v with
  | [], v => simp
  | u, [] => simp
  | a :: u', b :: v' =>
      rw [List.cons_append, figEdges_cons_eq, List.cons_append, figEdges_cons_eq,
        ← List.cons_append, ← List.cons_append,
        wayEdgesS8B_append_cons a u' b v', wayEdgesS8B_append_cons b v' a u',
        figLast_append_cons a u' b v', figLast_append_cons b v' a u']
      simp only [List.countP_append, List.countP_cons]
      omega

theorem mem_figEdges_append_comm {u v : List P} {e : P × P}
    (h : e ∈ figEdges (u ++ v)) : e ∈ figEdges (v ++ u) := by
  match u, v with
  | [], v => simpa using h
  | u, [] => simpa using h
  | a :: u', b :: v' =>
      rw [List.cons_append, figEdges_cons_eq, ← List.cons_append,
        wayEdgesS8B_append_cons a u' b v', figLast_append_cons a u' b v'] at h
      rw [List.cons_append, figEdges_cons_eq, ← List.cons_append,
        wayEdgesS8B_append_cons b v' a u', figLast_append_cons b v' a u']
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with (h | h | h) | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))

/-- A rotation of a figure has exactly the same boundary edges. -/
theorem mem_figEdges_rot {F H : Fig P} (h : Rot F H) {e : P × P}
    (he : e ∈ figEdges F) : e ∈ figEdges H := by
  obtain ⟨p, s, hF, hH⟩ := h
  subst hF; subst hH
  exact mem_figEdges_append_comm he

/-- A rotation of a figure has exactly the same boundary. -/
theorem onBoundary_rot {F H : Fig P} (h : Rot F H) (Z : P) :
    OnBoundary F Z ↔ OnBoundary H Z := by
  obtain ⟨p, s, hF, hH⟩ := h
  subst hF; subst hH
  constructor
  · rintro ⟨e, he, hZ⟩; exact ⟨e, mem_figEdges_append_comm he, hZ⟩
  · rintro ⟨e, he, hZ⟩; exact ⟨e, mem_figEdges_append_comm he, hZ⟩

/-- A rotation of a figure has exactly the same ray crossing numbers. -/
theorem crossings_rot {F H : Fig P} (h : Rot F H) (Z W : P) :
    crossings F Z W = crossings H Z W := by
  classical
  obtain ⟨p, s, hF, hH⟩ := h
  subst hF; subst hH
  exact countP_figEdges_append_comm _ p s


/-! ## §5  Distinctness under rotation -/

omit [ElemPlane P] in
theorem allDistinct_append : ∀ (u v : List P),
    AllDistinct (u ++ v) ↔ (AllDistinct u ∧ AllDistinct v ∧ ∀ x ∈ u, ∀ y ∈ v, x ≠ y)
  | [], v => by simp [AllDistinct]
  | a :: u', v => by
      simp only [List.cons_append, AllDistinct, allDistinct_append u' v]
      constructor
      · rintro ⟨hne, hu, hv, hcross⟩
        refine ⟨⟨fun x hx => hne x (List.mem_append_left _ hx), hu⟩, hv, ?_⟩
        intro x hx y hy
        rcases List.mem_cons.1 hx with h | h
        · exact h ▸ hne y (List.mem_append_right _ hy)
        · exact hcross x h y hy
      · rintro ⟨⟨hne, hu⟩, hv, hcross⟩
        refine ⟨?_, hu, hv, fun x hx y hy => hcross x (List.mem_cons_of_mem a hx) y hy⟩
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact hne x h
        · exact hcross a (by simp) x h

omit [ElemPlane P] in
theorem mem_of_rot {F H : Fig P} (h : Rot F H) {x : P} (hx : x ∈ H) : x ∈ F := by
  obtain ⟨p, s, hF, hH⟩ := h
  subst hF; subst hH
  rcases List.mem_append.1 hx with k | k
  · exact List.mem_append_right _ k
  · exact List.mem_append_left _ k

omit [ElemPlane P] in
theorem allDistinct_rot {F H : Fig P} (h : Rot F H) (hd : AllDistinct F) : AllDistinct H := by
  obtain ⟨p, s, hF, hH⟩ := h
  subst hF; subst hH
  obtain ⟨hp, hs, hcross⟩ := (allDistinct_append p s).1 hd
  exact (allDistinct_append s p).2 ⟨hs, hp, fun x hx y hy => Ne.symm (hcross y hy x hx)⟩

omit [ElemPlane P] in
theorem figLast_mem_cons : ∀ (a : P) (t : List P), figLast a t ∈ a :: t
  | _, [] => by simp
  | a, b :: t => by
      rw [figLast_cons]
      exact List.mem_cons_of_mem a (figLast_mem_cons b t)

omit [ElemPlane P] in
theorem figLast_mem_of_ne_nil : ∀ (a : P) (t : List P), t ≠ [] → figLast a t ∈ t
  | _, [], h => absurd rfl h
  | _, b :: t, _ => figLast_mem_cons b t

/-- Both endpoints of a boundary edge of an all-distinct figure with at least two vertices
are distinct.  (`figEdges_ne` of `Elements/BookI_45_simple.lean`, re-proved here: that module
is *below* canonical I.45 and importing it would close a cycle.) -/
theorem figEdges_ne_i45 {F : Fig P} (hlen : 2 ≤ F.length) (hd : AllDistinct F)
    {e : P × P} (he : e ∈ figEdges F) : e.1 ≠ e.2 := by
  match F, hlen, hd, he with
  | a :: t, hlen, hd, he =>
      rw [figEdges_cons_eq, List.mem_append, List.mem_singleton] at he
      have ht : t ≠ [] := by
        rintro rfl; simp at hlen
      rcases he with he | rfl
      · obtain ⟨pre, suf, hw⟩ := mem_wayEdgesS8B_iff.1 he
        rw [hw] at hd
        obtain ⟨-, hd', -⟩ := (allDistinct_append pre (e.1 :: e.2 :: suf)).1 hd
        exact hd'.1 e.2 (by simp)
      · exact fun h => hd.1 _ (figLast_mem_of_ne_nil a t ht) h.symm

/-! ## §6  The two arcs of a vertex-to-vertex split -/

/-- The open chain of boundary edges from `X` along `γ` to `Y`: everything of the child
`arcFig X γ Y` except its closing chord edge. -/
def arcChain (X : P) (γ : List P) (Y : P) : List (P × P) :=
  wayEdgesS8B (X :: γ) ++ [(figLast X γ, Y)]

theorem figEdges_arcFig (X : P) (γ : List P) (Y : P) :
    figEdges (arcFig X γ Y) = arcChain X γ Y ++ [(Y, X)] := by
  show figEdges (X :: (γ ++ [Y])) = _
  rw [figEdges_cons_eq, figLast_concat, arcChain, ← List.cons_append,
    show (X :: γ) ++ [Y] = (X :: γ) ++ (Y :: ([] : List P)) from rfl,
    wayEdgesS8B_append_cons X γ Y []]
  simp

/-- The parent's own edge list, split at the two chord endpoints. -/
theorem figEdges_arcSplitList (A : P) (α : List P) (B : P) (β : List P) :
    figEdges (A :: α ++ B :: β) = arcChain A α B ++ arcChain B β A := by
  show figEdges (A :: (α ++ B :: β)) = _
  rw [figEdges_cons_eq, figLast_append_cons, ← List.cons_append,
    wayEdgesS8B_append_cons A α B β, arcChain, arcChain]
  simp

theorem arcChain_cons (X C : P) (γ : List P) (Y : P) :
    arcChain X (C :: γ) Y = (X, C) :: arcChain C γ Y := by
  rw [arcChain, arcChain, wayEdgesS8B_cons_cons, figLast_cons, List.cons_append]

theorem arcChain_concat (X : P) (γ : List P) (D Y : P) :
    arcChain X (γ ++ [D]) Y = arcChain X γ D ++ [(D, Y)] := by
  rw [arcChain, arcChain, figLast_concat, ← List.cons_append,
    wayEdgesS8B_append_cons X γ D []]
  simp

/-- Both endpoints of an arc-chain edge are vertices of that arc. -/
theorem mem_arcList_of_mem_arcChain {X : P} {γ : List P} {Y : P} {e : P × P}
    (he : e ∈ arcChain X γ Y) : e.1 ∈ X :: γ ++ [Y] ∧ e.2 ∈ X :: γ ++ [Y] := by
  rw [arcChain, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · obtain ⟨h₁, h₂⟩ := mem_of_mem_wayEdgesS8B he
    exact ⟨List.mem_append_left _ h₁, List.mem_append_left _ h₂⟩
  · exact ⟨List.mem_append_left _ (figLast_mem_cons X γ), by simp⟩

omit [ElemPlane P] in
/-- The two arcs of an all-distinct cyclic list share exactly the two cut vertices. -/
theorem eq_of_mem_both_arcs {A B : P} {α β : List P}
    (hd : AllDistinct (A :: α ++ B :: β)) {x : P}
    (hα : x ∈ A :: α ++ [B]) (hβ : x ∈ B :: β ++ [A]) : x = A ∨ x = B := by
  obtain ⟨hdα, hdβ, hcross⟩ := (allDistinct_append (A :: α) (B :: β)).1 hd
  rw [List.mem_append, List.mem_singleton] at hα hβ
  rcases hα with hx | rfl
  · rcases List.mem_cons.1 hx with h | h
    · exact Or.inl h
    · exfalso
      rcases hβ with hy | rfl
      · exact hcross x hx x hy rfl
      · exact hdα.1 x h rfl
  · exact Or.inr rfl

/-! ## §7  Crossing counts of an edge list -/

open Classical in
/-- The number of edges of a finite edge list properly met by the forward ray `Z→W`. -/
noncomputable def edgeCrossings (c : List (P × P)) (Z W : P) : Nat :=
  c.countP (fun e => decide (RayMeetsEdge Z W e))

theorem crossings_eq_edgeCrossings (F : Fig P) (Z W : P) :
    crossings F Z W = edgeCrossings (figEdges F) Z W := rfl

theorem edgeCrossings_append (c d : List (P × P)) (Z W : P) :
    edgeCrossings (c ++ d) Z W = edgeCrossings c Z W + edgeCrossings d Z W := by
  classical
  simp [edgeCrossings, List.countP_append]

/-- `1` if the forward ray `Z→W` properly meets the edge `(U,V)`, `0` otherwise. -/
noncomputable def edgeInd (Z W U V : P) : Nat := edgeCrossings [(U, V)] Z W

theorem edgeCrossings_cons (U V : P) (c : List (P × P)) (Z W : P) :
    edgeCrossings ((U, V) :: c) Z W = edgeInd Z W U V + edgeCrossings c Z W :=
  edgeCrossings_append [(U, V)] c Z W

theorem edgeInd_symm (Z W U V : P) : edgeInd Z W U V = edgeInd Z W V U := by
  classical
  have h : RayMeetsEdge Z W (U, V) ↔ RayMeetsEdge Z W (V, U) := by
    constructor
    · rintro ⟨X, hX, hb⟩; exact ⟨X, hX, ElemPlane.btw_symm hb⟩
    · rintro ⟨X, hX, hb⟩; exact ⟨X, hX, ElemPlane.btw_symm hb⟩
  by_cases hx : RayMeetsEdge Z W (U, V)
  · simp [edgeInd, edgeCrossings, hx, h.1 hx]
  · have hy : ¬ RayMeetsEdge Z W (V, U) := fun k => hx (h.2 k)
    simp [edgeInd, edgeCrossings, hx, hy]

end I45Research
end Elements
