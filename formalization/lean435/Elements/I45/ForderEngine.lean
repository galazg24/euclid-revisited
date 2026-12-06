module

public import Elements.I45.TriangleParityProof
public import Elements.I45.Accessibility
public import Elements.I45.NormalizedSplit

@[expose] public section


/-!
# I.45 repair — the Forder X.7–X.10 engine  (WS-V7-B, spine rows 27–30)

`Elements/I45/Accessibility.lean` states the four open rows of the S8B spine as named
`Prop`s (never axioms, never class fields):

| row | statement | Forder |
|---|---|---|
| 27 | `AccessibleSideToEndpointsS8B` | X.8 |
| 28 | `AccessibleEndpointToSideS8B` | X.9 |
| 29 | `BoundaryPointReachableS8B` | X.7 |
| 30 | `TwoGateAccessibilityExistsS8B` | X.10 |

`tools/v7/WSV7B_OBSTRUCTION.md` isolates a single new geometric obligation shared by rows
27, 28 and 30:

> a nondegenerate triangle whose closed region contains no vertex of `F` and whose two sides
> other than the new one are already known boundary-free, plus `SimpleRectilinearFig`'s
> nonadjacent-edge-disjointness clause, implies the third side is boundary-free.

This module **proves** that lemma (`emptyTriangle_third_side_boundaryFree`, §1) from the
WS-V7-A parity toolkit — it is not a new Pasch argument at all, but a direct corollary of the
just-proved `segmentTriangleCrossingParity`: an edge of `F` whose two endpoints are outside
the closed triangle crosses an even number of the triangle's sides, and if two of the three
sides are already known to be missed the third must be missed too.  Note that the
nonadjacent-edge-disjointness clause of `SimpleRectilinearFig` turns out **not** to be
needed: the "no vertex of `F` inside" hypothesis already carries the whole argument.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. The empty-triangle lemma (`WSV7B_OBSTRUCTION.md`, row 27 item 2)

The obligation the obstruction record calls "the single real obstruction shared by rows 27,
28 and 30".
-/

/-- The closed triangle boundary is contained in the closed triangle. -/
theorem inTri_of_onTriangleBoundary {A B C Z : P} (hnc : ¬ Collinear A B C)
    (h : OnTriangleBoundary A B C Z) : InTri A B C Z := by
  rcases h with h | h | h
  · exact inTri_of_onSegment_ab hnc h
  · exact inTri_of_onSegment_bc hnc h
  · exact inTri_of_onSegment_ca hnc h

/-- Everything on a boundary-free closed segment is off the boundary — in particular both of
its endpoints. -/
theorem not_onBoundary_of_free_left {F : Fig P} {A B : P}
    (h : ∀ Z : P, OnSegment A B Z → ¬ OnBoundary F Z) : ¬ OnBoundary F A :=
  h A (Or.inl rfl)

theorem not_onBoundary_of_free_right {F : Fig P} {A B : P}
    (h : ∀ Z : P, OnSegment A B Z → ¬ OnBoundary F Z) : ¬ OnBoundary F B :=
  h B (Or.inr (Or.inl rfl))

/--
**The empty-triangle lemma.**

Let `ABC` be a nondegenerate triangle whose *closed* region contains no vertex of `F`, and
suppose the two closed sides `AB` and `BC` miss the boundary of `F` entirely.  Then the third
closed side `CA` misses it too.

Proof: let `Z` be a point of `CA` on the boundary, carried by the closed edge `e` of `F`.
Both endpoints of `e` are vertices of `F`, hence outside the closed triangle; so `Z` is
strictly inside `e`, and by `segmentTriangleCrossingParity` the open segment `e` crosses an
even number of the triangle's sides.  It crosses neither `AB` nor `BC` (those are
boundary-free), hence not `CA` either — contradicting the crossing at `Z`.
-/
theorem emptyTriangle_third_side_boundaryFree [ElemDim P] {F : Fig P} {A B C : P}
    (hnc : ¬ Collinear A B C)
    (hempty : ∀ V ∈ F, ¬ InTri A B C V)
    (hAB : ∀ Z : P, OnSegment A B Z → ¬ OnBoundary F Z)
    (hBC : ∀ Z : P, OnSegment B C Z → ¬ OnBoundary F Z) :
    ∀ Z : P, OnSegment C A Z → ¬ OnBoundary F Z := by
  classical
  rintro Z hZ ⟨e, he, hZe⟩
  obtain ⟨hm₁, hm₂⟩ := figEdges_mem he
  -- neither endpoint of `e` lies in the closed triangle
  have hU : ¬ InTri A B C e.1 := hempty _ hm₁
  have hV : ¬ InTri A B C e.2 := hempty _ hm₂
  have hbU : ¬ OnTriangleBoundary A B C e.1 := fun h => hU (inTri_of_onTriangleBoundary hnc h)
  have hbV : ¬ OnTriangleBoundary A B C e.2 := fun h => hV (inTri_of_onTriangleBoundary hnc h)
  -- the triangle's own vertices are off the boundary, hence off the closed edge `e`
  have hAoff : ¬ OnBoundary F A := not_onBoundary_of_free_left hAB
  have hBoff : ¬ OnBoundary F B := not_onBoundary_of_free_right hAB
  have hCoff : ¬ OnBoundary F C := not_onBoundary_of_free_right hBC
  have hsA : ¬ OnSegment e.1 e.2 A := fun h => hAoff ⟨e, he, h⟩
  have hsB : ¬ OnSegment e.1 e.2 B := fun h => hBoff ⟨e, he, h⟩
  have hsC : ¬ OnSegment e.1 e.2 C := fun h => hCoff ⟨e, he, h⟩
  -- the parity identity for the segment `e` against the triangle
  have hpar := segmentTriangleCrossingParity (P := P) hnc hbU hbV hsA hsB hsC
  rw [ind_neg hU, ind_neg hV] at hpar
  -- neither `AB` nor `BC` is crossed
  have hnAB : ¬ SegMeetsEdge A B (e.1, e.2) := by
    rintro ⟨X, hX, hXe⟩
    exact hAB X (Or.inr (Or.inr hX)) ⟨e, he, Or.inr (Or.inr hXe)⟩
  have hnBC : ¬ SegMeetsEdge B C (e.1, e.2) := by
    rintro ⟨X, hX, hXe⟩
    exact hBC X (Or.inr (Or.inr hX)) ⟨e, he, Or.inr (Or.inr hXe)⟩
  rw [ind_neg hnAB, ind_neg hnBC] at hpar
  -- hence `CA` is not crossed either
  have hnCA : ¬ SegMeetsEdge C A (e.1, e.2) := by
    intro h
    rw [ind_pos h] at hpar
    exact absurd hpar (by decide)
  -- but `Z` is exactly such a crossing
  rcases hZ with rfl | rfl | hZb
  · exact hCoff ⟨e, he, hZe⟩
  · exact hAoff ⟨e, he, hZe⟩
  · rcases hZe with rfl | rfl | hZe'
    · exact hU (inTri_of_onSegment_ca hnc (Or.inr (Or.inr hZb)))
    · exact hV (inTri_of_onSegment_ca hnc (Or.inr (Or.inr hZb)))
    · exact hnCA ⟨Z, hZb, hZe'⟩

/-- The `AB`/`CA` form: the two known-free sides share the vertex `A`. -/
theorem emptyTriangle_third_side_boundaryFree' [ElemDim P] {F : Fig P} {A B C : P}
    (hnc : ¬ Collinear A B C)
    (hempty : ∀ V ∈ F, ¬ InTri A B C V)
    (hAB : ∀ Z : P, OnSegment A B Z → ¬ OnBoundary F Z)
    (hCA : ∀ Z : P, OnSegment C A Z → ¬ OnBoundary F Z) :
    ∀ Z : P, OnSegment B C Z → ¬ OnBoundary F Z := by
  have h :=
    emptyTriangle_third_side_boundaryFree (F := F) (A := C) (B := A) (C := B)
      (notCollinear_rot (notCollinear_rot hnc))
      (fun V hV => fun hin => hempty V hV (inTri_rot.mp hin))
      hCA hAB
  exact h

/-! ## 2. The cyclic edge list has no reversed edge

One finite-list fact about `figEdges` that the local parity calculation of §3 needs and that
is not yet anywhere in the tree: an accepted figure never carries a boundary edge together
with its reverse.  This is exactly what the "consecutive edges are noncollinear" clause of
`SimpleRectilinearFig` cannot say — its proviso `f.2 ≠ e.1` excludes the reversed pair — so
it has to come from `AllDistinct` plus the length clause instead.

`figEdgesAux_nodup` / `figEdges_nodup` / `countP_eq_one_of_unique`
(`Elements/I45/InternalDiagonal.lean` §10) supply the counting half and are reused verbatim.
-/

/-- AUXILIARY.  A cyclic edge chain whose closing vertex lies **outside** the vertex list
never contains an edge together with its reverse. -/
theorem figEdgesAux_no_reverse : ∀ {first : P} {l : List P} {x y : P},
    AllDistinct l → first ∉ l →
    (x, y) ∈ figEdgesAux first l → (y, x) ∈ figEdgesAux first l → False
  | _, [], _, _, _, _, h, _ => by simp [figEdgesAux] at h
  | first, [c], x, y, _, hf, h₁, h₂ => by
      simp only [figEdgesAux, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact hf (by rw [← h₁.2, h₂.1]; exact List.mem_singleton_self c)
  | first, c :: d :: t, x, y, hd, hf, h₁, h₂ => by
      have hcd : c ≠ d := hd.1 d (by simp)
      have key : ∀ {u : P}, (u, c) ∈ figEdgesAux first (d :: t) → False := by
        intro u hu
        rcases (figEdgesAux_mem hu).2 with h | h
        · exact hd.1 c h rfl
        · exact hf (by rw [← h]; exact List.mem_cons_self ..)
      simp only [figEdgesAux, List.mem_cons, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | h₁
      · rcases h₂ with ⟨h, -⟩ | h₂
        · exact hcd h.symm
        · exact key h₂
      · rcases h₂ with ⟨rfl, rfl⟩ | h₂
        · exact key h₁
        · exact figEdgesAux_no_reverse hd.2 (fun h => hf (List.mem_cons_of_mem c h)) h₁ h₂

/-- **No boundary edge of an accepted figure occurs reversed.** -/
theorem figEdges_no_reverse {F : Fig P} (hlen : 3 ≤ F.length) (hd : AllDistinct F) {x y : P}
    (h₁ : (x, y) ∈ figEdges F) (h₂ : (y, x) ∈ figEdges F) : False := by
  cases F with
  | nil => simp [figEdges] at h₁
  | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b t' =>
          cases t' with
          | nil => simp at hlen
          | cons c t'' =>
              have hab : a ≠ b := hd.1 b (by simp)
              have hac : a ≠ c := hd.1 c (by simp)
              have hanot : a ∉ b :: c :: t'' := fun h => hd.1 a h rfl
              have hkey : (b, a) ∉ figEdgesAux a (b :: c :: t'') := by
                intro h
                simp only [figEdgesAux, List.mem_cons, Prod.mk.injEq] at h
                rcases h with ⟨-, h⟩ | h
                · exact hac h
                · exact hd.2.1 b (figEdgesAux_mem h).1 rfl
              have hE : figEdges (a :: b :: c :: t'')
                  = (a, b) :: figEdgesAux a (b :: c :: t'') := rfl
              rw [hE, List.mem_cons] at h₁ h₂
              rcases h₁ with h₁ | h₁
              · have hx : x = a := congrArg Prod.fst h₁
                have hy : y = b := congrArg Prod.snd h₁
                subst hx; subst hy
                rcases h₂ with h₂ | h₂
                · exact hab (congrArg Prod.fst h₂).symm
                · exact hkey h₂
              · rcases h₂ with h₂ | h₂
                · have hy : y = a := congrArg Prod.fst h₂
                  have hx : x = b := congrArg Prod.snd h₂
                  subst hx; subst hy
                  exact hkey h₁
                · exact figEdgesAux_no_reverse (l := b :: c :: t'') hd.2 hanot h₁ h₂

/-- **A point interior to a boundary edge determines that edge.**  All four adjacency cases
of `EdgeAdjacent` are settled: the two "same successor / same predecessor" cases by
`figEdges_succ_unique` / `figEdges_pred_unique`, the two "consecutive" cases by the corner
clause of `SimpleRectilinearFig` (their reversed sub-case by `figEdges_no_reverse`), and the
nonadjacent case by the disjointness clause. -/
theorem figEdges_unique_of_btw {F : Fig P} (hF : SimpleRectilinearFig F) {e₁ e₂ f₁ f₂ Z : P}
    (he : (e₁, e₂) ∈ figEdges F) (hf : (f₁, f₂) ∈ figEdges F)
    (hZe : Btw e₁ Z e₂) (hZf : Btw f₁ Z f₂) : (e₁, e₂) = (f₁, f₂) := by
  classical
  have hd : AllDistinct F := hF.2.1
  have hene : e₁ ≠ e₂ := ne₁₃_of_btw hZe
  have hfne : f₁ ≠ f₂ := ne₁₃_of_btw hZf
  have hZe' : OnSegment e₁ e₂ Z := Or.inr (Or.inr hZe)
  have hZf' : OnSegment f₁ f₂ Z := Or.inr (Or.inr hZf)
  by_cases hadj : EdgeAdjacent (e₁, e₂) (f₁, f₂)
  · rcases hadj with h | h | h | h
    · simp only at h
      subst h
      exact congrArg (Prod.mk e₁) (figEdges_succ_unique hd he hf)
    · -- `e₁ = f₂`
      simp only at h
      subst h
      by_cases h' : e₂ = f₁
      · subst h'
        exact absurd (figEdges_no_reverse hF.1 hd he hf) id
      · have hnc : ¬ Collinear f₁ e₁ e₂ := hF.2.2.1 (f₁, e₁) hf (e₁, e₂) he rfl h'
        exact absurd (eq_of_onSegment_corner hfne hene hnc hZf' hZe') (ne₁₂_of_btw hZe).symm
    · -- `e₂ = f₁`
      simp only at h
      subst h
      by_cases h' : f₂ = e₁
      · subst h'
        exact absurd (figEdges_no_reverse hF.1 hd hf he) id
      · have hnc : ¬ Collinear e₁ e₂ f₂ := hF.2.2.1 (e₁, e₂) he (e₂, f₂) hf rfl h'
        have := eq_of_onSegment_corner hene hfne hnc hZe' hZf'
        exact absurd this (ne₂₃_of_btw hZe)
    · simp only at h
      subst h
      exact congrArg (fun w => (w, e₂)) (figEdges_pred_unique hd he hf)
  · exact absurd hZf' (hF.2.2.2 (e₁, e₂) he (f₁, f₂) hf hadj Z hZe')

/-! ## 3. S8B-L7 — the one-crossing parity flip

`S8B_SOURCE_SOUNDNESS_CHECKPOINT.md` §4:

> Take a point `W` farther along that same suitable line past `D₁`.  The boundary crossings on
> the two forward rays based at `D₀` and at `D₁` differ by exactly the one crossing `C`; all
> other crossings occur after `D₁` and occur in both counts.

This is spine item **L7** `parity_flip_across_single_proper_side_crossing`
(checkpoint §14), which the packaged spine bundles into the `oppositeParity` field of
row 30's `TwoGateDataS8B` and which `tools/v7/WSV7C_OBSTRUCTION.md` asks for as a standalone
lemma, because spine row 41 `BoundaryExteriorNudgeS8B` needs the very same calculation in its
two local cases.  It is proved here in the sharp `countP` form
(`crossings F D₀ W = crossings F D₁ W + 1`), from which both consumers read off what they
need.
-/

/-- The forward ray from a point of a ray is contained in the forward ray from its origin. -/
theorem onRayFwd_mono [ElemDim P] {D₀ D₁ W X : P} (hDW : Btw D₀ D₁ W)
    (h : OnRayFwd D₁ W X) : OnRayFwd D₀ W X := by
  obtain ⟨hXD₁, hray⟩ := h
  rcases hray with hXD₁' | hXW | hb | hb
  · exact absurd hXD₁' hXD₁
  · subst hXW
    exact ⟨Ne.symm (ne₁₃_of_btw hDW), onRay_self D₀ X⟩
  · have hb' : Btw D₀ X W :=
      ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm hb) (ElemPlane.btw_symm hDW))
    exact ⟨Ne.symm (ne₁₂_of_btw hb'), onRay_of_btw_mid hb'⟩
  · have hb' : Btw D₀ W X := (btw_chain hDW hb).2
    exact ⟨Ne.symm (ne₁₃_of_btw hb'), onRay_of_btw hb'⟩

/-- Conversely, a point of the forward ray from the origin is either on the forward ray from
the further point, or on the closed segment joining the two. -/
theorem onRayFwd_split [ElemDim P] {D₀ D₁ W X : P} (hDW : Btw D₀ D₁ W)
    (h : OnRayFwd D₀ W X) : OnRayFwd D₁ W X ∨ OnSegment D₀ D₁ X := by
  obtain ⟨hXD₀, hray⟩ := h
  rcases hray with hXD₀' | hXW | hb | hb
  · exact absurd hXD₀' hXD₀
  · subst hXW
    exact Or.inl ⟨Ne.symm (ne₂₃_of_btw hDW), onRay_self D₁ X⟩
  · by_cases hXD₁ : X = D₁
    · exact Or.inr (Or.inr (Or.inl hXD₁))
    · rcases btw_order hb hDW hXD₁ with h' | h'
      · exact Or.inr (Or.inr (Or.inr h'))
      · have hb' : Btw D₁ X W := btw_inner h' hb
        exact Or.inl ⟨Ne.symm (ne₁₂_of_btw hb'), onRay_of_btw_mid hb'⟩
  · have hb' : Btw D₁ W X := btw_inner hDW hb
    exact Or.inl ⟨Ne.symm (ne₁₃_of_btw hb'), onRay_of_btw hb'⟩

/-- AUXILIARY.  A `countP` split along a disjoint alternative. -/
theorem countP_split {α : Type v} (p₀ p₁ q : α → Bool) :
    ∀ {l : List α},
      (∀ x ∈ l, (p₀ x = true ↔ (p₁ x = true ∨ q x = true)) ∧ ¬ (p₁ x = true ∧ q x = true)) →
      l.countP p₀ = l.countP p₁ + l.countP q
  | [], _ => by simp
  | a :: t, h => by
      have ha := h a (List.mem_cons_self ..)
      have ht := countP_split p₀ p₁ q (fun x hx => h x (List.mem_cons_of_mem a hx))
      rw [List.countP_cons, List.countP_cons, List.countP_cons, ht]
      rcases hb₁ : p₁ a with _ | _ <;> rcases hb : q a with _ | _ <;>
        simp only [hb₁, hb] at ha ⊢ <;> simp_all <;> omega

/-- A forward ray along a line missing every vertex is generic. -/
theorem rayGeneric_of_line {F : Fig P} {b : Line P} {Z W : P}
    (hvert : ∀ V ∈ F, ¬ On V b) (hZb : On Z b) (hWb : On W b) (hZW : Z ≠ W) :
    RayGeneric F Z W :=
  fun V hV hfwd => hvert V hV (on_of_onRay hfwd.2 hZW hZb hWb)

/--
**S8B-L7, the one-crossing parity flip.**

Let `b` be a transversal of the simple figure `F` through no vertex of `F`, carrying
`D₀`, `C`, `D₁`, `W` in that order (`Btw D₀ C D₁`, `Btw D₀ D₁ W`), with `C` the *only*
boundary point of the closed segment `D₀D₁` and a proper interior point of the boundary edge
`e₀`.  Then the two forward rays `D₀→W` and `D₁→W` differ in exactly one crossing.
-/
theorem crossings_flip_across_side [ElemDim P] {F : Fig P} {b : Line P} {D₀ D₁ C W : P}
    {e₀ : P × P}
    (hF : SimpleRectilinearFig F)
    (hvert : ∀ V ∈ F, ¬ On V b)
    (hD₀b : On D₀ b) (hD₁b : On D₁ b)
    (he₀ : e₀ ∈ figEdges F) (hCe₀ : Btw e₀.1 C e₀.2)
    (hDC : Btw D₀ C D₁) (hDW : Btw D₀ D₁ W)
    (hsole : ∀ Z : P, OnSegment D₀ D₁ Z → OnBoundary F Z → Z = C) :
    crossings F D₀ W = crossings F D₁ W + 1 := by
  classical
  have hWb : On W b := on₃_of_btw hDW hD₀b hD₁b
  have hCb : On C b := onMid_of_btw hDC hD₀b hD₁b
  have hD₁W : D₁ ≠ W := ne₂₃_of_btw hDW
  have hD₀CW : Btw D₀ C W := btw_outer hDC hDW
  have hCD₁W : Btw C D₁ W := btw_inner hDC hDW
  -- the transversal meets each boundary edge in at most one interior point
  have hmeet : ∀ f ∈ figEdges F, ∀ X : P, On X b → Btw f.1 X f.2 → Btw f.1 C f.2 → X = C := by
    intro f hf X hXb hX hC
    by_contra hne
    obtain ⟨g, hf₁g, hf₂g⟩ := ElemPlane.post_1 (ne₁₃_of_btw hX)
    have hXg : On X g := onMid_of_btw hX hf₁g hf₂g
    have hCg : On C g := onMid_of_btw hC hf₁g hf₂g
    exact hvert f.1 (figEdges_mem hf).1
      (ElemPlane.line_unique hne hXg hCg hXb hCb ▸ hf₁g)
  -- the forward ray from `C` is not the forward ray from `D₁`
  have hnotC : ¬ OnRay D₁ W C := by
    rintro (h | h | h | h)
    · exact ne₁₂_of_btw hCD₁W h
    · exact ne₁₃_of_btw hCD₁W h
    · exact ElemPlane.btw_asymm hCD₁W h
    · exact not_btw_acb hCD₁W (ElemPlane.btw_symm h)
  have hpair : ∀ f ∈ figEdges F,
      (RayMeetsEdge D₀ W f ↔ (RayMeetsEdge D₁ W f ∨ Btw f.1 C f.2)) ∧
      ¬ (RayMeetsEdge D₁ W f ∧ Btw f.1 C f.2) := by
    intro f hf
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨X, hfwd, hXf⟩
      rcases onRayFwd_split hDW hfwd with h | h
      · exact Or.inl ⟨X, h, hXf⟩
      · have hXC : X = C := hsole X h ⟨f, hf, Or.inr (Or.inr hXf)⟩
        exact Or.inr (hXC ▸ hXf)
    · rintro (⟨X, hfwd, hXf⟩ | hC)
      · exact ⟨X, onRayFwd_mono hDW hfwd, hXf⟩
      · exact ⟨C, ⟨Ne.symm (ne₁₂_of_btw hD₀CW), onRay_of_btw_mid hD₀CW⟩, hC⟩
    · rintro ⟨⟨X, hfwd, hXf⟩, hC⟩
      have hXb : On X b := on_of_onRay hfwd.2 hD₁W hD₁b hWb
      have hXC : X = C := hmeet f hf X hXb hXf hC
      exact hnotC (hXC ▸ hfwd.2)
  have hcount : crossings F D₀ W
      = crossings F D₁ W + (figEdges F).countP (fun f => decide (Btw f.1 C f.2)) := by
    simp only [crossings]
    refine countP_split _ _ _ ?_
    intro f hf
    obtain ⟨h₁, h₂⟩ := hpair f hf
    simp only [decide_eq_true_eq]
    exact ⟨h₁, h₂⟩
  have hone : (figEdges F).countP (fun f => decide (Btw f.1 C f.2)) = 1 := by
    refine countP_eq_one_of_unique (figEdges_nodup hF.2.1) he₀ (by simpa using hCe₀) ?_
    intro f hf hfC
    exact figEdges_unique_of_btw hF hf he₀ (by simpa using hfC) hCe₀
  rw [hcount, hone]

/-- **The parity form of L7.**  The two gate points have opposite ray parity along the common
direction `W`, on rays that are generic because the transversal misses every vertex. -/
theorem crossings_parity_flip [ElemDim P] {F : Fig P} {b : Line P} {D₀ D₁ C W : P}
    {e₀ : P × P}
    (hF : SimpleRectilinearFig F)
    (hvert : ∀ V ∈ F, ¬ On V b)
    (hD₀b : On D₀ b) (hD₁b : On D₁ b)
    (he₀ : e₀ ∈ figEdges F) (hCe₀ : Btw e₀.1 C e₀.2)
    (hDC : Btw D₀ C D₁) (hDW : Btw D₀ D₁ W)
    (hsole : ∀ Z : P, OnSegment D₀ D₁ Z → OnBoundary F Z → Z = C) :
    D₀ ≠ W ∧ D₁ ≠ W ∧ RayGeneric F D₀ W ∧ RayGeneric F D₁ W ∧
      crossings F D₀ W % 2 ≠ crossings F D₁ W % 2 := by
  have hWb : On W b := on₃_of_btw hDW hD₀b hD₁b
  have hD₀W : D₀ ≠ W := ne₁₃_of_btw hDW
  have hD₁W : D₁ ≠ W := ne₂₃_of_btw hDW
  refine ⟨hD₀W, hD₁W, rayGeneric_of_line hvert hD₀b hWb hD₀W,
    rayGeneric_of_line hvert hD₁b hWb hD₁W, ?_⟩
  have := crossings_flip_across_side hF hvert hD₀b hD₁b he₀ hCe₀ hDC hDW hsole
  omega

/-! ## 4. Finite selection along a transversal

The two ordinary-implementation items `tools/v7/WSV7B_OBSTRUCTION.md` lists under row 29
item 1 and row 30 item 1, and which `tools/v7/WSV7C_OBSTRUCTION.md` needs for row 41's
"take `Q` before its first child-boundary intersection":

* a line through a given non-vertex point carrying **no vertex** of `F`
  (`exists_vertexFree_line`);
* the **first boundary point** along a ray from a point of such a line
  (`exists_boundaryFree_step`) — the missing *segment* form of `exists_rayCeiling`, obtained
  from S2's `exists_rayFloor_s2` rather than proved again;
* the two together (`exists_gatePair`), which is the gate configuration of checkpoint §2.
-/

section Selection

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

open Classical in
/-- The point of `g` collinear with `C` and `V`, when there is one; otherwise the default. -/
noncomputable def vertexFoot (g : Line P) (C V dflt : P) : P :=
  if h : ∃ X : P, On X g ∧ Collinear C V X then h.choose else dflt

theorem vertexFoot_spec {g : Line P} {C V dflt : P} (h : ∃ X : P, On X g ∧ Collinear C V X) :
    On (vertexFoot g C V dflt) g ∧ Collinear C V (vertexFoot g C V dflt) := by
  classical
  rw [vertexFoot, dite_eq_left h]
  exact h.choose_spec

/-- **A transversal through no vertex.**  Checkpoint §2: *"Choose a line `b` through `C`,
distinct from the side-line and through no polygon vertex."*  Only finiteness of the vertex
list is used. -/
theorem exists_vertexFree_line (F : Fig P) {C : P} (hC : C ∉ F) :
    ∃ (b : Line P) (W : P), On C b ∧ On W b ∧ C ≠ W ∧ ∀ V ∈ F, ¬ On V b := by
  classical
  obtain ⟨g, hCg⟩ := exists_line_off_point (P := P) C
  obtain ⟨A, B, hAB, hAg, hBg⟩ := ElemPlane.line_two_points (P := P) g
  obtain ⟨W, hAWB, hWL⟩ :=
    exists_btw_not_mem (P := P) (F.map (fun V => vertexFoot g C V A)) hAB
  have hWg : On W g := onMid_of_btw hAWB hAg hBg
  have hCW : C ≠ W := fun h => hCg (h ▸ hWg)
  obtain ⟨b, hCb, hWb⟩ := ElemPlane.post_1 hCW
  refine ⟨b, W, hCb, hWb, hCW, ?_⟩
  intro V hV hVb
  have hex : ∃ X : P, On X g ∧ Collinear C V X := ⟨W, hWg, ⟨b, hCb, hVb, hWb⟩⟩
  obtain ⟨hFg, hFcol⟩ := vertexFoot_spec (dflt := A) hex
  have hCV : C ≠ V := fun h => hC (h ▸ hV)
  obtain ⟨l, hCl, hVl, hFl⟩ := hFcol
  have hlb : l = b := ElemPlane.line_unique hCV hCl hVl hCb hVb
  have hFb : On (vertexFoot g C V A) b := by rw [← hlb]; exact hFl
  have heq : vertexFoot g C V A = W := by
    by_contra hne
    exact hCg (by rw [ElemPlane.line_unique hne hFg hWg hFb hWb]; exact hCb)
  exact hWL (List.mem_map.mpr ⟨V, hV, heq⟩)

open Classical in
/-- The point in which the transversal `b` meets the closed edge `f`, when there is one. -/
noncomputable def edgeCut (b : Line P) (f : P × P) (dflt : P) : P :=
  if h : ∃ X : P, On X b ∧ OnSegment f.1 f.2 X then h.choose else dflt

theorem edgeCut_spec {b : Line P} {f : P × P} {dflt : P}
    (h : ∃ X : P, On X b ∧ OnSegment f.1 f.2 X) :
    On (edgeCut b f dflt) b ∧ OnSegment f.1 f.2 (edgeCut b f dflt) := by
  classical
  rw [edgeCut, dite_eq_left h]
  exact h.choose_spec

/-- A transversal through no vertex meets each closed boundary edge at most once. -/
theorem edgeCut_unique {F : Fig P} {b : Line P} (hvert : ∀ V ∈ F, ¬ On V b) {f : P × P}
    (hf : f ∈ figEdges F) {X Y : P} (hXb : On X b) (hXf : OnSegment f.1 f.2 X)
    (hYb : On Y b) (hYf : OnSegment f.1 f.2 Y) : X = Y := by
  obtain ⟨h₁, h₂⟩ := figEdges_mem hf
  by_cases hff : f.1 = f.2
  · exfalso
    rcases hXf with rfl | rfl | hb
    · exact hvert _ h₁ hXb
    · exact hvert _ h₂ hXb
    · exact ne₁₃_of_btw hb hff
  · by_contra hne
    obtain ⟨l, hf₁l, hf₂l⟩ := ElemPlane.post_1 hff
    exact hvert _ h₁ (by
      rw [← ElemPlane.line_unique hne (on_of_onSegment hf₁l hf₂l hXf)
        (on_of_onSegment hf₁l hf₂l hYf) hXb hYb]
      exact hf₁l)

open Classical in
/-- Clamp a candidate point to the forward ray `C→W`. -/
noncomputable def clampRay (C W X : P) : P := if X ≠ C ∧ OnRay C W X then X else W

theorem clampRay_good {C W : P} (hCW : C ≠ W) (X : P) :
    clampRay C W X ≠ C ∧ OnRay C W (clampRay C W X) := by
  classical
  by_cases h : X ≠ C ∧ OnRay C W X
  · rw [clampRay, ite_eq_left h]; exact h
  · rw [clampRay, ite_eq_right h]; exact ⟨Ne.symm hCW, onRay_self C W⟩

theorem clampRay_eq {C W X : P} (h : X ≠ C ∧ OnRay C W X) : clampRay C W X = X := by
  classical
  rw [clampRay, ite_eq_left h]

/--
**The first boundary point along a ray.**  On a transversal `b` through no vertex of `F`,
from a point `C` of `b` towards a second point `W` of `b`, there is a point `D` of the open
segment `CW` such that the closed segment `CD` meets the boundary of `F` at most at `C`.

This is the *segment* form of `exists_rayCeiling` the obstruction record asks for; it is
obtained from S2's dual `exists_rayFloor_s2` rather than proved by a second list induction.
-/
theorem exists_boundaryFree_step {F : Fig P} {b : Line P} {C W : P}
    (hvert : ∀ V ∈ F, ¬ On V b) (hCb : On C b) (hWb : On W b) (hCW : C ≠ W) :
    ∃ D : P, Btw C D W ∧ ∀ Z : P, OnSegment C D Z → OnBoundary F Z → Z = C := by
  classical
  obtain ⟨D, hCDW, hfeet⟩ :=
    exists_rayFloor_s2 (P := P) hCW
      ((figEdges F).map (fun f => clampRay C W (edgeCut b f W)))
      (by
        intro E hE
        obtain ⟨f, -, rfl⟩ := List.mem_map.mp hE
        exact clampRay_good hCW _)
  have hDb : On D b := onMid_of_btw hCDW hCb hWb
  refine ⟨D, hCDW, ?_⟩
  intro Z hZ hZbd
  by_contra hZC
  obtain ⟨f, hf, hZf⟩ := hZbd
  have hZb : On Z b := on_of_onSegment hCb hDb hZ
  have hex : ∃ X : P, On X b ∧ OnSegment f.1 f.2 X := ⟨Z, hZb, hZf⟩
  obtain ⟨hcb, hcf⟩ := edgeCut_spec (dflt := W) hex
  have hcut : edgeCut b f W = Z := edgeCut_unique hvert hf hcb hcf hZb hZf
  have hray : OnRay C W Z := by
    rcases hZ with rfl | rfl | hb
    · exact absurd rfl hZC
    · exact onRay_of_btw_mid hCDW
    · exact onRay_of_btw_mid (btw_outer hb hCDW)
  have hmem : clampRay C W (edgeCut b f W) ∈
      (figEdges F).map (fun f => clampRay C W (edgeCut b f W)) :=
    List.mem_map.mpr ⟨f, hf, rfl⟩
  have hCDZ : Btw C D Z := by
    rw [hcut, clampRay_eq ⟨hZC, hray⟩] at hmem
    exact hfeet Z hmem
  rcases hZ with rfl | rfl | hb
  · exact hZC rfl
  · exact ne₂₃_of_btw hCDZ rfl
  · exact not_btw_acb hb hCDZ

/--
**The gate configuration** (checkpoint §2).  On a transversal through no vertex of `F`, the
two rays from a point `C` carry gates `D₀`, `D₁` so close that `C` is the only possible
boundary point of the whole closed segment `D₀D₁`; and a further point `W` beyond `D₁` on the
same transversal is supplied for the parity comparison.
-/
theorem exists_gatePair {F : Fig P} {b : Line P} {C : P}
    (hvert : ∀ V ∈ F, ¬ On V b) (hCb : On C b) :
    ∃ D₀ D₁ W : P, On D₀ b ∧ On D₁ b ∧ Btw D₀ C D₁ ∧ Btw D₀ D₁ W ∧
      (∀ Z : P, OnSegment D₀ D₁ Z → OnBoundary F Z → Z = C) := by
  classical
  -- a second point of `b`, distinct from `C`, and its opposite
  obtain ⟨A, B, hAB, hAb, hBb⟩ := ElemPlane.line_two_points (P := P) b
  obtain ⟨W₁, hW₁b, hCW₁⟩ : ∃ W₁ : P, On W₁ b ∧ C ≠ W₁ := by
    by_cases h : C = A
    · exact ⟨B, hBb, by rw [h]; exact hAB⟩
    · exact ⟨A, hAb, h⟩
  obtain ⟨W₀, hW₁CW₀⟩ := ElemPlane.btw_extend (Ne.symm hCW₁)
  have hW₀b : On W₀ b := on₃_of_btw hW₁CW₀ hW₁b hCb
  have hCW₀ : C ≠ W₀ := ne₂₃_of_btw hW₁CW₀
  obtain ⟨D₁, hCD₁W₁, hfree₁⟩ := exists_boundaryFree_step hvert hCb hW₁b hCW₁
  obtain ⟨D₀, hCD₀W₀, hfree₀⟩ := exists_boundaryFree_step hvert hCb hW₀b hCW₀
  have hD₁b : On D₁ b := onMid_of_btw hCD₁W₁ hCb hW₁b
  have hD₀b : On D₀ b := onMid_of_btw hCD₀W₀ hCb hW₀b
  -- the two gates lie on opposite sides of `C`
  have hD₁CW₀ : Btw D₁ C W₀ := btw_inner (ElemPlane.btw_symm hCD₁W₁) hW₁CW₀
  have hD₀CD₁ : Btw D₀ C D₁ :=
    btw_inner (ElemPlane.btw_symm hCD₀W₀) (ElemPlane.btw_symm hD₁CW₀)
  refine ⟨D₀, D₁, W₁, hD₀b, hD₁b, hD₀CD₁, (btw_chain hD₀CD₁ hCD₁W₁).2, ?_⟩
  intro Z hZ hZbd
  rcases hZ with rfl | rfl | hb
  · exact hfree₀ Z (Or.inr (Or.inl rfl)) hZbd
  · exact hfree₁ Z (Or.inr (Or.inl rfl)) hZbd
  · by_cases hZC : Z = C
    · exact hZC
    · rcases btw_order hb hD₀CD₁ hZC with h | h
      · exact hfree₀ Z (Or.inr (Or.inr (ElemPlane.btw_symm h))) hZbd
      · exact hfree₁ Z (Or.inr (Or.inr (btw_inner h hb))) hZbd

end Selection

/-! ## 4b. The crossbar step for rows 27/28

`tools/v7/WSV7B2_OBSTRUCTION.md` identifies the *hypothesis* of §1's empty-triangle lemma as
the last piece of genuine mathematics in rows 27/28:

> if `V` lies in the closed triangle `A C R`, `V ≠ A`, and `V` is on neither of the lines
> `AC`, `AR`, then the ray `A→V` meets the open segment `CR`.

That is Euclid's crossbar, and it is **already a field of the frozen `ElemAngles`**
(`Elements/Axioms.lean`: *"a ray from the vertex into the interior of an angle meets the
opposite side"*, carried over from the old track's `OrderedPlane.crossbar`).  The only work
is the translation between `InTri`'s `SideClause` presentation and `InteriorAngle`; no new
assumption of any kind is added, and no Pasch argument has to be written.
-/

/-- **Crossbar, at the `InTri` interface.**  A point of the closed triangle `ACR` off the two
lines through `A` is joined to `A` by a ray meeting the open opposite side `CR`. -/
theorem exists_crossbar_of_inTri [ElemDim P] [ElemAngles P] {A C R V : P} {p q : Line P}
    (hnc : ¬ Collinear A C R)
    (hAp : On A p) (hCp : On C p) (hAq : On A q) (hRq : On R q)
    (hin : InTri A C R V) (hVp : ¬ On V p) (hVq : ¬ On V q) :
    ∃ X : P, Btw C X R ∧ OnRay A V X := by
  have hAC : A ≠ C := ne₁₂_of_not_collinear hnc
  have hAR : A ≠ R := ne₁₃_of_not_collinear hnc
  refine ElemAngles.crossbar (A := C) (C := A) (B := R) (D := V) ⟨?_, ?_⟩
  · intro l hAl hCl
    rw [ElemPlane.line_unique hAC hAl hCl hAp hCp]
    exact sameSide_symm ((hin.1 p hAp hCp).resolve_left hVp)
  · intro m hAm hRm
    rw [ElemPlane.line_unique hAR hAm hRm hAq hRq]
    exact sameSide_symm ((hin.2.2 q hRq hAq).resolve_left hVq)

/-- **The per-edge form of the empty-triangle lemma.**  If neither endpoint of the segment
`UV` lies in the closed triangle and two of the three sides are not crossed, the third is not
crossed either. -/
theorem no_third_crossing [ElemDim P] {A B C U V : P}
    (hnc : ¬ Collinear A B C)
    (hU : ¬ InTri A B C U) (hV : ¬ InTri A B C V)
    (hsA : ¬ OnSegment U V A) (hsB : ¬ OnSegment U V B) (hsC : ¬ OnSegment U V C)
    (hAB : ¬ SegMeetsEdge A B (U, V)) (hBC : ¬ SegMeetsEdge B C (U, V)) :
    ¬ SegMeetsEdge C A (U, V) := by
  classical
  have hbU : ¬ OnTriangleBoundary A B C U := fun h => hU (inTri_of_onTriangleBoundary hnc h)
  have hbV : ¬ OnTriangleBoundary A B C V := fun h => hV (inTri_of_onTriangleBoundary hnc h)
  have hpar := segmentTriangleCrossingParity (P := P) hnc hbU hbV hsA hsB hsC
  rw [ind_neg hU, ind_neg hV, ind_neg hAB, ind_neg hBC] at hpar
  intro h
  rw [ind_pos h] at hpar
  exact absurd hpar (by decide)

/-! ## 4c. The empty-triangle selection (rows 27/28, checkpoint §2 "choose a point after the
last one")

With §4b's crossbar the checkpoint's selection step becomes the same finite floor selection
as §4: on the last segment of the way, list one candidate per vertex — the point where the
line `AV` meets the line of that segment — and take a point strictly before every candidate.
-/

section EmptyTriangle

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/-- A line missing `A` meets each line `AV` at most once. -/
theorem vertexFoot_unique {n : Line P} {A V : P} (hAn : ¬ On A n) (hAV : A ≠ V)
    {X Y : P} (hXn : On X n) (hXc : Collinear A V X) (hYn : On Y n) (hYc : Collinear A V Y) :
    X = Y := by
  by_contra hne
  obtain ⟨l, hAl, hVl, hXl⟩ := hXc
  obtain ⟨m, hAm, hVm, hYm⟩ := hYc
  have hlm : l = m := ElemPlane.line_unique hAV hAl hVl hAm hVm
  have hYl : On Y l := by rw [hlm]; exact hYm
  have hln : l = n := ElemPlane.line_unique hne hXl hYl hXn hYn
  exact hAn (hln ▸ hAl)

/--
**The empty-triangle selection.**  Let `n` be a line through `C` and `B'` missing `A`.  There
is a point `R` of the open segment `CB'` which lies on no line `AV`, `V` a vertex of `F`
other than `A`, and for which the closed triangle `ACR` contains no vertex of `F` other than
possibly `A` and the vertices on the line `AC`.

This is exactly the hypothesis `emptyTriangle_third_side_boundaryFree` (§1) consumes, and the
only remaining ingredient of Forder X.8/X.9 beyond list surgery.
-/
theorem exists_emptyTriangle_point (F : Fig P) {n : Line P} {A C B' : P}
    (hCn : On C n) (hB'n : On B' n) (hCB' : C ≠ B') (hAn : ¬ On A n) :
    ∃ R : P, Btw C R B' ∧
      (∀ V ∈ F, V ≠ A → ¬ Collinear A V R) ∧
      (∀ V ∈ F, V ≠ A → ¬ Collinear A C V → ¬ InTri A C R V) := by
  classical
  obtain ⟨R, hCRB', hfeet⟩ :=
    exists_rayFloor_s2 (P := P) hCB'
      (F.map (fun V => clampRay C B' (vertexFoot n A V B')))
      (by
        intro E hE
        obtain ⟨V, -, rfl⟩ := List.mem_map.mp hE
        exact clampRay_good hCB' _)
  have hRn : On R n := onMid_of_btw hCRB' hCn hB'n
  -- every point of `n` collinear with `A` and a vertex is *beyond* `R`
  have hbeyond : ∀ V ∈ F, V ≠ A → ∀ X : P, On X n → Collinear A V X →
      OnRay C B' X → X ≠ C → Btw C R X := by
    intro V hV hVA X hXn hXc hXray hXC
    have hAV : A ≠ V := fun h => hVA h.symm
    have hex : ∃ Y : P, On Y n ∧ Collinear A V Y := ⟨X, hXn, hXc⟩
    obtain ⟨hFn, hFc⟩ := vertexFoot_spec (g := n) (C := A) (V := V) (dflt := B') hex
    have heq : vertexFoot n A V B' = X := vertexFoot_unique hAn hAV hFn hFc hXn hXc
    have hmem : clampRay C B' (vertexFoot n A V B') ∈
        F.map (fun V => clampRay C B' (vertexFoot n A V B')) := List.mem_map.mpr ⟨V, hV, rfl⟩
    rw [heq, clampRay_eq ⟨hXC, hXray⟩] at hmem
    exact hfeet X hmem
  have hoff : ∀ V ∈ F, V ≠ A → ¬ Collinear A V R := by
    intro V hV hVA hcol
    have := hbeyond V hV hVA R hRn hcol (onRay_of_btw_mid hCRB') (Ne.symm (ne₁₂_of_btw hCRB'))
    exact ne₂₃_of_btw this rfl
  refine ⟨R, hCRB', hoff, ?_⟩
  intro V hV hVA hVAC hin
  have hAC : A ≠ C := fun h => hAn (h ▸ hCn)
  have hAR : A ≠ R := fun h => hAn (h ▸ hRn)
  have hnc : ¬ Collinear A C R := by
    rintro ⟨l, hAl, hCl, hRl⟩
    have hln : l = n := ElemPlane.line_unique (ne₁₂_of_btw hCRB') hCl hRl hCn hRn
    exact hAn (hln ▸ hAl)
  obtain ⟨p, hAp, hCp⟩ := ElemPlane.post_1 hAC
  obtain ⟨q, hAq, hRq⟩ := ElemPlane.post_1 hAR
  have hVp : ¬ On V p := fun h => hVAC ⟨p, hAp, hCp, h⟩
  have hVq : ¬ On V q := fun h => hoff V hV hVA ⟨q, hAq, h, hRq⟩
  obtain ⟨X, hCXR, hXray⟩ := exists_crossbar_of_inTri hnc hAp hCp hAq hRq hin hVp hVq
  have hXn : On X n := onMid_of_btw hCXR hCn hRn
  have hAV : A ≠ V := fun h => hVA h.symm
  have hXc : Collinear A V X := by
    obtain ⟨l, hAl, hVl⟩ := ElemPlane.post_1 hAV
    exact ⟨l, hAl, hVl, on_of_onRay hXray hAV hAl hVl⟩
  have hCXB' : Btw C X B' := btw_outer hCXR hCRB'
  exact not_btw_acb hCXR
    (hbeyond V hV hVA X hXn hXc (onRay_of_btw_mid hCXB') (Ne.symm (ne₁₂_of_btw hCXR)))

end EmptyTriangle

/-! ## 5. The two-gate configuration at an interior point of a side

Everything of spine row 30 (`TwoGateAccessibilityExistsS8B`) **except its `every` field**:
the gates themselves, their off-boundary status, and their opposite parity.  The residual
`every` field is the Forder X.7 propagation, rows 27–29 — see
`tools/v7/WSV7B_OBSTRUCTION.md`.
-/

section Gates

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] in
/-- Every vertex of a figure is the first endpoint of a boundary edge. -/
theorem exists_edge_fst {F : Fig P} {V : P} (h : V ∈ F) : ∃ e ∈ figEdges F, e.1 = V := by
  cases F with
  | nil => simp at h
  | cons a t => exact figEdgesAux_exists_fst a t a h

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] in
/-- **No vertex lies in the interior of a boundary edge.**  (Its own outgoing edge would meet
that edge either non-adjacently — excluded by the disjointness clause — or at a collinear
corner — excluded by the corner clause.) -/
theorem not_mem_of_btw_edge {F : Fig P} (hF : SimpleRectilinearFig F) {e₀ : P × P}
    (he₀ : e₀ ∈ figEdges F) {C : P} (hC : Btw e₀.1 C e₀.2) : C ∉ F := by
  intro hCF
  obtain ⟨f, hf, hf1⟩ := exists_edge_fst hCF
  have hCf : OnSegment f.1 f.2 C := Or.inl hf1.symm
  have hCe : OnSegment e₀.1 e₀.2 C := Or.inr (Or.inr hC)
  have hcol : Collinear C e₀.1 e₀.2 := by
    obtain ⟨l, h₁, h₂, h₃⟩ := ElemPlane.btw_collinear hC
    exact ⟨l, h₂, h₁, h₃⟩
  by_cases hadj : EdgeAdjacent e₀ f
  · rcases hadj with h | h | h | h
    · exact ne₁₂_of_btw hC (by rw [h, hf1])
    · -- `e₀.1 = f.2`, so `f` is the edge *into* `e₀.1`, arriving at `C`
      have hne : e₀.2 ≠ f.1 := by rw [hf1]; exact Ne.symm (ne₂₃_of_btw hC)
      have hnc := hF.2.2.1 f hf e₀ he₀ h.symm hne
      rw [hf1, ← h] at hnc
      exact hnc hcol
    · exact ne₂₃_of_btw hC (h.trans hf1).symm
    · have := figEdges_pred_unique hF.2.1 (a := e₀.1) (b := f.1) (c := e₀.2) he₀
        (by rw [h]; exact hf)
      exact ne₁₂_of_btw hC (by rw [this, hf1])
  · exact hF.2.2.2 e₀ he₀ f hf hadj C hCe hCf

/--
**The two gates of Forder X.10, with their opposite parity.**

For any interior point `C` of any boundary side of an accepted simple figure there are two
off-boundary points `D₀`, `D₁` on a common transversal through `C` and through no vertex,
whose forward rays in a common direction have different crossing parity — so exactly one of
them is `Outside F`.

Every field of `TwoGateDataS8B` is produced here **except `every`**, which is the Forder X.7
propagation of `tools/v7/WSV7B_OBSTRUCTION.md` rows 27–29.
-/
theorem exists_oppositeParity_gates_at_side {F : Fig P} (hF : SimpleRectilinearFig F)
    {e₀ : P × P} (he₀ : e₀ ∈ figEdges F) {C : P} (hCe₀ : Btw e₀.1 C e₀.2) :
    ∃ D₀ D₁ : P, ¬ OnBoundary F D₀ ∧ ¬ OnBoundary F D₁ ∧
      (∃ W₀ W₁ : P, D₀ ≠ W₀ ∧ D₁ ≠ W₁ ∧ RayGeneric F D₀ W₀ ∧ RayGeneric F D₁ W₁ ∧
        crossings F D₀ W₀ % 2 ≠ crossings F D₁ W₁ % 2) ∧
      (Outside F D₀ ∨ Outside F D₁) ∧
      Btw D₀ C D₁ ∧
      (∀ Z : P, OnSegment D₀ D₁ Z → OnBoundary F Z → Z = C) := by
  classical
  obtain ⟨b, W', hCb, hW'b, hCW', hvert⟩ :=
    exists_vertexFree_line F (not_mem_of_btw_edge hF he₀ hCe₀)
  obtain ⟨D₀, D₁, W, hD₀b, hD₁b, hD₀CD₁, hD₀D₁W, hsole⟩ := exists_gatePair hvert hCb
  have hoff₀ : ¬ OnBoundary F D₀ := fun h =>
    ne₁₂_of_btw hD₀CD₁ (hsole D₀ (Or.inl rfl) h)
  have hoff₁ : ¬ OnBoundary F D₁ := fun h =>
    ne₂₃_of_btw hD₀CD₁ (hsole D₁ (Or.inr (Or.inl rfl)) h).symm
  obtain ⟨h₀, h₁, hg₀, hg₁, hp⟩ :=
    crossings_parity_flip hF hvert hD₀b hD₁b he₀ hCe₀ hD₀CD₁ hD₀D₁W hsole
  refine ⟨D₀, D₁, hoff₀, hoff₁, ⟨W, W, h₀, h₁, hg₀, hg₁, hp⟩, ?_, hD₀CD₁, hsole⟩
  rcases Nat.mod_two_eq_zero_or_one (crossings F D₀ W) with h | h
  · exact Or.inl ⟨hoff₀, W, h₀, hg₀, h⟩
  · exact Or.inr ⟨hoff₁, W, h₁, hg₁, by omega⟩

end Gates

/-! ## 6. Shared order and selection primitives (rows 27–30 and row 41)

The residue tables of `tools/v7/WSV7B2_OBSTRUCTION.md` and `tools/v7/WSV7C_OBSTRUCTION.md`
share three ingredients that §§1–5 do not yet contain:

* the **ray-order glue** `onRay_of_onSegment_step`, `not_btw_of_onSegment`,
  `btw_of_btw_of_onSegment`, `onRay_or_btw`, `btw_of_opposite`, needed wherever a "floor"
  along a ray is compared with a closed edge;
* `exists_boundaryFree_step_off` — the *unconditional* first-boundary-point selection: unlike
  §4's `exists_boundaryFree_step` it needs **no** vertex-free hypothesis on the line, only
  that the origin is off the boundary.  The edges that lie *along* the line, which
  `edgeCut` cannot resolve, are handled by their two endpoints;
* `onSegment_of_inTri_collinear` — a point of a closed triangle collinear with two of its
  vertices lies on the closed side joining them.  This is what lets the empty-triangle
  selection of §4c ignore the vertices on the base line.
-/

section Shared

variable [ElemDim P]

/-- A point of the closed segment `[C,D]`, other than `C`, is a non-origin point of the ray
`C→W` whenever `D` lies strictly between `C` and `W`. -/
theorem onRay_of_onSegment_step {C D W Y : P} (hCDW : Btw C D W)
    (hY : OnSegment C D Y) (hYC : Y ≠ C) : OnRay C W Y := by
  rcases hY with rfl | rfl | hb
  · exact absurd rfl hYC
  · exact onRay_of_btw_mid hCDW
  · exact onRay_of_btw_mid (btw_outer hb hCDW)

/-- Nothing on the closed segment `[C,D]` lies strictly beyond `D`. -/
theorem not_btw_of_onSegment {C D Y : P} (hY : OnSegment C D Y) : ¬ Btw C D Y := by
  rcases hY with rfl | rfl | hb
  · exact fun h => ne₁₃_of_btw h rfl
  · exact fun h => ne₂₃_of_btw h rfl
  · exact not_btw_acb hb

/-- Shrinking a floor: a closed segment inside a shorter one is inside the longer one. -/
theorem onSegment_of_btw_sub {C D D' Y : P} (h : Btw C D D')
    (hY : OnSegment C D Y) : OnSegment C D' Y := by
  rcases hY with rfl | rfl | hb
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr (btw_outer hb h))

/-- **A closed segment whose endpoints are both beyond a floor stays beyond it.** -/
theorem btw_of_btw_of_onSegment {C D U V Y : P} (hU : Btw C D U) (hV : Btw C D V)
    (hY : OnSegment U V Y) : Btw C D Y := by
  rcases hY with rfl | rfl | hb
  · exact hU
  · exact hV
  · have hCD : C ≠ D := ne₁₂_of_btw hU
    have hUC : U ≠ C := Ne.symm (ne₁₃_of_btw hU)
    have hVC : V ≠ C := Ne.symm (ne₁₃_of_btw hV)
    rcases btw_or_btw_of_onRay hCD (onRay_of_btw hU) (onRay_of_btw hV) hUC hVC
      (ne₁₃_of_btw hb) with h | h
    · have hCUY : Btw C U Y :=
        ElemPlane.btw_symm
          (btw_inner (ElemPlane.btw_symm hb) (ElemPlane.btw_symm h))
      exact btw_outer hU hCUY
    · have hCVY : Btw C V Y :=
        ElemPlane.btw_symm (btw_inner hb (ElemPlane.btw_symm h))
      exact btw_outer hV hCVY

/-- A point of the line `CW`, other than `C`, is on the ray `C→W` or strictly across `C`. -/
theorem onRay_or_btw {m : Line P} {C W U : P} (hCm : On C m) (hWm : On W m) (hUm : On U m)
    (hCW : C ≠ W) (hUC : U ≠ C) : OnRay C W U ∨ Btw U C W := by
  by_cases hUW : U = W
  · exact Or.inl (hUW ▸ onRay_self C W)
  · rcases ElemPlane.btw_total hCm hWm hUm hCW (fun h => hUW h.symm) (Ne.symm hUC)
      with h | h | h
    · exact Or.inl (onRay_of_btw h)
    · exact Or.inr (ElemPlane.btw_symm h)
    · exact Or.inl (onRay_of_btw_mid h)

/-- Points across `C` from the ray `C→W` are across `C` from every non-origin ray point. -/
theorem btw_of_opposite {C W U Y : P} (hU : Btw U C W) (hY : OnRay C W Y) (hYC : Y ≠ C) :
    Btw U C Y := by
  rcases hY with h | h | h | h
  · exact absurd h hYC
  · exact h ▸ hU
  · exact ElemPlane.btw_symm
      (btw_inner (ElemPlane.btw_symm h) (ElemPlane.btw_symm hU))
  · exact (btw_chain hU h).1

/-- **A transversal meets a closed edge at most once** unless the whole edge lies on it. -/
theorem edgeCut_unique' {m : Line P} {f : P × P} (hnb : ¬ (On f.1 m ∧ On f.2 m))
    {X Y : P} (hXm : On X m) (hXf : OnSegment f.1 f.2 X)
    (hYm : On Y m) (hYf : OnSegment f.1 f.2 Y) : X = Y := by
  by_cases hff : f.1 = f.2
  · have hX : X = f.1 := by
      rcases hXf with h | h | h
      · exact h
      · exact h.trans hff.symm
      · exact absurd hff (ne₁₃_of_btw h)
    have hY : Y = f.1 := by
      rcases hYf with h | h | h
      · exact h
      · exact h.trans hff.symm
      · exact absurd hff (ne₁₃_of_btw h)
    rw [hX, hY]
  · by_contra hne
    obtain ⟨l, h1, h2⟩ := ElemPlane.post_1 hff
    have hlm : l = m :=
      ElemPlane.line_unique hne (on_of_onSegment h1 h2 hXf) (on_of_onSegment h1 h2 hYf)
        hXm hYm
    exact hnb ⟨hlm ▸ h1, hlm ▸ h2⟩

/-- **Two floors, the nearer one.** -/
theorem exists_nearer {C W D₁ D₂ : P} (h₁ : Btw C D₁ W) (h₂ : Btw C D₂ W) :
    ∃ D : P, Btw C D W ∧
      (∀ Y : P, OnSegment C D Y → OnSegment C D₁ Y) ∧
      (∀ Y : P, OnSegment C D Y → OnSegment C D₂ Y) := by
  classical
  by_cases hne : D₁ = D₂
  · exact ⟨D₁, h₁, fun _ h => h, fun _ h => by rw [← hne]; exact h⟩
  · rcases btw_order h₁ h₂ hne with h | h
    · exact ⟨D₁, h₁, fun _ h => h, fun _ hY => onSegment_of_btw_sub h hY⟩
    · exact ⟨D₂, h₂, fun _ hY => onSegment_of_btw_sub h hY, fun _ h => h⟩

/-- **A point of a closed triangle collinear with two of its vertices lies on that side.** -/
theorem onSegment_of_inTri_collinear {A C R V : P} (hnc : ¬ Collinear A C R)
    (hin : InTri A C R V) (hcol : Collinear A C V) : OnSegment A C V := by
  classical
  have hAC : A ≠ C := ne₁₂_of_not_collinear hnc
  have hAR : A ≠ R := ne₁₃_of_not_collinear hnc
  have hCR : C ≠ R := ne₁₂_of_not_collinear (notCollinear_rot hnc)
  obtain ⟨l, hAl, hCl, hVl⟩ := hcol
  by_contra hns
  have hVA : V ≠ A := fun h => hns (Or.inl h)
  have hVC : V ≠ C := fun h => hns (Or.inr (Or.inl h))
  have hnb : ¬ Btw A V C := fun h => hns (Or.inr (Or.inr h))
  rcases ElemPlane.btw_total hAl hVl hCl (Ne.symm hVA) hVC hAC with h | h | h
  · exact hnb h
  · -- `Btw V A C`: the line `RA` separates `C` from `V`
    obtain ⟨q, hRq, hAq⟩ := ElemPlane.post_1 (Ne.symm hAR)
    rcases hin.2.2 q hRq hAq with hVq | hs
    · exact hnc ⟨l, hAl, hCl, by
        rw [← ElemPlane.line_unique hVA hVq hAq hVl hAl]; exact hRq⟩
    · exact hs.2.2 ⟨A, hAq, ElemPlane.btw_symm h⟩
  · -- `Btw A C V`: the line `CR` separates `A` from `V`
    obtain ⟨p, hCp, hRp⟩ := ElemPlane.post_1 hCR
    rcases hin.2.1 p hCp hRp with hVp | hs
    · exact hnc ⟨l, hAl, hCl, by
        rw [← ElemPlane.line_unique hVC hVp hCp hVl hCl]; exact hRp⟩
    · exact hs.2.2 ⟨C, hCp, h⟩

end Shared

section SharedSelection

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/--
**The first boundary point along a ray, unconditionally.**

From a point `C` **off** the boundary of `K`, along any line `m` through `C` and a second
point `W`, there is a point `D` of the open segment `CW` such that the whole closed segment
`CD` misses the boundary of `K`.

Unlike §4's `exists_boundaryFree_step` this asks nothing of `m`: the boundary edges that lie
*along* `m` — for which the single crossing point `edgeCut` is undefined — are floored by
their two endpoints instead, and `C ∉ ∂K` rules out an edge straddling `C`.
-/
theorem exists_boundaryFree_step_off {K : Fig P} {m : Line P} {C W : P}
    (hC : ¬ OnBoundary K C) (hCm : On C m) (hWm : On W m) (hCW : C ≠ W) :
    ∃ D : P, Btw C D W ∧ ∀ Y : P, OnSegment C D Y → ¬ OnBoundary K Y := by
  classical
  obtain ⟨D, hCDW, hfloor⟩ :=
    exists_rayFloor_s2 (P := P) hCW
      ((figEdges K).map (fun f => clampRay C W (edgeCut m f W))
        ++ ((figEdges K).map (fun f => clampRay C W f.1)
          ++ (figEdges K).map (fun f => clampRay C W f.2)))
      (by
        intro E hE
        rcases List.mem_append.mp hE with h | h
        · obtain ⟨f, -, rfl⟩ := List.mem_map.mp h
          exact clampRay_good hCW _
        · rcases List.mem_append.mp h with h | h
          · obtain ⟨f, -, rfl⟩ := List.mem_map.mp h
            exact clampRay_good hCW _
          · obtain ⟨f, -, rfl⟩ := List.mem_map.mp h
            exact clampRay_good hCW _)
  have hDm : On D m := onMid_of_btw hCDW hCm hWm
  refine ⟨D, hCDW, ?_⟩
  intro Y hY hYb
  have hYC : Y ≠ C := by rintro rfl; exact hC hYb
  have hYray : OnRay C W Y := onRay_of_onSegment_step hCDW hY hYC
  have hYm : On Y m := on_of_onSegment hCm hDm hY
  obtain ⟨f, hf, hYf⟩ := hYb
  refine not_btw_of_onSegment hY ?_
  by_cases hnb : On f.1 m ∧ On f.2 m
  · have h1C : f.1 ≠ C := fun h => hC ⟨f, hf, Or.inl h.symm⟩
    have h2C : f.2 ≠ C := fun h => hC ⟨f, hf, Or.inr (Or.inl h.symm)⟩
    rcases onRay_or_btw hCm hWm hnb.1 hCW h1C with h1 | h1
    · rcases onRay_or_btw hCm hWm hnb.2 hCW h2C with h2 | h2
      · have hb1 : Btw C D f.1 := by
          have hmem : clampRay C W f.1 ∈
              (figEdges K).map (fun f => clampRay C W (edgeCut m f W))
                ++ ((figEdges K).map (fun f => clampRay C W f.1)
                  ++ (figEdges K).map (fun f => clampRay C W f.2)) :=
            List.mem_append.mpr (Or.inr (List.mem_append.mpr
              (Or.inl (List.mem_map.mpr ⟨f, hf, rfl⟩))))
          have := hfloor _ hmem
          rwa [clampRay_eq ⟨h1C, h1⟩] at this
        have hb2 : Btw C D f.2 := by
          have hmem : clampRay C W f.2 ∈
              (figEdges K).map (fun f => clampRay C W (edgeCut m f W))
                ++ ((figEdges K).map (fun f => clampRay C W f.1)
                  ++ (figEdges K).map (fun f => clampRay C W f.2)) :=
            List.mem_append.mpr (Or.inr (List.mem_append.mpr
              (Or.inr (List.mem_map.mpr ⟨f, hf, rfl⟩))))
          have := hfloor _ hmem
          rwa [clampRay_eq ⟨h2C, h2⟩] at this
        exact btw_of_btw_of_onSegment hb1 hb2 hYf
      · exact absurd (⟨f, hf, Or.inr (Or.inr (ElemPlane.btw_symm
          (btw_of_opposite h2 h1 h1C)))⟩ : OnBoundary K C) hC
    · rcases onRay_or_btw hCm hWm hnb.2 hCW h2C with h2 | h2
      · exact absurd (⟨f, hf, Or.inr (Or.inr (btw_of_opposite h1 h2 h2C))⟩ : OnBoundary K C) hC
      · exfalso
        have hb1 : Btw f.1 C Y := btw_of_opposite h1 hYray hYC
        have hb2 : Btw f.2 C Y := btw_of_opposite h2 hYray hYC
        rcases hYf with rfl | rfl | hb
        · exact ne₁₃_of_btw hb1 rfl
        · exact ne₁₃_of_btw hb2 rfl
        · exact hC ⟨f, hf, Or.inr (Or.inr (btw_outer hb1 hb))⟩
  · have hex : ∃ X : P, On X m ∧ OnSegment f.1 f.2 X := ⟨Y, hYm, hYf⟩
    obtain ⟨hcb, hcf⟩ := edgeCut_spec (dflt := W) hex
    have hcut : edgeCut m f W = Y := edgeCut_unique' hnb hcb hcf hYm hYf
    have hmem : clampRay C W (edgeCut m f W) ∈
        (figEdges K).map (fun f => clampRay C W (edgeCut m f W))
          ++ ((figEdges K).map (fun f => clampRay C W f.1)
            ++ (figEdges K).map (fun f => clampRay C W f.2)) :=
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨f, hf, rfl⟩))
    rw [hcut, clampRay_eq ⟨hYC, hYray⟩] at hmem
    exact hfloor Y hmem

end SharedSelection

/-! ## Audit -/

/-- info: 'Elements.I45Research.emptyTriangle_third_side_boundaryFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emptyTriangle_third_side_boundaryFree

/-- info: 'Elements.I45Research.figEdges_no_reverse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms figEdges_no_reverse

/-- info: 'Elements.I45Research.figEdges_unique_of_btw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms figEdges_unique_of_btw

/-- info: 'Elements.I45Research.crossings_flip_across_side' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms crossings_flip_across_side

/-- info: 'Elements.I45Research.crossings_parity_flip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms crossings_parity_flip

/-- info: 'Elements.I45Research.exists_vertexFree_line' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_vertexFree_line

/-- info: 'Elements.I45Research.exists_boundaryFree_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_boundaryFree_step

/-- info: 'Elements.I45Research.exists_gatePair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_gatePair

/-- info: 'Elements.I45Research.not_mem_of_btw_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_mem_of_btw_edge

/-- info: 'Elements.I45Research.exists_oppositeParity_gates_at_side' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_oppositeParity_gates_at_side

/-- info: 'Elements.I45Research.exists_crossbar_of_inTri' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_crossbar_of_inTri

/-- info: 'Elements.I45Research.no_third_crossing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_third_crossing

/-- info: 'Elements.I45Research.exists_emptyTriangle_point' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_emptyTriangle_point

/-- info: 'Elements.I45Research.btw_of_btw_of_onSegment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms btw_of_btw_of_onSegment

/-- info: 'Elements.I45Research.edgeCut_unique'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edgeCut_unique'

/-- info: 'Elements.I45Research.exists_nearer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_nearer

/-- info: 'Elements.I45Research.onSegment_of_inTri_collinear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onSegment_of_inTri_collinear

/-- info: 'Elements.I45Research.exists_boundaryFree_step_off' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_boundaryFree_step_off

end I45Research
end Elements
