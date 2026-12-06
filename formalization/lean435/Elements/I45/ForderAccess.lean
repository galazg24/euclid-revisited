module

public import Elements.I45.ForderEngine

@[expose] public section


/-!
# I.45 repair — Forder X.8 and the cyclic edge walk  (WS-V7-B2, spine rows 27, 29)

`Elements/I45/ForderEngine.lean` proved every *geometric* obligation the rows 27–30 residue
of `tools/v7/WSV7B2_OBSTRUCTION.md` isolates.  This module performs the assembly that record
calls for:

| § | content | spine |
|---|---|---|
| 1 | way surgery: the last segment of an `EndTouchesBoundaryWayS8B` | rows 27/28 item 1 |
| 2 | `segment_free_of_emptyTriangle` — the shared triangle step | rows 27/28 item 3 |
| 3 | **spine row 27** `AccessibleSideToEndpointsS8B` (Forder X.8) | row 27 |
| 4 | the cyclic `figEdges` walk under successor adjacency | row 29 item 2 |
| 5 | **row 29 from rows 27/28** and the first-boundary-hit selection | row 29 |

The one item of the residue table this module does **not** close is spine row 28
(Forder X.9); `tools/v7/WSV7B2_OBSTRUCTION.md` records the exact reason (a corner sector
obstruction which the empty-triangle machinery alone does not resolve).

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 0. Two segment facts -/

/-- A closed sub-segment of a closed segment. -/
theorem onSegment_of_onSegment [ElemDim P] {a b C Z : P}
    (hC : OnSegment a b C) (hZ : OnSegment a C Z) : OnSegment a b Z := by
  rcases hZ with rfl | rfl | hb
  · exact Or.inl rfl
  · exact hC
  · rcases hC with rfl | rfl | hc
    · exact absurd rfl (ne₁₃_of_btw hb)
    · exact Or.inr (Or.inr hb)
    · exact Or.inr (Or.inr (btw_outer hb hc))

/-! ## 1. Way surgery — the last segment (`WSV7B2_OBSTRUCTION.md`, rows 27/28 item 1)

> Given a way from `B` ending at `C` whose only boundary points are `C`, produce `B'` with
> `AccessibleS8B F B B'`, `¬ OnBoundary F B'`, `B' ≠ C`, and `[B',C]` boundary-free except
> at `C`.  Note the statement in `Accessibility.lean` permits the way to touch `C` at
> *intermediate* points, so the extraction must truncate at the **first** way-edge carrying
> `C`; a straight "drop the last vertex" split is wrong.
-/

/-- AUXILIARY.  The list induction behind `exists_lastSegment`: walk along the way until the
first edge whose closed segment carries `C`, and stop there. -/
theorem exists_lastSegment_aux [ElemDim P] {F : Fig P} :
    ∀ (w : List P) (X C : P), w.head? = some X → w.getLast? = some C →
      ¬ OnBoundary F X → X ≠ C →
      (∀ e ∈ wayEdgesS8B w, ∀ Z : P, OnSegment e.1 e.2 Z → (Z = C ∨ ¬ OnBoundary F Z)) →
      ∃ B' : P, AccessibleS8B F X B' ∧ ¬ OnBoundary F B' ∧ B' ≠ C ∧
        ∀ Z : P, OnSegment B' C Z → (Z = C ∨ ¬ OnBoundary F Z)
  | [], _, _, h, _, _, _, _ => by simp [List.head?] at h
  | [a], X, C, h, hl, _, hXC, _ => by
      simp only [List.head?, Option.some.injEq] at h
      simp only [List.getLast?, List.getLast, Option.some.injEq] at hl
      exact absurd (h.symm.trans hl) hXC
  | a :: b :: t, X, C, h, hl, hX, hXC, hfree => by
      simp only [List.head?, Option.some.injEq] at h
      subst h
      have hedge : (a, b) ∈ wayEdgesS8B (a :: b :: t) := by
        rw [wayEdgesS8B_cons_cons]; exact List.mem_cons_self ..
      by_cases hCseg : OnSegment a b C
      · refine ⟨a, accessibleS8B_refl F a, hX, hXC, ?_⟩
        intro Z hZ
        exact hfree (a, b) hedge Z (onSegment_of_onSegment hCseg hZ)
      · have hbfree : ∀ Z : P, OnSegment a b Z → ¬ OnBoundary F Z := by
          intro Z hZ
          rcases hfree (a, b) hedge Z hZ with hZC | hh
          · exact absurd (hZC ▸ hZ) hCseg
          · exact hh
        have hbC : b ≠ C := fun hb => hCseg (hb ▸ (Or.inr (Or.inl rfl)))
        have hboff : ¬ OnBoundary F b := hbfree b (Or.inr (Or.inl rfl))
        have hl' : (b :: t).getLast? = some C := by
          simpa [List.getLast?, List.getLast] using hl
        obtain ⟨B', hacc, hB'off, hB'C, hB'seg⟩ :=
          exists_lastSegment_aux (b :: t) b C rfl hl' hboff hbC
            (fun e he => hfree e (by rw [wayEdgesS8B_cons_cons]; exact List.mem_cons_of_mem _ he))
        refine ⟨B', accessibleS8B_trans ⟨[a, b], ⟨rfl, rfl⟩, ?_⟩ hacc, hB'off, hB'C, hB'seg⟩
        intro e he Z hZ
        have hee : e = (a, b) := by simpa using he
        subst hee
        exact hbfree Z hZ

/-- **The last segment of a way ending at a boundary point.** -/
theorem exists_lastSegment [ElemDim P] {F : Fig P} {B C : P}
    (hend : EndTouchesBoundaryWayS8B F B C) :
    ∃ B' : P, AccessibleS8B F B B' ∧ ¬ OnBoundary F B' ∧ B' ≠ C ∧
      ∀ Z : P, OnSegment B' C Z → (Z = C ∨ ¬ OnBoundary F Z) := by
  obtain ⟨hCb, hBoff, w, ⟨hh, hlst⟩, hfree⟩ := hend
  exact exists_lastSegment_aux w B C hh hlst hBoff (fun hb => hBoff (hb ▸ hCb)) hfree

/-! ## 2. The shared triangle step (`WSV7B2_OBSTRUCTION.md`, rows 27/28 item 3)

The "edge sweep" of the residue table, isolated once.  `bad` names the finitely many edges
that touch the target `Y` — for a vertex target the edges incident to it, for an
edge-interior target the carrying edge — and whose contribution the caller discharges
separately (in every instance from the *first* conclusion of `exists_emptyTriangle_point`,
"`F₀` is on no line `Y V`").  Every other edge is handled by §4b's `no_third_crossing`.
-/

theorem segment_free_of_emptyTriangle [ElemDim P] {F : Fig P} {Y R S : P}
    (bad : P × P → Prop)
    (hnc : ¬ Collinear Y R S)
    (hsY : ∀ e ∈ figEdges F, ¬ bad e → ¬ OnSegment e.1 e.2 Y)
    (hsR : ∀ e ∈ figEdges F, ¬ bad e → ¬ OnSegment e.1 e.2 R)
    (hsS : ∀ e ∈ figEdges F, ¬ bad e → ¬ OnSegment e.1 e.2 S)
    (hRS : ∀ e ∈ figEdges F, ¬ bad e → ¬ SegMeetsEdge R S e)
    (hYR : ∀ e ∈ figEdges F, ¬ bad e → ¬ SegMeetsEdge Y R e)
    (hvert : ∀ e ∈ figEdges F, ¬ bad e → ¬ InTri Y R S e.1 ∧ ¬ InTri Y R S e.2)
    (hinc : ∀ e ∈ figEdges F, bad e → ∀ Z : P, OnSegment S Y Z → Z ≠ Y →
      ¬ OnSegment e.1 e.2 Z) :
    ∀ Z : P, OnSegment S Y Z → Z = Y ∨ ¬ OnBoundary F Z := by
  classical
  intro Z hZ
  by_cases hZY : Z = Y
  · exact Or.inl hZY
  refine Or.inr ?_
  rintro ⟨e, he, hZe⟩
  by_cases hb : bad e
  · exact hinc e he hb Z hZ hZY hZe
  · have hU := (hvert e he hb).1
    have hV := (hvert e he hb).2
    have hmain : ¬ SegMeetsEdge S Y (e.1, e.2) :=
      no_third_crossing hnc hU hV (hsY e he hb) (hsR e he hb) (hsS e he hb)
        (hYR e he hb) (hRS e he hb)
    have hInTri : InTri Y R S Z := inTri_of_onSegment_ca hnc hZ
    rcases hZe with hq | hq | hq
    · exact hU (hq ▸ hInTri)
    · exact hV (hq ▸ hInTri)
    · rcases hZ with hs | hs | hs
      · exact hsS e he hb (hs ▸ (Or.inr (Or.inr hq)))
      · exact hZY hs
      · exact hmain ⟨Z, hs, hq⟩

/-! ## 3. Spine row 27 — Forder X.8 -/

section Row27

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/--
**Forder X.8, one endpoint at a time.**

`C` is a proper interior point of the boundary edge `e₀`, `E` is one of the two endpoints of
`e₀`, and a way from `B` reaches `C` touching the boundary only there.  Then a way from `B`
reaches `E`, touching the boundary only there.
-/
theorem endTouchesBoundary_endpoint_core {F : Fig P} (hF : SimpleRectilinearFig F)
    {e₀ : P × P} (he₀ : e₀ ∈ figEdges F) {E C B : P}
    (hEF : E ∈ F) (hCe₀ : Btw e₀.1 C e₀.2)
    (hEinc : e₀.1 = E ∨ e₀.2 = E)
    (hECX : ∀ X : P, Btw E X C → Btw e₀.1 X e₀.2)
    (hend : EndTouchesBoundaryWayS8B F B C) :
    EndTouchesBoundaryWayS8B F B E := by
  classical
  have hCF : C ∉ F := not_mem_of_btw_edge hF he₀ hCe₀
  have hCE : C ≠ E := fun h => hCF (h ▸ hEF)
  obtain ⟨B', hacc, hB'off, hB'C, hB'seg⟩ := exists_lastSegment hend
  -- `B'` is off the line of the side `e₀`
  obtain ⟨m, hm1, hmC, hm2⟩ := ElemPlane.btw_collinear hCe₀
  have hB'm : ¬ On B' m := by
    intro hB'm
    have h1F : OnBoundary F e₀.1 := ⟨e₀, he₀, Or.inl rfl⟩
    have h2F : OnBoundary F e₀.2 := ⟨e₀, he₀, Or.inr (Or.inl rfl)⟩
    have hB'1 : B' ≠ e₀.1 := fun h => hB'off (h ▸ h1F)
    have hB'2 : B' ≠ e₀.2 := fun h => hB'off (h ▸ h2F)
    have hcontra : ∀ V : P, OnBoundary F V → V ≠ C → ¬ Btw B' V C := by
      intro V hV hVC hbb
      exact (hB'seg V (Or.inr (Or.inr hbb))).elim hVC (fun h => h hV)
    rcases ElemPlane.btw_total hB'm hm1 hm2 hB'1 (ne₁₃_of_btw hCe₀) hB'2 with h | h | h
    · -- `Btw B' e₀.1 e₀.2`
      refine hcontra e₀.1 h1F (fun hq => hCF (hq ▸ (figEdges_mem he₀).1)) ?_
      exact ElemPlane.btw_symm (btw_inner (ElemPlane.btw_symm hCe₀) (ElemPlane.btw_symm h))
    · exact hB'off ⟨e₀, he₀, Or.inr (Or.inr h)⟩
    · -- `Btw B' e₀.2 e₀.1`
      refine hcontra e₀.2 h2F (fun hq => hCF (hq ▸ (figEdges_mem he₀).2)) ?_
      exact ElemPlane.btw_symm (btw_inner hCe₀ (ElemPlane.btw_symm h))
  -- the line of the last segment misses `E`
  have hEm : On E m := by
    rcases hEinc with h | h
    · exact h ▸ hm1
    · exact h ▸ hm2
  obtain ⟨n, hCn, hB'n⟩ := ElemPlane.post_1 (Ne.symm hB'C)
  have hEn : ¬ On E n := by
    intro hEn
    exact hB'm (by rw [← ElemPlane.line_unique hCE hCn hEn hmC hEm]; exact hB'n)
  -- the empty-triangle selection at the apex `E`
  obtain ⟨F₀, hCF₀B', hoff, hnoin⟩ :=
    exists_emptyTriangle_point F hCn hB'n (Ne.symm hB'C) hEn
  have hF₀n : On F₀ n := onMid_of_btw hCF₀B' hCn hB'n
  have hF₀C : F₀ ≠ C := Ne.symm (ne₁₂_of_btw hCF₀B')
  have hF₀in : OnSegment B' C F₀ := onSegment_symm (Or.inr (Or.inr hCF₀B'))
  have hF₀off : ¬ OnBoundary F F₀ := (hB'seg F₀ hF₀in).elim (fun h => absurd h hF₀C) id
  have hnc : ¬ Collinear E C F₀ := by
    rintro ⟨l, hEl, hCl, hF₀l⟩
    exact hEn (by rw [ElemPlane.line_unique hF₀C.symm hCl hF₀l hCn hF₀n] at hEl; exact hEl)
  have hEF₀ : E ≠ F₀ := ne₁₃_of_not_collinear hnc
  -- the edge sweep
  have hres : ∀ Z : P, OnSegment F₀ E Z → Z = E ∨ ¬ OnBoundary F Z := by
    refine segment_free_of_emptyTriangle (F := F) (fun e => e.1 = E ∨ e.2 = E) hnc ?_ ?_ ?_ ?_
      ?_ ?_ ?_
    · -- `E` is on no edge that misses it
      intro e he hb hEe
      have hb1 : e.1 ≠ E := fun h => hb (Or.inl h)
      have hb2 : e.2 ≠ E := fun h => hb (Or.inr h)
      rcases hEe with h | h | h
      · exact hb1 h.symm
      · exact hb2 h.symm
      · exact not_mem_of_btw_edge hF he h hEF
    · -- `C` is on no edge but `e₀`, which is incident to `E`
      intro e he hb hCe
      rcases hCe with h | h | h
      · exact hCF (h ▸ (figEdges_mem he).1)
      · exact hCF (h ▸ (figEdges_mem he).2)
      · have heq := figEdges_unique_of_btw hF he he₀ h hCe₀
        have h1 : e.1 = e₀.1 := congrArg Prod.fst heq
        have h2 : e.2 = e₀.2 := congrArg Prod.snd heq
        rcases hEinc with hq | hq
        · exact hb (Or.inl (h1.trans hq))
        · exact hb (Or.inr (h2.trans hq))
    · exact fun e he _ h => hF₀off ⟨e, he, h⟩
    · -- the side `C F₀` is boundary-free
      rintro e he _ ⟨X, hX, hXe⟩
      have hXin : OnSegment B' C X :=
        onSegment_symm (Or.inr (Or.inr (btw_outer hX hCF₀B')))
      exact (hB'seg X hXin).elim (fun h => ne₁₂_of_btw hX h.symm)
        (fun h => h ⟨e, he, Or.inr (Or.inr hXe)⟩)
    · -- the side `E C` is crossed only by `e₀`
      rintro e he hb ⟨X, hX, hXe⟩
      have heq := figEdges_unique_of_btw hF he he₀ hXe (hECX X hX)
      have h1 : e.1 = e₀.1 := congrArg Prod.fst heq
      have h2 : e.2 = e₀.2 := congrArg Prod.snd heq
      rcases hEinc with hq | hq
      · exact hb (Or.inl (h1.trans hq))
      · exact hb (Or.inr (h2.trans hq))
    · -- no vertex of `F` lies in the closed triangle `E C F₀`
      have key : ∀ V : P, V ∈ F → V ≠ E → ¬ InTri E C F₀ V := by
        intro V hV hVE hin
        by_cases hcol : Collinear E C V
        · have hseg : OnSegment E C V := onSegment_of_inTri_collinear hnc hin hcol
          rcases hseg with h | h | h
          · exact hVE h
          · exact hCF (h ▸ hV)
          · exact not_mem_of_btw_edge hF he₀ (hECX V h) hV
        · exact hnoin V hV hVE hcol hin
      intro e he hb
      exact ⟨key e.1 (figEdges_mem he).1 (fun h => hb (Or.inl h)),
        key e.2 (figEdges_mem he).2 (fun h => hb (Or.inr h))⟩
    · -- the edges through `E` would put `F₀` on a vertex line through `E`
      intro e he hb Z hZ hZE hZe
      obtain ⟨V', hV'F, hV'E, hV'l⟩ :
          ∃ V' : P, V' ∈ F ∧ V' ≠ E ∧ ∀ l : Line P, On E l → On V' l →
            (On e.1 l ∧ On e.2 l) := by
        have hne : e.1 ≠ e.2 :=
          figEdges_ne_i45 (Nat.le_trans (by omega) hF.1) hF.2.1 he
        rcases hb with h | h
        · exact ⟨e.2, (figEdges_mem he).2, fun hq => hne (h.trans hq.symm),
            fun l hEl hV'l => ⟨h ▸ hEl, hV'l⟩⟩
        · exact ⟨e.1, (figEdges_mem he).1, fun hq => hne (hq.trans h.symm),
            fun l hEl hV'l => ⟨hV'l, h ▸ hEl⟩⟩
      obtain ⟨q, hEq, hF₀q⟩ := ElemPlane.post_1 hEF₀
      obtain ⟨l, hEl, hV'l0⟩ := ElemPlane.post_1 (Ne.symm hV'E)
      obtain ⟨he1l, he2l⟩ := hV'l l hEl hV'l0
      have hZl : On Z l := on_of_onSegment he1l he2l hZe
      have hZq : On Z q := on_of_onSegment hF₀q hEq hZ
      have hlq : l = q := ElemPlane.line_unique (Ne.symm hZE) hEl hZl hEq hZq
      exact hoff V' hV'F hV'E ⟨q, hEq, hlq ▸ hV'l0, hF₀q⟩
  -- assemble
  have hB'F₀free : ∀ Z : P, OnSegment B' F₀ Z → ¬ OnBoundary F Z := by
    intro Z hZ
    have hZin : OnSegment B' C Z := onSegment_of_onSegment hF₀in hZ
    refine (hB'seg Z hZin).elim (fun h => ?_) id
    subst h
    rcases hZ with h | h | h
    · exact absurd h (Ne.symm hB'C)
    · exact absurd h (Ne.symm hF₀C)
    · exact absurd (ElemPlane.btw_symm hCF₀B') (not_btw_acb h)
  have haccF₀ : AccessibleS8B F B F₀ :=
    accessibleS8B_trans hacc ⟨[B', F₀], ⟨rfl, rfl⟩, by
      intro e he Z hZ
      have hee : e = (B', F₀) := by simpa using he
      subst hee
      exact hB'F₀free Z hZ⟩
  exact endTouchesBoundaryWayS8B_of_accessible haccF₀ hend.2.1
    (endTouchesBoundaryWayS8B_of_segment (onBoundary_of_mem hEF) hF₀off hres)

/-- **Spine row 27 is proved** (`AccessibleSideToEndpointsS8B`, Forder X.8). -/
theorem accessibleSideToEndpointsS8B : AccessibleSideToEndpointsS8B P := by
  intro F B A C D hF hAD hACD hend
  have hCe₀ : Btw (A, D).1 C (A, D).2 := hACD
  constructor
  · refine endTouchesBoundary_endpoint_core hF hAD (figEdges_mem hAD).1 hCe₀ (Or.inl rfl)
      ?_ hend
    intro X hX
    exact btw_outer hX hACD
  · refine endTouchesBoundary_endpoint_core hF hAD (figEdges_mem hAD).2 hCe₀ (Or.inr rfl)
      ?_ hend
    intro X hX
    exact ElemPlane.btw_symm (btw_outer hX (ElemPlane.btw_symm hACD))

end Row27

/-! ## 4. The cyclic edge walk (`WSV7B2_OBSTRUCTION.md`, row 29 item 2)

> Iterating rows 27/28 around `figEdges F` reaches every boundary point. … nothing in the
> tree yet states that the edge cycle of a `Fig` is connected under `EdgeAdjacent`.

It is stated and proved here in the only form the propagation needs: a property closed under
"move from the first endpoint of a boundary edge to its second" and holding at *some* vertex
holds at *every* vertex.  Pure list combinatorics — `figEdgesAux` is by construction the
successor chain closing back to the head.
-/

/-- AUXILIARY.  Walking forward along `figEdgesAux first l` from any entry reaches `first`. -/
theorem reach_first_of_mem {R : P → Prop} : ∀ (first : P) (l : List P),
    (∀ e ∈ figEdgesAux first l, R e.1 → R e.2) → ∀ v ∈ l, R v → R first
  | _, [], _, v, hv, _ => by simp at hv
  | first, [a], step, v, hv, hR => by
      have hva : v = a := by simpa using hv
      subst hva
      exact step (v, first) (by simp [figEdgesAux]) hR
  | first, a :: b :: t, step, v, hv, hR => by
      have step' : ∀ e ∈ figEdgesAux first (b :: t), R e.1 → R e.2 := by
        intro e he
        exact step e (by rw [figEdgesAux]; exact List.mem_cons_of_mem _ he)
      rcases List.mem_cons.mp hv with rfl | hv'
      · have hb : R b := step (v, b) (by rw [figEdgesAux]; exact List.mem_cons_self ..) hR
        exact reach_first_of_mem first (b :: t) step' b (List.mem_cons_self ..) hb
      · exact reach_first_of_mem first (b :: t) step' v hv' hR

/-- AUXILIARY.  From `first`, walking forward along `figEdgesAux first l` reaches every
entry of `l`. -/
theorem reach_all_of_first {R : P → Prop} : ∀ (first : P) (l : List P),
    (∀ e ∈ figEdgesAux first l, R e.1 → R e.2) →
    ∀ a t, l = a :: t → R a → ∀ v ∈ l, R v
  | _, [], _, _, _, h, _, _, _ => by simp at h
  | first, [c], step, a, t, hl, hR, v, hv => by
      have hac : a = c := (by simpa using congrArg List.head? hl : c = a).symm
      have hvc : v = c := by simpa using hv
      subst hvc; subst hac
      exact hR
  | first, c :: d :: s, step, a, t, hl, hR, v, hv => by
      have hac : a = c := (by simpa using congrArg List.head? hl : c = a).symm
      subst hac
      have step' : ∀ e ∈ figEdgesAux first (d :: s), R e.1 → R e.2 := by
        intro e he
        exact step e (by rw [figEdgesAux]; exact List.mem_cons_of_mem _ he)
      have hd : R d := step (a, d) (by rw [figEdgesAux]; exact List.mem_cons_self ..) hR
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hR
      · exact reach_all_of_first first (d :: s) step' d s rfl hd v hv'

/--
**The boundary edge cycle is connected.**  A property of points that propagates from the
first endpoint of every boundary edge to its second, and that holds at one vertex of an
accepted figure, holds at every vertex.
-/
theorem reach_all_of_mem {F : Fig P} {R : P → Prop}
    (step : ∀ e ∈ figEdges F, R e.1 → R e.2) {v : P} (hv : v ∈ F) (hR : R v) :
    ∀ u ∈ F, R u := by
  cases F with
  | nil => simp at hv
  | cons a t =>
      have hfirst : R a := reach_first_of_mem a (a :: t) step v hv hR
      exact reach_all_of_first a (a :: t) step a t rfl hfirst

/-! ## Audit -/

/-- info: 'Elements.I45Research.exists_lastSegment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_lastSegment

/-- info: 'Elements.I45Research.segment_free_of_emptyTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segment_free_of_emptyTriangle

/-- info: 'Elements.I45Research.endTouchesBoundary_endpoint_core' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endTouchesBoundary_endpoint_core

/-- info: 'Elements.I45Research.accessibleSideToEndpointsS8B' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accessibleSideToEndpointsS8B

/-- info: 'Elements.I45Research.reach_all_of_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms reach_all_of_mem

end I45Research
end Elements
