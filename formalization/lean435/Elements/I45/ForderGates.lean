module

public import Elements.I45.ForderAccess

@[expose] public section


/-!
# I.45 repair — Forder X.10, the two-gate system  (WS-V7-B2, spine row 30)

`Elements/I45/ForderEngine.lean` §5 produced every field of `TwoGateDataS8B` **except**
`every`; `tools/v7/WSV7B2_OBSTRUCTION.md` records that the residue of spine row 30 "is its
`every` field and nothing else, and that field is precisely rows 27–29 followed by checkpoint
§2 step A2".

This module writes step A2 and closes row 30 **from the row-29 statement**:

> Let `B'C` be the last segment.  The line `AᵢAᵢ₊₁` divides the plane into two sides.  `B'`
> lies on the side containing exactly one of `D₀,D₁`; call it `D`.  Choose `F₀` on the open
> segment `B'C`, after all the finitely many intersections of `B'C` with the lines joining
> `D` to polygon vertices. … Therefore `DF₀` misses the polygon.  Truncate the old way at
> `F₀` and append `D`.

Two things the checkpoint leaves implicit are supplied here as lemmas: that a boundary-free
approach to `C` never runs *along* the side line (`not_on_sideLine_of_free` — which applies to
the two gates as well, so that "the side containing exactly one of `D₀,D₁`" denotes at all),
and the degenerate configuration in which `D`, `C` and `B'` are collinear, where there is no
triangle and the gate is reached along the common line instead.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. A boundary-free approach never runs along the side line -/

/--
**The approach to an interior point of a side is transverse to that side.**

If `X` is off the boundary and the closed segment `XC` meets the boundary only at the interior
side point `C`, then `X` is off the line of that side: otherwise one of the side's own
endpoints would lie strictly between `X` and `C`.
-/
theorem not_on_sideLine_of_free [ElemDim P] {F : Fig P} {e₀ : P × P} (he₀ : e₀ ∈ figEdges F)
    {C : P} (hCe₀ : Btw e₀.1 C e₀.2) {m : Line P} (hm1 : On e₀.1 m) (hm2 : On e₀.2 m)
    {X : P} (hXoff : ¬ OnBoundary F X)
    (hfree : ∀ Z : P, OnSegment X C Z → OnBoundary F Z → Z = C) :
    ¬ On X m := by
  intro hXm
  have h1F : OnBoundary F e₀.1 := ⟨e₀, he₀, Or.inl rfl⟩
  have h2F : OnBoundary F e₀.2 := ⟨e₀, he₀, Or.inr (Or.inl rfl)⟩
  have hX1 : X ≠ e₀.1 := fun h => hXoff (h ▸ h1F)
  have hX2 : X ≠ e₀.2 := fun h => hXoff (h ▸ h2F)
  rcases ElemPlane.btw_total hXm hm1 hm2 hX1 (ne₁₃_of_btw hCe₀) hX2 with h | h | h
  · -- `Btw X e₀.1 e₀.2`: the first endpoint is strictly inside `[X,C]`
    have hb : Btw X e₀.1 C :=
      ElemPlane.btw_symm (btw_inner (ElemPlane.btw_symm hCe₀) (ElemPlane.btw_symm h))
    exact ne₁₂_of_btw hCe₀ (hfree e₀.1 (Or.inr (Or.inr hb)) h1F)
  · exact hXoff ⟨e₀, he₀, Or.inr (Or.inr h)⟩
  · -- `Btw X e₀.2 e₀.1`: the second endpoint is strictly inside `[X,C]`
    have hb : Btw X e₀.2 C :=
      ElemPlane.btw_symm (btw_inner hCe₀ (ElemPlane.btw_symm h))
    exact (ne₂₃_of_btw hCe₀).symm (hfree e₀.2 (Or.inr (Or.inr hb)) h2F)

/-! ## 2. Step A2 — the last segment detoured to a gate -/

section Gates

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/--
**Checkpoint §2 step A2.**  A boundary-free approach `B'` to the interior side point `C`
reaches, by a boundary-free way, any gate `D` at `C` lying on the same side of the side line.
-/
theorem accessible_to_sameSide_gate {F : Fig P} (hF : SimpleRectilinearFig F)
    {e₀ : P × P} (he₀ : e₀ ∈ figEdges F) {C : P} (hCe₀ : Btw e₀.1 C e₀.2)
    {m : Line P} (hm1 : On e₀.1 m) (hm2 : On e₀.2 m)
    {B' D : P} (hB'off : ¬ OnBoundary F B') (hB'C : B' ≠ C)
    (hB'free : ∀ Z : P, OnSegment B' C Z → OnBoundary F Z → Z = C)
    (hDoff : ¬ OnBoundary F D)
    (hDfree : ∀ Z : P, OnSegment D C Z → OnBoundary F Z → Z = C)
    (hside : SameSide m B' D) :
    AccessibleS8B F B' D := by
  classical
  have hmC : On C m := onMid_of_btw hCe₀ hm1 hm2
  have hCbd : OnBoundary F C := ⟨e₀, he₀, Or.inr (Or.inr hCe₀)⟩
  have hCF : C ∉ F := not_mem_of_btw_edge hF he₀ hCe₀
  have hDC : D ≠ C := fun h => hDoff (h ▸ hCbd)
  have hB'm : ¬ On B' m := hside.1
  by_cases hB'D : B' = D
  · exact hB'D ▸ accessibleS8B_refl F B'
  by_cases hcol : Collinear D C B'
  · -- degenerate: the gate lies on the line of the last segment
    obtain ⟨n, hDn, hCn, hB'n⟩ := hcol
    have hnotmid : ¬ Btw B' C D := fun h => hside.2.2 ⟨C, hmC, h⟩
    refine ⟨[B', D], ⟨rfl, rfl⟩, ?_⟩
    intro e he Z hZ
    have hee : e = (B', D) := by simpa using he
    subst hee
    intro hZb
    have hZC : Z ≠ C := by
      rintro rfl
      rcases hZ with h | h | h
      · exact hB'C h.symm
      · exact hDC h.symm
      · exact hnotmid h
    rcases ElemPlane.btw_total hCn hB'n hDn (Ne.symm hB'C) hB'D (Ne.symm hDC) with h | h | h
    · -- `Btw C B' D` : the segment lies inside `[C,D]`
      have hsub : OnSegment D C Z :=
        onSegment_of_onSegment (Or.inr (Or.inr (ElemPlane.btw_symm h))) (onSegment_symm hZ)
      exact hZC (hDfree Z hsub hZb)
    · exact hnotmid h
    · -- `Btw C D B'` : the segment lies inside `[C,B']`
      have hsub : OnSegment B' C Z :=
        onSegment_of_onSegment (Or.inr (Or.inr (ElemPlane.btw_symm h))) hZ
      exact hZC (hB'free Z hsub hZb)
  · -- the generic configuration: the empty triangle `D C F₀`
    obtain ⟨n, hCn, hB'n⟩ := ElemPlane.post_1 (Ne.symm hB'C)
    have hDn : ¬ On D n := fun h => hcol ⟨n, h, hCn, hB'n⟩
    obtain ⟨F₀, hCF₀B', hoffV, hnoin⟩ :=
      exists_emptyTriangle_point F hCn hB'n (Ne.symm hB'C) hDn
    have hF₀n : On F₀ n := onMid_of_btw hCF₀B' hCn hB'n
    have hF₀C : F₀ ≠ C := Ne.symm (ne₁₂_of_btw hCF₀B')
    have hF₀in : OnSegment B' C F₀ := onSegment_symm (Or.inr (Or.inr hCF₀B'))
    have hF₀off : ¬ OnBoundary F F₀ := fun h => hF₀C (hB'free F₀ hF₀in h)
    have hnc : ¬ Collinear D C F₀ := by
      rintro ⟨l, hDl, hCl, hF₀l⟩
      exact hDn (by rw [ElemPlane.line_unique hF₀C.symm hCl hF₀l hCn hF₀n] at hDl; exact hDl)
    have hsame : SameSide m F₀ D :=
      sameSide_trans (sameSide_of_btw_end (ElemPlane.btw_symm hCF₀B') hmC hB'm) hside
    have hoffm : ∀ Z : P, OnSegment F₀ D Z → ¬ On Z m := by
      intro Z hZ hZm
      rcases hZ with rfl | rfl | hb
      · exact hsame.1 hZm
      · exact hsame.2.1 hZm
      · exact hsame.2.2 ⟨Z, hZm, hb⟩
    -- the edge sweep on the triangle `D C F₀`
    have hres : ∀ Z : P, OnSegment F₀ D Z → Z = D ∨ ¬ OnBoundary F Z := by
      refine segment_free_of_emptyTriangle (F := F) (fun e => e = e₀) hnc ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact fun e he _ h => hDoff ⟨e, he, h⟩
      · intro e he hb hCe
        rcases hCe with h | h | h
        · exact hCF (h ▸ (figEdges_mem he).1)
        · exact hCF (h ▸ (figEdges_mem he).2)
        · exact hb (figEdges_unique_of_btw hF he he₀ h hCe₀)
      · exact fun e he _ h => hF₀off ⟨e, he, h⟩
      · rintro e he _ ⟨X, hX, hXe⟩
        have hsub : OnSegment B' C X :=
          onSegment_symm (Or.inr (Or.inr (btw_outer hX hCF₀B')))
        exact ne₁₂_of_btw hX (hB'free X hsub ⟨e, he, Or.inr (Or.inr hXe)⟩).symm
      · rintro e he _ ⟨X, hX, hXe⟩
        exact ne₂₃_of_btw hX (hDfree X (Or.inr (Or.inr hX)) ⟨e, he, Or.inr (Or.inr hXe)⟩)
      · have key : ∀ V : P, V ∈ F → ¬ InTri D C F₀ V := by
          intro V hV hin
          have hVD : V ≠ D := fun h => hDoff (h ▸ onBoundary_of_mem hV)
          by_cases hcolV : Collinear D C V
          · have hseg : OnSegment D C V := onSegment_of_inTri_collinear hnc hin hcolV
            exact hCF (hDfree V hseg (onBoundary_of_mem hV) ▸ hV)
          · exact hnoin V hV hVD hcolV hin
        exact fun e he _ =>
          ⟨key e.1 (figEdges_mem he).1, key e.2 (figEdges_mem he).2⟩
      · intro e he hb Z hZ _ hZe
        subst hb
        exact hoffm Z hZ (on_of_onSegment hm1 hm2 hZe)
    have hF₀Dfree : ∀ Z : P, OnSegment F₀ D Z → ¬ OnBoundary F Z := by
      intro Z hZ
      rcases hres Z hZ with rfl | h
      · exact hDoff
      · exact h
    have hB'F₀free : ∀ Z : P, OnSegment B' F₀ Z → ¬ OnBoundary F Z := by
      intro Z hZ hZb
      have hZC : Z ≠ C := by
        rintro rfl
        rcases hZ with h | h | h
        · exact hB'C h.symm
        · exact hF₀C h.symm
        · exact not_btw_acb h (ElemPlane.btw_symm hCF₀B')
      exact hZC (hB'free Z (onSegment_of_onSegment hF₀in hZ) hZb)
    refine accessibleS8B_trans ⟨[B', F₀], ⟨rfl, rfl⟩, ?_⟩ ⟨[F₀, D], ⟨rfl, rfl⟩, ?_⟩
    · intro e he Z hZ
      have hee : e = (B', F₀) := by simpa using he
      subst hee
      exact hB'F₀free Z hZ
    · intro e he Z hZ
      have hee : e = (F₀, D) := by simpa using he
      subst hee
      exact hF₀Dfree Z hZ

/-- **The `every` field of `TwoGateDataS8B`.**  Every off-boundary point is boundary-free
accessible to one of the two gates at `C`. -/
theorem accessible_to_gate {F : Fig P} (hF : SimpleRectilinearFig F)
    {e₀ : P × P} (he₀ : e₀ ∈ figEdges F) {C : P} (hCe₀ : Btw e₀.1 C e₀.2)
    {D₀ D₁ : P} (hoff₀ : ¬ OnBoundary F D₀) (hoff₁ : ¬ OnBoundary F D₁)
    (hDCD : Btw D₀ C D₁)
    (hsole : ∀ Z : P, OnSegment D₀ D₁ Z → OnBoundary F Z → Z = C)
    {B : P} (hend : EndTouchesBoundaryWayS8B F B C) :
    AccessibleS8B F B D₀ ∨ AccessibleS8B F B D₁ := by
  classical
  obtain ⟨m, hm1, hmC, hm2⟩ := ElemPlane.btw_collinear hCe₀
  obtain ⟨B', hacc, hB'off, hB'C, hB'seg⟩ := exists_lastSegment hend
  have hB'free : ∀ Z : P, OnSegment B' C Z → OnBoundary F Z → Z = C :=
    fun Z hZ hb => (hB'seg Z hZ).elim id (fun h => absurd hb h)
  have h₀free : ∀ Z : P, OnSegment D₀ C Z → OnBoundary F Z → Z = C := by
    intro Z hZ hb
    exact hsole Z (onSegment_of_onSegment (Or.inr (Or.inr hDCD)) hZ) hb
  have h₁free : ∀ Z : P, OnSegment D₁ C Z → OnBoundary F Z → Z = C := by
    intro Z hZ hb
    refine hsole Z (onSegment_symm
      (onSegment_of_onSegment (Or.inr (Or.inr (ElemPlane.btw_symm hDCD))) hZ)) hb
  have hB'm : ¬ On B' m := not_on_sideLine_of_free he₀ hCe₀ hm1 hm2 hB'off hB'free
  have hD₀m : ¬ On D₀ m := not_on_sideLine_of_free he₀ hCe₀ hm1 hm2 hoff₀ h₀free
  have hD₁m : ¬ On D₁ m := not_on_sideLine_of_free he₀ hCe₀ hm1 hm2 hoff₁ h₁free
  rcases sameSide_or_sep hB'm hD₀m with hs | hsp
  · exact Or.inl (accessibleS8B_trans hacc
      (accessible_to_sameSide_gate hF he₀ hCe₀ hm1 hm2 hB'off hB'C hB'free hoff₀ h₀free hs))
  · have hsep : Sep m D₀ D₁ := sep_of_btw hmC hD₀m hD₁m hDCD
    have hnot : ¬ ∃ Z : P, On Z m ∧ Btw B' Z D₁ :=
      ElemPlane.two_sides hD₀m hB'm hD₁m
        ⟨hsp.2.2.choose, hsp.2.2.choose_spec.1,
          ElemPlane.btw_symm hsp.2.2.choose_spec.2⟩
        ⟨hsep.2.2.choose, hsep.2.2.choose_spec.1, hsep.2.2.choose_spec.2⟩
    have hs : SameSide m B' D₁ := ⟨hB'm, hD₁m, hnot⟩
    exact Or.inr (accessibleS8B_trans hacc
      (accessible_to_sameSide_gate hF he₀ hCe₀ hm1 hm2 hB'off hB'C hB'free hoff₁ h₁free hs))

/-- **Spine row 30 from spine row 29.**  Forder X.10: an accepted simple figure carries a
two-gate system.  Every field of `TwoGateDataS8B` is theorem-produced; the only named input
is the row-29 statement `BoundaryPointReachableS8B`. -/
theorem twoGateAccessibilityExistsS8B_of_reachable
    (h5 : BoundaryPointReachableS8B P) : TwoGateAccessibilityExistsS8B P := by
  classical
  intro F hF
  obtain ⟨V, hV⟩ := exists_mem_of_simple hF
  obtain ⟨e₀, he₀, -⟩ := exists_edge_fst hV
  have hne : e₀.1 ≠ e₀.2 :=
    figEdges_ne_i45 (Nat.le_trans (by omega) hF.1) hF.2.1 he₀
  obtain ⟨C, hCe₀⟩ := btw_dense_s1 (P := P) hne
  obtain ⟨D₀, D₁, hoff₀, hoff₁, hpar, -, hDCD, hsole⟩ :=
    exists_oppositeParity_gates_at_side hF he₀ hCe₀
  refine ⟨⟨D₀, D₁, hoff₀, hoff₁, ?_, hpar⟩⟩
  intro B hB
  exact accessible_to_gate hF he₀ hCe₀ hoff₀ hoff₁ hDCD hsole
    (h5 hF hB ⟨e₀, he₀, Or.inr (Or.inr hCe₀)⟩)

end Gates

/-! ## Audit -/

/-- info: 'Elements.I45Research.not_on_sideLine_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_on_sideLine_of_free

/-- info: 'Elements.I45Research.accessible_to_sameSide_gate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accessible_to_sameSide_gate

/-- info: 'Elements.I45Research.accessible_to_gate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accessible_to_gate

/-- info: 'Elements.I45Research.twoGateAccessibilityExistsS8B_of_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoGateAccessibilityExistsS8B_of_reachable

end I45Research
end Elements
