module

public import Elements.BookI_30_34
public import Elements.Model

@[expose] public section


/-!
# The area layer: figure equality, dissection, and its producers

The **assumptions** of this layer are declared in `Elements/Axioms.lean` (classes `ElemArea`,
`ElemAreaCN5`, `ElemAreaHalves`, together with the definitions `Fig`, `ConvexFig`, `Cut`,
`Dissect`, `FigCong`, `FigLt`, `Double` that their fields mention).  **This file assumes
nothing**: it derives the congruence calculus for `FigEq`, proves the first *producers* —
concrete configurations that provably dissect — and carries the degenerate-interpretation
guards.

Design document: `docs/PLAN-AREA.md`.  Euclid is cited by number against
`vendor/fitzpatrick/Book01`.

## Why the producers are the point of the file

The predecessor track (`lean/`) made its decomposition relation a **primitive** occurring only
in hypothesis position; reading it as the empty relation satisfied every axiom, so no positive
instance was derivable and four producers had to be assumed — and, worse, the whole layer then
admitted the "all figures are equal" reading, which is what made the converse of Pythagoras
false on its base.

Here `Dissect` is a **definition**, so the producers are theorems.  `dissect_cevian` below is
the first of them, and `figEq_all_true_refutes_cn5` is what it buys: **in every model of the
base with `ElemDim`, `FigEq` is not the total relation.**  That is a theorem about all models,
not a probe against one interpretation.

## Guard ledger for this file

| Reading (`PLAN-AREA` §5) | Status here |
|---|---|
| §5.1 `FigEq := fun _ _ => True` (all figures equal) | **REFUTED**, `figEq_all_true_refutes_cn5` — a theorem, so it holds of every model carrying `[ElemDim]` |
| §5.3 empty dissection relation | **NOT AVAILABLE**: `Dissect` is defined, and `dissect_cevian` inhabits it |
| §5.4 one-point carrier | refuted already by `ElemDim` (`Model.dot_no_dim`); this layer is *vacuous* there — `dot_no_convexFig` |
| §5.5 `FigEq := (· = ·)` (too fine) | **REFUTED**, `cn4_refutes_identity` |
| §5.6.3 `FigEq F G := F.length = G.length` | **not refuted here**; see the note at the end of the file |
| joint satisfiability with a *two-dimensional* base | **not established**, exactly as `Elements/Model.lean` records for the base itself |
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## L3 — the congruence calculus of `FigEq`

Everything here is derived; `PLAN-AREA` §2.5. -/

section Calculus

variable [ElemArea P]

omit [ElemPlane P] [ElemArea P] in
/-- AUXILIARY.  Every figure is a rotation of itself (the trivial rotation). -/
theorem rot_refl (F : Fig P) : Rot F F := ⟨[], F, by simp, by simp⟩

omit [ElemArea P] in
/-- AUXILIARY.  Corresponding vertices of a figure and itself span equal straight-lines. -/
theorem segCongAt_refl (F : Fig P) : SegCongAt F F :=
  ⟨rfl, fun _ _ _ _ _ _ _ => segCong_refl _ _⟩

omit [ElemArea P] in
/-- AUXILIARY.  Figure congruence is reflexive. -/
theorem figCong_refl (F : Fig P) : FigCong F F := ⟨F, Or.inl (rot_refl F), segCongAt_refl F⟩

/-- Every figure is equal to itself.  Derived from C.N. 4, not assumed. -/
theorem figEq_refl (F : Fig P) : FigEq F F := ElemArea.cn4_fig (figCong_refl F)

/-- Figure equality is symmetric.  Derived from C.N. 1, exactly as `segCong_symm` is. -/
theorem figEq_symm {F G : Fig P} (h : FigEq F G) : FigEq G F :=
  ElemArea.cn1_fig h (figEq_refl F)

/-- Figure equality is transitive in the modern shape.  Derived from C.N. 1. -/
theorem figEq_trans {F G H : Fig P} (h₁ : FigEq F G) (h₂ : FigEq G H) : FigEq F H :=
  ElemArea.cn1_fig (figEq_symm h₁) h₂

/-- **Listing-invariance, rotation half.**  A figure named from a different starting vertex is
the same figure.  A *theorem*, because the dihedral quantifier sits inside `FigCong`; the
predecessor track had no such invariance at all and worked around it by choosing piece
listings by hand. -/
theorem figEq_rot {F H : Fig P} (h : Rot F H) : FigEq F H :=
  ElemArea.cn4_fig ⟨H, Or.inl h, segCongAt_refl H⟩

/-- **Listing-invariance, reversal half.**  A figure named round the other way is the same
figure. -/
theorem figEq_reverse (F : Fig P) : FigEq F F.reverse :=
  ElemArea.cn4_fig ⟨F.reverse, Or.inr (rot_refl _), segCongAt_refl _⟩

/-- Equals may be substituted in the left argument of "is less than". -/
theorem figLt_congr_left {F F' G : Fig P} (h : FigEq F F') (hlt : FigLt F G) : FigLt F' G := by
  obtain ⟨ps, hd, hl, Q, hQ, hEq⟩ := hlt
  exact ⟨ps, hd, hl, Q, hQ, ElemArea.cn1_fig h hEq⟩

/-- **C.N. 5 in its `FigLt` shape**: no figure is equal to a part of itself. -/
theorem not_figLt_self [ElemAreaCN5 P] (F : Fig P) : ¬ FigLt F F := by
  rintro ⟨ps, hd, hl, Q, hQ, hEq⟩
  exact ElemAreaCN5.cn5_fig hd hl hQ hEq

/-- **"The greater to the lesser, which is impossible"** — Euclid's own closing move at
Props. 1.39 and 1.40.  Derived from C.N. 5 and C.N. 1; `PLAN-AREA` §4.2 argues that this,
and not the general asymmetry of `FigLt`, is all Book I needs — which is why Block B of this
layer is empty. -/
theorem figEq_not_figLt [ElemAreaCN5 P] {F G : Fig P} (hlt : FigLt F G) (heq : FigEq F G) :
    False := by
  obtain ⟨ps, hd, hl, Q, hQ, hEq⟩ := hlt
  exact ElemAreaCN5.cn5_fig hd hl hQ (ElemArea.cn1_fig heq hEq)

/-- **"Doubles of equal things are equal"** — the common notion the transmitted text prints in
brackets at Prop. 1.47.  **Derived** from C.N. 2, and therefore *not* a field; contrast
`fig_halves`, which is not derivable (`PLAN-AREA` §4.4). -/
theorem double_congr {F F' G G' : Fig P} (hF : Double F G) (hF' : Double F' G')
    (h : FigEq G G') : FigEq F F' := by
  obtain ⟨G₁, G₂, hd, h₁, h₂⟩ := hF
  obtain ⟨G₁', G₂', hd', h₁', h₂'⟩ := hF'
  refine ElemArea.cn2_fig hd hd' ⟨?_, ?_, trivial⟩
  · exact figEq_trans h₁ (figEq_trans h (figEq_symm h₁'))
  · exact figEq_trans h₂ (figEq_trans h (figEq_symm h₂'))

end Calculus

/-! ## L3b — Prop. 1.4's whole-figure clause

Euclid's Prop. 1.4 concludes three things, not two:

> "… they will also have the base equal to the base, **and the triangle will be equal to the
> triangle**, and the remaining angles subtended by the equal sides will be equal to the
> corresponding remaining angles."

`prop_I_4` (`Elements/BookI.lean`) states the first and third and omits the second, because it
is `ElemSAS.sas` under Euclid's number and lives far below this layer: giving *it* the
figure-equality conclusion would put `[ElemArea P]` into the signature of the single most
consumed theorem in the development, and so into the signature of every consumer of it,
including the many that stand below the area layer and must not depend on it.  The resolution
foreseen in `ElemSAS`'s own doc-comment is taken here instead: a **sibling** declaration
carrying the clause and the `[ElemArea P]` binder, leaving `prop_I_4` itself lean.

This file is where the sibling belongs.  It is the first file in which `FigEq` is in scope and
`prop_I_4` is already imported, so the statement creates no new proposition edge — it consumes
`prop_I_4` and C.N. 4 for figures, and nothing else. -/

section WholeFigure

/-- AUXILIARY.  Two triangles with their three pairs of corresponding sides equal are
congruent **figures**, hence equal figures by C.N. 4.  The index bookkeeping is exactly that
of `prop_I_34_diagonal_halves`.

*(Proved at stage E30 in `Elements/BookI_46_48.lean`; moved here unchanged so that
`prop_I_4_figure` below can use it.)* -/
theorem figCong_triangle {A B C A' B' C' : P}
    (h₁ : SegCong A B A' B') (h₂ : SegCong B C B' C') (h₃ : SegCong A C A' C') :
    FigCong ([A, B, C] : Fig P) [A', B', C'] := by
  refine ⟨[A, B, C], Or.inl (rot_refl _), rfl, ?_⟩
  intro a b ha hb _ _ hab
  match a, b, ha, hb, hab with
  | 0, 0, _, _, hab => exact absurd rfl hab
  | 1, 1, _, _, hab => exact absurd rfl hab
  | 2, 2, _, _, hab => exact absurd rfl hab
  | 0, 1, _, _, _ => exact h₁
  | 1, 0, _, _, _ => exact segCong_flip_left (segCong_flip_right h₁)
  | 1, 2, _, _, _ => exact h₂
  | 2, 1, _, _, _ => exact segCong_flip_left (segCong_flip_right h₂)
  | 0, 2, _, _, _ => exact h₃
  | 2, 0, _, _, _ => exact segCong_flip_left (segCong_flip_right h₃)
  | _ + 3, _, ha, _, _ => exact absurd ha (by simp)
  | _, _ + 3, _, hb, _ => exact absurd hb (by simp)

/-- AUXILIARY.  Equal-sided triangles are equal figures.  C.N. 4.

*(Proved at stage E30 in `Elements/BookI_46_48.lean`; moved here unchanged.)* -/
theorem figEq_triangle [ElemArea P] {A B C A' B' C' : P}
    (h₁ : SegCong A B A' B') (h₂ : SegCong B C B' C') (h₃ : SegCong A C A' C') :
    FigEq ([A, B, C] : Fig P) [A', B', C'] :=
  ElemArea.cn4_fig (figCong_triangle h₁ h₂ h₃)

/--
**Proposition 1.4 (SAS), the whole proposition — the SELECTED PRIMARY for Prop. 1.4.**

> "If two triangles have two sides equal to two sides, respectively, and have the angle(s)
> enclosed by the equal straight-lines equal, they will also have the base equal to the base,
> **and the triangle will be equal to the triangle**, and the remaining angles subtended by
> the equal sides will be equal to the corresponding remaining angles."

All three conclusions, in Euclid's own order.  `prop_I_4` (`Elements/BookI.lean`) is retained
as the **family variant** without the middle clause: it is what every consumer below the area
layer calls, and it is the one that is literally `ElemSAS.sas`.  This declaration is
`prop_I_4` plus C.N. 4 for figures, and nothing else — no proposition later than 1.4 is
reached, here or transitively.

**Why the clause is now provable and was not before.**  Euclid gets it by superposition and
C.N. 4 ("things coinciding with one another are equal"); this track has no motions, so C.N. 4
enters as `ElemArea.cn4_fig` with `FigCong` — corresponding vertices spanning equal
straight-lines — as the metric-free surrogate for coincidence.  The three pairs of equal
sides that Prop. 1.4's hypotheses and first conclusion supply are exactly a `FigCong` of the
two triangles (`figCong_triangle`), so the clause is one application of `cn4_fig`.  The
assumption traded for it is visible in the signature: `[ElemArea P]`, which `prop_I_4` does
not carry.

**Not a new axiom and not a new hypothesis.**  `cn4_fig` is the Block-C field the area layer
already had, and Props. 1.35–1.48 already reach it through Prop. 1.4 in exactly this way
(`prop_I_47`'s two triangle equalities, `Elements/BookI_46_48.lean`).  What was missing was
the statement of Euclid's clause under his own number; that is what this is.

**Repairs audit finding V3-CUR-001 / action item V4-P0-01** ("whole-figure equality source
clause omitted").
-/
theorem prop_I_4_figure [ElemDim P] [ElemSAS P] [ElemArea P] {A B C D E F : P}
    (h₁ : ¬ Collinear A B C) (h₂ : ¬ Collinear D E F)
    (hAB : SegCong A B D E) (hAC : SegCong A C D F)
    (hA : AngCong B A C E D F) :
    SegCong B C E F ∧ FigEq ([A, B, C] : Fig P) [D, E, F] ∧
      AngCong A B C D E F ∧ AngCong A C B D F E :=
  let h := prop_I_4 h₁ h₂ hAB hAC hA
  ⟨h.1, figEq_triangle hAB h.1 hAC, h.2.1, h.2.2⟩

end WholeFigure

/-! ## L4 — producers: configurations that provably dissect

`PLAN-AREA` §3.  These are the theorems the predecessor track had to assume. -/

section Producers

omit [ElemPlane P] in
/-- AUXILIARY.  The edges of a triangle, computed. -/
theorem figEdges_triple (A B C : P) :
    figEdges [A, B, C] = [(A, B), (B, C), (C, A)] := rfl

/-- AUXILIARY.  A triangle is a convex figure exactly when its vertices are not collinear.
For a triangle the "all remaining vertices on one side" clause of `ConvexFig` has a single
vertex to quantify over, so it says precisely that the third vertex is off the edge's line. -/
theorem convexFig_triangle [ElemDim P] {A B C : P} (h : ¬ Collinear A B C) :
    ConvexFig ([A, B, C] : Fig P) := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear h
  have hAC : A ≠ C := ne₁₃_of_not_collinear h
  have hBC : B ≠ C :=
    ne₁₂_of_not_collinear (fun ⟨l, h₁, h₂, h₃⟩ => h ⟨l, h₃, h₁, h₂⟩)
  refine ⟨by simp, ⟨?_, ?_, by simp, trivial⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact hBC
  · intro e he
    rw [figEdges_triple] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
      refine ⟨l, hAl, hBl, ?_⟩
      have hCl : ¬ On C l := fun hx => h ⟨l, hAl, hBl, hx⟩
      intro X hX Y hY hX1 hX2 hY1 hY2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hX1 | exact absurd rfl hX2
          | exact absurd rfl hY1 | exact absurd rfl hY2
          | exact sameSide_refl hCl
    · obtain ⟨l, hBl, hCl⟩ := ElemPlane.post_1 hBC
      refine ⟨l, hBl, hCl, ?_⟩
      have hAl : ¬ On A l := fun hx => h ⟨l, hx, hBl, hCl⟩
      intro X hX Y hY hX1 hX2 hY1 hY2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hX1 | exact absurd rfl hX2
          | exact absurd rfl hY1 | exact absurd rfl hY2
          | exact sameSide_refl hAl
    · obtain ⟨l, hCl, hAl⟩ := ElemPlane.post_1 (Ne.symm hAC)
      refine ⟨l, hCl, hAl, ?_⟩
      have hBl : ¬ On B l := fun hx => h ⟨l, hAl, hx, hCl⟩
      intro X hX Y hY hX1 hX2 hY1 hY2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hX1 | exact absurd rfl hX2
          | exact absurd rfl hY1 | exact absurd rfl hY2
          | exact sameSide_refl hBl

/--
**The cevian cut** — the first producer, and the one the whole design turns on.

A straight-line drawn from a vertex of a triangle to a point of the opposite side divides the
triangle into two triangles.  Euclid draws exactly this at Props. 1.37–1.41 and never argues
for it.

This is a **theorem**, and its existence is what makes `cn5_fig` non-vacuous
(`figEq_all_true_refutes_cn5`).
-/
theorem dissect_cevian [ElemDim P] {A B C D : P} (h : ¬ Collinear A B C) (hD : Btw B D C) :
    Dissect ([A, B, C] : Fig P) [[A, B, D], [D, C, A]] := by
  obtain ⟨m, hBm, hDm, hCm⟩ := ElemPlane.btw_collinear hD
  have hAm : ¬ On A m := fun hx => h ⟨m, hx, hBm, hCm⟩
  have hAD : A ≠ D := fun he => hAm (he ▸ hDm)
  -- the two pieces are genuine triangles
  have hABD : ¬ Collinear A B D := by
    rintro ⟨n, hAn, hBn, hDn⟩
    exact hAm (ElemPlane.line_unique (ne₁₂_of_btw hD).symm hDn hBn hDm hBm ▸ hAn)
  have hDCA : ¬ Collinear D C A := by
    rintro ⟨n, hDn, hCn, hAn⟩
    exact hAm (ElemPlane.line_unique (ne₂₃_of_btw hD) hDn hCn hDm hCm ▸ hAn)
  have hcut : Cut ([A, B, C] : Fig P) A D [A, B, D] [D, C, A] :=
    ⟨Or.inl (convexFig_triangle h), convexFig_triangle hABD, convexFig_triangle hDCA, hAD,
      [B], [C], rfl, rfl, Or.inr (Or.inl ⟨[], B, C, [], rot_refl _, rfl, rfl, hD⟩)⟩
  exact Dissect.cut (pre := []) (post := []) (Dissect.refl (convexFig_triangle h)) hcut

omit [ElemPlane P] in
/-- AUXILIARY.  The edges of a quadrilateral, computed. -/
theorem figEdges_quad (A B C D : P) :
    figEdges [A, B, C, D] = [(A, B), (B, C), (C, D), (D, A)] := rfl

/--
**A parallelogram is a convex figure.**

The parallelogram is given as at Prop. 1.34: `A`, `B` on `g` and `C`, `D` on the parallel `h`;
`A`, `C` on `k` and `B`, `D` on the parallel `l`.  Its boundary order is therefore
`A`, `B`, `D`, `C`.

The whole proof is one observation, applied four times: two points of a line parallel to `m`
are never separated by `m`, since the crossing point would lie on both
(`sameSide_of_parallel`).  Euclid reads this off the diagram.  Neutral — Post. 5 is not used.
-/
theorem convexFig_parallelogram {g h k l : Line P} {A B C D : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hCk : On C k) (hBl : On B l) (hDl : On D l) :
    ConvexFig ([A, B, D, C] : Fig P) := by
  have hAB : A ≠ B := fun he => hpar₂.2 ⟨A, hAk, he ▸ hBl⟩
  have hCD : C ≠ D := fun he => hpar₂.2 ⟨C, hCk, he ▸ hDl⟩
  have hAD : A ≠ D := fun he => hpar₁.2 ⟨A, hAg, he ▸ hDh⟩
  have hAC : A ≠ C := fun he => hpar₁.2 ⟨A, hAg, he ▸ hCh⟩
  have hBD : B ≠ D := fun he => hpar₁.2 ⟨B, hBg, he ▸ hDh⟩
  have hBC : B ≠ C := fun he => hpar₁.2 ⟨B, hBg, he ▸ hCh⟩
  refine ⟨by simp, ⟨?_, ?_, ?_, by simp, trivial⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact fun he => hCD he.symm
  · intro e he
    rw [figEdges_quad] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · refine ⟨g, hAg, hBg, ?_⟩
      intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1 | exact absurd rfl h2
          | exact absurd rfl h3 | exact absurd rfl h4
          | exact sameSide_of_parallel hpar₁ (by assumption) (by assumption)
    · refine ⟨l, hBl, hDl, ?_⟩
      intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1 | exact absurd rfl h2
          | exact absurd rfl h3 | exact absurd rfl h4
          | exact sameSide_of_parallel (parallel_symm hpar₂) (by assumption) (by assumption)
    · refine ⟨h, hDh, hCh, ?_⟩
      intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1 | exact absurd rfl h2
          | exact absurd rfl h3 | exact absurd rfl h4
          | exact sameSide_of_parallel (parallel_symm hpar₁) (by assumption) (by assumption)
    · refine ⟨k, hCk, hAk, ?_⟩
      intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1 | exact absurd rfl h2
          | exact absurd rfl h3 | exact absurd rfl h4
          | exact sameSide_of_parallel hpar₂ (by assumption) (by assumption)

/--
**The diagonal cut** — the second producer.

A diagonal of a parallelogram divides it into two triangles.  This is the decomposition
Euclid draws at Prop. 1.34 ("a diagonal cuts them in half") and consumes at Props. 1.35–1.47;
the predecessor track had to **assume** it (`DiagonalDivides`).  Here it is a theorem, and its
one real obligation is the convexity of the parallelogram, discharged above.
-/
theorem dissect_parallelogram_diagonal [ElemDim P] {g h k l : Line P} {A B C D : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hCk : On C k) (hBl : On B l) (hDl : On D l) :
    Dissect ([A, B, D, C] : Fig P) [[B, D, C], [C, A, B]] := by
  have hAB : A ≠ B := fun he => hpar₂.2 ⟨A, hAk, he ▸ hBl⟩
  have hCD : C ≠ D := fun he => hpar₂.2 ⟨C, hCk, he ▸ hDl⟩
  have hBC : B ≠ C := fun he => hpar₁.2 ⟨B, hBg, he ▸ hCh⟩
  have hpara := convexFig_parallelogram hpar₁ hpar₂ hAg hBg hCh hDh hAk hCk hBl hDl
  -- the two triangles the diagonal makes are genuine triangles
  have hBDC : ¬ Collinear B D C := by
    rintro ⟨n, hBn, hDn, hCn⟩
    exact hpar₁.2 ⟨B, hBg, ElemPlane.line_unique hCD.symm hDn hCn hDh hCh ▸ hBn⟩
  have hCAB : ¬ Collinear C A B := by
    rintro ⟨n, hCn, hAn, hBn⟩
    exact hpar₁.2 ⟨C, ElemPlane.line_unique hAB hAn hBn hAg hBg ▸ hCn, hCh⟩
  have hcut : Cut ([A, B, D, C] : Fig P) B C [B, D, C] [C, A, B] :=
    ⟨Or.inl hpara, convexFig_triangle hBDC, convexFig_triangle hCAB, hBC,
      [D], [A], rfl, rfl, Or.inl ⟨[A], [B, D, C], rfl, rfl⟩⟩
  exact Dissect.cut (pre := []) (post := []) (Dissect.refl hpara) hcut

/--
AUXILIARY.  **A dissection may be refined at any one of its parts.**  If `F` divides into
`pre ++ G :: post` and `G` itself divides into `qs`, then `F` divides into
`pre ++ qs ++ post`.

**V7 (WS-V7-F).**  In V6 this was proved by induction on the dissection of the part: base case
the undivided part, step re-associating the two lists and applying `Dissect.cut` at the same
chord one level up.  In V7 refinement closure is a *constructor* of `Dissect` — it has to be,
because `Dissect.triangulated` supplies a division of a part that no chord induction reaches —
so this theorem is now that constructor, and is retained under its V6 name for its consumers.
Its statement is unchanged.
-/
theorem dissect_refine {F : Fig P} :
    ∀ {G : Fig P} {qs : List (Fig P)}, Dissect G qs →
      ∀ {pre post : List (Fig P)},
        Dissect F (pre ++ G :: post) → Dissect F (pre ++ qs ++ post) := by
  intro G qs hg pre post h
  exact Dissect.refine h hg

end Producers

/-! ## Degenerate-interpretation guards

`PLAN-AREA` §5.  The first two are **theorems of the base**, hence statements about *every*
model, which is strictly stronger than the interpretation-probes of `Elements/Model.lean`;
the third and fourth are model-level and are honest about being vacuous. -/

section Guards

/--
**§5.1 — "all figures are equal" is REFUTED.**

This is the exclusion the predecessor track lacked, and the reason the layer is shaped the way
it is.  There, the analogous collapse ("all areas are zero") satisfied every field, and with it
the converse of Pythagoras was false on the base.

The proof is exactly `PLAN-AREA` §5.1: take a triangle (`ElemDim`), bisect its base
(Prop. 1.10), cut along the cevian (`dissect_cevian`, a theorem), and apply C.N. 5.

Note what the statement is: not "some interpretation fails a field", but "**no** model of
`ElemPlane + ElemDim + ElemArea + ElemAreaCN5` has `FigEq` total".
-/
theorem figEq_all_true_refutes_cn5 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemArea P] [ElemAreaCN5 P]
    (htotal : ∀ F G : Fig P, FigEq F G) : False := by
  obtain ⟨A, B, C, _, hBC, _, hnc⟩ := ElemDim.three_noncollinear (P := P)
  obtain ⟨D, hD, _⟩ := prop_I_10 hBC
  have hdis : Dissect ([A, B, C] : Fig P) [[A, B, D], [D, C, A]] := dissect_cevian hnc hD
  exact ElemAreaCN5.cn5_fig (Q := [A, B, D]) hdis (by simp) (by simp) (htotal _ _)

/--
**§5.5 — "figure equality is identity of vertex lists" is REFUTED.**

The opposite failure to §5.1, and it shows the layer is pinned from both sides: `cn5_fig`
bounds `FigEq` from above, `cn4_fig` bounds it from below.  A triangle and the same triangle
named round the other way are equal figures and distinct lists.
-/
theorem cn4_refutes_identity [ElemDim P] [ElemArea P] {A B C : P} (h : ¬ Collinear A B C) :
    FigEq ([A, B, C] : Fig P) [C, B, A] ∧ ([A, B, C] : Fig P) ≠ [C, B, A] := by
  refine ⟨figEq_reverse [A, B, C], ?_⟩
  intro he
  exact ne₁₃_of_not_collinear h (List.cons.inj he).1

end Guards

/-! ## Model-level guards, in the style of `Elements/Model.lean`

The honest position, stated first: **neither model in this repository carries a single figure**,
because a figure needs three points not in a straight-line and the ruler has none, while the
one-point model has no lines at all.  So both models satisfy the whole layer **vacuously** —
which is exactly why the two exclusions above are stated as theorems of the base instead.  What
the instances below do establish is that the three new classes add no inconsistency to the
ruler base: they are inhabited jointly with it. -/

namespace Model

/-- **No list of points is a convex figure on the ruler.**  Every point lies on the single
line, so no vertex is ever off an edge's line, and `SameSide` is uninhabited.  (The ruler is
one-dimensional; this is `ElemDim`'s failure showing up in the area layer.) -/
theorem ruler_no_convexFig (F : Fig Int) : ¬ ConvexFig F := by
  rintro ⟨hlen, hdist, hedge⟩
  match F, hlen, hdist with
  | a :: b :: c :: t, _, ⟨ha, hb, _⟩ =>
    obtain ⟨l, _, _, hside⟩ := hedge (a, b) (by simp [figEdges, figEdgesAux])
    exact (hside c (by simp) c (by simp)
      (fun he => ha c (by simp) he.symm) (fun he => hb c (by simp) he.symm)
      (fun he => ha c (by simp) he.symm) (fun he => hb c (by simp) he.symm)).1 trivial

/-- **V7 (WS-V7-F).**  Nothing is ever *certifiably triangulated* on the ruler either: the
leaf of a certificate is a convex triangle, and there is no convex figure here.  (The split
case never has to be inspected — the recursion bottoms out at leaves.) -/
theorem ruler_no_certifiedTriangulation (F : Fig Int) (ts : List (Int × Int × Int)) :
    ¬ I45Research.CertifiedTriangulation F ts := by
  intro h
  induction h with
  | triangle _ hcv => exact ruler_no_convexFig _ hcv
  | split _ _ _ _ _ _ _ ih₁ _ => exact ih₁

/-- Hence **nothing is ever dissected on the ruler**: every constructor of `Dissect` demands
a convex figure — `refl` the whole, `cut` and `glue` the two pieces (the V6 widening of `Cut`
relaxes only the figure being cut, never its pieces), `refine` a dissection of the whole to
start from, and `triangulated` a certificate whose leaves are convex triangles. -/
theorem ruler_no_dissect (F : Fig Int) (ps : List (Fig Int)) : ¬ Dissect F ps := by
  intro h
  induction h with
  | refl hc => exact ruler_no_convexFig _ hc
  | cut _ hcut _ => exact ruler_no_convexFig _ hcut.2.1
  | glue hcut _ _ _ _ => exact ruler_no_convexFig _ hcut.2.1
  | refine _ _ ih _ => exact ih
  | triangulated hct => exact ruler_no_certifiedTriangulation _ _ hct

/-- The area layer on the ruler, with `FigEq` all-`True`.  **Labelled honestly**: `cn1_fig`
and `cn4_fig` hold because the conclusion is `True`; `cn2_fig` and `cn3_fig` hold *also*
vacuously, since `Dissect` is uninhabited here.  This instance establishes joint satisfiability
of the three new classes with `ElemPlane`, and nothing else. -/
instance rulerArea : ElemArea Int where
  FigEq _ _ := True
  cn1_fig _ _ := trivial
  cn2_fig _ _ _ := trivial
  cn3_fig _ _ _ _ := trivial
  cn4_fig _ := trivial

/-- C.N. 5 for figures holds on the ruler **wholly vacuously** — there are no dissections to
apply it to.  In particular the ruler does *not* refute the all-figures-equal reading; only
`figEq_all_true_refutes_cn5`, which needs `ElemDim`, does. -/
instance rulerAreaCN5 : ElemAreaCN5 Int where
  cn5_fig hd _ _ := absurd hd (ruler_no_dissect _ _)

/-- Halving holds on the ruler **wholly vacuously**, for the same reason. -/
instance rulerAreaHalves : ElemAreaHalves Int where
  fig_halves hd _ _ _ _ := absurd hd (ruler_no_dissect _ _)

/-- **§5.4 — the one-point carrier.**  The layer is *vacuous* there too, and for a different
reason: `dotPlane` has no lines at all, so no edge of any figure lies on one.  It is `ElemDim`,
not this layer, that refutes the one-point model (`Model.dot_no_dim`). -/
theorem dot_no_convexFig (F : Fig Unit) : ¬ ConvexFig F := by
  rintro ⟨hlen, _, hedge⟩
  match F, hlen with
  | a :: b :: c :: t, _ =>
    obtain ⟨l, _, _, _⟩ := hedge (a, b) (by simp [figEdges, figEdgesAux])
    exact l.elim

end Model

/-! ## What is NOT guarded

* **`FigEq F G := F.length = G.length`** (`PLAN-AREA` §5.6.3) is **not refuted in this
  file**.  The design conjectured it is excluded by `cn5_fig`, via a chord of a quadrilateral
  that leaves a quadrilateral; refuting it needs a convex *quadrilateral* producer with an
  edge-interior cut point, which this stage does not build.

  **The producer was built, and the refutation is available — conditionally.**
  `dissect_parallelogram_chord` (`Elements/BookI_46_48.lean`, stage E20) is exactly the
  producer this paragraph asks for, and `length_figEq_refutes_cn5` is the refutation,
  derived precisely as the design conjectured: the chord divides a four-vertex figure into two
  four-vertex figures, so under the length reading the whole equals a part, against C.N. 5.
  So the diagnosis above was **correct**, and it named the missing piece accurately.

  **What is stated here is the fact, not the verdict.**  `length_figEq_refutes_cn5` is
  conditional: the parallelogram and its chord are hypotheses, so what is refuted is the
  length reading *in any model where one such configuration exists*, not in every model of the
  base.  Contrast `figEq_all_true_refutes_cn5` above, which is unconditional.  Whether
  "conditionally closed" is the right entry for this guard — and whether the conditionality
  can now be lifted — is **`PLAN-AREA` §5.6.3's call and the author's**, and is deliberately
  not decided in this comment.  What is no longer accurate is the bare word *unverified*.
* **Joint satisfiability with a genuinely two-dimensional base is not established.**  The two
  models here carry no figures at all.  This is the same position `Elements/Model.lean` records
  for `pasch`, `two_sides`, `post_5` and `sas`, and it is not improved by this stage.

## Audit -/

/-- info: 'Elements.figCong_triangle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms figCong_triangle

/-- info: 'Elements.figEq_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms figEq_triangle

/-- info: 'Elements.prop_I_4_figure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_4_figure

/-- info: 'Elements.dissect_cevian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dissect_cevian

/-- info: 'Elements.figEq_all_true_refutes_cn5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms figEq_all_true_refutes_cn5

/-- info: 'Elements.Model.rulerAreaCN5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Model.rulerAreaCN5

end Elements
