module

public import Elements.BookII.CellForms
public import Elements.BookII.RectCut

@[expose] public section


/-!
# Book II — the grid of chords on a supplied rectangle, and Props. II.4–II.8  (`RR08`)

`RectCut.lean` draws **one** chord across a supplied rectangle.  Propositions II.4–II.8
conclude with cell lists of three, four and nine parts, so they need the chords *iterated*, and
the iteration is where `Dissect`'s order-rigidity bites: the list a chord tree produces is its
**in-order leaf sequence**, and which piece is written first is fixed by which piece is refined
next, not by where the pieces lie on the page.  This file establishes the two iterated cuts the
five propositions need and proves the five statements on them.

## What is proved

* `sqOn_congr`, `rectOn_congr`, `rectOn_of_sqOn'` — designation transport.  `SqOn`/`RectOn`
  depend on their straight-lines only through `SegCong`, so a designation made on Euclid's own
  straight-line is a designation made on any straight-line equal to it.  This is what carries a
  statement's designations onto the *drawn* figure after Prop. 1.3 has laid the cut off.
* `exists_rect_cut_three` — two chords across the **first** side of a supplied rectangle: for
  `L₁, P, Q, L₂` in order on a straight-line equal to that side, the rectangle divides into
  three, in the list order `(QL₂, PQ, L₁P)`, which is the **reverse** of the spatial order.
* `exists_rect_cut_three_second` — two chords across the **second** side, in the list order
  `(L₁P, QL₂, PQ)`.  Both orders are forced: see §1.
* `sumOf_rect_three` — `exists_rect_cut_three` read as a `SumOf` of three designations.
* `ii4_cells_realize_rev` — `CellForms.ii4_cells_realize` in `DiagonalGrid.dissect_cells`'s
  leaf order `[CK, GE, AG, HF]` rather than `dissect_cells'`'s `[HF, AG, GE, CK]`: the same
  drawn square, the same four drawn cells, the same designations, the square on the *second*
  piece first.  II.5 and II.6 need it and II.4 does not, for the reason §2 records.
* `ii4_cells_of_sqOn`, `ii4_cells_of_sqOn_rev` — II.4's four cells on the **supplied** square
  rather than on the drawn one: the cut is laid off on the square's own side [Prop. 1.3] and
  the designations are carried over by `sqOn_congr`/`rectOn_congr`.
* `prop_II_4_construction` … `prop_II_8_construction` — the five propositions' statements
  **verbatim**, proved, at the base the construction consumes, which is the base they already
  bind.

## §1  The two list orders, and why they are not interchangeable

`exists_rect_cut hR hE` (`RectCut.lean`) writes `Dissect [a,b,c,d] [[e,b,c,f],[f,d,a,e]]`: the
piece at the `b` end first.  Refining the **first** part again with the same wrapper writes the
two sub-pieces with the `b`-end one first once more, so the three widths come out

    (b-end, middle, a-end)   =   the reverse of the spatial order from `a`.

Refining the **second** part instead gives `(b-end, a-end, middle)`.  Neither is a free choice:
the stated cell lists of II.5, II.6 and II.8 pick out one of them, and a proof that permuted a
list to fit would be asserting something the base does not prove (`Dissect` is order-rigid,
`Axioms.lean:1276`; `RR08_PROOF_PATTERN.md` §3).  `exists_rect_cut_three` is the first shape;
`exists_rect_cut_three_second`, which cuts the *other* side with `exists_rect_cut_second` and
then refines its second part, is `(L₁P, QL₂, PQ)`.

## §2  What each proposition uses

| proposition | cells | route |
|---|---|---|
| II.4 | `[S₁, R, R, S₂]` | `ii4_cells_of_sqOn` — Euclid's diagonal grid, on the supplied square |
| II.5 | `[Y, X, X, S]`, `[Y, X, X]` | `ii4_cells_of_sqOn_rev` on `sq(CB)` cut at `D`; `sumOf_rect_three` |
| II.6 | `[Y, X, X, S]`, `[Y, X, X]` | `ii4_cells_of_sqOn_rev` on `sq(CD)` cut at `B`; `sumOf_rect_three` |
| II.7 | `[S₃, X, X, S₂]`, `[X, S₂]` | `ii4_cells_of_sqOn`; `prop_II_3_construction` — II.7's second row **is** II.3 |
| II.8 | nine cells, `[X, Y]` | `exists_rect_cut_three` into three strips, each cut again by `exists_rect_cut_three_second`; `prop_II_3_construction` — **not Euclid's figure**, see §9; the canonical takes its nine cells from `DoubledGrid.lean` (`ii8_cells_of_sqOn`, 2026-09-16, finding `F001`) |

II.5 and II.6 need the `_rev` leaf order because each names the square on the piece *remote*
from the bisection point first: `SumOf Q [Y, X, X, S]` puts the square on `DB` at the head, and
`DiagonalGrid.dissect_cells` — the other of the two orders Euclid's three chords draw — is the
one that delivers it.  Note that with that order **no designation has to be transported**:
`RectOn X C D D B` is exactly what the two complements present.  Had the list been written the
other way the rectangle's designation would have had to be read through a rotation.

**II.5 is stated at `hD : Btw C D B`, narrowed by the author on 2026-09-12** — see §8, and
`books/book-ii/DISCLOSED_DEVIATIONS.md` entry 7 for the defect that narrowing repairs.

## What it consumes

Prop. 1.3 (`[ElemCircleRay] [ElemCircleCircle]`) to lay the cuts off on the supplied figure's
own side, `RectCut.lean`'s chord (Props. 1.29/1.31/1.34, hence `[ElemParallel]`),
`GridOnSquare.lean`'s diagonal grid for the four-cell cases, and `figEq_rect`
(`[ElemDim] [ElemSAS] [ElemAngles] [ElemArea]`).  That is exactly the binder list
`prop_II_4` … `prop_II_8` already carry (`PII_04.lean`, from `ecc14f7`); **no binder is
widened by this file and no class is added.**  Every class named has a ℂ instance in
`elements-model/`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §3  Designation transport -/

/-- A square on a straight-line is a square on any straight-line equal to it.  `SqOn` reaches
its straight-line only through `SegCong` (`Vocabulary.lean`, V4), so this is C.N. 1. -/
theorem sqOn_congr {S : Fig P} {X Y X' Y' : P} (h : SqOn S X Y) (hc : SegCong X Y X' Y') :
    SqOn S X' Y' := by
  obtain ⟨A, B, C, D, rfl, hsq, hside⟩ := h
  exact ⟨A, B, C, D, rfl, hsq, segCong_trans' hside hc⟩

/-- The same for Def. II.1's designation (V3). -/
theorem rectOn_congr {R : Fig P} {X Y Z W X' Y' Z' W' : P} (h : RectOn R X Y Z W)
    (h₁ : SegCong X Y X' Y') (h₂ : SegCong Z W Z' W') : RectOn R X' Y' Z' W' := by
  obtain ⟨A, B, C, D, rfl, hrect, hAB, hBC⟩ := h
  exact ⟨A, B, C, D, rfl, hrect, segCong_trans' hAB h₁, segCong_trans' hBC h₂⟩

/-- V4/V3 coherence, with both straight-lines moved: the square on `XY` is the rectangle
contained by any two straight-lines each equal to `XY`. -/
theorem rectOn_of_sqOn' {S : Fig P} {X Y X' Y' Z' W' : P} (h : SqOn S X Y)
    (h₁ : SegCong X Y X' Y') (h₂ : SegCong X Y Z' W') : RectOn S X' Y' Z' W' :=
  rectOn_congr (rectOn_of_sqOn h) h₁ h₂

section Cuts

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/-! ## §4  Two chords across one side -/

/--
**Two chords across the first side, and the three pieces they leave.**  `L₁, P, Q, L₂` lie in
that order on a straight-line, and `[a,b,c,d]` is a rectangle whose first side `ab` is equal to
`L₁L₂`.  Then `[a,b,c,d]` divides into three rectangles of widths `QL₂`, `PQ`, `L₁P` —
**in that list order**, which is the reverse of the order in which they lie between `a` and `b`
(§1).  The common height is `bc`.

Both cut points are laid off by Prop. 1.3 on the figure's own side: nothing in the hypotheses
names a point of `[a,b,c,d]`, exactly as in `RectCut.lean`.
-/
theorem exists_rect_cut_three {L₁ P' Q L₂ : P} (h₁ : Btw L₁ P' L₂) (h₂ : Btw P' Q L₂)
    {a b c d : P} (hR : Rect a b c d) (hab : SegCong a b L₁ L₂) :
    ∃ e f g h : P,
      Dissect ([a, b, c, d] : Fig P) [[g, b, c, h], [h, f, e, g], [f, d, a, e]] ∧
      Rect g b c h ∧ SegCong g b Q L₂ ∧
      Rect h f e g ∧ SegCong h f P' Q ∧ SegCong f e b c ∧
      Rect f d a e ∧ SegCong f d L₁ P' ∧ SegCong d a b c := by
  have hab' : a ≠ b := ne₂₃_of_not_collinear hR.2.2.1.1
  have hL₁P' : L₁ ≠ P' := ne₁₂_of_btw h₁
  have hP'Q : P' ≠ Q := ne₁₂_of_btw h₂
  -- the first chord: lay `L₁P'` off on the side `ab`  [Prop. 1.3]
  have hlt₁ : SegLt L₁ P' a b :=
    segLt_congr_right hab' ⟨P', h₁, segCong_refl L₁ P'⟩ (segCong_symm hab)
  obtain ⟨e, haeb, hae⟩ := prop_I_3 hL₁P' hlt₁
  have heb : SegCong e b P' L₂ := ElemPlane.cn3_seg haeb h₁ hae hab
  obtain ⟨f, hcfd, hRae, hReb, hdis₁⟩ := exists_rect_cut hR haeb
  -- the second chord, across the piece `[e,b,c,f]`
  have heb' : e ≠ b := ne₂₃_of_not_collinear hReb.2.2.1.1
  have hlt₂ : SegLt P' Q e b :=
    segLt_congr_right heb' ⟨Q, h₂, segCong_refl P' Q⟩ (segCong_symm heb)
  obtain ⟨g, hegb, heg⟩ := prop_I_3 hP'Q hlt₂
  have hgb : SegCong g b Q L₂ := ElemPlane.cn3_seg hegb h₂ heg heb
  obtain ⟨h, hcheq, hReg, hRgb, hdis₂⟩ := exists_rect_cut hReb hegb
  refine ⟨e, f, g, h, ?_, hRgb, hgb, hReg.rot.rot, ?_, ?_, hRae.rot.rot, ?_, ?_⟩
  · simpa using Dissect.refine (pre := []) (post := [[f, d, a, e]]) hdis₁ hdis₂
  · -- `hf ≅ eg ≅ P'Q`  [opposite sides of `[e,g,h,f]`]
    exact segCong_trans' (segCong_symm (segCong_flip_right hReg.1)) heg
  · -- `fe ≅ gh ≅ bc`  [opposite sides twice]
    exact segCong_trans' (segCong_flip_left (segCong_symm hReg.2.1)) (segCong_symm hRgb.2.1)
  · -- `fd ≅ ea ≅ L₁P'`
    exact segCong_trans' (segCong_symm (segCong_flip_right hRae.1)) hae
  · -- `da ≅ ad ≅ bc`
    exact segCong_symm (segCong_flip_right hR.2.1)

/--
**Two chords across the second side.**  Same data, but the rectangle's *second* side `bc` is
the one equal to `L₁L₂`; the three pieces come out in the list order `(L₁P', QL₂, P'Q)`, and
their common height is `ab`.
-/
theorem exists_rect_cut_three_second {L₁ P' Q L₂ : P} (h₁ : Btw L₁ P' L₂) (h₂ : Btw P' Q L₂)
    {a b c d : P} (hR : Rect a b c d) (hbc : SegCong b c L₁ L₂) :
    ∃ e f g h : P,
      Dissect ([a, b, c, d] : Fig P) [[f, a, b, e], [g, c, d, h], [h, f, e, g]] ∧
      Rect f a b e ∧ SegCong f a L₁ P' ∧ SegCong a b a b ∧
      Rect g c d h ∧ SegCong g c Q L₂ ∧ SegCong c d a b ∧
      Rect h f e g ∧ SegCong h f P' Q ∧ SegCong f e a b := by
  have hbc' : b ≠ c := ne₂₃_of_not_collinear hR.2.2.2.1.1
  have hL₁P' : L₁ ≠ P' := ne₁₂_of_btw h₁
  have hP'Q : P' ≠ Q := ne₁₂_of_btw h₂
  have hlt₁ : SegLt L₁ P' b c :=
    segLt_congr_right hbc' ⟨P', h₁, segCong_refl L₁ P'⟩ (segCong_symm hbc)
  obtain ⟨e, hbec, hbe⟩ := prop_I_3 hL₁P' hlt₁
  have hec : SegCong e c P' L₂ := ElemPlane.cn3_seg hbec h₁ hbe hbc
  obtain ⟨f, hdfa, hRbe, hRec, hdis₁⟩ := exists_rect_cut_second hR hbec
  -- the second chord, across the piece `[e,c,d,f]`
  have hec' : e ≠ c := ne₂₃_of_not_collinear hRec.2.2.1.1
  have hlt₂ : SegLt P' Q e c :=
    segLt_congr_right hec' ⟨Q, h₂, segCong_refl P' Q⟩ (segCong_symm hec)
  obtain ⟨g, hegc, heg⟩ := prop_I_3 hP'Q hlt₂
  have hgc : SegCong g c Q L₂ := ElemPlane.cn3_seg hegc h₂ heg hec
  obtain ⟨h, hdhf, hReg, hRgc, hdis₂⟩ := exists_rect_cut hRec hegc
  refine ⟨e, f, g, h, ?_, hRbe.rot.rot, ?_, segCong_refl a b, hRgc, hgc, ?_,
    hReg.rot.rot, ?_, ?_⟩
  · simpa using Dissect.refine (pre := [[f, a, b, e]]) (post := []) hdis₁ hdis₂
  · -- `fa ≅ be ≅ L₁P'`
    exact segCong_trans' (segCong_symm (segCong_flip_right hRbe.1)) hbe
  · -- `cd ≅ ab`
    exact segCong_symm (segCong_flip_right hR.1)
  · -- `hf ≅ eg ≅ P'Q`
    exact segCong_trans' (segCong_symm (segCong_flip_right hReg.1)) heg
  · -- `fe ≅ gh ≅ cd ≅ ab`
    exact segCong_trans' (segCong_flip_left (segCong_symm hReg.2.1))
      (segCong_trans' (segCong_symm hRgc.2.1) (segCong_symm (segCong_flip_right hR.1)))

/-! ## §5  The three-cell conclusion, in designations -/

variable [ElemArea P]

/--
**Three cells on a supplied rectangle.**  `L₁, P', Q, L₂` in order; `R` is any rectangle
contained by `L₁L₂` and `M₁M₂`.  Then `R` divides into the rectangles contained by `QL₂`,
`P'Q` and `L₁P'` with `M₁M₂` — in that list order (§1).
-/
theorem sumOf_rect_three {L₁ P' Q L₂ M₁ M₂ : P} (h₁ : Btw L₁ P' L₂) (h₂ : Btw P' Q L₂)
    {R F₁ F₂ F₃ : Fig P} (hR : RectOn R L₁ L₂ M₁ M₂)
    (hF₁ : RectOn F₁ Q L₂ M₁ M₂) (hF₂ : RectOn F₂ P' Q M₁ M₂) (hF₃ : RectOn F₃ L₁ P' M₁ M₂) :
    SumOf R [F₁, F₂, F₃] := by
  obtain ⟨a, b, c, d, rfl, hrect, hab, hbc⟩ := hR
  obtain ⟨a₁, b₁, c₁, d₁, rfl, hr₁, hs₁, ht₁⟩ := hF₁
  obtain ⟨a₂, b₂, c₂, d₂, rfl, hr₂, hs₂, ht₂⟩ := hF₂
  obtain ⟨a₃, b₃, c₃, d₃, rfl, hr₃, hs₃, ht₃⟩ := hF₃
  obtain ⟨e, f, g, h, hdis, Rg, wg, Rh, wh, hh, Rf, wf, hf⟩ :=
    exists_rect_cut_three h₁ h₂ hrect hab
  refine ⟨_, hdis, ?_, ?_, ?_, trivial⟩
  · exact figEq_rect Rg hr₁ (segCong_trans' wg (segCong_symm hs₁))
      (segCong_trans' hbc (segCong_symm ht₁))
  · exact figEq_rect Rh hr₂ (segCong_trans' wh (segCong_symm hs₂))
      (segCong_trans' hh (segCong_trans' hbc (segCong_symm ht₂)))
  · exact figEq_rect Rf hr₃ (segCong_trans' wf (segCong_symm hs₃))
      (segCong_trans' hf (segCong_trans' hbc (segCong_symm ht₃)))

/-! ## §6  II.4's four cells, on the supplied square -/

/--
**`CellForms.ii4_cells_realize` with the square traversed from the other end.**  Same drawn
square, same four drawn cells, same designations — only the *order* of the cell list differs:
`DiagonalGrid.dissect_cells` writes `[CK, GE, AG, HF]`, the square on the second piece first,
where `dissect_cells'` writes `[HF, AG, GE, CK]`.  Both are drawn leaf orders of Euclid's own
chords; which one a proposition needs is fixed by which end of the cut straight-line its
enunciation names first, and no permutation principle is available to convert between them
(`Dissect` is order-rigid, `Axioms.lean:1276`).

II.5 and II.6 need this order, because each names the square on the piece *remote* from the
bisection point first.
-/
theorem ii4_cells_realize_rev {A B C D E : P} (hACB : Btw A C B) (hsq : Square A B E D)
    {S₂ R S₁ : Fig P} (hS₂ : SqOn S₂ C B) (hR : RectOn R A C C B) (hS₁ : SqOn S₁ A C) :
    SumOf ([B, A, D, E] : Fig P) [S₂, R, R, S₁] := by
  obtain ⟨F, G, H, K, -, sqK, sqH, hHDAC, rcG, hGCCB, rcF, hGFAC, hFECB, hdis, -⟩ :=
    exists_ii4_diagram hACB hsq
  obtain ⟨A₂, B₂, C₂, D₂, rfl, sqS₂, hsS₂⟩ := hS₂
  obtain ⟨a, b, c, d, rfl, rcR, hab, hbc⟩ := hR
  obtain ⟨A₁, B₁, C₁, D₁, rfl, sqS₁, hsS₁⟩ := hS₁
  refine ⟨_, hdis, ?_, ?_, ?_, ?_, trivial⟩
  · -- `CK ≡ S₂`: squares on `KB = BC` and on `A₂B₂ = CB`
    exact figEq_square sqK sqS₂ (segCong_trans' (segCong_flip_right sqK.1) (segCong_symm hsS₂))
  · -- `GE ≡ R`: read as drawn — `GF = AC`, `FE = CB`
    exact figEq_rect rcF rcR (segCong_trans' hGFAC (segCong_symm hab))
      (segCong_trans' hFECB (segCong_symm hbc))
  · -- `AG ≡ R`: read from `C`, so that its first side is `AC`; `AH = GC = CB`
    exact figEq_trans (figEq_rot ⟨[G], [C, A, H], rfl, rfl⟩)
      (figEq_rect rcG.rot rcR
        (segCong_trans' (segCong_flip_left (segCong_refl A C)) (segCong_symm hab))
        (segCong_trans' (segCong_trans' (segCong_flip_left (segCong_symm rcG.1)) hGCCB)
          (segCong_symm hbc)))
  · -- `HF ≡ S₁`: squares on `HD = AC` and on `A₁B₁ = AC`
    exact figEq_square sqH sqS₁ (segCong_trans' hHDAC (segCong_symm hsS₁))

omit [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P] in
/-- AUXILIARY.  The cut of the enunciation, laid off on a supplied square's own side
[Prop. 1.3], with the square written as `exists_ii4_diagram` writes it. -/
theorem exists_cut_on_sqOn {A B C : P} (hACB : Btw A C B) {S : Fig P} (hS : SqOn S A B) :
    ∃ W X Y Z C' : P, S = [W, X, Y, Z] ∧ Square X W Z Y ∧
      Btw X C' W ∧ SegCong X C' A C ∧ SegCong C' W C B := by
  obtain ⟨W, X, Y, Z, rfl, hsq, hside⟩ := hS
  have hWX : W ≠ X := ne₂₃_of_not_collinear (rect_of_square hsq).2.2.1.1
  have hAC : A ≠ C := ne₁₂_of_btw hACB
  have hXW : SegCong X W A B := segCong_symm (segCong_flip_right (segCong_symm hside))
  have hlt : SegLt A C X W :=
    segLt_congr_right (Ne.symm hWX) ⟨C, hACB, segCong_refl A C⟩
      (segCong_flip_right (segCong_symm hside))
  obtain ⟨C', hXC'W, hXC'⟩ := prop_I_3 hAC hlt
  exact ⟨W, X, Y, Z, C', rfl, hsq.rev.rot.rot, hXC'W, hXC',
    ElemPlane.cn3_seg hXC'W hACB hXC' hXW⟩

/--
**II.4's conclusion on the supplied square.**  `S` is *any* square on `AB`, so the grid is
drawn on `S` itself after the cut has been laid off on its side [Prop. 1.3]; the designations
travel with `sqOn_congr`/`rectOn_congr`.
-/
theorem ii4_cells_of_sqOn {A B C : P} (hACB : Btw A C B)
    {S S₁ R S₂ : Fig P} (hS : SqOn S A B) (hS₁ : SqOn S₁ A C)
    (hR : RectOn R A C C B) (hS₂ : SqOn S₂ C B) :
    SumOf S [S₁, R, R, S₂] := by
  obtain ⟨W, X, Y, Z, C', rfl, hsq, hXC'W, hXC', hC'W⟩ := exists_cut_on_sqOn hACB hS
  exact ii4_cells_realize hXC'W hsq (sqOn_congr hS₁ (segCong_symm hXC'))
    (rectOn_congr hR (segCong_symm hXC') (segCong_symm hC'W))
    (sqOn_congr hS₂ (segCong_symm hC'W))

/-- **`ii4_cells_of_sqOn` in the other drawn leaf order** (see `ii4_cells_realize_rev`). -/
theorem ii4_cells_of_sqOn_rev {A B C : P} (hACB : Btw A C B)
    {S S₂ R S₁ : Fig P} (hS : SqOn S A B) (hS₂ : SqOn S₂ C B)
    (hR : RectOn R A C C B) (hS₁ : SqOn S₁ A C) :
    SumOf S [S₂, R, R, S₁] := by
  obtain ⟨W, X, Y, Z, C', rfl, hsq, hXC'W, hXC', hC'W⟩ := exists_cut_on_sqOn hACB hS
  exact ii4_cells_realize_rev hXC'W hsq (sqOn_congr hS₂ (segCong_symm hC'W))
    (rectOn_congr hR (segCong_symm hXC') (segCong_symm hC'W))
    (sqOn_congr hS₁ (segCong_symm hXC'))

/-! ## §7  Props. II.4 and II.7, at the base their construction consumes

The statements are **verbatim** `prop_II_4`'s and `prop_II_7`'s (`PII_04.lean`, `PII_07.lean`),
which discharge themselves by `exact` against these.
-/

/--
**Prop. II.4**, proved.

> "If a straight-line is cut at random, (then) the square on the whole (straight-line) is equal
> to the (sum of the) squares on the pieces (of the straight-line), and twice the rectangle
> contained by the pieces."
-/
theorem prop_II_4_construction (A B C : P) (hcut : CutInto A B [C])
    (S : Fig P) (hS : SqOn S A B)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A C)
    (S₂ : Fig P) (hS₂ : SqOn S₂ C B)
    (R : Fig P) (hR : RectOn R A C C B) :
    SumOf S [S₁, R, R, S₂] :=
  ii4_cells_of_sqOn hcut.1 hS hS₁ hR hS₂

/--
**Prop. II.7**, proved.

> "If a straight-line is cut at random, (then) the sum of the square on the whole
> (straight-line), and (the square) on one of the pieces (of the straight-line), is equal to
> twice the rectangle contained by the whole, and the said piece, and the square on the
> remaining piece."

Row 1 is II.4's grid on the square on the whole; **row 2 is Prop. II.3 itself** — the
rectangle contained by the whole and a piece divides into the rectangle contained by the two
pieces and the square on that piece — so it is discharged by `prop_II_3_construction`
(`RectCut.lean`) and not re-proved.
-/
theorem prop_II_7_construction (A B C : P) (hC : Btw A C B)
    (S₁ S₂ S₃ : Fig P)
    (hS₁ : SqOn S₁ A B) (hS₂ : SqOn S₂ C B) (hS₃ : SqOn S₃ A C)
    (R : Fig P) (hR : RectOn R A B C B)
    (X : Fig P) (hX : RectOn X A C C B) :
    SumOf S₁ [S₃, X, X, S₂] ∧ SumOf R [X, S₂] := by
  have hflip : SegCong C B B C := segCong_flip_right (segCong_refl C B)
  exact ⟨ii4_cells_of_sqOn hC hS₁ hS₃ hX hS₂,
    prop_II_3_construction A B C hC R (rectOn_congr hR (segCong_refl A B) hflip)
      X hX S₂ (sqOn_congr hS₂ hflip)⟩

/-! ## §8  Props. II.5 and II.6

**II.5 is stated at `hD : Btw C D B`, the author's narrowing of 2026-09-12**
(`books/book-ii/repair-v2/AUTHOR_DECISIONS.md`).  The hypotheses it carried at `ecc14f7` —
`Btw A D B` with `D ≠ C` — admit `D` on *either* side of the bisection point, while the cells
they were given are Euclid's own setting-out, in which `D` lies on `CB`.  The enunciation
`AD·DB + CD² = CB²` is symmetric in `A` and `B`; the cell rendering is not.  The restated
statement is **false over the shipped ℂ plane** on the other half of its domain, kernel-checked
in `books/book-ii/repair-v2/RR08_II5Countermodel.lean` (`rr08_ii5_check.sh`), and the general
lesson is `books/book-ii/DISCLOSED_DEVIATIONS.md` entry 7.  The symmetric case is literally
this proposition with `A` and `B` exchanged and is not separately rendered.

II.6 needed no narrowing: `ComposedOf A D B` is `Btw A B D` (`Vocabulary.lean`, V10), which
places `D` beyond `B` and admits no second case.
-/

/--
**Prop. II.5**, proved, at the author's narrowed hypothesis.

> "If a straight-line is cut into equal and unequal (pieces) then the rectangle contained by
> the unequal pieces of the whole (straight-line), plus the square on the (difference) between
> the (equal and unequal) pieces, is equal to the square on half (the straight-line)."

Row 1 is II.4's grid on the square on `CB`, cut at `D` — and it is II.4's grid in
`dissect_cells`'s leaf order, because the enunciation names the square on `DB` first.
Row 2 divides the rectangle contained by `AD` and `DB` by two chords: `AD` is `DB`, `CD` and
`CD`, the middle division point being Euclid's `C` and the third the point `E` of `CA` with
`CE ≅ CD` [Prop. 1.3].
-/
theorem prop_II_5_construction (A B C D : P)
    (hC : Bisects C A B) (hD : Btw C D B)
    (R : Fig P) (hR : RectOn R A D D B)
    (S : Fig P) (hS : SqOn S C D)
    (Q : Fig P) (hQ : SqOn Q C B)
    (X : Fig P) (hX : RectOn X C D D B)
    (Y : Fig P) (hY : SqOn Y D B) :
    SumOf Q [Y, X, X, S] ∧ SumOf R [Y, X, X] := by
  obtain ⟨hACB, hACCB⟩ := hC
  refine ⟨ii4_cells_of_sqOn_rev hD hQ hY hX hS, ?_⟩
  -- the third division point of `AD`: `E` on `CA` with `CE ≅ CD`  [Prop. 1.3]
  have hCD : C ≠ D := ne₁₂_of_btw hD
  have hCA : C ≠ A := Ne.symm (ne₁₂_of_btw hACB)
  have hCBCA : SegCong C B C A := segCong_flip_right (segCong_symm hACCB)
  have hlt : SegLt C D C A :=
    segLt_congr_right hCA ⟨D, hD, segCong_refl C D⟩ hCBCA
  obtain ⟨E, hCEA, hCE⟩ := prop_I_3 hCD hlt
  have hEA : SegCong E A D B :=
    ElemPlane.cn3_seg hCEA hD hCE (segCong_symm hCBCA)
  -- `D, C, A` in order: `B, D, C` and `B, C, A`
  have hDCA : Btw D C A := btw_inner (ElemPlane.btw_symm hD) (ElemPlane.btw_symm hACB)
  exact sumOf_rect_three hDCA hCEA
    (rectOn_congr hR (segCong_flip_right (segCong_refl A D)) (segCong_refl D B))
    (rectOn_of_sqOn' hY (segCong_symm hEA) (segCong_refl D B))
    (rectOn_congr hX (segCong_symm hCE) (segCong_refl D B))
    (rectOn_congr hX (segCong_flip_right (segCong_refl C D)) (segCong_refl D B))

/--
**Prop. II.6**, proved.

> "If a straight-line is cut in half, and any straight-line added to it straight-on, then the
> rectangle contained by the whole (straight-line) with the (straight-line) having being added,
> and the (straight-line) having being added, plus the square on half (the original
> straight-line), is equal to the square on the sum of half (the original straight-line) and
> the (straight-line) having been added."

One figure and one shape with II.5; only the straight-lines the cells stand on differ.
-/
theorem prop_II_6_construction (A B C D : P)
    (hC : Bisects C A B) (hD : ComposedOf A D B)
    (R : Fig P) (hR : RectOn R A D D B)
    (S : Fig P) (hS : SqOn S C B)
    (T : Fig P) (hT : SqOn T C D)
    (X : Fig P) (hX : RectOn X C B B D)
    (Y : Fig P) (hY : SqOn Y B D) :
    SumOf T [Y, X, X, S] ∧ SumOf R [Y, X, X] := by
  obtain ⟨hACB, hACCB⟩ := hC
  have hABD : Btw A B D := hD
  have hCBD : Btw C B D := btw_inner hACB hABD
  have hACD : Btw A C D := btw_outer hACB hABD
  refine ⟨ii4_cells_of_sqOn_rev hCBD hT hY hX hS, ?_⟩
  exact sumOf_rect_three hACD hCBD hR
    (rectOn_of_sqOn' hY (segCong_refl B D) (segCong_flip_right (segCong_refl B D)))
    (rectOn_congr hX (segCong_refl C B) (segCong_flip_right (segCong_refl B D)))
    (rectOn_congr hX (segCong_symm hACCB) (segCong_flip_right (segCong_refl B D)))

/-! ## §9  Prop. II.8 — the nine cells -/

/--
**Prop. II.8**, proved.

> "If a straight-line is cut at random then four times the rectangle contained by the whole
> (straight-line), and one of the pieces (of the straight-line), plus the square on the
> remaining piece, is equal to the square described on the whole and the former piece, as on
> one (complete straight-line)."

Row 1 is a nine-cell dissection of the square on `AD`.  `AD` is `AC`, `CB` and `BD`, and
`BD ≅ CB` by hypothesis, so the square divides into three strips of widths `BD`, `CB`, `AC` —
that is `exists_rect_cut_three` — and each strip into three cells of heights `AC`, `BD`, `CB` —
that is `exists_rect_cut_three_second`, cutting the other side.  The two strips of width `CB`
give `X, Y, Y` each and the strip of width `AC` gives `Q, X, X`, which is the stated list.  The
cells of the last strip are the only ones read through a rotation (`figEq_rot`): there the
width is the *second* straight-line of `X`'s designation, not the first.

**This is not Euclid's figure, and is not claimed to be** (finding `B2-V2-PRIMARY-F001`,
2026-09-16).  The three strips are cut *independently*, each by Prop. 1.3 from its own vertex:
`exists_rect_cut_three` hands the first strip back with its second side running from the base
upward and the other two with theirs running downward, so `exists_rect_cut_three_second` puts
the `AC`-tall cell at the *bottom* of the `BD` strip and at the *top* of the other two.  When
`AC ≠ CB` the horizontal cuts of the `BD` strip (at heights `AC`, `AC + CB` from the base) lie
on no common straight-line with those of the other two (at `CB`, `2·CB`): nine correct cells,
but no sub-parallelogram `CP`, no diagonal, no Prop.-1.43 complement and no gnomon `STU`.
Euclid's *"let the (rest of the) figure be drawn double"* is constructed in
`Elements/BookII/DoubledGrid.lean`, and the canonical `prop_II_8` takes its nine-cell conjunct
from `ii8_cells_of_sqOn` there.  This theorem stays because it is true, kernel-checked, and
`Elements.BookII.prop_II_8_composed` (`ComposedSums.lean`) consumes its two `SumOf` facts,
which are all the composed clause needs.

Row 2 is Prop. II.3 itself and is discharged by `prop_II_3_construction` (`RectCut.lean`).
-/
theorem prop_II_8_construction (A B C D : P)
    (hcut : CutInto A B [C])
    (hD : Btw A B D) (hBD : SegCong B D B C)
    (R : Fig P) (hR : RectOn R A B B C)
    (Q : Fig P) (hQ : SqOn Q A C)
    (S : Fig P) (hS : SqOn S A D)
    (X : Fig P) (hX : RectOn X A C C B)
    (Y : Fig P) (hY : SqOn Y C B) :
    SumOf S [X, Y, Y, X, Y, Y, Q, X, X] ∧ SumOf R [X, Y] := by
  have hACB : Btw A C B := hcut.1
  have hACD : Btw A C D := btw_outer hACB hD
  have hCBD : Btw C B D := btw_inner hACB hD
  have hBDCB : SegCong B D C B := segCong_flip_right hBD
  refine ⟨?_, prop_II_3_construction A B C hACB R hR X hX Y
    (sqOn_congr hY (segCong_flip_right (segCong_refl C B)))⟩
  -- the square on `AD`, as a literal vertex list
  obtain ⟨a, b, c, d, rfl, hsq, hab⟩ := hS
  obtain ⟨x₁, x₂, x₃, x₄, rfl, rcX, hx₁, hx₂⟩ := hX
  obtain ⟨y₁, y₂, y₃, y₄, rfl, sqY, hy₁⟩ := hY
  obtain ⟨q₁, q₂, q₃, q₄, rfl, sqQ, hq₁⟩ := hQ
  have rcY : Rect y₁ y₂ y₃ y₄ := rect_of_square sqY
  have rcQ : Rect q₁ q₂ q₃ q₄ := rect_of_square sqQ
  have hy₂ : SegCong y₂ y₃ C B := segCong_trans' (segCong_symm sqY.1) hy₁
  have hq₂ : SegCong q₂ q₃ A C := segCong_trans' (segCong_symm sqQ.1) hq₁
  have hbc : SegCong b c A D := segCong_trans' (segCong_symm hsq.1) hab
  -- the three strips
  obtain ⟨e, f, g, h, hdis₀, Rg, wg, Rh, wh, hfe, Rf, wf, hda⟩ :=
    exists_rect_cut_three hACD hCBD (rect_of_square hsq) hab
  have hgbCB : SegCong g b C B := segCong_trans' wg hBDCB
  have hfeAD : SegCong f e A D := segCong_trans' hfe hbc
  have hdaAD : SegCong d a A D := segCong_trans' hda hbc
  -- strip 1, height `BD`
  obtain ⟨e₁, f₁, g₁, h₁, hdis₁, R₁a, w₁a, -, R₁b, w₁b, t₁b, R₁c, w₁c, t₁c⟩ :=
    exists_rect_cut_three_second hACD hCBD Rg hbc
  -- strip 2, height `CB`
  obtain ⟨e₂, f₂, g₂, h₂, hdis₂, R₂a, w₂a, -, R₂b, w₂b, t₂b, R₂c, w₂c, t₂c⟩ :=
    exists_rect_cut_three_second hACD hCBD Rh hfeAD
  -- strip 3, height `AC`
  obtain ⟨e₃, f₃, g₃, h₃, hdis₃, R₃a, w₃a, -, R₃b, w₃b, t₃b, R₃c, w₃c, t₃c⟩ :=
    exists_rect_cut_three_second hACD hCBD Rf hdaAD
  have hdis : Dissect ([a, b, c, d] : Fig P)
      [[f₁, g, b, e₁], [g₁, c, h, h₁], [h₁, f₁, e₁, g₁],
       [f₂, h, f, e₂], [g₂, e, g, h₂], [h₂, f₂, e₂, g₂],
       [f₃, f, d, e₃], [g₃, a, e, h₃], [h₃, f₃, e₃, g₃]] := by
    have s₁ := Dissect.refine (pre := []) (post := [([h, f, e, g] : Fig P), [f, d, a, e]])
      hdis₀ hdis₁
    have s₂ := Dissect.refine (pre := [([f₁, g, b, e₁] : Fig P), [g₁, c, h, h₁],
      [h₁, f₁, e₁, g₁]]) (post := [([f, d, a, e] : Fig P)]) (by simpa using s₁) hdis₂
    have s₃ := Dissect.refine (pre := [([f₁, g, b, e₁] : Fig P), [g₁, c, h, h₁],
      [h₁, f₁, e₁, g₁], [f₂, h, f, e₂], [g₂, e, g, h₂], [h₂, f₂, e₂, g₂]]) (post := [])
      (by simpa using s₂) hdis₃
    simpa using s₃
  refine ⟨_, hdis, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  -- row 1, height `BD ≅ CB`
  · exact figEq_rect R₁a rcX (segCong_trans' w₁a (segCong_symm hx₁))
      (segCong_trans' hgbCB (segCong_symm hx₂))
  · exact figEq_rect R₁b rcY (segCong_trans' (segCong_trans' w₁b hBDCB) (segCong_symm hy₁))
      (segCong_trans' (segCong_trans' t₁b hgbCB) (segCong_symm hy₂))
  · exact figEq_rect R₁c rcY (segCong_trans' w₁c (segCong_symm hy₁))
      (segCong_trans' (segCong_trans' t₁c hgbCB) (segCong_symm hy₂))
  -- row 2, height `CB`
  · exact figEq_rect R₂a rcX (segCong_trans' w₂a (segCong_symm hx₁))
      (segCong_trans' wh (segCong_symm hx₂))
  · exact figEq_rect R₂b rcY (segCong_trans' (segCong_trans' w₂b hBDCB) (segCong_symm hy₁))
      (segCong_trans' (segCong_trans' t₂b wh) (segCong_symm hy₂))
  · exact figEq_rect R₂c rcY (segCong_trans' w₂c (segCong_symm hy₁))
      (segCong_trans' (segCong_trans' t₂c wh) (segCong_symm hy₂))
  -- row 3, height `AC`: the square on `AC`, then the two cells read through a rotation
  · exact figEq_rect R₃a rcQ (segCong_trans' w₃a (segCong_symm hq₁))
      (segCong_trans' wf (segCong_symm hq₂))
  · exact figEq_trans (figEq_rot ⟨[g₃], [a, e, h₃], rfl, rfl⟩)
      (figEq_rect R₃b.rot rcX
        (segCong_trans' (segCong_trans' t₃b wf) (segCong_symm hx₁))
        (segCong_trans' (segCong_trans'
          (segCong_trans' (segCong_flip_left (segCong_symm R₃b.1)) w₃b) hBDCB)
          (segCong_symm hx₂)))
  · exact figEq_trans (figEq_rot ⟨[h₃], [f₃, e₃, g₃], rfl, rfl⟩)
      (figEq_rect R₃c.rot rcX
        (segCong_trans' (segCong_trans' t₃c wf) (segCong_symm hx₁))
        (segCong_trans' (segCong_trans' (segCong_flip_left (segCong_symm R₃c.1)) w₃c)
          (segCong_symm hx₂)))

end Cuts

/-! ## §8  Audit — every theorem above closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.exists_rect_cut_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rect_cut_three

/-- info: 'Elements.exists_rect_cut_three_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rect_cut_three_second

/-- info: 'Elements.sumOf_rect_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumOf_rect_three

/-- info: 'Elements.ii4_cells_realize_rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ii4_cells_realize_rev

/-- info: 'Elements.ii4_cells_of_sqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ii4_cells_of_sqOn

/-- info: 'Elements.prop_II_4_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_4_construction

/-- info: 'Elements.prop_II_5_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_5_construction

/-- info: 'Elements.prop_II_6_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_6_construction

/-- info: 'Elements.prop_II_7_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_7_construction

/-- info: 'Elements.prop_II_8_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_8_construction

end Elements
