module

public import Elements.BookII.HalfSquareGrid

@[expose] public section


/-!
# Book II — the chord across a rectangle, and Props. II.1, II.2, II.3  (`RR08`)

> "and let `BG` be made equal to `A` [Prop. 1.3] … and let `DK`, `EL`, and `CH` be drawn
> through (points) `D`, `E`, and `C` (respectively), parallel to `BG` [Prop. 1.31]."
> (II.1, `vendor/fitzpatrick/Book02/Book2.tex:94-95`)

Book II's first three propositions are one construction: a rectangle is **supplied** by the
statement (a `∀`-quantified figure with `RectOn`/`SqOn`), a straight-line of the enunciation is
cut at a point, and the rectangle must be *divided* correspondingly.  This file draws that
chord, identifies both pieces, and proves the three propositions on it.

## What is proved

* `parallel_of_two_right` — Prop. 1.28 at two right angles, **neutral**: two straight-lines
  perpendicular to one and the same straight-line are parallel.  The same-side premise
  `TransConfig` wants is *derived* by a case split, not assumed, because `Rect` supplies no
  side information at all.
* `rect_lines`, `rect_convexFig` — **a `Rect` carries its diagram.**  Def. II.1's rectangle
  (`Vocabulary.lean`, V1) is four right angles and two opposite-side congruences and says
  nothing about a boundary; it follows that its opposite sides lie on parallels, and hence
  that it is a `ConvexFig`.  Nothing in the tree had this, and nothing in Book II can dissect a
  supplied `RectOn` figure without it: `Dissect.refl` and `Cut` both demand convexity.
* `exists_rect_chord`, `exists_rect_cut`, `exists_rect_cut_second` — the chord itself.  Its
  foot on the opposite side is a **plane-separation fact**, not a diagram reading, exactly as
  in `GridOnSquare.lean`; both pieces are parallelograms carrying a right angle, hence
  rectangles [Props. 1.29, 1.34].  Two wrappers, because `Dissect` is a relation on *literal
  vertex lists* and the orientation of the pieces is not a cosmetic choice.
* `sumOf_rect_chain` — II.1's recursion, stated over the orientation the chord preserves.
* `prop_II_1_construction`, `prop_II_2_construction`, `prop_II_3_construction` — the three
  propositions' statements **verbatim**, proved.

## What it consumes — the `RR08` finding

`prop_II_1`, `prop_II_2` and `prop_II_3` (`PII_01.lean`, `PII_02.lean`, `PII_03.lean`) bound
**B_wd** = `[ElemDim] [ElemSAS] [ElemAngles] [ElemArea]`, verbatim `figEq_rect`'s
(`books/book-ii/repair-v2/SIGNATURE_REPAIR_DESIGN.md` §6), and now bind what the demonstration
here consumes: that base together with `[ElemCircleRay] [ElemCircleCircle] [ElemAngleArm]
[ElemAngleCN5] [ElemParallel]` — that is, `prop_I_46`'s base
(`Elements/BookI_43_46.lean:354`) plus `[ElemArea]`.  The widening is the author's, under
ruling S5 applied (`books/book-ii/repair-v2/AUTHOR_DECISIONS.md`, "Amendment, 2026-09-12 — S5
STANDS AS RULED"); no statement moved with it.

The reason is mechanical, and is the same for all three: the conclusion is a `Dissect` of a
figure the statement only quantifies over, and **no hypothesis names either endpoint of the
chord**.  So the feet must be laid off [Prop. 1.3, hence the two circle classes — `ElemPlane`
carries no segment transfer, `Axioms.lean`'s `ElemCircleRay` doc-comment] and the piece must
then be shown to be a rectangle [Props. 1.29/1.34, hence Post. 5].  Fitzpatrick's own citation
list for II.1 is I.11, I.3, I.31, I.34, and for II.2/II.3 I.46 and I.31, so every class is
earned by the source proof; this is the free choice ruling **S5** left open
(`SIGNATURE_REPAIR_DESIGN.md` §3.3, "free, but the choice must be recorded").  §6b below is the
pinned negative control, and `books/book-ii/repair-v2/RR08_PROOF_PATTERN.md` is the record.

The same base is already bound one proposition later: `prop_II_4` … `prop_II_8` carry exactly
this binder list (`PII_04.lean`), under the author ruling of 2026-09-12 that landed with the
RR05 conclusion-shape repair.  What II.1–II.3 consume is therefore not a new kind of
assumption; it is the same construction base, earned the same way.

**No statement is changed by this file**: the three theorems below are the canonicals' own
statements, character for character; the diff of the canonicals across the binder widening is
reproduced in `RR08_PROOF_PATTERN.md` §4 and touches exactly the binder line and the proof
body.  No class, no field, no axiom is added; nothing under
`elements/Elements/BookI*` or any protected path is touched.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §0  Plane separation and non-collinearity -/

/-- AUXILIARY.  A line has two sides: two points each separated from a common third point
lie together.  `ElemPlane.two_sides`, read positively. -/
theorem sameSide_of_sep_sep {l : Line P} {A B C : P}
    (h₁ : Sep l A B) (h₂ : Sep l A C) : SameSide l B C :=
  ⟨h₁.2.1, h₂.2.1, ElemPlane.two_sides h₁.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2⟩

/-- AUXILIARY.  A non-collinear triple has distinct last two points. -/
theorem ne₂₃_of_not_collinear [ElemDim P] {A B C : P} (h : ¬ Collinear A B C) : B ≠ C := by
  rintro rfl
  by_cases hAB : A = B
  · subst hAB
    obtain ⟨m, hm⟩ := exists_line_through A
    exact h ⟨m, hm, hm, hm⟩
  · obtain ⟨m, hA, hB⟩ := ElemPlane.post_1 hAB
    exact h ⟨m, hA, hB, hB⟩

section Neutral

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]

/-! ## §1  Two straight-lines perpendicular to one and the same straight-line are parallel -/

/--
**Prop. 1.28 at two right angles.**  `k` and `l` both cross `g`, at `A` and at `B`; `D` on
`k` and `C` on `l` make `∠DAB` and `∠ABC` right.  Then `k ∥ l`.

The same-side premise Prop. 1.28's transversal configuration wants is **not** assumed: if
`D` and `C` fall on opposite sides of `g`, the argument runs at `C`'s own production beyond
`B`, whose angle with `BA` is right too [`isRight_supp`].  That is what lets the lemma be
applied to `Rect`, whose definition carries congruences and right angles and no diagram.

**NEUTRAL — no `[ElemParallel P]`**: Prop. 1.28 is I.27's corollary and Post. 5 is not used.
-/
theorem parallel_of_two_right {g k l : Line P} {A B C D : P}
    (hkl : k ≠ l)
    (hAg : On A g) (hBg : On B g)
    (hAk : On A k) (hDk : On D k) (hBl : On B l) (hCl : On C l)
    (hBk : ¬ On B k) (hAl : ¬ On A l)
    (hrA : IsRight D A B) (hrB : IsRight A B C) : Parallel k l := by
  have hDA : D ≠ A := ne₁₂_of_not_collinear hrA.1
  have hCB : C ≠ B := Ne.symm (ne₂₃_of_not_collinear hrB.1)
  have hDg : ¬ On D g := fun hx => hrA.1 ⟨g, hx, hAg, hBg⟩
  have hCg : ¬ On C g := fun hx => hrB.1 ⟨g, hAg, hBg, hx⟩
  obtain ⟨D₂, hDAD₂⟩ := ElemPlane.btw_extend hDA
  obtain ⟨C₂, hCBC₂⟩ := ElemPlane.btw_extend hCB
  have hD₂k : On D₂ k := on₃_of_btw hDAD₂ hDk hAk
  have hC₂l : On C₂ l := on₃_of_btw hCBC₂ hCl hBl
  rcases sameSide_or_sep hDg hCg with hs | hsep
  · -- `D` and `C` on one side of `g`: Euclid's own figure
    exact prop_I_28_supplementary
      { gne := hkl, Gg := hAk, Gi := hAg, Hh := hBl, Hi := hBg, Hg := hBk, Gh := hAl
        Ag := hD₂k, Bg := hDk, AGB := ElemPlane.btw_symm hDAD₂
        Ch := hC₂l, Dh := hCl, CHD := ElemPlane.btw_symm hCBC₂
        BD := hs }
      (sumTwoRight_of_isRight hrA hrB)
  · -- `D` and `C` on opposite sides: run the same argument at `C₂`
    have hC₂B : C₂ ≠ B := Ne.symm (ne₂₃_of_btw hCBC₂)
    have hC₂g : ¬ On C₂ g := by
      intro hx
      exact hCg (ElemPlane.line_unique hC₂B hx hBg hC₂l hBl ▸ hCl)
    have hsepCC₂ : Sep g C C₂ := sep_of_btw hBg hCg hC₂g hCBC₂
    have hrB₂ : IsRight A B C₂ := isRight_flip (isRight_supp (isRight_flip hrB) hCBC₂)
    exact prop_I_28_supplementary
      { gne := hkl, Gg := hAk, Gi := hAg, Hh := hBl, Hi := hBg, Hg := hBk, Gh := hAl
        Ag := hD₂k, Bg := hDk, AGB := ElemPlane.btw_symm hDAD₂
        Ch := hCl, Dh := hC₂l, CHD := hCBC₂
        BD := sameSide_of_sep_sep (sep_symm hsep) hsepCC₂ }
      (sumTwoRight_of_isRight hrA hrB₂)

/-! ## §2  A `Rect` carries its diagram -/

/--
**Def. II.1's rectangle is the diagram Euclid draws.**  `Rect A B C D` is stated as four
right angles and two opposite-side equalities (`Vocabulary.lean`, V1); nothing in it says
that `A B C D` is read round a boundary.  It follows: the two pairs of opposite sides lie on
parallels, by §1 applied at each of the two transversals `AB` and `AD`.

**NEUTRAL — no `[ElemParallel P]`.**
-/
theorem rect_lines {A B C D : P} (h : Rect A B C D) :
    ∃ g h' k l : Line P,
      On A g ∧ On B g ∧ On D h' ∧ On C h' ∧
      On A k ∧ On D k ∧ On B l ∧ On C l ∧
      Parallel g h' ∧ Parallel k l := by
  obtain ⟨-, -, r₀, r₁, -, r₃⟩ := h
  have hAB : A ≠ B := ne₂₃_of_not_collinear r₀.1
  have hDC : D ≠ C := Ne.symm (ne₁₂_of_not_collinear r₃.1)
  have hAD : A ≠ D := Ne.symm (ne₂₃_of_not_collinear r₃.1)
  have hBC : B ≠ C := ne₂₃_of_not_collinear r₁.1
  obtain ⟨g, hAg, hBg⟩ := ElemPlane.post_1 hAB
  obtain ⟨h', hDh, hCh⟩ := ElemPlane.post_1 hDC
  obtain ⟨k, hAk, hDk⟩ := ElemPlane.post_1 hAD
  obtain ⟨l, hBl, hCl⟩ := ElemPlane.post_1 hBC
  have hBk : ¬ On B k := fun hx => r₀.1 ⟨k, hDk, hAk, hx⟩
  have hAl : ¬ On A l := fun hx => r₁.1 ⟨l, hx, hBl, hCl⟩
  have hDg : ¬ On D g := fun hx => r₀.1 ⟨g, hx, hAg, hBg⟩
  have hAh : ¬ On A h' := fun hx => r₃.1 ⟨h', hCh, hDh, hx⟩
  refine ⟨g, h', k, l, hAg, hBg, hDh, hCh, hAk, hDk, hBl, hCl, ?_, ?_⟩
  · exact parallel_of_two_right (fun he => hAh (he ▸ hAg)) hAk hDk hAg hBg hDh hCh
      hDg hAh (isRight_flip r₀) (isRight_flip r₃)
  · exact parallel_of_two_right (fun he => hBk (he ▸ hBl)) hAg hBg hAk hDk hBl hCl
      hBk hAl r₀ r₁

/-! ## §3  A rectangle is a convex figure -/

/--
**Def. II.1's rectangle is a `ConvexFig`.**  Every dissection of Book II starts here:
`Dissect.refl` (`Axioms.lean`) demands convexity of the whole, and `Cut` demands it of both
pieces, so a proposition that divides a supplied `RectOn` figure cannot begin without this.

**NEUTRAL — no `[ElemParallel P]`.**
-/
theorem rect_convexFig {A B C D : P} (h : Rect A B C D) :
    ConvexFig ([A, B, C, D] : Fig P) := by
  obtain ⟨g, h', k, l, hAg, hBg, hDh, hCh, hAk, hDk, hBl, hCl, hgh, hkl⟩ := rect_lines h
  exact convexFig_parallelogram hgh hkl hAg hBg hDh hCh hAk hDk hBl hCl

end Neutral

/-! ## §4  The chord: one parallel across a rectangle, at a point of a side

Euclid draws it at II.1 ("let `DK`, `EL`, and `CH` be drawn through `D`, `E`, and `C`,
parallel to `BG`", `Book2.tex:95`) and at II.2 and II.3 through the square's own cut point
("let `CF` be drawn through `C`, parallel to either of `AD` or `BE`", `Book2.tex:153`).
It is the single
construction the first three propositions of Book II consume, and it is what forces their
class base past `figEq_rect`'s: the chord's foot is **not given** — it must be drawn.
-/

section Cut

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/--
**The rectangle `A B C D`, cut across at the point `E` of the side `AB`.**

The parallel to `AD` through `E` [Prop. 1.31] meets the opposite side `CD` at `F` — a plane
separation fact, not a diagram reading: the parallel separates `A` from `B` because `E` lies
between them, `D` lies with `A` and `C` with `B` because each pair lies on a line parallel to
it, so it separates `D` from `C` and the side `CD` crosses it.  Both pieces are
parallelograms carrying a right angle, hence rectangles [Props. 1.29, 1.34 —
`rect_of_parallelogram_right`], and the chord `EF` dissects the whole.

What the pieces are **contained by** is read off their own `Rect`: `A E F D` has the sides
`AE` and `EF ≅ AD`, and `E B C F` has `EB` and `BC`.
-/
theorem exists_rect_chord {A B C D E : P} (hR : Rect A B C D) (hE : Btw A E B) :
    ∃ F : P, Btw C F D ∧ Rect A E F D ∧ Rect E B C F := by
  obtain ⟨g, h', k, l, hAg, hBg, hDh, hCh, hAk, hDk, hBl, hCl, hgh, hkl⟩ := rect_lines hR
  obtain ⟨-, -, r₀, r₁, -, -⟩ := id hR
  have hBk : ¬ On B k := fun hx => r₀.1 ⟨k, hDk, hAk, hx⟩
  have hAl : ¬ On A l := fun hx => r₁.1 ⟨l, hx, hBl, hCl⟩
  have hDg : ¬ On D g := fun hx => r₀.1 ⟨g, hx, hAg, hBg⟩
  have hEA : E ≠ A := Ne.symm (ne₁₂_of_btw hE)
  have hEB : E ≠ B := ne₂₃_of_btw hE
  have hEg : On E g := onMid_of_btw hE hAg hBg
  have hEk : ¬ On E k := fun hx => hBk (ElemPlane.line_unique hEA hx hAk hEg hAg ▸ hBg)
  have hEl : ¬ On E l := fun hx => hAl (ElemPlane.line_unique hEB hx hBl hEg hBg ▸ hAg)
  -- `q`: the parallel to `AD` through `E`  [Prop. 1.31], hence parallel to `BC` too [1.30]
  obtain ⟨q, hEq, hqk⟩ := prop_I_31 hEk
  have hql : Parallel q l := prop_I_30' hqk (parallel_symm hkl) (fun he => hEl (he ▸ hEq))
  have hAq : ¬ On A q := off_of_parallel (parallel_symm hqk) hAk
  have hBq : ¬ On B q := off_of_parallel (parallel_symm hql) hBl
  -- `F`: the parallel crosses `CD`, because it separates `D` from `C`
  have hsAB : Sep q A B := sep_of_btw hEq hAq hBq hE
  have hsAC : Sep q A C := sep_of_sep_of_sameSide hsAB (sameSide_of_parallel hql hBl hCl)
  have hsCD : Sep q C D :=
    sep_of_sep_of_sameSide (sep_symm hsAC) (sameSide_of_parallel hqk hAk hDk)
  obtain ⟨hCq, hDq, F, hFq, hCFD⟩ := hsCD
  have hFh : On F h' := onMid_of_btw hCFD hCh hDh
  -- the two pieces are parallelograms carrying a right angle
  have hncEAD : ¬ Collinear E A D := not_collinear_of_off_line hEA hEg hAg hDg
  have hrDAE : IsRight D A E :=
    isRight_flip (isRight_congr (isRight_flip r₀) hncEAD
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid hE) hEA)))
  have hRect₁ : Rect A E F D :=
    rect_of_parallelogram_right hgh (parallel_symm hqk) hAg hEg hDh hFh hAk hDk hEq hFq hrDAE
  have hrFEB : IsRight F E B := isRight_flip (isRight_supp hRect₁.2.2.2.1 hE)
  exact ⟨F, hCFD, hRect₁,
    rect_of_parallelogram_right hgh hql hEg hBg hFh hCh hEq hFq hBl hCl hrFEB⟩

omit [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P]
  [ElemAngles P] [ElemParallel P] in
/-- AUXILIARY.  The chord's two ends are two points: they lie on the two parallels
`AB` and `DC`. -/
theorem ne_of_rect_chord {A E F D : P} (h : Rect A E F D) : E ≠ F :=
  ne₂₃_of_not_collinear h.2.2.2.1.1

/--
**The chord, as a dissection — the cut side written first.**  `Rect A B C D` cut at `E`
inside `AB`: `[A,B,C,D]` divides into `[E,B,C,F]` and `[F,D,A,E]`.
-/
theorem exists_rect_cut {A B C D E : P} (hR : Rect A B C D) (hE : Btw A E B) :
    ∃ F : P, Btw C F D ∧ Rect A E F D ∧ Rect E B C F ∧
      Dissect ([A, B, C, D] : Fig P) [[E, B, C, F], [F, D, A, E]] := by
  obtain ⟨F, hCFD, h₁, h₂⟩ := exists_rect_chord hR hE
  refine ⟨F, hCFD, h₁, h₂, ?_⟩
  have cut : Cut ([A, B, C, D] : Fig P) E F [E, B, C, F] [F, D, A, E] :=
    cut_quad_edges (rect_convexFig hR) ⟨[], [A, B, C, D], rfl, rfl⟩
      (rect_convexFig h₂) (rect_convexFig h₁.rot.rot)
      (ne_of_rect_chord h₁) hE hCFD
  exact Dissect.cut (pre := []) (post := []) (Dissect.refl (rect_convexFig hR)) cut

/--
**The chord across the second side.**  `Rect A B C D` cut at `E` inside `BC`: `[A,B,C,D]`
divides into `[F,A,B,E]` and `[E,C,D,F]`, in that order — the piece carrying `B` first.

This is the orientation Prop. II.1's recursion needs: both pieces come out written with a
*piece of the cut straight-line* as their first side, which is the shape the recursive step
consumes again.
-/
theorem exists_rect_cut_second {A B C D E : P} (hR : Rect A B C D) (hE : Btw B E C) :
    ∃ F : P, Btw D F A ∧ Rect B E F A ∧ Rect E C D F ∧
      Dissect ([A, B, C, D] : Fig P) [[F, A, B, E], [E, C, D, F]] := by
  obtain ⟨F, hDFA, h₁, h₂⟩ := exists_rect_chord hR.rot hE
  refine ⟨F, hDFA, h₁, h₂, ?_⟩
  have cut : Cut ([A, B, C, D] : Fig P) F E [F, A, B, E] [E, C, D, F] :=
    cut_quad_edges (rect_convexFig hR) ⟨[A, B, C], [D], rfl, rfl⟩
      (rect_convexFig h₁.rot.rot) (rect_convexFig h₂)
      (Ne.symm (ne_of_rect_chord h₁)) hDFA hE
  exact Dissect.cut (pre := []) (post := []) (Dissect.refl (rect_convexFig hR)) cut

/-! ## §5  Props. II.2 and II.3, at the base their construction consumes

The statements are **verbatim** `prop_II_2`'s and `prop_II_3`'s (`PII_02.lean`, `PII_03.lean`),
which discharge themselves by `exact` against these.  See the file header.
-/

section Props

variable [ElemArea P]

/--
**Prop. II.3**, proved — at the base the construction consumes, which is the base
`prop_II_3` now binds.

> "If a straight-line is cut at random, (then) the rectangle contained by the whole
> (straight-line), and one of the pieces (of the straight-line), is equal to the rectangle
> contained by (both of) the pieces, and the square on the aforementioned piece."
-/
theorem prop_II_3_construction (A B C : P) (hC : Btw A C B)
    (R : Fig P) (hR : RectOn R A B B C)
    (R' : Fig P) (hR' : RectOn R' A C C B)
    (S : Fig P) (hS : SqOn S B C) :
    SumOf R [R', S] := by
  obtain ⟨W, X, Y, Z, rfl, hrect, hWX, hXY⟩ := hR
  obtain ⟨a, b, c, d, rfl, hrect', hab, hbc⟩ := hR'
  obtain ⟨a', b', c', d', rfl, hsq, hab'⟩ := hS
  have hCB : C ≠ B := ne₂₃_of_btw hC
  have hWXne : W ≠ X := ne₂₃_of_not_collinear hrect.2.2.1.1
  -- cut off `CB` from the side `WX`  [Prop. 1.3]
  have hlt : SegLt C B W X :=
    segLt_congr_right hWXne ⟨C, ElemPlane.btw_symm hC, segCong_flip_right (segCong_refl C B)⟩
      (segCong_flip_left (segCong_symm hWX))
  obtain ⟨E, hWEX, hWE⟩ := prop_I_3 hCB hlt
  obtain ⟨F, hYFZ, hR₁, hR₂, hdis⟩ := exists_rect_cut hrect hWEX
  -- the remainder of the side, by C.N. 3
  have hEX : SegCong E X C A :=
    ElemPlane.cn3_seg hWEX (ElemPlane.btw_symm hC) (segCong_flip_right hWE)
      (segCong_flip_right hWX)
  refine ⟨[[E, X, Y, F], [F, Z, W, E]], hdis, ?_, ?_, trivial⟩
  · -- the rectangle contained by the two pieces
    exact figEq_rect hR₂ hrect'
      (segCong_trans' (segCong_flip_right hEX) (segCong_symm hab))
      (segCong_trans' (segCong_flip_right hXY) (segCong_symm hbc))
  · -- the square on the aforementioned piece
    have hFZ : SegCong F Z C B :=
      segCong_trans' (segCong_flip_left (segCong_symm hR₁.1)) hWE
    have hZW : SegCong Z W B C :=
      segCong_trans' (segCong_flip_left (segCong_symm hrect.2.1)) hXY
    have hb'c' : SegCong b' c' B C :=
      segCong_trans' (segCong_symm hsq.1) hab'
    exact figEq_rect hR₁.rot.rot (rect_of_square hsq)
      (segCong_trans' (segCong_flip_right hFZ) (segCong_symm hab'))
      (segCong_trans' hZW (segCong_symm hb'c'))

/--
**Prop. II.2**, proved — at the base the construction consumes, which is the base
`prop_II_2` now binds.

> "If a straight-line is cut at random, (then) the (sum of the) rectangle(s) contained by the
> whole (straight-line), and each of the pieces (of the straight-line), is equal to the square
> on the whole."
-/
theorem prop_II_2_construction (A B C : P) (hC : Btw A C B)
    (R₁ : Fig P) (hR₁ : RectOn R₁ A B B C)
    (R₂ : Fig P) (hR₂ : RectOn R₂ B A A C)
    (S : Fig P) (hS : SqOn S A B) :
    SumOf S [R₁, R₂] := by
  obtain ⟨W, X, Y, Z, rfl, hsq, hWX⟩ := hS
  obtain ⟨a, b, c, d, rfl, hrect₁, hab, hbc⟩ := hR₁
  obtain ⟨a', b', c', d', rfl, hrect₂, hab', hbc'⟩ := hR₂
  have hrect : Rect W X Y Z := rect_of_square hsq
  have hAC : A ≠ C := ne₁₂_of_btw hC
  have hWXne : W ≠ X := ne₂₃_of_not_collinear hrect.2.2.1.1
  have hlt : SegLt A C W X :=
    segLt_congr_right hWXne ⟨C, hC, segCong_refl A C⟩ (segCong_symm hWX)
  obtain ⟨E, hWEX, hWE⟩ := prop_I_3 hAC hlt
  obtain ⟨F, hYFZ, hRa, hRb, hdis⟩ := exists_rect_cut hrect hWEX
  have hEX : SegCong E X C B := ElemPlane.cn3_seg hWEX hC hWE hWX
  refine ⟨[[E, X, Y, F], [F, Z, W, E]], hdis, ?_, ?_, trivial⟩
  · -- the rectangle contained by the whole and the piece `BC`
    have hXY : SegCong X Y A B :=
      segCong_trans' (segCong_symm hsq.1) hWX
    have hYF : SegCong Y F B C :=
      segCong_flip_right (segCong_trans' hRb.rot.2.1 (segCong_flip_left hEX))
    exact figEq_trans (figEq_rot ⟨[E], [X, Y, F], rfl, rfl⟩)
      (figEq_rect hRb.rot hrect₁
        (segCong_trans' hXY (segCong_symm hab))
        (segCong_trans' hYF (segCong_symm hbc)))
  · -- the rectangle contained by the whole and the piece `AC`
    have hZW : SegCong Z W B A :=
      segCong_flip_right (segCong_trans' (segCong_flip_left (segCong_symm hrect.2.1))
        (segCong_trans' (segCong_symm hsq.1) hWX))
    exact figEq_trans (figEq_rot ⟨[F], [Z, W, E], rfl, rfl⟩)
      (figEq_rect hRa.rot.rot.rot hrect₂
        (segCong_trans' hZW (segCong_symm hab'))
        (segCong_trans' hWE (segCong_symm hbc')))

/-! ## §6  Prop. II.1 — the variadic chain of chords

II.1's cut is a *list*, and its proof is a recursion: one chord takes off the rectangle on the
first piece and leaves a rectangle on the remainder of the cut straight-line, which the
recursion consumes again.  The orientation matters and is the whole difficulty: `Dissect` is a
relation on **literal vertex lists**, so the remainder must come out of the chord written in
the same shape the recursive call demands.  `exists_rect_cut` delivers exactly that shape —
both its pieces carry a piece of the cut straight-line as their first side — and
`exists_rect_cut_second` converts the proposition's own orientation into it once, at the top.
-/

/--
**The recursion.**  `[W,X,Y,Z]` is a rectangle whose side `XW` is equal to the cut
straight-line `BC` and whose side `XY` is equal to the uncut one; then it divides into
rectangles equal, in order, to the rectangles on the pieces.
-/
theorem sumOf_rect_chain (A A' : P) :
    ∀ (cs : List P) (B C W X Y Z : P), CutInto B C cs →
      Rect W X Y Z → SegCong X W B C → SegCong X Y A A' →
      ∀ Rs : List (Fig P), Rs.length = (cutPieces B C cs).length →
        (∀ q ∈ List.zip Rs (cutPieces B C cs), RectOn q.1 A A' q.2.1 q.2.2) →
        SumOf ([W, X, Y, Z] : Fig P) Rs := by
  intro cs
  induction cs with
  | nil =>
    intro B C W X Y Z _ hrect hXW hXY Rs hlen hRs
    match Rs, hlen with
    | [R₀], _ =>
      obtain ⟨a, b, c, d, rfl, hrect₀, hab, hbc⟩ :=
        hRs (R₀, (B, C)) (by simp [cutPieces])
      refine ⟨[[W, X, Y, Z]], Dissect.refl (rect_convexFig hrect), ?_, trivial⟩
      exact figEq_trans (figEq_rot ⟨[W], [X, Y, Z], rfl, rfl⟩)
        (figEq_rect hrect.rot hrect₀
          (segCong_trans' hXY (segCong_symm hab))
          (segCong_trans' (segCong_trans' hrect.rot.2.1 hXW) (segCong_symm hbc)))
  | cons c cs ih =>
    intro B C W X Y Z hcut hrect hXW hXY Rs hlen hRs
    obtain ⟨hBcC, hcut'⟩ := hcut
    match Rs, hlen with
    | R₁ :: Rs', hlen' =>
      have hz : List.zip (R₁ :: Rs') (cutPieces B C (c :: cs))
          = (R₁, (B, c)) :: List.zip Rs' (cutPieces c C cs) := rfl
      obtain ⟨a, b, e, d, rfl, hrect₁, hab, hbc⟩ :=
        hRs (R₁, (B, c)) (by rw [hz]; exact List.mem_cons_self ..)
      have hBc : B ≠ c := ne₁₂_of_btw hBcC
      have hXWne : X ≠ W := Ne.symm (ne₂₃_of_not_collinear hrect.2.2.1.1)
      -- one chord: cut off `Bc` from the side `XW`  [Prop. 1.3]
      obtain ⟨E, hXEW, hXE⟩ :=
        prop_I_3 hBc (segLt_congr_right hXWne ⟨c, hBcC, segCong_refl B c⟩ (segCong_symm hXW))
      obtain ⟨F, hYFZ, hRa, hRb, hdis⟩ := exists_rect_cut hrect (ElemPlane.btw_symm hXEW)
      have hEW : SegCong E W c C := ElemPlane.cn3_seg hXEW hBcC hXE hXW
      -- the remainder is a rectangle of the very same shape, on the rest of the cut line
      obtain ⟨qs', hdis', hf'⟩ :=
        ih c C F Z W E hcut' hRa.rot.rot
          (segCong_trans' (segCong_symm hRa.1) (segCong_flip_left hEW))
          (segCong_trans' (segCong_flip_left (segCong_symm hrect.2.1)) hXY)
          Rs' (by simpa [cutPieces] using hlen')
          (fun q hq => hRs q (by rw [hz]; exact List.mem_cons_of_mem _ hq))
      refine ⟨[E, X, Y, F] :: qs', ?_, ?_, hf'⟩
      · simpa using
          Dissect.refine (pre := [([E, X, Y, F] : Fig P)]) (post := []) hdis hdis'
      · exact figEq_trans (figEq_rot ⟨[E], [X, Y, F], rfl, rfl⟩)
          (figEq_rect hRb.rot hrect₁
            (segCong_trans' hXY (segCong_symm hab))
            (segCong_trans' (segCong_trans' hRb.rot.2.1 hXE) (segCong_symm hbc)))

-- `hA` is Euclid's "if there are two straight-lines"; it is part of the enunciation and is
-- kept verbatim, though the demonstration below does not consume it.
set_option linter.unusedVariables false in
/--
**Prop. II.1**, proved — at the base the construction consumes, which is the base
`prop_II_1` now binds.

> "If there are two straight-lines, and one of them is cut into any number of pieces
> whatsoever, (then) the rectangle contained by the two straight-lines is equal to the (sum
> of the) rectangles contained by the uncut (straight-line), and every one of the pieces (of
> the cut straight-line)."
-/
theorem prop_II_1_construction (A A' B C : P) (cs : List P)
    (hA : A ≠ A') (hcut : CutInto B C cs)
    (R : Fig P) (hR : RectOn R A A' B C)
    (Rs : List (Fig P))
    (hlen : Rs.length = (cutPieces B C cs).length)
    (hRs : ∀ q ∈ List.zip Rs (cutPieces B C cs), RectOn q.1 A A' q.2.1 q.2.2) :
    SumOf R Rs := by
  obtain ⟨W, X, Y, Z, rfl, hrect, hWX, hXY⟩ := hR
  cases cs with
  | nil =>
    match Rs, hlen with
    | [R₀], _ =>
      obtain ⟨a, b, c, d, rfl, hrect₀, hab, hbc⟩ :=
        hRs (R₀, (B, C)) (by simp [cutPieces])
      exact ⟨[[W, X, Y, Z]], Dissect.refl (rect_convexFig hrect),
        figEq_rect hrect hrect₀ (segCong_trans' hWX (segCong_symm hab))
          (segCong_trans' hXY (segCong_symm hbc)), trivial⟩
  | cons c cs =>
    obtain ⟨hBcC, hcut'⟩ := hcut
    match Rs, hlen with
    | R₁ :: Rs', hlen' =>
      have hz : List.zip (R₁ :: Rs') (cutPieces B C (c :: cs))
          = (R₁, (B, c)) :: List.zip Rs' (cutPieces c C cs) := rfl
      obtain ⟨a, b, e, d, rfl, hrect₁, hab, hbc⟩ :=
        hRs (R₁, (B, c)) (by rw [hz]; exact List.mem_cons_self ..)
      have hBc : B ≠ c := ne₁₂_of_btw hBcC
      have hXYne : X ≠ Y := ne₂₃_of_not_collinear hrect.2.2.2.1.1
      obtain ⟨E, hXEY, hXE⟩ :=
        prop_I_3 hBc (segLt_congr_right hXYne ⟨c, hBcC, segCong_refl B c⟩ (segCong_symm hXY))
      obtain ⟨F, hZFW, hRa, hRb, hdis⟩ := exists_rect_cut_second hrect hXEY
      have hEY : SegCong E Y c C := ElemPlane.cn3_seg hXEY hBcC hXE hXY
      obtain ⟨qs', hdis', hf'⟩ :=
        sumOf_rect_chain A A' cs c C E Y Z F hcut' hRb
          (segCong_flip_left hEY)
          (segCong_flip_left (segCong_trans' (segCong_symm hrect.1) hWX))
          Rs' (by simpa [cutPieces] using hlen')
          (fun q hq => hRs q (by rw [hz]; exact List.mem_cons_of_mem _ hq))
      refine ⟨[F, W, X, E] :: qs', ?_, ?_, hf'⟩
      · simpa using
          Dissect.refine (pre := [([F, W, X, E] : Fig P)]) (post := []) hdis hdis'
      · exact figEq_trans (figEq_rot ⟨[F], [W, X, E], rfl, rfl⟩)
          (figEq_rect hRa.rot.rot.rot hrect₁
            (segCong_trans' hWX (segCong_symm hab))
            (segCong_trans' hXE (segCong_symm hbc)))

end Props

end Cut

/-! ## §6b  NEGATIVE CONTROL — the same proof does not typecheck at `figEq_rect`'s base

**B_wd** — `[ElemDim] [ElemSAS] [ElemAngles] [ElemArea]`, verbatim `figEq_rect`'s
(`books/book-ii/repair-v2/SIGNATURE_REPAIR_DESIGN.md` §6) — is the base `prop_II_1`,
`prop_II_2` and `prop_II_3` bound before RR08, and is what the widening had to be justified
against.  **This control is the justification, and it must stay green**: it is what makes the
widening a measurement rather than a convenience.  The demonstration above is not available at
B_wd, and the failure is mechanical: the
chord's foot has to be **laid off** (Prop. 1.3, hence `[ElemCircleRay]`/`[ElemCircleCircle]`)
and the piece has to be **identified as a rectangle** (Props. 1.29/1.34, hence
`[ElemParallel]`).  The control below is exactly that instance failure, pinned.

Scope, stated so it is not overread: this shows that *this* demonstration is unavailable at
B_wd, not that no demonstration is.  The general claim is `[inference]` and is argued in
`books/book-ii/repair-v2/RR08_PROOF_PATTERN.md` §4 from the shape of `SumOf`: its conclusion
is a `Dissect` of a ∀-supplied figure, whose chord endpoints are named by no hypothesis.
-/

section NegativeControl

variable [ElemDim P] [ElemSAS P] [ElemAngles P] [ElemArea P]

/-- error: failed to synthesize instance of type class
  ElemCircleRay P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example (A B C : P) (hC : Btw A C B)
    (R : Fig P) (hR : RectOn R A B B C)
    (R' : Fig P) (hR' : RectOn R' A C C B)
    (S : Fig P) (hS : SqOn S B C) :
    SumOf R [R', S] :=
  prop_II_3_construction A B C hC R hR R' hR' S hS

end NegativeControl

/-! ## §7  Audit — every theorem above closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.parallel_of_two_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parallel_of_two_right

/-- info: 'Elements.rect_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rect_lines

/-- info: 'Elements.rect_convexFig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rect_convexFig

/-- info: 'Elements.exists_rect_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rect_chord

/-- info: 'Elements.exists_rect_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rect_cut

/-- info: 'Elements.exists_rect_cut_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rect_cut_second

/-- info: 'Elements.sumOf_rect_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumOf_rect_chain

/-- info: 'Elements.prop_II_1_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_1_construction

/-- info: 'Elements.prop_II_2_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_2_construction

/-- info: 'Elements.prop_II_3_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_3_construction

end Elements
