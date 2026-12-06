module

public import Elements.BookII.StackedCarrier
public import Elements.BookII.GoldenSection
public import Elements.BookII.RectGrid
public import Elements.BookII.DoubleSquare

@[expose] public section


/-!
# II.11 — the area equality, by Euclid's own chain through II.6 and I.47

`GoldenSection.lean` builds the section point `H` and stops there, its header recording that
"what remains `sorry` below is the **area equality alone**: Euclid's second paragraph
(`Book2.tex:898-913`) runs `prop_II_6` against `prop_I_47` and then splits both sides at `H`".
This module is that second paragraph, at the base `prop_II_11` already binds.

Author ruling **D-9** (`books/book-ii/repair-v2/AUTHOR_DECISIONS.md`, 2026-09-11) binds the
route: "follow Euclid's literal source chain through II.6 and I.47 … Maximum fidelity to the
Fitzpatrick text", and "`PII_11.lean` **and its construction family** must route through II.6
and I.47 explicitly".  Both citations are discharged here by the propositions themselves —
`prop_II_6_construction` (`RectGrid.lean`) and `exists_sqOn_dissect_of_isRight`
(`DoubleSquare.lean`, Prop. 1.47 at Def. II.1's designations) — not by a substitute.

## Euclid's paragraph, and where each sentence lands

`Book2.tex:898-913`, with his letters (`A`, `B` the given straight-line; `ABDC` the square on
it; `E` the midpoint of `AC`; `F` on `CA` produced with `EF ≅ EB`; `H` the section):

| Euclid | here |
|---|---|
| "since the straight-line `AC` has been cut in half at `E`, and `AF` has been added to it, the rectangle contained by `CF` and `FA`, plus the square on `AE`, is equal to the square on `EF` [Prop. 2.6]" | `prop_II_6_construction C A E F` |
| "But `EF` is equal to `EB`.  Thus the (rectangle contained) by `CF` and `FA`, plus the (square) on `AE`, is equal to the (square) on `EB`" | the square on `EB` **is** the square on `EF`, `SqOn` reaching its straight-line only through `SegCong` |
| "But the (sum of the squares) on `BA` and `AE` is equal to the (square) on `EB` [Prop. 1.47].  For the angle at `A` (is) a right-angle" | `exists_sqOn_dissect_of_isRight`, at `IsRight E A B` |
| "**Let the (square) on `AE` have been subtracted from both.**  Thus the remaining rectangle contained by `CF` and `FA` is equal to the (square) on `AB`" | `figEq_head_of_stack` (`StackedCarrier.lean`) — **this is the step the gnomon blocks**, and §0 of that module is why it needs a carrier |
| "And `FK` is the (rectangle contained) by `CF` and `FA` … `AD` is the (square) on `AB` … Let `AK` have been subtracted from both.  Thus the remainder `FH` is equal to the remainder `HD`" | `sumOf_rect_cut_sq_first` against `prop_II_2_construction`, then `cn3_fig` |
| "And `HD` is the (rectangle contained) by `AB` and `BH` … and `FH` (is) the (square) on `AH`" | the two designations, `figEq_rectOn` / `figEq_sqOn` |

## The two subtractions are not the same step

Euclid performs C.N. 3 twice, and only the first is obstructed.  The second subtracts `AK`
from `FK` and from `AD`: both remainders are **rectangles**, each a genuine part of a two-part
dissection drawn by one chord, so `cn3_fig` applies directly.  The first subtracts the square
on `AE` from the square on `EF`, and *that* remainder is the gnomon — an L, never a part of a
`Dissect`.  `StackedCarrier.lean` exists for the first and is not needed for the second; the
asymmetry is worth naming, because a reader who sees "C.N. 3" twice will expect one lemma.

## Class base

`prop_I_47_full`'s, verbatim, which is `prop_II_11`'s own binder list — so this module moves no
binder.  `[ElemAreaHalves]` is consumed twice over: inside Prop. 1.47 and inside
`applied_parallelogram_list`.
-/

namespace Elements

namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  Two designation lemmas -/

section Designation

variable [ElemDim P] [ElemSAS P] [ElemAngles P] [ElemArea P]

/-- **Rectangles contained by equal straight-lines are equal figures**, at Def. II.1's
designation — `figEq_rect` (`Vocabulary.lean`, V2) read through `RectOn` rather than through a
pair of literal vertex lists.  `DoubleSquare.lean`'s `figEq_sqOn` is the same lemma for `SqOn`;
this one was missing. -/
theorem figEq_rectOn {R R' : Fig P} {X Y Z W X' Y' Z' W' : P}
    (hR : RectOn R X Y Z W) (hR' : RectOn R' X' Y' Z' W')
    (h₁ : SegCong X Y X' Y') (h₂ : SegCong Z W Z' W') : FigEq R R' := by
  obtain ⟨a, b, c, d, rfl, hr, ha, hb⟩ := hR
  obtain ⟨a', b', c', d', rfl, hr', ha', hb'⟩ := hR'
  exact figEq_rect hr hr'
    (segCong_trans' (segCong_trans' ha h₁) (segCong_symm ha'))
    (segCong_trans' (segCong_trans' hb h₂) (segCong_symm hb'))

end Designation

/-! ## §2  Prop. II.3 with the square written first -/

section Cut

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]

/--
**Prop. II.3, in the other cell order.**

`prop_II_3_construction` (`RectCut.lean`) concludes `SumOf R [R', S]` — rectangle first, square
second — because it lays off the piece `CB` on the side of the supplied rectangle.  Laying off
the *other* piece `AC` instead puts the square first:

    SumOf R [S, R']

and `Dissect` is a relation on literal lists in a fixed order, so the two are different
statements and neither follows from the other (`RR08_PROOF_PATTERN.md` §3).  The order is
load-bearing here: `cn3_fig` cancels **tails** and concludes about **heads**, and the pair
known to be equal at II.11's second subtraction is the pair of rectangles, so the squares must
stand at the head.  Nothing is permuted to make a proof close — a second chord is drawn, at
the other point of the side, and the cells come out in the order the proposition needs.
-/
theorem sumOf_rect_cut_sq_first (A B C : P) (hC : Btw A C B)
    (R : Fig P) (hR : RectOn R A B B C)
    (S : Fig P) (hS : SqOn S B C)
    (R' : Fig P) (hR' : RectOn R' A C C B) :
    SumOf R [S, R'] := by
  obtain ⟨W, X, Y, Z, rfl, hrect, hWX, hXY⟩ := hR
  obtain ⟨a', b', c', d', rfl, hsq, hab'⟩ := hS
  obtain ⟨a, b, c, d, rfl, hrect', hab, hbc⟩ := hR'
  have hAC : A ≠ C := ne₁₂_of_btw hC
  have hWXne : W ≠ X := ne₂₃_of_not_collinear hrect.2.2.1.1
  -- lay off `AC` — not `CB` — on the side `WX`  [Prop. 1.3]
  have hlt : SegLt A C W X :=
    segLt_congr_right hWXne ⟨C, hC, segCong_refl A C⟩ (segCong_symm hWX)
  obtain ⟨E, hWEX, hWE⟩ := prop_I_3 hAC hlt
  obtain ⟨F, -, hR₁, hR₂, hdis⟩ := exists_rect_cut hrect hWEX
  -- the remainder of the side is the other piece, by C.N. 3
  have hEX : SegCong E X C B := ElemPlane.cn3_seg hWEX hC hWE hWX
  refine ⟨[[E, X, Y, F], [F, Z, W, E]], hdis, ?_, ?_, trivial⟩
  · -- the square on the aforementioned piece
    obtain ⟨s₁, -, -, -, -, -, -⟩ := id hsq
    exact figEq_rect hR₂ (rect_of_square hsq)
      (segCong_trans' hEX (segCong_flip_left (segCong_symm hab')))
      (segCong_trans' hXY (segCong_trans' (segCong_symm hab') s₁))
  · -- the rectangle contained by both pieces
    exact figEq_rect hR₁.rot.rot hrect'
      (segCong_trans' (segCong_trans' (segCong_flip_left (segCong_symm hR₁.1)) hWE)
        (segCong_symm hab))
      (segCong_trans' (segCong_trans' (segCong_flip_left (segCong_symm hrect.2.1)) hXY)
        (segCong_flip_left (segCong_symm hbc)))

end Cut

/-! ## §3  Prop. II.11's area equality -/

section Golden

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/--
**Prop. II.11**, proved — the statement of `prop_II_11` verbatim, with the instance-binder list
and nothing else removed.

> To cut a given straight-line such that the rectangle contained by the whole (straight-line),
> and one of the pieces (of the straight-line), is equal to the square on the remaining piece.
> (`vendor/fitzpatrick/Book02/Book2.tex:881-882`)

The point `H` is `exists_ii11_figure`'s, unchanged; what is added is the area equality, in
Euclid's order and from his two citations.
-/
theorem prop_II_11_construction (A B : P) (hAB : A ≠ B) :
    ∃ H : P, Btw A H B ∧
      ∀ R S : Fig P, RectOn R A B B H → SqOn S A H → FigEq R S := by
  obtain ⟨C, D, E, F, H, hsq, -, hbis, hCAF, hEFEB, hrBAE, hAHB, hAHAF⟩ :=
    exists_ii11_figure hAB
  refine ⟨H, hAHB, ?_⟩
  intro R S hR hS
  -- ## the straight-lines of the figure
  have hncBAE : ¬ Collinear B A E := hrBAE.1
  have hEA : E ≠ A := Ne.symm' (ne₂₃_of_not_collinear hncBAE)
  have hAF : A ≠ F := ne₂₃_of_btw hCAF
  have hFA : F ≠ A := Ne.symm' hAF
  have hCA : C ≠ A := ne₁₂_of_btw hCAF
  have hCF : C ≠ F := ne₁₃_of_btw hCAF
  have hAH : A ≠ H := ne₁₂_of_btw hAHB
  have hBA : B ≠ A := Ne.symm' hAB
  -- `AC ≅ AB`, a side of the square `ABDC`
  have hACAB : SegCong A C A B := by
    obtain ⟨s₁, s₂, s₃, -, -, -, -⟩ := id hsq
    exact segCong_flip_left (segCong_symm (segCong_trans' (segCong_trans' s₁ s₂) s₃))
  -- ## the figures the two citations are stated over
  have hSb : SqOn ([A, B, D, C] : Fig P) A B := sqOn_of_square hsq
  obtain ⟨SAE, hSAE⟩ := exists_sqOn hEA
  obtain ⟨Yf, hYf⟩ := exists_sqOn hAF
  obtain ⟨Xr, hXr⟩ := exists_rectOn hEA hAF
  obtain ⟨R₆, hR₆⟩ := exists_rectOn hCF hFA
  -- ## "the (sum of the squares) on `BA` and `AE` is equal to the (square) on `EB`"  [Prop. 1.47]
  have hrEAB : IsRight E A B := isRight_flip hrBAE
  have hncAEB : ¬ Collinear A E B := fun ⟨l, h₁, h₂, h₃⟩ => hncBAE ⟨l, h₃, h₁, h₂⟩
  obtain ⟨Z, z₁, z₂, hZEB, hZd, hz₁, hz₂⟩ :=
    exists_sqOn_dissect_of_isRight hncAEB hrEAB (sqOn_flip hSAE) hSb
  -- "But `EF` is equal to `EB`": the same figure is the square on `EF`
  have hZEF : SqOn Z E F := by
    obtain ⟨a, b, c, d, rfl, hsqZ, hside⟩ := hZEB
    exact ⟨a, b, c, d, rfl, hsqZ, segCong_trans' hside (segCong_symm hEFEB)⟩
  -- ## "the rectangle contained by `CF` and `FA`, plus the square on `AE`, is equal to the
  --    square on `EF`"  [Prop. 2.6, at `Bisects E C A` and `ComposedOf C F A`]
  obtain ⟨hZsum, hR₆sum⟩ :=
    prop_II_6_construction C A E F hbis hCAF R₆ hR₆ SAE hSAE Z hZEF Xr hXr Yf hYf
  -- ## "Let the (square) on `AE` have been subtracted from both"  [C.N. 3, through the carrier]
  obtain ⟨p, q, r, s, rfl, hR₆rect, -, -⟩ := id hR₆
  have hG : ∃ X' Y' Z' : P, ¬ Collinear X' Y' Z' ∧ FigEq SAE ([X', Y', Z'] : Fig P) := by
    obtain ⟨a, b, c, d, rfl, hsqAE, -⟩ := id hSAE
    exact exists_tri_figEq_rect (rect_of_square hsqAE)
  have hCF_AD : FigEq ([p, q, r, s] : Fig P) ([A, B, D, C] : Fig P) :=
    figEq_trans
      (figEq_head_of_stack hR₆rect hG hR₆sum (by simpa using hZsum) hZd hz₂) hz₁
  -- ## "Let `AK` have been subtracted from both"  [C.N. 3, both remainders genuine parts]
  obtain ⟨SFA, hSFA⟩ := exists_sqOn hFA
  obtain ⟨Rca, hRca⟩ := exists_rectOn hCA hAF
  obtain ⟨R₂, hR₂⟩ := exists_rectOn hBA hAH
  obtain ⟨us, hUd, hU⟩ :=
    sumOf_rect_cut_sq_first C F A hCAF ([p, q, r, s] : Fig P) hR₆ SFA hSFA Rca hRca
  obtain ⟨vs, hVd, hV⟩ := prop_II_2_construction A B H hAHB R hR R₂ hR₂ _ hSb
  -- both part lists have length two; peeled by `rcases` rather than by a term-level `match`,
  -- which would name an auxiliary `Elements.BookII.prop_II_11_construction.match_*` and put a
  -- Book II token into every scan of this environment (regression row [20]).
  rcases us with _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, us'⟩⟩⟩
  · exact hU.elim
  · exact hU.2.elim
  case _ =>
    rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, vs'⟩⟩⟩
    · exact hV.elim
    · exact hV.2.elim
    case _ =>
      obtain ⟨hu₁, hu₂, -⟩ := hU
      obtain ⟨hv₁, hv₂, -⟩ := hV
      have hAK : FigEq u₂ v₂ :=
        figEq_trans hu₂ (figEq_trans
          (figEq_rectOn hRca hR₂ (segCong_flip_right (segCong_flip_left hACAB))
            (segCong_symm hAHAF))
          (figEq_symm hv₂))
      have hFH : FigEq u₁ v₁ := ElemArea.cn3_fig hUd hVd hCF_AD ⟨hAK, trivial⟩
      exact figEq_trans (figEq_symm hv₁) (figEq_trans (figEq_symm hFH)
        (figEq_trans hu₁ (figEq_sqOn hSFA hS (segCong_flip_left (segCong_symm hAHAF)))))
    case _ => exact hV.2.2.elim
  case _ => exact hU.2.2.elim

end Golden

/-! ## §4  Audit -/

section Audit

variable {P : Type u} [ElemPlane P]

/-- info: 'Elements.BookII.figEq_rectOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms figEq_rectOn

/-- info: 'Elements.BookII.sumOf_rect_cut_sq_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumOf_rect_cut_sq_first

/-- info: 'Elements.BookII.prop_II_11_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_11_construction

end Audit

end BookII

end Elements
