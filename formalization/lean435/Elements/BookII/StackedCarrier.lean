module

public import Elements.BookII.RectCut
public import Elements.BookII.DissectTransport
public import Elements.BookI_45_exists

@[expose] public section


/-!
# The stacked carrier — Common Notion 3 where the remainder is a gnomon

**This module exists because four of Euclid's fourteen propositions subtract a square from a
square and the remainder is an L.**

II.11 and II.14 each reach their conclusion by the same step: two figures are
shown equal (by Prop. 1.47, or by Prop. 2.4/2.5/2.6 on a grid), a common part is taken away,
and the remainders are declared equal [C.N. 3].  When this module was written II.12 and II.13
were expected to need it too — `DISSECT_TRANSPORT.md` §4.3 predicted exactly this apparatus
for them — and **they did not**: both are proved instead through the measure on a common base
(`Elements/BookII/CommonBase.lean`, `Elements/BookII/ObtuseSums.lean`, 2026-09-12), which
performs no subtraction at all.  §3b below records what that changed and what it did not.  `ElemArea.cn3_fig` (`Axioms.lean`) *is* that
common notion, and it is available:

```lean
cn3_fig : Dissect F (p :: ps) → Dissect G (q :: qs) → FigEq F G → Forall2 FigEq ps qs →
          FigEq p q
```

but it takes the two remainders as **single parts of a dissection**, and every part of a
`Dissect` is convex (`dissect_parts_convex`, `DissectTransport.lean`).  At II.11 the whole is
the square on `EF`, the subtracted part is the square on `EA` standing in its corner, and the
remainder is Euclid's **gnomon** — an L-shaped hexagon, never a `ConvexFig`, so never a part
(`Vocabulary.lean`, V18/D2, and `books/book-ii/repair-v2/DISSECT_TRANSPORT.md` §3, which
records the same obstruction for the II.5–II.8 conclusion shapes).  The grid does supply the
*cells* of the gnomon, and Prop. 2.6 supplies a rectangle dissected into exactly those cells —
but three parts cannot be cancelled against one, and no lemma in the tree groups contiguous
parts of a dissection back into one.

**The remedy is Euclid's own and costs no new assumption: apply the two magnitudes to one
straight-line and subtract there.**  `applied_parallelogram_list` (`BookI_45_exists.lean:204`,
Prop. 1.45's induction) extends a parallelogram along a fixed side by strips respectively equal
to a list of given triangles, keeping the earlier parts *in place* as parts.  Starting from the
rectangle itself and appending **one** triangle equal to the square to be added, it produces a
figure `W` with

    Dissect W [R, r]        FigEq r (the square)

— a two-part dissection whose head is the rectangle *itself*, not merely something equal to it.
That is the shape `cn3_fig` wants, and the three-cells-against-one mismatch disappears: `R`'s
own dissection refines `W`'s in place (`Dissect.refine`), so `W` is a sum of the same four
parts the grid gives, hence equal to the square by C.N. 2, and C.N. 3 then cancels.

`books/book-ii/repair-v2/DISSECT_TRANSPORT.md` §4.3 predicted a carrier by **application of
areas** for II.12/II.13; this module is that prediction carried out, and the measurement of
§0.2 below is that II.11 and II.14 need it.  II.12 and II.13 turned out not to: application of
areas is what they need, but as a *measure* rather than as a stack — see
`Elements/BookII/CommonBase.lean`.

**Nothing here is an assumption.**  No class, no field, no axiom; every theorem below is proved
from Book I's frozen Props. 1.34, 1.38, 1.41, 1.44, 1.45 apparatus and the Common Notions.

## 0.1  What is proved

| declaration | content |
|---|---|
| `double_of_rect` | a rectangle is double either triangle its diagonal cuts off [Prop. 1.34 by C.N. 4] |
| `exists_tri_figEq_rect` | **a triangle equal to a given rectangle** — double the base of a half, [Prop. 1.38] |
| `exists_stack_rect` | the carrier: `Dissect W [R, r]` with `r` equal to a given triangle |
| `figEq_head_of_stack` | **C.N. 3 with a gnomon remainder**, the theorem II.11 and II.14 call |

## 0.2  The class base, measured

Everything below is stated at `applied_parallelogram_list`'s own binder list
(`BookI_45_exists.lean:72-74`), which is **character-for-character `prop_I_47_full`'s**:

    [ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS]
    [ElemAngleArm] [ElemAngleCN5] [ElemAngles] [ElemParallel] [ElemArea] [ElemAreaHalves]

`prop_II_11` and `prop_II_14` already bind exactly this list, so for them this module costs no
binder movement whatever.  `prop_II_12` and `prop_II_13` bound neither `[ElemParallel]` nor
`[ElemAreaHalves]` when this module was written; **they bind both since 2026-09-12**, but not
because of this module — they are proved without it.  §3b below is the measurement of what
*this* carrier costs, and it is stated at the binder list those two carried at `0c38d08`.
-/

namespace Elements

namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

section Carrier

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/-! ## §1  A triangle equal to a given rectangle -/

omit [ElemParallel P] [ElemAreaHalves P] in
/--
**A rectangle is double the triangle its diagonal cuts off.**

The diagonal `BD` divides `ABCD` into `BCD` and `DAB` (`dissect_quad_diagonal`, which needs
only the convexity `rect_convexFig` supplies), and the two triangles have their three pairs of
sides equal — the two opposite-side congruences of `Rect` and the shared diagonal — so they are
equal figures [C.N. 4, `figEq_triangle`].  This is Prop. 1.34's second clause at a rectangle,
proved from the definition rather than cited, because `Rect` is not stated as a parallelogram.
-/
theorem double_of_rect {A B C D : P} (h : Rect A B C D) :
    Double ([A, B, C, D] : Fig P) [B, C, D] := by
  obtain ⟨s₁, s₂, -, -, -, -⟩ := id h
  refine ⟨[B, C, D], [D, A, B], dissect_quad_diagonal (rect_convexFig h), figEq_refl _, ?_⟩
  exact figEq_symm (figEq_triangle (segCong_flip_right s₂)
    (segCong_flip_left (segCong_symm s₁)) (segCong_flip_right (segCong_refl B D)))

/--
**A triangle equal to a given rectangle.**

`ABCD` is double the triangle `BCD`; produce `Z` on `CD` beyond `D` with `DZ ≅ CD` [Post. 2,
Prop. 1.3], and the triangle `BCZ` is double `BCD` as well, `BD` being its median [Prop. 1.38].
Doubles of equal things are equal [C.N. 2, `double_congr`], so `BCZ` is equal to the rectangle.

This is what lets `applied_parallelogram_list` — which appends **triangles** — append a square
or a rectangle as a *single* part of the carrier's dissection.  Appending its two diagonal
halves instead would give two parts, and two parts cannot be cancelled against the one part
Prop. 1.47 leaves.
-/
theorem exists_tri_figEq_rect {A B C D : P} (h : Rect A B C D) :
    ∃ X Y Z : P, ¬ Collinear X Y Z ∧ FigEq ([A, B, C, D] : Fig P) [X, Y, Z] := by
  have hncBCD : ¬ Collinear B C D := (h.2.2.2.2.1).1
  have hCD : C ≠ D := ne₂₃_of_not_collinear hncBCD
  -- "let `CD` be produced to `Z`, and `DZ` made equal to `CD`"  [Post. 2, Prop. 1.3]
  obtain ⟨G, hCDG⟩ := ElemPlane.btw_extend hCD
  obtain ⟨Z, hZray, hZD, hDZ⟩ := segment_transfer (ne₂₃_of_btw hCDG) (Ne.symm' hCD)
  have hCDZ : Btw C D Z := btw_of_onRay_extend hCDG hZray hZD
  have hncBCZ : ¬ Collinear B C Z := by
    rintro ⟨l, hBl, hCl, hZl⟩
    obtain ⟨m, hCm, hDm, hZm⟩ := ElemPlane.btw_collinear hCDZ
    exact hncBCD ⟨l, hBl, hCl,
      ElemPlane.line_unique (ne₁₃_of_btw hCDZ) hCm hZm hCl hZl ▸ hDm⟩
  have hmed : FigEq ([B, C, D] : Fig P) [B, D, Z] :=
    prop_I_38_median hncBCZ hCDZ (segCong_symm (segCong_flip_right hDZ))
  refine ⟨B, C, Z, hncBCZ, double_congr (double_of_rect h) ?_ (figEq_refl _)⟩
  exact ⟨[B, C, D], [D, Z, B], dissect_cevian hncBCZ hCDZ, figEq_refl _,
    figEq_trans (figEq_rot ⟨[D, Z], [B], rfl, rfl⟩) (figEq_symm hmed)⟩

/-! ## §2  The carrier -/

/--
**The stacked carrier.**  To the rectangle `ABCD`, applied along its own side, is added a strip
equal to a given triangle, and the rectangle **remains a part** of the enlarged figure.

This is `applied_parallelogram_list` at a one-element list, with the rectangle's own diagram
(`rect_lines`) supplying the two pairs of parallels and its own right angle `∠BCD` standing as
the given angle.  The conclusion is deliberately phrased with the literal `[A, B, C, D]` as the
first part rather than with a figure merely equal to it: that is the whole point — a part can
be refined in place (`Dissect.refine`), a figure equal to a part cannot
(`DISSECT_TRANSPORT.md`).
-/
theorem exists_stack_rect {A B C D : P} (hR : Rect A B C D) {X Y Zt : P}
    (hncT : ¬ Collinear X Y Zt) :
    ∃ W r : Fig P, Dissect W [([A, B, C, D] : Fig P), r] ∧ FigEq ([X, Y, Zt] : Fig P) r := by
  obtain ⟨g, h', k, l, hAg, hBg, hDh, hCh, hAk, hDk, hBl, hCl, hgh, hkl⟩ := rect_lines hR
  have hncBCD : ¬ Collinear B C D := (hR.2.2.2.2.1).1
  obtain ⟨-, A', C', rs, -, -, -, -, -, -, -, -, -, -, hdis, hfig⟩ :=
    applied_parallelogram_list hncBCD [(X, Y, Zt)]
      (by rintro t ht; rcases List.mem_singleton.1 ht with rfl; exact hncT)
      hgh hkl hAg hBg hDh hCh hAk hDk hBl hCl (angCong_refl B C D)
      (Dissect.refl (rect_convexFig hR))
  -- `ts` is a one-element list, so `rs` is too; peeled by `rcases` rather than by a term-level
  -- `match`, which would name an auxiliary `Elements.BookII.exists_stack_rect.match_*` and put
  -- a Book II token into every scan of this environment (regression row [20]).
  rcases rs with _ | ⟨r, rs'⟩
  · exact hfig.elim
  · rcases rs' with _ | ⟨r₂, rs₂⟩
    · exact ⟨[A', B, C, C'], r, by simpa using hdis, hfig.1⟩
    · exact hfig.2.elim

/-! ## §3  Common Notion 3, with a gnomon remainder -/

/--
**C.N. 3 where the remainder is not a part.**

*Read:* `R` is a rectangle which is a sum of the parts `ps`; `Z` is a sum of the same parts
together with one further magnitude `G`; and `Z` is *also* divided into two parts `z₁`, `z₂` of
which the second is equal to `G`.  Then `R` is equal to `z₁`.

In Euclid's words at II.11 (`Book2.tex:906-909`): the square on `EF` is the rectangle contained
by `CF`, `FA` together with the square on `AE` [Prop. 2.6]; it is also the square on `AB`
together with the square on `AE` [Prop. 1.47]; "let the (square) on `AE` have been subtracted
from both"; thus the rectangle is equal to the square on `AB`.

The subtraction cannot be performed on `Z` itself, because the remainder there is the gnomon.
It is performed on the carrier `W` of §2, which is equal to `Z` by C.N. 2 through the parts and
carries `R` as a genuine part.  `hG` asks for a triangle equal to `G`; `exists_tri_figEq_rect`
supplies one whenever `G` is a rectangle or a square, which is every case Book II presents.
-/
theorem figEq_head_of_stack {A B C D : P} (hR : Rect A B C D)
    {G Z z₁ z₂ : Fig P} {ps : List (Fig P)}
    (hG : ∃ X Y Zt : P, ¬ Collinear X Y Zt ∧ FigEq G ([X, Y, Zt] : Fig P))
    (hRsum : SumOf ([A, B, C, D] : Fig P) ps)
    (hZsum : SumOf Z (ps ++ [G]))
    (hZd : Dissect Z [z₁, z₂]) (hz₂ : FigEq z₂ G) :
    FigEq ([A, B, C, D] : Fig P) z₁ := by
  obtain ⟨X, Y, Zt, hncT, hGT⟩ := hG
  obtain ⟨W, r, hW, hTr⟩ := exists_stack_rect hR hncT
  obtain ⟨ρs, hRd, hρ⟩ := hRsum
  have hrG : FigEq r G := figEq_symm (figEq_trans hGT hTr)
  have hWd : Dissect W (ρs ++ [r]) := by
    have h := Dissect.refine (F := W) (G := ([A, B, C, D] : Fig P)) (pre := []) (post := [r])
      (by simpa using hW) hRd
    simpa using h
  have hWZ : FigEq W Z :=
    figEq_of_sumOf_sumOf ⟨ρs ++ [r], hWd, forall2_figEq_append (cs := [r]) (ds := [G]) hρ ⟨hrG, trivial⟩⟩ hZsum
  exact ElemArea.cn3_fig hW hZd hWZ ⟨figEq_trans hrG (figEq_symm hz₂), trivial⟩

end Carrier

/-! ## §3b  The two classes this carrier costs, measured

The binder list

    [ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS]
    [ElemAngleArm] [ElemAngleCN5] [ElemAngles] [ElemArea] [ElemAreaCN5]

— **no `[ElemParallel]`, no `[ElemAreaHalves]`** — is the one `prop_II_12` and `prop_II_13`
carried at commit `0c38d08`, when this section was written.  The two controls below measure
that `figEq_head_of_stack` is **not offerable** there: each is the theorem stated at exactly
one of those two bases and each is a `#guard_msgs`-checked instance-synthesis failure, naming
the class by name.  They fail for their own stated reason — synthesis, not a broken build —
and the module is green with them in place.

**What this measured, and what it did not.**  It is a measurement of what *this carrier*
costs, and it was never a claim that II.12 and II.13 are unprovable at that base; that scope
restriction was written into this section from the start, and it is what the outcome turned
on.  On 2026-09-12 both propositions were proved — through the measure on a common base
(`Elements/BookII/CommonBase.lean`), which performs no gnomon subtraction and calls nothing
in this module — and their bases were widened to `prop_I_47_full`'s plus `[ElemAreaCN5]` as a
design change, because that is what *their* demonstration consumes.  So the sentence this
section used to end with, "neither is bound where those two propositions stand", is no longer
true of where they stand; the controls below are unchanged, still green, and still measure
exactly what they always measured.  `[UNVERIFIED]` beyond that: no countermodel is offered for
either base, and none should be read in.
-/

section MissingAtObtuseBase

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemArea P] [ElemAreaCN5 P]

/-- error: failed to synthesize instance of type class
  ElemParallel P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example {A B C D : P} (hR : Rect A B C D) {G Z z₁ z₂ : Fig P} {ps : List (Fig P)}
    (hG : ∃ X Y Zt : P, ¬ Collinear X Y Zt ∧ FigEq G ([X, Y, Zt] : Fig P))
    (hRsum : SumOf ([A, B, C, D] : Fig P) ps)
    (hZsum : SumOf Z (ps ++ [G]))
    (hZd : Dissect Z [z₁, z₂]) (hz₂ : FigEq z₂ G) :
    FigEq ([A, B, C, D] : Fig P) z₁ :=
  figEq_head_of_stack hR hG hRsum hZsum hZd hz₂

end MissingAtObtuseBase

section MissingHalvesAtObtuseBase

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaCN5 P]

/-- error: failed to synthesize instance of type class
  ElemAreaHalves P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example {A B C D : P} (hR : Rect A B C D) {G Z z₁ z₂ : Fig P} {ps : List (Fig P)}
    (hG : ∃ X Y Zt : P, ¬ Collinear X Y Zt ∧ FigEq G ([X, Y, Zt] : Fig P))
    (hRsum : SumOf ([A, B, C, D] : Fig P) ps)
    (hZsum : SumOf Z (ps ++ [G]))
    (hZd : Dissect Z [z₁, z₂]) (hz₂ : FigEq z₂ G) :
    FigEq ([A, B, C, D] : Fig P) z₁ :=
  figEq_head_of_stack hR hG hRsum hZsum hZd hz₂

end MissingHalvesAtObtuseBase

/-! ## §4  Audit -/

section Audit

variable {P : Type u} [ElemPlane P]

/-- info: 'Elements.BookII.double_of_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms double_of_rect

/-- info: 'Elements.BookII.exists_tri_figEq_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_tri_figEq_rect

/-- info: 'Elements.BookII.exists_stack_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_stack_rect

/-- info: 'Elements.BookII.figEq_head_of_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms figEq_head_of_stack

end Audit

end BookII

end Elements
