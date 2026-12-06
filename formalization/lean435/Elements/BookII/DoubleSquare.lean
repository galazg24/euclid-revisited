module

public import Elements.BookII.DissectTransport
public import Elements.BookII.RectCut
public import Elements.BookI_47_assembly

@[expose] public section


/-!
# Book II — the doubled carrier of Props. II.9 and II.10  (`RR08`)

> "the (sum of the) squares on the unequal pieces of the whole (straight-line) is **double**
> the (sum of the) square on half (the straight-line) and (the square) on the (difference)
> between the (equal and unequal) pieces."  (II.9, `vendor/fitzpatrick/Book02/Book2.tex:665-668`)

II.9 and II.10 conclude in Route β's shape — `∀ W, SumOf W [V, V] → FigEq U W`, decision S1,
`books/book-ii/repair-v2/AUTHOR_DECISIONS.md` — and nothing is ever redissected: `U` and `W`
are compared as magnitudes.  What such a proof needs, and all it needs, is **one figure with
two actual dissections**: `eqSum_of_double_carrier` (`DissectTransport.lean`) states the
requirement exactly, and `books/book-ii/repair-v2/DISSECT_TRANSPORT.md` §4.2 identifies the
figure — Euclid's own square on `AF`, carrying the Prop.-1.47 dissection of the triangle `ADF`
and a second one from the right **isosceles** triangle `AX'F`, where `X'` is on the
perpendicular at `C` with `CX' ≅ CD`.  This file builds it.

That route is forced.  Dissection transport across `FigEq` is **not derivable at
`[ElemArea]`** — kernel-checked, with the countermodel `modZArea` pinning the independence to
that class exactly (`DissectTransport.lean`, `DISSECT_TRANSPORT.md`) — so no proof may refine
a part that is merely *equal* to a dissected figure.  Euclid's own demonstration, through his
point `E` and the two half-right angles, gives `sq(AF) ≡ sq(AE) + sq(EF)` with
`sq(AE) ≡ 2·sq(AC)` and `sq(EF) ≡ 2·sq(CD)`; that is a **four**-part reading whose two parts
are equal to the doubles of the *separate* right-hand squares, and it cannot be matched
against `W`'s two parts without exactly the transport that is unavailable
`[inference: the parts of the Prop.-1.47 dissection are only *equal* to `sq(AE)` and
`sq(EF)`, so refining them into `[≡ sq(AC), ≡ sq(AC)]` and `[≡ sq(CD), ≡ sq(CD)]` is an
instance of `TransportConvex`; not formalized]`.  The `X'` route
halves the same square instead, into two parts each equal to one realized `sq(AC) + sq(CD)`.

## What is proved

| declaration | content |
|---|---|
| `figEq_sqOn`, `sqOn_flip`, `sqOn_congr`, `sqOn_of_square` | Def. II.1's `SqOn` designation is well defined and does not order its endpoints |
| `exists_sqOn_dissect_of_isRight` | **Prop. 1.47 read through the designations**: a right angle gives a figure that *is* the square on the hypotenuse and *divides* into two parts equal to the caller's designated squares on the legs |
| `exists_sqOn_sumOf_of_isRight` | the same as a `SumOf` |
| `exists_perp_pair_len` | `exists_perp_pair` (`BookI_43_46.lean:295`) with the cut-off length freed |
| `exists_isoRight_apex` | **the geometric heart** — `∠AX'F` is right and `X'A ≅ X'F` |
| `exists_double_carrier` | the carrier with both of its dissections, and both orderings of the left-hand pair |
| `prop_II_9_construction`, `prop_II_10_construction` | the two propositions' statements **verbatim**, proved |

## What it consumes — the `RR08` finding for II.9 and II.10

`prop_II_9` and `prop_II_10` (`PII_09.lean`, `PII_10.lean`) bind **B_wd** =
`[ElemDim] [ElemSAS] [ElemAngles] [ElemArea]`, verbatim `figEq_rect`'s
(`books/book-ii/repair-v2/SIGNATURE_REPAIR_DESIGN.md` §6) — the last two of the fourteen at
that base, and they still bind it: **this file changes no canonical.**  The demonstration here
consumes

    [ElemCircleRay]  [ElemCircleCircle]  [ElemAngleArm]  [ElemAngleCN5]
    [ElemParallel]   [ElemAreaHalves]

in addition, i.e. **exactly `prop_I_47_full`'s binder list** (`BookI_47_assembly.lean:362`),
which is **verbatim the list `prop_II_11` and `prop_II_14` already bind** (`PII_11.lean`,
`PII_14.lean`).  It is one class wider than II.1–II.8's: `[ElemAreaHalves]`, and that one
class is Prop. 1.47's "doubles of equals are equal", nothing else.

The reason is mechanical and is Euclid's own.  The conclusion compares `U` with a *composed*
figure, and no hypothesis of either proposition names a single point off the straight-line
`AB`; so the whole comparison figure must be **constructed** — the perpendiculars at `C` and
at `D` [Prop. 1.11, hence the two circle classes: `ElemPlane` carries no segment transfer,
`Axioms.lean`'s `ElemCircleRay` doc-comment], the cut-offs `CX' ≅ CD` and `DF ≅ DB` [Prop. 1.3,
the same two], the parallel through `F` and the rectangle `CDFG` [Props. 1.28, 1.29, 1.31,
1.34, hence Post. 5], the angle-sum that makes `∠AX'F` right [Prop. 1.32, Post. 5 again], and
three applications of Prop. 1.47, which carries `[ElemAreaHalves]` through Prop. 1.41.

Fitzpatrick's own bracketed citations are, **measured**: for II.9 (`Book2.tex:628-725`)
Props. 1.3, 1.5, 1.6, 1.11, 1.29, 1.31, 1.32, 1.34 and 1.47; for II.10 (`:726-842`) the same
together with Prop. 1.15 and **Post. 5** named outright (`:791`), which II.10's own header
already records as "a proof-time fact".  Props. 1.29, 1.31 and 1.34 are Post.-5 consumers, so
`[ElemParallel]` is earned by II.9's source demonstration too and not only by II.10's; and
Props. 1.3 and 1.11 are what carry the two circle classes.  No class bound here is an artefact
of the rendering: each is what the source demonstration spends.

**§5 is the pinned negative control**, in two steps: the same term offered at B_wd fails
instance synthesis on `ElemCircleRay`, and offered at II.1–II.8's base fails on
`ElemAreaHalves` — which measures the one class that separates II.9/II.10 from its
predecessors rather than merely reporting the first gap.

Scope, stated so it is not overread: the controls show that *this* demonstration is
unavailable at those bases, not that no demonstration is.  The general claim is `[inference]`
from the shape of the conclusion — a comparison against a composed carrier no hypothesis
exhibits — and is **not** backed by a countermodel; none was constructed and none is claimed.
`[UNVERIFIED]` beyond the mechanism.

No class, no field and no axiom is added; nothing under `elements/Elements/BookI*`,
`Vocabulary.lean`, `RectCut.lean` or any `PII_*.lean` is touched by this file.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

section Wd

variable [ElemDim P] [ElemSAS P] [ElemAngles P] [ElemArea P]

/-- **Squares on equal straight-lines are equal figures, at Def. II.1's designation.**
`figEq_square` (`BookI_46_48.lean`) stated for `SqOn` rather than for `Square`'s own four
vertices: this is the well-definedness `figEq_rect` is for `RectOn`, specialised. -/
theorem figEq_sqOn {S S' : Fig P} {X Y X' Y' : P}
    (hS : SqOn S X Y) (hS' : SqOn S' X' Y') (h : SegCong X Y X' Y') : FigEq S S' := by
  obtain ⟨A, B, C, D, rfl, hsq, hside⟩ := hS
  obtain ⟨A', B', C', D', rfl, hsq', hside'⟩ := hS'
  exact figEq_square hsq hsq' (segCong_trans' (segCong_trans' hside h) (segCong_symm hside'))

omit [ElemDim P] [ElemSAS P] [ElemAngles P] [ElemArea P] in
/-- The square of Euclid's own Prop. 1.46 is "the square on" its base, in Def. II.1's sense. -/
theorem sqOn_of_square {A B C D : P} (h : Square A B C D) : SqOn ([A, B, C, D] : Fig P) A B :=
  ⟨A, B, C, D, rfl, h, segCong_refl A B⟩

omit [ElemDim P] [ElemSAS P] [ElemAngles P] [ElemArea P] in
/-- The square on `XY` is the square on `YX`: the designation does not order the endpoints. -/
theorem sqOn_flip {S : Fig P} {X Y : P} (h : SqOn S X Y) : SqOn S Y X := by
  obtain ⟨A, B, C, D, rfl, hsq, hside⟩ := h
  exact ⟨A, B, C, D, rfl, hsq, segCong_flip_right hside⟩

omit [ElemDim P] [ElemSAS P] [ElemAngles P] [ElemArea P] in
/-- The square on `XY` is the square on any straight-line equal to `XY`. -/
theorem sqOn_congr {S : Fig P} {X Y X' Y' : P} (h : SqOn S X Y) (hc : SegCong X Y X' Y') :
    SqOn S X' Y' := by
  obtain ⟨A, B, C, D, rfl, hsq, hside⟩ := h
  exact ⟨A, B, C, D, rfl, hsq, segCong_trans' hside hc⟩

end Wd

/-! ## Prop. 1.47 at the designations -/

section Pythagoras

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/--
**Prop. 1.47, read through Def. II.1's designations.**

For a triangle right-angled at `A`, there is a figure `Z` which **is** the square on the
hypotenuse `BC` and which **divides** into two parts, one equal to the square on `AC` and the
other equal to the square on `AB` — whichever figures the caller designates for those squares.

This is `prop_I_47_full` with its diagram discarded: what a Book II proof consumes from
Pythagoras is a `SumOf` on designated squares, never Euclid's letters.
-/
theorem exists_sqOn_dissect_of_isRight {A B C : P} (hnc : ¬ Collinear A B C)
    (hright : IsRight B A C) {Sb Sc : Fig P} (hSb : SqOn Sb A B) (hSc : SqOn Sc A C) :
    ∃ Z z₁ z₂ : Fig P, SqOn Z B C ∧ Dissect Z [z₁, z₂] ∧ FigEq z₁ Sc ∧ FigEq z₂ Sb := by
  obtain ⟨D, E, F, G, H, K, L, M, hsqBC, hsqAB, hsqAC, -, -, -, hdis, heq₁, heq₂⟩ :=
    prop_I_47_full hnc hright
  refine ⟨[B, D, E, C], [M, E, C, L], [L, B, D, M], ?_, hdis, ?_, ?_⟩
  · obtain ⟨s₁, s₂, s₃, -⟩ := id hsqBC
    exact ⟨B, D, E, C, rfl, hsqBC,
      segCong_flip_right (segCong_trans' (segCong_trans' s₁ s₂) s₃)⟩
  · exact figEq_trans heq₁ (figEq_sqOn (sqOn_of_square hsqAC) hSc (segCong_refl A C))
  · exact figEq_trans heq₂ (figEq_sqOn (sqOn_of_square hsqAB) hSb (segCong_refl A B))

/-- **Prop. 1.47 as a sum**, the form every carrier step below consumes. -/
theorem exists_sqOn_sumOf_of_isRight {A B C : P} (hnc : ¬ Collinear A B C)
    (hright : IsRight B A C) {Sb Sc : Fig P} (hSb : SqOn Sb A B) (hSc : SqOn Sc A C) :
    ∃ Z : Fig P, SqOn Z B C ∧ SumOf Z [Sc, Sb] := by
  obtain ⟨Z, z₁, z₂, hZsq, hdis, h₁, h₂⟩ := exists_sqOn_dissect_of_isRight hnc hright hSb hSc
  exact ⟨Z, hZsq, [z₁, z₂], hdis, h₁, h₂, trivial⟩

end Pythagoras

/-! ## §2  The perpendicular at a point of a line, cut off to a prescribed length -/

section Perp

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]

/--
AUXILIARY.  **The perpendicular at `A`, cut off on both sides to a prescribed length.**

`exists_perp_pair` (`BookI_43_46.lean:295`) with the length freed: there the two cut-offs are
made equal to `AB` itself, because Prop. 1.46 wants a square; Book II wants a perpendicular of
a length the enunciation names.  The straight-line the two points lie on is returned as well,
since every use below has to say that a third point lies on it.

Props. 1.11 and 1.3, exactly as in `exists_perp_pair`; the two cut-offs straddle `A`, which is
what `Btw E' A E` records.
-/
theorem exists_perp_pair_len {g : Line P} {A B X Y : P}
    (hAB : A ≠ B) (hAg : On A g) (hBg : On B g) (hXY : X ≠ Y) :
    ∃ (k : Line P) (E E' : P),
      On A k ∧ On E k ∧ On E' k ∧ ¬ On E g ∧ ¬ On E' g ∧ Btw E' A E ∧
      IsRight E A B ∧ IsRight E' A B ∧ SegCong A E X Y ∧ SegCong A E' X Y := by
  obtain ⟨F, hrF⟩ := prop_I_11 (Ne.symm' hAB) hBg hAg
  have hFg : ¬ On F g := fun hF => hrF.1 ⟨g, hBg, hAg, hF⟩
  have hAF : A ≠ F := fun he => hFg (by rw [← he]; exact hAg)
  obtain ⟨k, hAk, hFk⟩ := ElemPlane.post_1 hAF
  have hkg : ∀ Z : P, On Z k → Z ≠ A → ¬ On Z g := fun Z hZk hZA hZg =>
    hFg (by rw [← ElemPlane.line_unique hZA hZk hAk hZg hAg]; exact hFk)
  obtain ⟨E, hEray, hEA, hAEXY⟩ := segment_transfer hAF hXY
  obtain ⟨F', hFAF'⟩ := ElemPlane.btw_extend (Ne.symm' hAF)
  have hAF' : A ≠ F' := ne₂₃_of_btw hFAF'
  obtain ⟨E', hE'ray, hE'A, hAE'XY⟩ := segment_transfer hAF' hXY
  have hEk : On E k := on_of_onRay hEray hAF hAk hFk
  have hF'k : On F' k := on₃_of_btw hFAF' hFk hAk
  have hE'k : On E' k := on_of_onRay hE'ray hAF' hAk hF'k
  have hEg : ¬ On E g := hkg E hEk hEA
  have hE'g : ¬ On E' g := hkg E' hE'k hE'A
  have hFAE' : Btw F A E' := btw_of_onRay_extend hFAF' hE'ray hE'A
  have hE'AE : Btw E' A E :=
    btw_of_onRay_extend (ElemPlane.btw_symm hFAE') hEray hEA
  have hncBAE : ¬ Collinear B A E := not_collinear_of_off_line (Ne.symm' hAB) hBg hAg hEg
  have harm : AngCong F A B E A B := ElemAngleArm.arm hEray hEA
  have hrBAE : IsRight B A E :=
    isRight_congr hrF hncBAE (angCong_flip_right (angCong_flip_left (angCong_symm harm)))
  have hrEAB : IsRight E A B := isRight_flip hrBAE
  exact ⟨k, E, E', hAk, hEk, hE'k, hEg, hE'g, hE'AE, hrEAB,
    isRight_supp hrEAB (ElemPlane.btw_symm hE'AE), hAEXY, hAE'XY⟩

end Perp

/-! ## §3  The apex of the right isosceles triangle -/

section Core

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/--
**The geometric heart of II.9 and II.10.**

`AB` is cut in half at `C`, and `D` lies on the straight-line beyond `C` (`Btw A C D`),
distinct from `B`.  Then there are two points — `F`, on the perpendicular at `D`, with
`DF ≅ DB`, and `X'`, on the perpendicular at `C`, with `CX' ≅ CD` and standing on the side
the figure forces — such that the triangle `AX'F` is **right-angled at `X'` and isosceles**.

Euclid's `F` is where the perpendicular at `D` meets `EB` (`Book2.tex:674-711`); here it is
laid off directly, which is the same point — `DF ≅ DB` is his own step, by the half-right
angles at `B` — and saves the straight-lines `EA`, `EB`.  `X'` is the auxiliary point of
`books/book-ii/repair-v2/DISSECT_TRANSPORT.md` §4.2.

The demonstration is one congruence and one angle-sum.  `G` is where the parallel to `AB`
through `F` meets the perpendicular at `C`, so `CDFG` is a rectangle [Props. 1.28, 1.29,
1.34]; hence `GF ≅ CD ≅ CX'`, and `X'G ≅ CB ≅ CA` by C.N. 2 or C.N. 3 on the two
straight-lines according to where `D` falls.  So the triangles `ACX'` and `X'GF` are equal in
the right angles at `C` and at `G` [Prop. 1.4], which gives `X'A ≅ X'F` and `∠CAX' ≅ ∠GX'F`.
The straight-line `AF` crosses the perpendicular at `C` — `A` and `F` are on opposite sides of
it — at a point `N` which falls **between `C` and `G`**, because `N` lies strictly between the
two parallels `AB` and `GF`.  So `N` is on the ray `X'C`, the angle `∠AX'F` is the two angles
`∠AX'N`, `∠NX'F` together [Prop. 1.32's `AngSum`, C.N. 2 for angles], and those are `∠AX'C`
and `∠X'AC` — which are together the exterior angle of the triangle `ACX'` at `C`
[Prop. 1.32], a right angle [Post. 4].
-/
theorem exists_isoRight_apex {A B C D : P}
    (hbis : Bisects C A B) (hACD : Btw A C D) (hDB : D ≠ B) :
    ∃ F X' : P,
      IsRight F D A ∧ SegCong D F D B ∧ ¬ Collinear D F A ∧
      IsRight X' C A ∧ SegCong C X' C D ∧ ¬ Collinear C X' A ∧
      IsRight A X' F ∧ SegCong X' A X' F ∧ ¬ Collinear X' A F := by
  obtain ⟨hACB, hACCB⟩ := hbis
  have hAC : A ≠ C := ne₁₂_of_btw hACB
  have hCB : C ≠ B := ne₂₃_of_btw hACB
  have hCD : C ≠ D := ne₂₃_of_btw hACD
  have hAD : A ≠ D := ne₁₃_of_btw hACD
  have hDC : D ≠ C := Ne.symm' hCD
  have hDA : D ≠ A := Ne.symm' hAD
  have hCA : C ≠ A := Ne.symm' hAC
  have hBC : B ≠ C := Ne.symm' hCB
  obtain ⟨g, hAg, hCg⟩ := ElemPlane.post_1 hAC
  have hBg : On B g := on₃_of_btw hACB hAg hCg
  have hDg : On D g := on₃_of_btw hACD hAg hCg
  -- --------------------------------------------------------- `F`, and the two candidate `X`
  obtain ⟨n, F, -, hDn, hFn, -, hFg, -, -, hrFDA, -, hDFDB, -⟩ :=
    exists_perp_pair_len hDA hDg hAg hDB
  obtain ⟨m, X₁, X₂, hCm, hX₁m, hX₂m, hX₁g, hX₂g, hX₂CX₁, hrX₁CA, hrX₂CA, hCX₁CD,
    hCX₂CD⟩ := exists_perp_pair_len hCA hCg hAg hCD
  have hAF : A ≠ F := fun he => hFg (he ▸ hAg)
  have hX₁C : X₁ ≠ C := fun he => hX₁g (he ▸ hCg)
  have hncDAF : ¬ Collinear D A F := not_collinear_of_off_line hDA hDg hAg hFg
  have hncDFA : ¬ Collinear D F A := fun ⟨q, h1, h2, h3⟩ => hncDAF ⟨q, h1, h3, h2⟩
  -- --------------------------------------------------------- the two perpendiculars
  have hmg : m ≠ g := fun he => hX₁g (he ▸ hX₁m)
  have hng : n ≠ g := fun he => hFg (he ▸ hFn)
  have hDm : ¬ On D m := fun hx => hmg (ElemPlane.line_unique hCD hCm hx hCg hDg)
  have hCn : ¬ On C n := fun hx => hng (ElemPlane.line_unique hCD hx hDn hCg hDg)
  have hAm : ¬ On A m := fun hx => hmg (ElemPlane.line_unique hCA hCm hx hCg hAg)
  have hmn : m ≠ n := fun he => hCn (he ▸ hCm)
  have hrX₁CD : IsRight X₁ C D :=
    isRight_flip (isRight_along_line hAg hCg hDg hAC hDC hX₁g (isRight_flip hrX₁CA))
  have hrCDF : IsRight C D F :=
    isRight_along_line hAg hDg hCg hAD hCD hFg (isRight_flip hrFDA)
  have hpmn : Parallel m n :=
    parallel_of_two_right hmn hCg hDg hCm hX₁m hDn hFn hDm hCn hrX₁CD hrCDF
  have hFm : ¬ On F m := fun hx => hpmn.2 ⟨F, hx, hFn⟩
  -- --------------------------------------------------------- the parallel through `F`, and `G`
  obtain ⟨h', hFh, hphg⟩ := prop_I_31 hFg
  have hAh : ¬ On A h' := fun hx => hphg.2 ⟨A, hx, hAg⟩
  have hCh : ¬ On C h' := fun hx => hphg.2 ⟨C, hx, hCg⟩
  have hmh : m ≠ h' := fun he => hCh (he ▸ hCm)
  have hnpmh : ¬ Parallel m h' := fun hp => (prop_I_30' hp (parallel_symm hphg) hmg).2 ⟨C, hCm, hCg⟩
  obtain ⟨G, hGm, hGh⟩ := lines_meet_of_not_parallel hmh hnpmh
  have hGg : ¬ On G g := fun hx => hphg.2 ⟨G, hGh, hx⟩
  have hGC : G ≠ C := fun he => hCh (he ▸ hGh)
  have hCG : C ≠ G := Ne.symm' hGC
  -- --------------------------------------------------------- `CDFG` is a rectangle
  have hrGCD : IsRight G C D := isRight_along_line hX₁m hCm hGm hX₁C hGC hDm hrX₁CD
  obtain ⟨hCDGF, hDFCG, -, -, -, hrFGC⟩ :=
    rect_of_parallelogram_right (parallel_symm hphg) hpmn hCg hDg hGh hFh hCm hGm hDn hFn
      hrGCD
  have hCGDB : SegCong C G D B := segCong_trans' (segCong_symm hDFCG) hDFDB
  -- --------------------------------------------------------- the crossing point `N`
  have hsepAF : Sep m A F :=
    sep_of_sep_of_sameSide (sep_of_btw hCm hAm hDm hACD) (sameSide_of_parallel hpmn hDn hFn)
  obtain ⟨N, hNm, hANF⟩ := hsepAF.2.2
  obtain ⟨q, hAq, hNq, hFq⟩ := ElemPlane.btw_collinear hANF
  have hAN : A ≠ N := ne₁₂_of_btw hANF
  have hNF : N ≠ F := ne₂₃_of_btw hANF
  have hNg : ¬ On N g := fun hx => hFg (ElemPlane.line_unique hAN hAq hNq hAg hx ▸ hFq)
  have hNh : ¬ On N h' := fun hx => hAh (ElemPlane.line_unique hNF hNq hFq hx hFh ▸ hAq)
  have hNC : N ≠ C := fun he => hNg (he ▸ hCg)
  have hNG : N ≠ G := fun he => hNh (he ▸ hGh)
  have hssNG : SameSide g N G :=
    sameSide_trans (sameSide_of_btw_end (ElemPlane.btw_symm hANF) hAg hFg)
      (sameSide_of_parallel (parallel_symm hphg) hFh hGh)
  have hssNC : SameSide h' N C :=
    sameSide_trans (sameSide_of_btw_end hANF hFh hAh) (sameSide_of_parallel hphg hAg hCg)
  have hCNG : Btw C N G := by
    rcases ElemPlane.btw_total hCm hNm hGm (Ne.symm' hNC) hNG hCG with hb | hb | hb
    · exact hb
    · exact absurd ⟨C, hCg, hb⟩ hssNG.2.2
    · exact absurd ⟨G, hGh, ElemPlane.btw_symm hb⟩ hssNC.2.2
  -- --------------------------------------------------------- choosing `X'`
  have hCBCA : SegCong C B C A := segCong_flip_right (segCong_symm hACCB)
  have hrayCDB : OnRay C D B := onRay_of_btw_of_btw hACD hACB
  obtain ⟨X', hX'm, hX'g, hrX'CA, hCX'CD, hX'GCA, hord⟩ :
      ∃ X' : P, On X' m ∧ ¬ On X' g ∧ IsRight X' C A ∧ SegCong C X' C D ∧
        SegCong X' G C A ∧ (Btw X' C G ∨ Btw X' G C) := by
    rcases btw_or_btw_of_onRay hCD (onRay_self C D) hrayCDB hDC hBC hDB with hb | hb
    · -- `D` falls inside `CB`:  `X'` is separated from `G` by `AB`
      obtain ⟨X', hX'm, hX'g, hrX'CA, hCX'CD, hsep⟩ :
          ∃ X' : P, On X' m ∧ ¬ On X' g ∧ IsRight X' C A ∧ SegCong C X' C D ∧
            Sep g X' G := by
        rcases sameSide_or_sep hX₁g hGg with hs | hsep
        · exact ⟨X₂, hX₂m, hX₂g, hrX₂CA, hCX₂CD,
            sep_of_sep_of_sameSide (sep_of_btw hCg hX₂g hX₁g hX₂CX₁) hs⟩
        · exact ⟨X₁, hX₁m, hX₁g, hrX₁CA, hCX₁CD, hsep⟩
      have hbtw : Btw X' C G := btw_of_sep_along_line hmg hCm hCg hX'm hGm hsep
      exact ⟨X', hX'm, hX'g, hrX'CA, hCX'CD,
        segCong_trans'
          (ElemPlane.cn2_seg hbtw hb (segCong_flip_left hCX'CD) hCGDB) hCBCA,
        Or.inl hbtw⟩
    · -- `D` falls beyond `B`:  `X'` is on the same side as `G`, and farther from `C`
      obtain ⟨X', hX'm, hX'g, hrX'CA, hCX'CD, hss⟩ :
          ∃ X' : P, On X' m ∧ ¬ On X' g ∧ IsRight X' C A ∧ SegCong C X' C D ∧
            SameSide g X' G := by
        rcases sameSide_or_sep hX₁g hGg with hs | hsep
        · exact ⟨X₁, hX₁m, hX₁g, hrX₁CA, hCX₁CD, hs⟩
        · exact ⟨X₂, hX₂m, hX₂g, hrX₂CA, hCX₂CD,
            sameSide_of_sep_sep
              (sep_of_btw hCg hX₁g hX₂g (ElemPlane.btw_symm hX₂CX₁)) hsep⟩
      have hX'C : X' ≠ C := fun he => hX'g (he ▸ hCg)
      have hCX' : C ≠ X' := Ne.symm' hX'C
      have hlt : SegLt C G C X' :=
        segLt_congr_right hCX'
          (segLt_congr_left (segCong_symm hCGDB)
            ⟨B, ElemPlane.btw_symm hb, segCong_refl D B⟩)
          (segCong_trans' (ElemPlane.segCong_rev D C) (segCong_symm hCX'CD))
      have hX'G : X' ≠ G := by
        rintro rfl
        obtain ⟨E₀, hE₀, hE₀c⟩ := hlt
        exact not_segCong_of_btw hE₀ (segCong_symm hE₀c)
      have hbtw : Btw X' G C := by
        rcases ElemPlane.btw_total hX'm hCm hGm hX'C hCG hX'G with hb' | hb' | hb'
        · exact absurd ⟨C, hCg, hb'⟩ hss.2.2
        · exfalso
          obtain ⟨E₀, hE₀, hE₀c⟩ := hlt
          exact ElemPlane.seg_asymm hE₀ hE₀c hb' (segCong_refl C X')
        · exact hb'
      refine ⟨X', hX'm, hX'g, hrX'CA, hCX'CD, ?_, Or.inr hbtw⟩
      have hsub : SegCong G X' B C :=
        ElemPlane.cn3_seg (ElemPlane.btw_symm hbtw) (ElemPlane.btw_symm hb) hCGDB
          (segCong_trans' hCX'CD (ElemPlane.segCong_rev C D))
      exact segCong_trans' (segCong_flip_right (segCong_flip_left hsub)) hCBCA
  -- --------------------------------------------------------- `N` is on the ray `X'C`
  have hX'C : X' ≠ C := fun he => hX'g (he ▸ hCg)
  have hX'G : X' ≠ G := by
    rcases hord with hb | hb
    · exact ne₁₃_of_btw hb
    · exact ne₁₂_of_btw hb
  obtain ⟨hrayN, hrayNG, hX'N⟩ : OnRay X' C N ∧ OnRay X' G N ∧ X' ≠ N := by
    rcases hord with hb | hb
    · have h1 : Btw X' C N :=
        ElemPlane.btw_symm (btw_inner (ElemPlane.btw_symm hCNG) (ElemPlane.btw_symm hb))
      have h2 : Btw X' N G :=
        ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm hCNG) (ElemPlane.btw_symm hb))
      exact ⟨onRay_of_btw h1, onRay_of_btw_mid h2, ne₁₃_of_btw h1⟩
    · have h1 : Btw X' N C :=
        ElemPlane.btw_symm (btw_outer hCNG (ElemPlane.btw_symm hb))
      have h2 : Btw X' G N :=
        ElemPlane.btw_symm (btw_inner hCNG (ElemPlane.btw_symm hb))
      exact ⟨onRay_of_btw_mid h1, onRay_of_btw h2, ne₁₂_of_btw h1⟩
  have hNX' : N ≠ X' := Ne.symm' hX'N
  -- --------------------------------------------------------- the triangle `AX'F` is genuine
  have hncAX'F : ¬ Collinear A X' F := by
    rintro ⟨r, hAr, hX'r, hFr⟩
    have hNr : On N r := ElemPlane.line_unique hAF hAq hFq hAr hFr ▸ hNq
    exact hAm (ElemPlane.line_unique hNX' hNr hX'r hNm hX'm ▸ hAr)
  have hncAFX' : ¬ Collinear A F X' := fun ⟨r, h1, h2, h3⟩ => hncAX'F ⟨r, h1, h3, h2⟩
  have hncX'AF : ¬ Collinear X' A F := fun ⟨r, h1, h2, h3⟩ => hncAX'F ⟨r, h2, h1, h3⟩
  have hncCAX' : ¬ Collinear C A X' := not_collinear_of_off_line hCA hCg hAg hX'g
  have hncCX'A : ¬ Collinear C X' A := fun ⟨r, h1, h2, h3⟩ => hncCAX' ⟨r, h1, h3, h2⟩
  have hncX'AC : ¬ Collinear X' A C := fun ⟨r, h1, h2, h3⟩ => hncCAX' ⟨r, h3, h2, h1⟩
  -- --------------------------------------------------------- Prop. 1.4 on `ACX'` and `X'GF`
  have hrX'GF : IsRight X' G F :=
    isRight_along_line hCm hGm hX'm hCG hX'G hFm (isRight_flip hrFGC)
  have hncGX'F : ¬ Collinear G X' F :=
    fun ⟨r, h1, h2, h3⟩ => hrX'GF.1 ⟨r, h2, h1, h3⟩
  obtain ⟨hAX'X'F, hangCAX', -⟩ :=
    prop_I_4 hncCAX' hncGX'F
      (segCong_flip_right (segCong_symm hX'GCA))
      (segCong_trans' hCX'CD hCDGF)
      (ElemAngles.post_4 (isRight_flip hrX'CA) hrX'GF)
  -- --------------------------------------------------------- the two angle-sums
  have hsum1 : AngSum A X' N N X' F A X' F :=
    ⟨N, interiorAngle_symm (interiorAngle_of_btw hncAFX' hANF),
      angCong_refl A X' N, angCong_refl N X' F⟩
  have hsum2 : AngSum A X' C X' A C X' C B := prop_I_32_exterior hncX'AC hACB
  have hangAN : AngCong A X' N A X' C :=
    angCong_trans' (ElemPlane.angCong_rev A X' N)
      (angCong_trans' (angCong_symm (ElemAngleArm.arm hrayN hNX'))
        (ElemPlane.angCong_rev C X' A))
  have hangNF : AngCong N X' F X' A C :=
    angCong_trans' (angCong_symm (ElemAngleArm.arm hrayNG hNX'))
      (angCong_trans' (angCong_symm hangCAX') (ElemPlane.angCong_rev C A X'))
  have hrX'CB : IsRight X' C B :=
    isRight_flip (isRight_supp (isRight_flip hrX'CA) hACB)
  have hrAX'F : IsRight A X' F :=
    isRight_congr hrX'CB hncAX'F
      (NeutralAngleCN.angSumCongr_neutral hsum1 hsum2 hangAN hangNF)
  exact ⟨F, X', hrFDA, hDFDB, hncDFA, hrX'CA, hCX'CD, hncCX'A, hrAX'F,
    segCong_flip_left hAX'X'F, hncX'AF⟩

end Core

/-! ## §4  The doubled carrier, and Props. II.9 and II.10 -/

section Carrier

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/--
**The carrier II.9 and II.10 compare against, with its two dissections.**

Under the hypotheses of the two propositions in their common shape — `AB` cut in half at `C`,
`D` beyond `C` on the straight-line, `D ≠ B` — there is a figure `Z` (Euclid's square on `AF`)
which

* divides into two parts `z₁`, `z₂`, **each equal to one and the same realized sum `Q` of the
  square on `AC` and the square on `CD`** — that is the square on `AX'`, by Prop. 1.47 on the
  triangle `ACX'`; and
* is equal to a figure that divides into parts equal to the square on `AD` and the square on
  `DB` — by Prop. 1.47 on the triangle `ADF`, `DF ≅ DB`.

Both orderings of that last pair are supplied, because II.9 is applied to whichever of `A`,
`B` lies on the far side of `C` from `D`, and the two summands change places with them.

Nothing is dissected twice and nothing is carried across `FigEq`: this is exactly the data
`eqSum_of_double_carrier` (`DissectTransport.lean`) asks for, and the reason II.9 and II.10
are Route β's provable pair (`DISSECT_TRANSPORT.md` §4.2).
-/
theorem exists_double_carrier {A B C D : P}
    (hbis : Bisects C A B) (hACD : Btw A C D) (hDB : D ≠ B)
    {T₁ T₂ Sa Sb : Fig P}
    (hT₁ : SqOn T₁ A C) (hT₂ : SqOn T₂ C D) (hSa : SqOn Sa A D) (hSb : SqOn Sb D B) :
    ∃ Z z₁ z₂ Q Y Y' : Fig P,
      Dissect Z [z₁, z₂] ∧ FigEq z₁ Q ∧ FigEq z₂ Q ∧ SumOf Q [T₁, T₂] ∧
      SumOf Y [Sa, Sb] ∧ FigEq Y Z ∧ SumOf Y' [Sb, Sa] ∧ FigEq Y' Z := by
  obtain ⟨F, X', hrFDA, hDFDB, hncDFA, hrX'CA, hCX'CD, hncCX'A, hrAX'F, hX'AX'F, hncX'AF⟩ :=
    exists_isoRight_apex hbis hACD hDB
  have hncDAF : ¬ Collinear D A F := fun ⟨r, h1, h2, h3⟩ => hncDFA ⟨r, h1, h3, h2⟩
  have hncX'FA : ¬ Collinear X' F A := fun ⟨r, h1, h2, h3⟩ => hncX'AF ⟨r, h1, h3, h2⟩
  -- the realized sum of the two right-hand squares:  Prop. 1.47 on `ACX'`
  obtain ⟨Q, hQsq, hQsum⟩ :=
    exists_sqOn_sumOf_of_isRight hncCX'A hrX'CA (sqOn_congr hT₂ (segCong_symm hCX'CD))
      (sqOn_flip hT₁)
  -- the carrier and its halving:  Prop. 1.47 on `AX'F`
  obtain ⟨Z, z₁, z₂, hZsq, hZdis, hz₁, hz₂⟩ :=
    exists_sqOn_dissect_of_isRight hncX'FA (isRight_flip hrAX'F)
      (sqOn_congr hQsq hX'AX'F) hQsq
  -- the two readings of the left-hand sum:  Prop. 1.47 on `ADF`
  obtain ⟨Y, hYsq, hYsum⟩ :=
    exists_sqOn_sumOf_of_isRight hncDFA hrFDA (sqOn_congr hSb (segCong_symm hDFDB))
      (sqOn_flip hSa)
  obtain ⟨Y', hY'sq, hY'sum⟩ :=
    exists_sqOn_sumOf_of_isRight hncDAF (isRight_flip hrFDA) (sqOn_flip hSa)
      (sqOn_congr hSb (segCong_symm hDFDB))
  exact ⟨Z, z₁, z₂, Q, Y, Y', hZdis, hz₁, hz₂, hQsum, hYsum,
    figEq_sqOn hYsq hZsq (segCong_refl F A), hY'sum,
    figEq_sqOn hY'sq hZsq (ElemPlane.segCong_rev A F)⟩

/--
**Proposition II.9**, statement verbatim, proved at the class base Prop. 1.47 consumes.

> If a straight-line is cut into equal and unequal (pieces, then) the (sum of the) squares on
> the unequal pieces of the whole (straight-line) is double the (sum of the) square on half
> (the straight-line) and (the square) on the (difference) between the (equal and unequal)
> pieces.  (`vendor/fitzpatrick/Book02/Book2.tex:665-668`)

The construction stands on whichever of `A`, `B` lies on the far side of `C` from `D`; that
is the one choice that makes `X'` fall the same way in both placements of `D`, and it is why
the carrier lemma supplies both orderings of `[Sa, Sb]`.
-/
theorem prop_II_9_construction
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A D B) (hDC : D ≠ C)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂]) :
    ∀ W : Fig P, SumOf W [V, V] → FigEq U W := by
  obtain ⟨hACB, hACCB⟩ := id hC
  have hAB : A ≠ B := ne₁₃_of_btw hACB
  have hDA : D ≠ A := Ne.symm' (ne₁₂_of_btw hD)
  have hCA : C ≠ A := Ne.symm' (ne₁₂_of_btw hACB)
  rcases btw_or_btw_of_onRay hAB (onRay_of_btw_mid hD) (onRay_of_btw_mid hACB) hDA hCA hDC
    with hb | hb
  · -- `D` falls between `A` and `C`:  the construction stands on `B`
    have hbis' : Bisects C B A :=
      ⟨ElemPlane.btw_symm hACB,
        segCong_flip_right (segCong_flip_left (segCong_symm hACCB))⟩
    have hBCD : Btw B C D := ElemPlane.btw_symm (btw_inner hb hACB)
    obtain ⟨Z, z₁, z₂, Q, -, Y', hZdis, hz₁, hz₂, hQsum, -, -, hY'sum, hY'Z⟩ :=
      exists_double_carrier hbis' hBCD (Ne.symm' (ne₁₂_of_btw hD))
        (sqOn_congr hT₁ (segCong_flip_right hACCB)) hT₂ (sqOn_flip hS₂) (sqOn_flip hS₁)
    exact eqSum_of_double_carrier
      (figEq_trans (figEq_of_sumOf_sumOf hU hY'sum) hY'Z) hZdis ⟨Q, hz₁, hQsum⟩
      ⟨Q, hz₂, hQsum⟩ hV
  · -- `D` falls between `C` and `B`:  the construction stands on `A`
    obtain ⟨Z, z₁, z₂, Q, Y, -, hZdis, hz₁, hz₂, hQsum, hYsum, hYZ, -, -⟩ :=
      exists_double_carrier hC hb (ne₂₃_of_btw hD) hT₁ hT₂ hS₁ hS₂
    exact eqSum_of_double_carrier
      (figEq_trans (figEq_of_sumOf_sumOf hU hYsum) hYZ) hZdis ⟨Q, hz₁, hQsum⟩
      ⟨Q, hz₂, hQsum⟩ hV

/--
**Proposition II.10**, statement verbatim, proved at the class base Prop. 1.47 consumes.

> If a straight-line is cut in half, and any straight-line added to it straight-on, (then) the
> sum of the square on the whole (straight-line) with the (straight-line) having been added,
> and the (square) on the (straight-line) having been added, is double the (sum of the square)
> on half (the straight-line), and the square described on the sum of half (the straight-line)
> and (straight-line) having been added, as on one (complete straight-line).
> (`vendor/fitzpatrick/Book02/Book2.tex:771-776`)

The addition puts `D` beyond `B`, so `A` is always the far endpoint and no case split arises;
the same carrier serves.  Euclid's own demonstration is the only place in Book II that appeals
to Post. 5 (`Book2.tex:791`), and `[ElemParallel P]` is bound below.
-/
theorem prop_II_10_construction
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A B D)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂]) :
    ∀ W : Fig P, SumOf W [V, V] → FigEq U W := by
  obtain ⟨Z, z₁, z₂, Q, Y, -, hZdis, hz₁, hz₂, hQsum, hYsum, hYZ, -, -⟩ :=
    exists_double_carrier hC (btw_outer hC.1 hD) (Ne.symm' (ne₂₃_of_btw hD)) hT₁ hT₂ hS₁ hS₂
  exact eqSum_of_double_carrier
    (figEq_trans (figEq_of_sumOf_sumOf hU hYsum) hYZ) hZdis ⟨Q, hz₁, hQsum⟩
    ⟨Q, hz₂, hQsum⟩ hV

end Carrier

/-! ## §5  NEGATIVE CONTROLS — the same proof does not typecheck at the two earlier bases

**B_wd** — `[ElemDim] [ElemSAS] [ElemAngles] [ElemArea]` — is the base `prop_II_9` and
`prop_II_10` bind.  The first control offers `prop_II_9_construction` there; instance
synthesis fails, and it fails for its own stated reason: Prop. 1.11's and Prop. 1.3's
`[ElemCircleRay]`, the class that produces the points `X'` and `F` at all.  **Both controls
must stay green**: they are what makes the widening a measurement rather than a convenience.

The second control is the sharper one.  It offers `prop_II_10_construction` at
**II.1–II.8's** base — B_wd together with `[ElemCircleRay] [ElemCircleCircle] [ElemAngleArm]
[ElemAngleCN5] [ElemParallel]`, the list those eight propositions carry — where every
construction class is present and only Prop. 1.47's own `[ElemAreaHalves]` is missing.  That
is the one class which separates II.9 and II.10 from their predecessors, and naming it is the
point of the control.
-/

section NegativeControls

section AtBwd

variable [ElemDim P] [ElemSAS P] [ElemAngles P] [ElemArea P]

/-- error: failed to synthesize instance of type class
  ElemCircleRay P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A D B) (hDC : D ≠ C)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂]) :
    ∀ W : Fig P, SumOf W [V, V] → FigEq U W :=
  prop_II_9_construction A B C D hC hD hDC S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV

end AtBwd

section AtBookIIEight

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]

/-- error: failed to synthesize instance of type class
  ElemAreaHalves P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A B D)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂]) :
    ∀ W : Fig P, SumOf W [V, V] → FigEq U W :=
  prop_II_10_construction A B C D hC hD S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV

end AtBookIIEight

end NegativeControls

/-! ## §6  Audit — every theorem above closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.figEq_sqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms figEq_sqOn

/-- info: 'Elements.exists_sqOn_dissect_of_isRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_sqOn_dissect_of_isRight

/-- info: 'Elements.exists_sqOn_sumOf_of_isRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_sqOn_sumOf_of_isRight

/-- info: 'Elements.exists_perp_pair_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_perp_pair_len

/-- info: 'Elements.exists_isoRight_apex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_isoRight_apex

/-- info: 'Elements.exists_double_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_double_carrier

/-- info: 'Elements.prop_II_9_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_9_construction

/-- info: 'Elements.prop_II_10_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_10_construction

end Elements
