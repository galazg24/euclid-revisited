module

public import Elements.BookII.RectGrid
public import Elements.BookII.DoubledGrid
public import Elements.BookII.ComposedSums
public import Elements.BookII.ProducedPoint
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.8

> If a straight-line is cut at random, (then) four times the rectangle contained by the whole
> (straight-line), and one of the pieces (of the straight-line), plus the square on the remaining
> piece, is equal to the square described on the whole and the former piece, as on one (complete
> straight-line).
> (`vendor/fitzpatrick/Book02/Book2.tex:565-568`)

Euclid's specimen (`Book2.tex:570-572`) names the whole `AB`, the cut point `C`, the chosen piece
`BC`, the remaining piece `AC`, and — after producing `BD` beyond `B` equal to `CB`
(`Book2.tex:574-575`) — the square `AEFD` on `AD` (`Book2.tex:575-576`). The binder names below
follow it: `A B` is the whole, `C` the cut point, `D` the produced endpoint.

**Row 1 (hypothesis) — the straight-line is cut at random, at a point between its endpoints,
into two pieces that together compose it.** `hcut : CutInto A B [C]` is the Book II word for
"let `AB` be cut, at random, at `C`"; it unfolds to `Btw A C B ∧ C ≠ B`, so `C` lies strictly
between the endpoints — the betweenness the register requires for the eightfold decomposition
of the gnomon `STU` (`Book2.tex:601-604`) — and the two pieces
`cutPieces A B [C] = [(A, C), (C, B)]` are adjacent and exhaust `AB`. `C` is otherwise
unconstrained: "at random".

**Row 2 (conclusion) — four times the rectangle on the whole and the chosen piece, plus the
square on the remaining piece, equals the square standing on the whole-and-piece: at the
granularity of Euclid's nine cells (the refined-sum idiom, `B2-RR05`, author ruling
2026-09-12).** Per idiom rule 1 the rectangle contained by `AB` and `BC` is not a term but the
∀-quantified figure `R` with `hR : RectOn R A B B C`, the square on the remaining piece `AC` is
`Q` with `hQ : SqOn Q A C`, and the square of the right-hand side is `S` with `hS : SqOn S A D`.
Euclid's figure — the square `AEFD` with *"the (rest of the) figure drawn double"*
(`Book2.tex:576-577`), two parallels to `AE` through `C` and `B` and two parallels to `AD` —
has nine cells, and his demonstration names every one: *the four (squares) DK, CK, GR, and RN*,
each equal to `CK` (`Book2.tex:588-597`), and `CK` is the square on `CB` (`BK = BD = CB`); *the
four (rectangles) AG, MQ, QL, and RF*, each equal to `AG` (`Book2.tex:597-604`), and `AG` is
contained by `AC` and `CG = BK = CB`; and `OH`, *"which is equal to the square on AC"*
(`Book2.tex:609-610`). The eight comprise the gnomon `STU`; the gnomon with `OH` is the whole
square (`Book2.tex:611-613`). The rectangle `AK`, which *is* `R` (*"AK is the (rectangle
contained) by AB and BD, for BK (is) equal to BD"*, `Book2.tex:606-607`), is `AG` with `CK`. The
two cell classes that are not designations of the enunciation are received as ∀-quantified
designated figures, `hX : RectOn X A C C B` (the class of the four rectangles) and
`hY : SqOn Y C B` (the class of the four squares), and the conclusion is the conjunction

* `SumOf S [X, Y, Y, X, Y, Y, Q, X, X]` — the square on `AD` is its nine cells, in the order
  the drawn figure realizes them by the two parallels to `AE` first (through `B`, then through
  `C`) and then, in each of the three columns, the two parallels to `AD` read from the top:
  `RF, KD, RN`; `QL, CK, GR`; `OH, AG, MQ` — four rectangles `X`, four squares `Y`, and `OH`.
  *(Superseded text, kept for the record: until 2026-09-16 this bullet read "row by row from
  the side `AD`: `AG, CK, KD`; `MQ, GR, RN`; `OH, QL, RF` — the order the drawn grid realizes by
  the two parallels to `AD` first and the two parallels to `AE` within each row". That
  described neither the proof then shipped — `prop_II_8_construction`, whose three columns are
  cut independently and are staggered whenever `AC ≠ CB` — nor a chord tree of Euclid's grid
  in that leaf order; finding `B2-V2-PRIMARY-F001`. The list itself is unchanged.)*
* `SumOf R [X, Y]` — the rectangle contained by `AB` and `BC` is `AG` with `CK`
  (`Book2.tex:606-607`), stated of the ∀-quantified `R` as its own dissection, `R` being a
  `RectOn` representative (`DISCLOSED_DEVIATIONS.md`, entry 2's boundary).

"Four times" is carried as Euclid carries it — *"the four (taken together) are quadruple
(square) CK"*, *"the four (taken together) are quadruple (rectangle) AG"*, *"the eight …
are quadruple (rectangle) AK"* (`Book2.tex:594-606`) — by four occurrences of `X` and four of
`Y` in the list, two copies of `R`'s refinement `[X, Y]` and two more distributed by the grid;
the numeral is visible as the count. The enunciation's equation `4 R + Q = S` is the identity of
the cell multisets; it is *not* additionally stated as a comparison of carriers, because that
comparison is exactly what needs dissection transport, which `[ElemArea P]` does not have
(`books/book-ii/repair-v2/DISSECT_TRANSPORT.md`).

**Row 3 (conclusion) — "as on one (complete straight-line)".** This clause is `Btw A B D`
together with `SegCong B D B C`, which is exactly what the proof pays for it: "let `BD` be
produced in a straight-line [with the straight-line `AB`], and let `BD` be made equal to `CB`"
(`Book2.tex:574-575`), transferred back at the end by "And `BD` (is) equal to `BC`"
(`Book2.tex:614`). `Btw A B D` places `D` beyond `B` on the line `AB` produced — the
collinearity the register insists on — and `SegCong B D B C` makes the produced part equal to
the chosen piece, so `AD` *is* the whole and the piece laid straight-on. The square of the
right-hand side then stands on that single straight-line, `SqOn S A D`, and on no substituted
one.

**The two clauses are `produced`, not received (`B2-RR04`, finding `B2-REC-F023`).** Euclid
does not suppose `D`; he makes it, by Post. 2 and Prop. 1.3. Until this repair `prop_II_8`
**bound** `(D : P) (hD : Btw A B D) (hBD : SegCong B D B C)` and asserted nothing about their
being satisfiable — measured at commit `132d936`, `PII_08.lean:123-125`. It now asserts, as its
**first conjunct**, `∃ D, Btw A B D ∧ SegCong B D B C`, discharged by
`Elements.BookII.exists_produced_beyond` (`ProducedPoint.lean`) from the cut alone; the old
statement is the second conjunct, verbatim, with `D` and its two clauses moved inside the `∀`.
This is `prop_II_12`'s shape and `PerpFoot.lean`'s precedent (`RR04_CONSTRUCTED_FEET.md` §3),
applied at the one place `B2-RR04` named and the perpendicular-foot stream did not reach. The
producer's base — `[ElemPlane] [ElemDim] [ElemCircleRay] [ElemCircleCircle]` — is contained in
the base below, so unlike II.12 **no binder changes** (measured at commit `e75d03a`;
`RR02_BOUND_BASES.tsv`'s II.8 row is unamended and its pinned base still holds).

Following the II.4–II.8 block decision, each row carries exactly the requirements its
`adjudication` names and no stronger clause said under the other hypotheses. Two consequences
of that, argued here so a C4/C6 reviewer need not reconstruct them:

* `S` is still a ∀-binder, and so is `D` *inside the second conjunct*. This is the
  idiom-rule-1/rule-2 shape, not a hoisted conclusion (C4): the second conjunct asserts the
  equality for *every* `D` beyond `B` with `BD ≡ BC` and every square on `AD`, which is the
  stronger reading. What the first conjunct adds is the existence of the **point** `D`, which
  is Post. 2 and Prop. 1.3 — decision D7 rejects the ∃-**carrier** form, the one quantifying a
  `Fig` (`COMPLETENESS-CRITERION.md:649`), and says nothing against producing a point; `S` is
  therefore left ∀-quantified and no square is asserted to exist here. Non-vacuity of the
  figure binders is still discharged by C15-II's witness at ℂ, not by strengthening the
  statement. *(Superseded text, kept for the record: until this repair this bullet read
  "`D` and `S` are received as ∀-binders … it asserts the existence of none of them. Existence
  is Prop. I.3 and I.46, which Euclid invokes in the* proof*." That defence is what
  `B2-REC-F023` rejected.)*
* The nine-cell grid on `AD` appears as the *conclusion's* cell list and nowhere as a
  hypothesis. The only configuration received is the cut `CutInto A B [C]`, the produced point
  `D`, and the designated figures standing on those points; supplying the grid would be a
  decisive supplied configuration (C6). The grid is *constructed* from those inputs alone —
  `Elements.exists_doubledGrid_of_sqOn` (`Elements/BookII/DoubledGrid.lean`) draws Euclid's
  figure double on the ∀-supplied square `S`.

**What changed, and why.** Until 2026-09-12 the conclusion was `SumOf S [K, Q]` with `K` a
∀-quantified carrier constrained by `hK : NTimes 4 K R`: a **two-part** dissection of the
exhibited square with a part equal to an arbitrary quadruple of `R`. Euclid never realizes
`4 R` as one part of `AEFD` — only as the gnomon `STU`, an L-shaped figure that can never be a
`Dissect` part (decision D2) — so the old shape was certifiable only by strips applied to a
side, the route `B2-RR05` forbids; and the M1 countermodel witness recorded for this proposition
(`COUNTERMODELS.tsv`, II.8: `K = K(8,1)`) addressed a binder that no longer exists. Old and new
are incomparable at `[ElemArea P]` by the same mechanism as II.4's
(`RR05_ShapeIncomparability.lean`, entry 5). Idiom rule 3's "never a repeated summand" is
amended by the author (`STATEMENT-IDIOM.md` §3, 2026-09-12); `NTimes 4`, which V9 keeps for
"a factor of exactly four", is no longer where this proposition's four lives. The nine-cell
grid — Euclid's *"let the (rest of the) figure be drawn double"* (`Book2.tex:576-577`): the
II.4 diagonal grid on the one diagonal `ED` at both side points `C` and `B`, with the two
Prop.-1.43 complement pairs in `CP` and `ML` and the gnomon `STU` — is constructed in
`Elements/BookII/DoubledGrid.lean` (`exists_doubledGrid`, added 2026-09-16 under finding
`B2-V2-PRIMARY-F001` / design `B2-V2-PR01`), and the first conjunct below is proved on it by
`ii8_cells_of_sqOn`. *(Superseded text, kept for the record: until that commit this sentence
read "The nine-cell grid is not yet constructed in the tree … constructing it is `B2-RR08`'s,
not a statement matter", and `B2-RR08` closed with the staggered strips of
`prop_II_8_construction` instead.)*

**Instance base (`B2-RR02`, amended 2026-09-12 under the `B2-RR05` conclusion repair).**
`[ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
[ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]` is verbatim the binder list of `prop_I_46`
(`Elements/BookI_43_46.lean:354`), plus `[ElemArea P]` for `SumOf`: the base at which a square
is described and a diagonal grid on it is constructed and its cells identified
(`Elements/BookII/GridOnSquare.lean`; the nine-cell figure is two such grids), ruling S5.
`[ElemSAS P]` still carries the well-definedness weight (`figEq_rect`). **`[ElemParallel P]` is
now bound**: Euclid's demonstration draws the figure with Prop. 1.31 and identifies its cells by
Props. 1.34, 1.36 and 1.43 (`Book2.tex:580-604`), so no conclusion at this figure is provable
without Postulate 5; the spread of Postulate-5 consumption to II.4–II.8 is recorded in
`DISCLOSED_DEVIATIONS.md` entry 5 and `RR02_BOUND_BASES.tsv`. No new class: every class named
has a ℂ instance in `elements-model/`.
**Amendment, 2026-09-13 (`B2-RR25`, the dissection-transport programme).**  The conclusion
gains a further conjunct: Euclid's composed clause as the enunciation states it, register
line 28 of `books/book-ii/census/REQUIRED_SOURCE_CLAUSES.tsv` — `∀ K, NTimes 4 K R → SumOf S [K, Q]`, four times the rectangle contained by the whole and the chosen piece together with the square on the remaining piece equal to the square on the whole and the former piece as on one straight-line (`Book2.tex:565-568`).  The cell-granular
conjuncts are byte-identical to `ecc14f7`'s and remain the statement's spatial content;
nothing is removed, no list is permuted.  The composed clause is proved by
`Elements.BookII.prop_II_8_composed` (`Elements/BookII/ComposedSums.lean`) through the transport principle
of `Elements/BookII/RectTransport.lean` (`sumOf_rectOn_of_figEq`): the exhibited square is cut
along its own side at the points the cells' measures lay off [Props. 1.44, 1.3, II.1], so the
dissection is of the square itself — **application of areas is used as machinery, and is said
to be**.  That route consumes `[ElemAreaCN5 P]` (uniqueness of the measure, C.N. 5 for figures) and `[ElemAreaHalves P]` (Prop. 1.44), which the canonical
now binds: a **design change measured, not designed** — the two pinned instance-synthesis
controls in `ComposedSums.lean` §3 and `RectTransport.lean` §6 name the missing class at the
former base — recorded in `books/book-ii/repair-v2/RR02_BOUND_BASES.tsv` (row II.8) and in
`books/book-ii/repair-v2/RR25_TRANSPORT_PROGRAMME.md`.  No new class: every class named has a
ℂ instance in `elements-model/`.
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.8"]
theorem prop_II_8 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    [ElemAreaCN5 P] [ElemAreaHalves P]
    (A B C : P)
    (hcut : CutInto A B [C]) :
    (∃ D : P, Btw A B D ∧ SegCong B D B C) ∧
    ∀ D : P, Btw A B D → SegCong B D B C →
      ∀ R : Fig P, RectOn R A B B C →
      ∀ Q : Fig P, SqOn Q A C →
      ∀ S : Fig P, SqOn S A D →
      ∀ X : Fig P, RectOn X A C C B →
      ∀ Y : Fig P, SqOn Y C B →
      SumOf S [X, Y, Y, X, Y, Y, Q, X, X] ∧ SumOf R [X, Y] ∧
      ∀ K : Fig P, NTimes 4 K R → SumOf S [K, Q] := by
  refine ⟨BookII.exists_produced_beyond hcut, ?_⟩
  intro D hD hBD R hR Q hQ S hS X hX Y hY
  -- the nine cells, on Euclid's figure drawn double  (`DoubledGrid.lean`, F001)
  refine ⟨ii8_cells_of_sqOn A B C D hcut.1 hD hBD Q hQ S hS X hX Y hY, ?_,
    BookII.prop_II_8_composed A B C D hcut hD hBD R hR Q hQ S hS X hX Y hY⟩
  -- `AK` is `AG` with `CK`: Prop. II.3 itself  (`RectCut.lean`)
  exact prop_II_3_construction A B C hcut.1 R hR X hX Y
    (sqOn_congr hY (segCong_flip_right (segCong_refl C B)))

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_8

end Elements
