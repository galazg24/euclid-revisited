module

public import Elements.BookII.Vocabulary
public import Elements.BookII.RectExists
public import Elements.BookII.RectCut
public import Elements.BookII.DiagonalGrid
public import Elements.BookII.GridOnSquare
public import Elements.BookII.HalfSquareGrid
public import Elements.BookII.CellForms
public import Elements.BookII.RectGrid
public import Elements.BookII.DoubledGrid
public import Elements.BookII.ObtuseCells
public import Elements.BookII.StackedCarrier
public import Elements.BookII.GoldenArea
public import Elements.BookII.Quadrature
public import Elements.BookII.CommonBase
public import Elements.BookII.ObtuseSums
public import Elements.BookII.PII_01
public import Elements.BookII.PII_02
public import Elements.BookII.PII_03
public import Elements.BookII.PII_04
public import Elements.BookII.PII_05
public import Elements.BookII.PII_06
public import Elements.BookII.PII_07
public import Elements.BookII.PII_08
public import Elements.BookII.PII_09
public import Elements.BookII.PII_10
public import Elements.BookII.PII_11
public import Elements.BookII.PII_12
public import Elements.BookII.PII_13
public import Elements.BookII.PII_14
public import Elements.BookII.PerpFoot
public import Elements.BookII.SemicircleMeet
public import Elements.BookII.GoldenSection
public import Elements.BookII.DissectTransport
public import Elements.BookII.DoubleSquare
public import Elements.BookII.ProducedPoint
public import Elements.BookII.MidpointBridge
public import Elements.BookII.RectTransport
public import Elements.BookII.ComposedSums
public import Elements.BookII.UnequalCut
public import Elements.BookII.DoubleConverse

@[expose] public section


/-!
# Book II — aggregator

`R1.2`: this file is a **pure aggregator**.  It carries import lines and this doc-comment, and
**no declaration of any kind** — no `theorem`, `lemma`, `def`, `class`, `structure` or
`instance`.  Everything Book II states lives in the modules imported above.

Order is the development order: the vocabulary layer first (`G2b`), then the fourteen
propositions `PII_01`–`PII_14` as they land, with each proposition's construction support
next to the layer it serves — `RectExists` (the `Rect`/`Square` representatives every
`RectOn`/`SqOn` clause in the book quantifies over), `DiagonalGrid` (Def. II.2's diagonal,
parallels and complements, proved on `prop_I_43`'s figure), `GridOnSquare` (II.4's and II.7's
four-cell diagram constructed and its cells identified) and `HalfSquareGrid` (II.5's and II.6's
one shared figure — the same grid with the rectangle applied outside the square, `B2-RR05`)
and `CellForms` (the II.4/II.7 cell list `[S₁, R, R, S₂]` realized, in its stated order, by the
drawn chords on the drawn square — `B2-RR05`'s conclusion-shape repair of 2026-09-12; a
realization, not a proof of any proposition) and `ObtuseCells` (the same office for II.12's
repaired equality row: the three dissections Euclid's own citations supply — Prop. 1.47 on
`BDC`, Prop. 2.4 on `CD` cut at `A`, Prop. 1.47 on `BDA` — realized in their stated orders on
the squares those citations construct, `Elements.ii12_cells_realize`) with the vocabulary,
`PerpFoot` (II.12's and
II.13's perpendicular feet, `B2-RR04` — constructed from the source givens, with the exterior and
interior positions **proved** rather than assumed, no new assumption class) after `PII_14`,
`SemicircleMeet` (II.14's semicircle-meets-the-perpendicular foundation, author ruling D-8 —
derived from the frozen Book I foundation, no new assumption class) next, and `GoldenSection`
(II.11's construction of the section point, `B2-RR06`) after the propositions it belongs to.

Every module listed here is reached by the environment walk (`tools/v7/source_scan.sh`),
which enumerates from an imported root: a kernel-checked theorem that no aggregator imports
is not evidence.

`RectCut` is Props. II.1, II.2 and II.3's own construction support (`RR08`): the chord across a
rectangle at a point of one of its sides, with both pieces identified as rectangles and the
whole dissected by it. It also carries `prop_II_1_construction`, `prop_II_2_construction` and
`prop_II_3_construction` — the three propositions' statements **verbatim**, proved, at the
class base the construction consumes rather than at the base the canonicals bind. That gap is
`RR08`'s reportable finding and is recorded in
`books/book-ii/repair-v2/RR08_PROOF_PATTERN.md`; the canonical `prop_II_1`–`prop_II_3` are not
changed by this file.

`RectGrid` is Props. II.4–II.8's own construction support (`RR08`): the iterated chords — two
across one side of a supplied rectangle, in each of the two list orders `Dissect`'s
order-rigidity makes available — together with II.4's four cells carried from the *drawn*
square of `CellForms` onto the **supplied** square, in both drawn leaf orders. It carries
`prop_II_4_construction` … `prop_II_8_construction`, the five propositions' statements
**verbatim**, proved, at the class base the construction consumes, which is here the same base
the canonicals already bind (`ecc14f7`) — so unlike II.1–II.3 and II.9/II.10 these five cost no
binder widening, and that is itself the reportable measurement. The canonical `prop_II_4` …
`prop_II_8` are not changed by this file.

`DoubledGrid` (2026-09-16, finding `B2-V2-PRIMARY-F001` / design `B2-V2-PR01`) is Prop. II.8's
figure *"drawn double"* (`Book2.tex:576-577`), constructed: the II.4 diagonal grid on the one
diagonal `ED` of the square on `AD` at **both** side points `C` and `B` — three `DiagonalGrid`s
sharing their lines — with Euclid's two Prop.-1.43 complement pairs (`CK = RN` in `CP`,
`MQ = QL` in `ML`), the gnomon `STU` of Def. II.2 on `AEFD`, the rectangle `AK` contained by
`AB` and `BD`, and the nine cells on the enunciation's own straight-lines.  `ii8_cells_of_sqOn`
realizes `prop_II_8`'s nine-cell conjunct, in its stated order, on that figure, and the canonical
now takes the conjunct from it; `RectGrid`'s `prop_II_8_construction` — whose independently cut
strips are *not* Euclid's figure and are staggered when `AC ≠ CB` — stays as the producer
`ComposedSums` consumes.  No class, no field, no axiom; the base is `prop_I_46`'s, with
`[ElemAreaHalves]` for Prop. 1.43, all of which `prop_II_8` already bound.

`DoubleSquare` is Props. II.9's and II.10's own construction support (`RR08`): the carrier
those two compare against — Euclid's square on `AF` — with the **two** dissections Route β
needs, the second of them taken on the right isosceles triangle `AX'F` whose apex is the
auxiliary point of `books/book-ii/repair-v2/DISSECT_TRANSPORT.md` §4.2.  It carries
`prop_II_9_construction` and `prop_II_10_construction` — the two propositions' statements
**verbatim**, proved, at the class base the construction consumes (`prop_I_47_full`'s, which
is verbatim `prop_II_11`'s and `prop_II_14`'s) rather than at the base the canonicals bind.
That gap is `RR08`'s reportable finding for these two; it is recorded in the module's own
header, together with the two pinned instance-synthesis controls (§5) that measure it — the
second of which names `[ElemAreaHalves]`, the single class separating II.9 and II.10 from
II.1–II.8.  The canonical `prop_II_9`, `prop_II_10` are not changed by this file.

`StackedCarrier` is not construction support for one proposition: it is the one piece of
machinery II.11, II.12, II.13 and II.14 share.  Each of those four performs Euclid's "let the
square on X have been subtracted from both" [C.N. 3] at a place where the remainder is his
**gnomon**, and a gnomon is never a part of a `Dissect` (`Vocabulary.lean`, V18/D2), so
`ElemArea.cn3_fig` cannot be applied to the figure Euclid subtracts from.  The module applies
the two magnitudes to one straight-line instead — `applied_parallelogram_list`, Prop. 1.45's
own induction — and subtracts there, where both remainders are genuine parts.  It adds no
class, no field and no axiom; its base is `prop_I_47_full`'s.  `DISSECT_TRANSPORT.md` §4.3
predicted exactly this apparatus for II.12/II.13; that it is needed for II.11 and II.14 too is
this stream's measurement.

`GoldenArea` is Prop. II.11's own construction support (`RR08`): the area equality of Euclid's
second paragraph, run through `prop_II_6_construction` and Prop. 1.47 as author ruling D-9
requires.  It carries `prop_II_11_construction` — II.11's statement **verbatim**, proved, at
the base the canonical already binds, so unlike II.1–II.3 and II.9/II.10 it costs no binder
widening.  It also carries `sumOf_rect_cut_sq_first`, Prop. II.3 in the other cell order, and
`figEq_rectOn`, the `RectOn` counterpart of `DoubleSquare`'s `figEq_sqOn`.

`CommonBase` is Props. II.12's and II.13's own construction support (`RR08`), and the one
module in Book II whose subject is not a figure: it measures every magnitude on **one**
straight-line.  Both propositions compare two sums of the same six magnitudes in two
different orders, and `Dissect` is order-rigid, so nothing in the tree reorders a sum; the
module descends the comparison to segment arithmetic on one ray, where the reordering is
C.N. 3 for straight-lines (`seg_swap`).  Its two outward-facing theorems are `meas_unique`
(the measure of a figure on a base is unique — segment trichotomy against C.N. 5 for figures)
and `i47_sumOf_of_sqOn`, **Prop. 1.47 on the square the caller supplies**, which is what
closes the `∀`/`∃` gap `books/book-ii/repair-v2/RR03_II12_ROW4.md` §5 reports for II.12's
Row 4.  Its base is `prop_I_44_exists`'s, which is verbatim `prop_I_47_full`'s, plus
`[ElemAreaCN5]`.  It adds no class, no field and no axiom.

`ObtuseSums` carries `prop_II_12_construction` and `prop_II_13_construction` — the two
propositions' conclusions **verbatim**, proved, at the base `CommonBase` consumes.  That base
is two classes wider than the one those canonicals bound before this stream — `[ElemParallel]`
and `[ElemAreaHalves]` — and unlike the earlier `RR08` findings this gap is **closed** rather
than reported: the two canonicals now bind them, as a design change recorded in
`books/book-ii/repair-v2/RR02_BOUND_BASES.tsv`.  Neither demonstration uses
`figEq_head_of_stack`: neither performs a gnomon subtraction.

`Quadrature` is Prop. II.14's own construction support (`RR08`): Euclid's reduction by
Prop. 1.45 to a right-angled parallelogram, his semicircle meet (`SemicircleMeet`, ruling D-8),
Prop. 2.5 and Prop. 1.47, and the same gnomon subtraction `GoldenArea` performs at II.11.  It
carries `prop_II_14_construction` — II.14's statement **verbatim**, proved, at the base the
canonical already binds.  Euclid's own first branch (the I.45 parallelogram already equilateral)
is a case of the proof, not an assumption, and the foot's position relative to the bisection
point is *derived*, both placements being handled by one lemma read from the two ends of the
straight-line.

`DissectTransport` is not construction support for a proposition: it is an independence
result, kept at the end. It shows dissection-transport across `FigEq` (`TransportConvex`,
`TransportAll`) is **not derivable at `[ElemArea]`** — the class `prop_II_4`–`prop_II_10`
actually bind — and, via `books/book-ii/repair-v2/DissectTransportCountermodel.lean`'s
countermodel, that this is independence from `ElemArea` exactly, not from anything stronger
(the countermodel is shown not to satisfy `ElemAreaCN5`). It does not repair or unblock the
II.4–II.8 conclusion shapes.

`RectTransport` and `ComposedSums` (`B2-RR25`, 2026-09-13) are the programme
`books/book-ii/repair-v2/DISSECT_TRANSPORT.md` §5.2 sketched, carried out for the one target
Book II needs.  `RectTransport` proves dissection transport **onto a rectangle** at the full
Book I base with C.N. 5 and the bracketed "halves" — `sumOf_rectOn_of_figEq`: a rectangle equal
to a sum is that sum — by applying every summand to the rectangle's own side [Props. 1.44,
1.45], adding the measures on `CommonBase`'s ruler, and cutting the rectangle itself by
Prop. II.1 at the partial sums; its two pinned instance-synthesis controls name `[ElemAreaCN5]`
and `[ElemAreaHalves]` as the classes the independence result above says are indispensable.
`ComposedSums` uses it to recover Euclid's **composed** clauses of II.4–II.8 and II.12 (register
lines 18, 21, 24, 26, 28, 42) as **additional** conjuncts of the canonicals, beside — never in
place of — the cell-granular forms the author ruled at `ecc14f7`; the canonicals `prop_II_4`,
`prop_II_5`, `prop_II_6`, `prop_II_8` now bind `[ElemAreaCN5] [ElemAreaHalves]` and `prop_II_7`
binds `[ElemAreaHalves]`, as design changes recorded in `RR02_BOUND_BASES.tsv`.  Application of
areas is used as machinery throughout and every module says so where it does.

`UnequalCut` (2026-09-16, finding `B2-V2-PRIMARY-F003` / design `B2-V2-PR03`) is Prop. II.5's
source-facing family: the enunciation *"cut … equally at `C`, and unequally at `D`"*
(`Book2.tex:343`) admits `D` on either side of `C`, and the canonical `prop_II_5` binds Euclid's
own side (`Btw C D B`) because its cell rows are false on the other (`RR08`, entry 7).
`prop_II_5_either_side` states the composed clause `SumOf Q [R, S]` at the register's own
hypotheses `Bisects C A B`, `Btw A D B`, `D ≠ C`, decided by `MidpointBridge`'s
`unequal_cut_orientation` and proved on Euclid's side by `ComposedSums` and on the other by
`prop_II_5_mirror` — the canonical's three conjuncts with `A` and `B` exchanged and *that*
figure's cells — with `prop_II_5_cells_either_side` joining the two cell lists under their
cases.  The canonical's own composed conjunct is now taken from `prop_II_5_either_side`.  No
class, no field, no axiom; the base is the canonical's.

`DoubleConverse` (`B2-RR27`, 2026-09-13) is an investigation module, kept at the end with
`DissectTransport`.  It names the converse of `eqSum_of_nTimes_two` — the statement the
register's `NTimes 2 U V` cells for II.9 and II.10 would need — proves that its guarded form
is **exactly** halving transport across `FigEq` (`doubleConverseGuarded_iff_transportHalving`),
that it is derivable from `TransportConvex`, and that the realized double it presupposes
**exists at II.9's and II.10's own base** (`realized_double_II_9`,
`realized_double_II_10`, from `DoubleSquare`'s carrier).  Its refutation is left to the
model (`books/book-ii/repair-v2/RR27_ConverseCountermodel.lean`).  It consumes no new binder
and changes no canonical.
-/
