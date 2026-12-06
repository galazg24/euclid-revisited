module

public import Elements.BookII.Vocabulary
public import Elements.BookII.DoubleSquare
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.10

> If a straight-line is cut in half, and any straight-line added to it straight-on, (then) the sum
> of the square on the whole (straight-line) with the (straight-line) having been added, and the
> (square) on the (straight-line) having been added, is double the (sum of the square) on half (the
> straight-line), and the square described on the sum of half (the straight-line) and
> (straight-line) having been added, as on one (complete straight-line).
> (`vendor/fitzpatrick/Book02/Book2.tex:771-776`)

The given straight-line is `A B`, cut in half at `C`; the added straight-line is `B D`, as in
Euclid's setting-out (`Book2.tex:781-782`, "let any straight-line `AB` be cut in half at (point)
`C`, and let any straight-line `BD` be added to it straight-on"), whose specimen conclusion is
"the (sum of the) squares on `AD` and `DB` is double the (sum of the) squares on `AC` and `CD`".
The statement below follows the specimen's letters exactly: the whole-with-the-addition is `AD`,
the addition is `DB`, the half is `AC`, and the half-plus-the-addition, taken as one straight-line,
is `CD`.

**Row 1 (hypothesis) — the given straight-line is cut in half.** `hC : Bisects C A B`, which
unfolds to `Btw A C B ∧ SegCong A C C B`: `C` lies strictly between the endpoints and the two
pieces `AC`, `CB` are equal. "Half (the straight-line)" in the conclusion is therefore one of the
two equal pieces, `AC`, and the square "on half" is the square on `AC` — never an abstract
halving of `AB`. Which of the two equal pieces is named is immaterial to the truth of the
statement (they are congruent), and the specimen fixes `AC`; the equal section is also what
`Book2.tex:786` uses to make `CE` equal to each of `AC` and `CB`.

**Row 2 (hypothesis) — a further straight-line added to it straight-on.** `hD : Btw A B D`.
Strict betweenness places `D` on the straight-line `AB`, beyond the endpoint `B`, and distinct
from it: that is exactly the register's two requirements for "straight-on" — collinearity *and*
outward direction — so that `AD` is the whole-with-the-addition and `CD` is the half together
with the addition. Nothing constrains the length of `BD`, as "any straight-line" demands: `D` is
∀-quantified and only its position beyond `B` on the line is fixed. The addition is stated as
`Btw A B D` rather than as a separate collinearity plus an ordering clause because `Btw` already
carries both, and the register's adjudication names precisely those two requirements.

**Row 3 (conclusion) — the sum of the squares on the whole-with-the-addition and on the addition
is double the sum of the square on the half and the square on half-plus-the-addition.** The four
squares are ∀-quantified figures under idiom rule 1: `S₁` with `hS₁ : SqOn S₁ A D` is the square
on the whole-with-the-addition and `S₂` with `hS₂ : SqOn S₂ D B` the square on the addition;
`T₁` with `hT₁ : SqOn T₁ A C` is the square on the half, and `T₂` with `hT₂ : SqOn T₂ C D` the
square described on half-plus-the-addition. The trailing clause "as on one (complete
straight-line)" is carried by that last binder and by nothing else: `SqOn T₂ C D` stands the
square on the single straight-line whose endpoints are `C` and `D`, not on any composition of two
squares standing on `CB` and `BD` separately. As the adjudication puts it, the clause "is
discharged in the figure because `C`, `B` and `D` are collinear in that order, so `CD` is already
a straight-line of the figure; it must nevertheless be stated, since it is what identifies the
straight-line the second right-hand square stands on." That order of `C`, `B`, `D` is already
fixed by `hC` and `hD` between them, so no collinearity hypothesis is added — supplying one would
receive as a premise diagram data the hypotheses already determine (criterion C4).

Neither sum in this enunciation has a carrier in the diagram. The enunciation speaks of "the sum
of the square on the whole … and the (square) on the (straight-line) having been added" and of
"the (sum of the square) on half … and the square described on the sum of half … and
(straight-line) having been added", and Euclid constructs no figure that is either sum — his
demonstration never draws the four squares as a pair of composite figures, proceeding instead
through the parallelogram of `Book2.tex:785-827` and I.47. So both sums are ∀-quantified
carriers, per decision D7 (idiom rule 2): `U` with `hU : SumOf U [S₁, S₂]` is any figure that
dissects into parts equal to the squares on `AD` and `DB`, and `V` with `hV : SumOf V [T₁, T₂]`
any figure that dissects into parts equal to the squares on `AC` and `CD`. Quantifying rather
than exhibiting is forced: an `∃`-carrier form would assert the existence of a figure Euclid never
constructs, and no theorem in the frozen base says that two arbitrary squares can be composed
into one figure. A ∀-form is vacuous where no carrier exists; that objection is answered by
criterion C15-II's exhibited non-vacuity witness at ℂ, not by strengthening the statement, so no
existence clause is added here.

**The doubling — Route β (`B2-RR03`, decision S1 / D-6, ruled 2026-09-11).** The conclusion is
`∀ W, SumOf W [V, V] → FigEq U W`: *every* figure composed of two copies of `V` is equal to `U`.
"Twice the sum" is the composed figure `W` — `SumOf W [V, V]` is provably `NTimes 2 W V` and the
frozen `Double W V` (`sumOf_pair_iff_nTimes_two`, `sumOf_pair_iff_double`,
`Elements/BookII/Vocabulary.lean`) — and `U` is *compared* with it as a magnitude, never
dissected again. Because `V` is the carrier of the sum `T₁ + T₂`, this says the sum on the left
is double the *sum* on the right — the reading the adjudication fixes ("as in II.9 the doubling
governs the sum of both right-hand squares"), rather than double one of the two right-hand
squares. No numeral or `+` appears, and the frozen `Double` is neither used nor shadowed.

**Why the shape changed.** The earlier conclusion `NTimes 2 U V` (idiom rule 3) demanded a
*second* dissection of the arbitrary carrier `U`, into two parts each equal to `V`, and was
**false in the shipped ℂ model**: with `A, B, C, D = 0, 1, 1/2, 2` and `U` the hexagon
`[(0,0), (−1,1/3), (3,1/3), (2,0), (4,−1), (−2,−1)]`, whose only two-part dissection has areas
`{1, 4}` (taken in the order `[4, 1]` for `[S₁, S₂]`), every hypothesis held and no part of area
`5/2` existed, although Euclid's `4 + 1 = 2(1/4 + 9/4)` is true
(`books/book-ii/repair-v2/COUNTERMODELS.md`, II.10). Under the repaired form that same
configuration satisfies the conclusion — every `W` has area 5, and so has `U` — and so does every
other carrier: the conclusion depends on `U` only through its `FigEq`-class (`eqSum_congr`),
which `hU` fixes wherever `FigEq` is additive over `Dissect`. This is RR03 outcome **(B)**,
Euclid's point configuration retained (`books/book-ii/repair-v2/RR03_WITNESS_OUTCOMES.tsv`,
`rr03_witness_recheck.py`). Both readings of "double" are recorded and related: the dissection
reading implies this one (`eqSum_of_nTimes_two`), and given one realized `W₀` this one is
exactly `FigEq U W₀` (`eqSum_iff_of_sumOf`). The ∀-form is D7's: `W` is quantified, never
asserted to exist, and its vacuity is discharged by criterion C15-II's non-vacuity witness at ℂ,
not by an existence clause here.

Euclid's proof of this proposition names Postulate 5 outright (`Book2.tex:791`) — the only
place in Book II that does. **That is a proof-time fact, and since `RR08` it is a bound one**:
the enunciation still names no parallels, but the demonstration is I.47's and `[ElemParallel P]`
appears below. Of the classes that are bound, `[ElemArea P]` is what the *vocabulary* of this
statement needs: `Bisects`, `Btw` and `SqOn` are `ElemPlane`-only, while `SumOf` and `FigEq` need
figure equality. `[ElemDim P] [ElemSAS P] [ElemAngles P]` are the well-definedness base (verbatim
`figEq_rect`'s, `Elements/BookII/Vocabulary.lean`); the remaining six are what the demonstration
consumes. See the instance-base note at the end of this header.

**Instance base (`B2-RR02`, amended 2026-09-12 under `RR08`).**
`[ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
[ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P] [ElemAreaHalves P]` is
**verbatim the binder list of `prop_I_47_full`** (`Elements/BookI_47_assembly.lean:362`), and
verbatim the list `prop_II_11` and `prop_II_14` already bind: it is precedented inside this
book rather than novel, and it adds no class, no field and no axiom — it is Prop. 1.47's own
base. Under ruling S5 (per-proposition minimal base) a statement is bound where its own proof
lives, and this one's proof lives there: `prop_II_10_construction` (`Elements/BookII/DoubleSquare.lean`).

`[ElemSAS P]` still carries the well-definedness weight — without it the universal-angle plane
(the shipped ℂ carrier with `AngCong := True`) satisfies the signature and falsifies the
statement, because there `IsRight` collapses to non-collinearity and `RectOn`/`SqOn` fix side
lengths only; `ElemSAS.sas` is false in that plane, so it is not a model of this signature
(`books/book-ii/repair-v2/COUNTERMODELS.tsv`).

**Why `figEq_rect`'s base does not suffice — measured, not asserted.** The conclusion compares
`U` with a *composed* carrier, and **no hypothesis names a single point off the straight-line
`AB`**; so the whole comparison figure has to be constructed — the perpendiculars at `C` and at
`D` [Prop. 1.11] with the cut-offs `CX' ≅ CD` and `DF ≅ DB` [Prop. 1.3], hence
`[ElemCircleRay P] [ElemCircleCircle P]`; the rectangle `CDFG` and the angle-sum that makes
`∠AX'F` right [Props. 1.29, 1.31, 1.34, 1.32], hence `[ElemParallel P]`; and three applications
of Prop. 1.47, which carries `[ElemAreaHalves P]` through Prop. 1.41. Euclid spends the same
classes: the bracketed citations of his own demonstration are Props. 1.3, 1.5, 1.6, 1.11, 1.15, 1.29,
1.31, 1.32, 1.34 and 1.47, with Post. 5 named outright at `:791`
(`vendor/fitzpatrick/Book02/Book2.tex:726-842`), and Props. 1.29, 1.31 and 1.34 are
Postulate-5 consumers. The same proof term offered at `figEq_rect`'s base fails on
`failed to synthesize ElemCircleRay P`, and offered at II.1–II.8's own base fails on
`failed to synthesize ElemAreaHalves P`; both are pinned as `#guard_msgs` negative controls in
`Elements/BookII/DoubleSquare.lean` §5. The second is the sharper measurement: every
construction class the predecessors carry is already present, so the **single** class that
separates this proposition from them is Prop. 1.47's own "doubles of equals are equal".
**Postulate-5 consumption therefore now reaches II.9 and II.10 too** — recorded in
`books/book-ii/repair-v2/RR02_BOUND_BASES.tsv` (a design change, not a re-pin) and in the S5
amendment note of `books/book-ii/repair-v2/AUTHOR_DECISIONS.md`. The enunciation still names no
parallels: the binder is a proof-time fact, exactly as this book's header discipline records
elsewhere.
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.10"]
theorem prop_II_10 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A B D)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂]) :
    ∀ W : Fig P, SumOf W [V, V] → FigEq U W :=
  prop_II_10_construction A B C D hC hD S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_10

end Elements
