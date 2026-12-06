module

public import Elements.BookII.Vocabulary
public import Elements.BookII.DoubleSquare
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.9

> If a straight-line is cut into equal and unequal (pieces, then) the (sum of the) squares on the
> unequal pieces of the whole (straight-line) is double the (sum of the) square on half (the
> straight-line) and (the square) on the (difference) between the (equal and unequal) pieces.
> (`vendor/fitzpatrick/Book02/Book2.tex:665-668`)

The whole straight-line is `A B`; it is cut equally at `C` and unequally at `D`, as in Euclid's
setting-out (`Book2.tex:670-672`, "let any straight-line `AB` be cut — equally at `C`, and
unequally at `D`"), whose specimen conclusion is "the (sum of the) squares on `AD` and `DB` is
double the (sum of the squares) on `AC` and `CD`". The statement below follows the specimen's
letters exactly: the unequal pieces are `AD` and `DB`, the half is `AC`, and the straight-line
between the two sections is `CD`.

**Row 1 (hypothesis) — the straight-line is cut in half at a point.** `hC : Bisects C A B`,
which unfolds to `Btw A C B ∧ SegCong A C C B`: `C` lies strictly between the endpoints and the
two pieces `AC`, `CB` are equal. "Half (the straight-line)" in the enunciation is therefore one
of the two equal pieces, `AC`, and the square "on half" is the square on `AC` — never an
abstract halving of `AB`. Which of the two equal pieces is named is immaterial to the truth of
the statement (they are congruent), and the specimen fixes `AC`.

**Row 2 (hypothesis) — cut again, unequally, at a second point.** The register's adjudication
names exactly two requirements: "`D` lies on `AB` strictly between its endpoints, so that `AD`
and `DB` are the pieces of a genuine section; and `D` differs from `C`, since the conclusion's
second square stands on the straight-line between the two sections (`CD`) and there is no such
straight-line if they coincide." These are `hD : Btw A D B` and `hDC : D ≠ C`, and nothing more.
In particular the inequality of the pieces is *not* rendered as `¬ SegCong A D D B`: that would
be a stronger clause saying the same thing under the other hypotheses (given `hC`, the pieces
at `D` are unequal precisely when `D ≠ C`), and the register asks for the two requirements it
names, exactly as its II.5 counterpart does. Neither side of the cut is privileged — `D` may
fall on either side of `C` — since the enunciation does not say which, and the square on `CD`
is the same square either way.

**Row 3 (conclusion) — the sum of the squares on the unequal pieces is double the sum of the
square on the half and the square on the between-piece.** The four squares are ∀-quantified
figures under idiom rule 1: `S₁` with `hS₁ : SqOn S₁ A D` and `S₂` with `hS₂ : SqOn S₂ D B`
are the squares on the unequal pieces; `T₁` with `hT₁ : SqOn T₁ A C` is the square on the
half; `T₂` with `hT₂ : SqOn T₂ C D` is the square on the straight-line between the sections.

Neither sum in this enunciation has a carrier in the diagram. In II.1 the sum of the rectangles
*is* the rectangle `BH`, and in I.47 the sum of the two squares *is* the square on the
hypotenuse; here the enunciation speaks of "the (sum of the) squares on `AD` and `DB`" and
"the (sum of the squares) on `AC` and `CD`", and Euclid constructs no figure that is either sum
— his demonstration never even draws the four squares, proceeding through the triangles of
`Book2.tex:674-711` and I.47. So both sums are ∀-quantified carriers, per decision D7 (idiom
rule 2): `U` with `hU : SumOf U [S₁, S₂]` is any figure that dissects into parts equal to the
squares on the unequal pieces, and `V` with `hV : SumOf V [T₁, T₂]` is any figure that
dissects into parts equal to the square on the half and the square on the between-piece.
Quantifying rather than exhibiting is forced: an `∃`-carrier form would assert the existence of
a figure Euclid never constructs, and no theorem in the frozen base says that two arbitrary
squares can be composed into one figure. A ∀-form is vacuous where no carrier exists; that
objection is answered by criterion C15-II's exhibited non-vacuity witness at ℂ, not by
strengthening the statement, so no existence clause is added here.

**The doubling — Route β (`B2-RR03`, decision S1 / D-6, ruled 2026-09-11).** The conclusion is
`∀ W, SumOf W [V, V] → FigEq U W`: *every* figure composed of two copies of `V` is equal to `U`.
"Twice the sum" is the composed figure `W` — `SumOf W [V, V]` is provably `NTimes 2 W V` and the
frozen `Double W V` (`sumOf_pair_iff_nTimes_two`, `sumOf_pair_iff_double`,
`Elements/BookII/Vocabulary.lean`) — and `U` is *compared* with it as a magnitude, never
dissected again. Because `V` is the carrier of the sum `T₁ + T₂`, this says the sum on the left
is double the *sum* on the right — the reading the register's adjudication fixes from
Fitzpatrick's footnote (`Book2.tex:720-721`, `a² + b² = 2[((a+b)/2)² + ((a+b)/2 − b)²]`),
rather than double one of the two right-hand squares. No numeral or `+` appears, and the frozen
`Double` is neither used nor shadowed.

**Why the shape changed.** The earlier conclusion `NTimes 2 U V` (idiom rule 3) demanded a
*second* dissection of the arbitrary carrier `U`, into two parts each equal to `V`, and was
**false in the shipped ℂ model**: with `A, B, C, D = 0, 3, 3/2, 1` and `U` the hexagon
`[(0,0), (−1,1/3), (3,1/3), (2,0), (4,−1), (−2,−1)]`, whose only two-part dissection has areas
`{1, 4}`, every hypothesis held and no part of area `5/2` existed, although Euclid's
`1 + 4 = 2(9/4 + 1/4)` is true (`books/book-ii/repair-v2/COUNTERMODELS.md`, II.9). Under the
repaired form that same configuration satisfies the conclusion — every `W` has area 5, and so
has `U` — and so does every other carrier: the conclusion depends on `U` only through its
`FigEq`-class (`eqSum_congr`), which `hU` fixes wherever `FigEq` is additive over `Dissect`.
This is RR03 outcome **(B)**, Euclid's point configuration retained
(`books/book-ii/repair-v2/RR03_WITNESS_OUTCOMES.tsv`, `rr03_witness_recheck.py`). Both readings
of "double" are recorded and related: the dissection reading implies this one
(`eqSum_of_nTimes_two`), and given one realized `W₀` this one is exactly `FigEq U W₀`
(`eqSum_iff_of_sumOf`). The ∀-form is D7's: `W` is quantified, never asserted to exist, and its
vacuity is discharged by criterion C15-II's non-vacuity witness at ℂ, not by an existence
clause here.

Of the classes bound below, `[ElemArea P]` is what the *vocabulary* of this statement needs —
`Bisects`, `Btw`, `SqOn` are `ElemPlane`-only, while `SumOf` and `FigEq` need figure equality.
`[ElemDim P] [ElemSAS P] [ElemAngles P]` are the well-definedness base (verbatim `figEq_rect`'s,
`Elements/BookII/Vocabulary.lean`, which closes the gap between where the designations
`RectOn`/`SqOn` are *used* and where they are *proved* to name one magnitude); the remaining six
are what the demonstration consumes. See the instance-base note at the end of this header.

**Instance base (`B2-RR02`, amended 2026-09-12 under `RR08`).**
`[ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
[ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P] [ElemAreaHalves P]` is
**verbatim the binder list of `prop_I_47_full`** (`Elements/BookI_47_assembly.lean:362`), and
verbatim the list `prop_II_11` and `prop_II_14` already bind: it is precedented inside this
book rather than novel, and it adds no class, no field and no axiom — it is Prop. 1.47's own
base. Under ruling S5 (per-proposition minimal base) a statement is bound where its own proof
lives, and this one's proof lives there: `prop_II_9_construction` (`Elements/BookII/DoubleSquare.lean`).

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
classes: the bracketed citations of his own demonstration are Props. 1.3, 1.5, 1.6, 1.11, 1.29, 1.31,
1.32, 1.34 and 1.47
(`vendor/fitzpatrick/Book02/Book2.tex:628-725`), and Props. 1.29, 1.31 and 1.34 are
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

@[euclid_canonical "II.9"]
theorem prop_II_9 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A D B) (hDC : D ≠ C)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂]) :
    ∀ W : Fig P, SumOf W [V, V] → FigEq U W :=
  prop_II_9_construction A B C D hC hD hDC S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_9

end Elements
