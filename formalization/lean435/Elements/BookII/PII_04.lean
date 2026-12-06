module

public import Elements.BookII.RectGrid
public import Elements.BookII.ComposedSums
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.4

> If a straight-line is cut at random, (then) the square on the whole (straight-line) is equal
> to the (sum of the) squares on the pieces (of the straight-line), and twice the rectangle
> contained by the pieces.
> (`vendor/fitzpatrick/Book02/Book2.tex:259-261`)

Euclid's specimen (`Book2.tex:263-265`) cuts `AB` at `C`; the pieces are `AC` and `CB`, and the
figure erected on the cut is the square `ADEB`, carrying the two squares `HF`, `CK` and the two
complements `AG`, `GE`. **Only the cut and the figures standing on it are received below**: the
square `S` on the whole, the squares `S₁`, `S₂` on the two pieces, and the rectangle `R`
contained by the two pieces. The four-cell decomposition of `ADEB` (`Book2.tex:286-290`) is
*not* a hypothesis — it is precisely what the conclusion `SumOf S [S₁, R, R, S₂]` asserts, so
supplying it would hoist the conclusion into a premise (criterion C4) and hand the proof its
decisive configuration (criterion C6).

**Row 1 (hypothesis) — the straight-line is cut at random at a point between its endpoints,
producing two pieces which together compose it.** `hcut : CutInto A B [C]` unfolds to
`Btw A C B ∧ C ≠ B`: `C` lies strictly between `A` and `B`, both pieces are non-degenerate, and
`cutPieces A B [C] = [(A, C), (C, B)]` exhausts `AB` in order. Betweenness is required for the
reason the register gives for II.2 and II.3 as well: the four figures are asserted to make up
the whole square `ADEB`, which holds only when `C` lies within `AB`. This is the II.1 list
idiom at a one-point cut.

**Row 2 (conclusion) — the square on the whole is the four figures Euclid names: the square on
`AC`, the rectangle contained by `AC` and `CB`, that rectangle again, and the square on `CB`.**
`SumOf S [S₁, R, R, S₂]` (`Vocabulary.lean`, V5): `S` dissects into four parts respectively
equal to `S₁`, `R`, `R`, `S₂`. This is the **cell-granular form ruled by the human author on
2026-09-12** (`books/book-ii/repair-v2/AUTHOR_DECISIONS.md`, "RR05 conclusion shapes";
`books/book-ii/DISCLOSED_DEVIATIONS.md`, entry 5) and it is Euclid's own last line before the
enunciation is repeated: *"the four (figures) HF, CK, AG, and GE are equal to the (sum of the)
squares on AC and BC, and twice the rectangle contained by AC and CB. But, the (figures) HF, CK,
AG, and GE are (equivalent to) the whole of ADEB, which is the square on AB"*
(`Book2.tex:286-290`). The register's three separately droppable clauses are each a list
position: *both squares, one per piece* — `hS₁ : SqOn S₁ A C`, `hS₂ : SqOn S₂ C B`, two
distinct summands; *the rectangle is the one contained by the two PIECES* — `hR : RectOn R A C C
B` names `AC` and `CB`, not the whole and a piece; *it is taken twice* — `R` occurs **twice** in
the list, as Euclid's two complements do: *"the (rectangles) AG and GE are equal to twice the
(rectangle contained) by AC and CB"* (`Book2.tex:284-285`). The reading of the repeated summand
as "twice" is not asserted here in prose: `sumOf_pair_iff_nTimes_two` (`Vocabulary.lean`,
§ "Route β", kernel-checked by `books/book-ii/repair-v2/rr03_interpretation_check.sh`) proves
that a figure is a sum of `[R, R]` exactly when it is `NTimes 2` of `R` — V7's "twice" — and the
frozen `Double` agrees (`sumOf_pair_iff_double`). No separate carrier `T` with `NTimes 2 T R` is
quantified any more; see "What changed" below.

**Order.** `SumOf` is a list relation and `Dissect` (`Axioms.lean:1276`) is order-rigid: each
constructor places the parts of a chord side by side, in place, so a part list is the in-order
leaf sequence of a chord tree, and every piece of every chord must be a *convex* figure
(`Cut`, `Axioms.lean:1100`). The order written, `[S₁, R, R, S₂]` = `HF, AG, GE, CK`, is the
order Euclid's two parallels realize: `DiagonalGrid.dissect_cells'`
(`Elements/BookII/DiagonalGrid.lean`) yields, in II.4's letters, exactly `[HF, AG, GE, CK]`
(`Elements/BookII/CellForms.lean`, `ii4_cells_realize`, kernel-checked). Euclid *names* the
figures "HF, CK, AG, and GE" (`Book2.tex:288`); that order, both squares first, is not the leaf
order of any chord tree on `ADEB` whose parts are these four cells — its first chord would have
to cut off the corner square `HF` alone, or `HF` with `CK`, as one piece, and the remainder (an
L-shaped hexagon; two squares meeting at the point `G`) is not convex — so it is realizable only
by strips applied to a side, the route `B2-RR05` rules out `[inference: the leaf-order argument
is by induction on `Dissect` and is not formalized; the exhaustive check over all four-leaf trees
on these cells is `books/book-ii/repair-v2/rr05_shape_recheck.py`, § "order"]`. The ruling's
*content* — the four cells, flat, the rectangle repeated — is carried; only the list order is the
drawn one rather than the named one, and this is recorded in entry 5.

**What changed, and why (`B2-RR05`).** Until 2026-09-12 the conclusion was
`SumOf S [S₁, S₂, T]` with `T` a ∀-quantified carrier constrained by `NTimes 2 T R`. That shape
demands a **three-part** dissection of the exhibited square with a part equal to an arbitrary
double of `R`; Euclid's figure has four cells and the two complements are not adjacent, so no
refinement of his cells realizes it, and `books/book-ii/repair-v2/DISSECT_TRANSPORT.md` shows
(kernel-checked, `DissectTransportCountermodel.lean`) that carrying a dissection across `FigEq`
is not available at `[ElemArea P]` at all. The old shape was therefore certifiable only by
application-of-areas strips on the square — the loss of spatial incidence `B2-RR05` forbids.
The two shapes are **incomparable at `[ElemArea P]`**: neither implies the other
(`books/book-ii/repair-v2/RR05_ShapeIncomparability.lean`, `rr05_shape_check.sh`, and
`rr05_shape_recheck.py`; disclosed in entry 5). This is a reading change of the same class as
ruling S1, not a weakening and not a strengthening.

**The carriers are ∀-quantified (decision D7), as before.** `S`, `S₁`, `S₂` and `R` are
∀-quantified figures constrained by `SqOn`/`RectOn` rather than terms of a rectangle-former
(idiom rule 1); their well-definedness — that any two rectangles on the same two lengths are
equal — is carried by `figEq_rect`, not by a definition. Non-vacuity of the ∀ is discharged at ℂ
by criterion C15-II, not by strengthening the statement. Idiom rule 3's "never a repeated
summand" is **amended by the author, 2026-09-12** (`books/book-ii/criteria/STATEMENT-IDIOM.md`,
§3, amendment): a repeated designated summand is the literal rendering of "twice" when the two
copies are two cells of the figure.

**Instance base (`B2-RR02`, amended 2026-09-12 under the `B2-RR05` conclusion repair).**
`[ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
[ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]` is verbatim the binder list of `prop_I_46`
(`Elements/BookI_43_46.lean:354`), the proposition that describes the square this conclusion
dissects, plus `[ElemArea P]`, which `SumOf` needs. This is the base at which the conclusion's
cells are constructed and identified — `exists_diagonalGrid_of_square`,
`DiagonalGrid.square_cells`, `exists_ii4_diagram` (`Elements/BookII/GridOnSquare.lean`) — and
under ruling S5 (per-proposition minimal base) a statement is bound where its own proof lives.
`[ElemSAS P]` still carries the well-definedness weight (`figEq_rect`; the universal-angle plane
of `books/book-ii/repair-v2/COUNTERMODELS.tsv` is excluded by it). **`[ElemParallel P]` is now
bound, and that is scholarly-visible:** Euclid's demonstration draws Prop. 1.31's parallels and
reasons with Prop. 1.29's alternate angles and Prop. 1.34 (`Book2.tex:267-279`), so the four
cells cannot be *identified* as the squares and rectangles the enunciation names without
Postulate 5. The earlier binder list (`figEq_rect`'s) sufficed to *state* the old conclusion but
proves no conclusion at this figure. Postulate-5 consumption therefore now reaches II.4–II.8 and
not only II.11 and II.14; recorded in `books/book-ii/DISCLOSED_DEVIATIONS.md` entry 5 and in
`books/book-ii/repair-v2/RR02_BOUND_BASES.tsv` (a design change, not a re-pin). No new class:
every class named has a ℂ instance in `elements-model/`.
**Amendment, 2026-09-13 (`B2-RR25`, the dissection-transport programme).**  The conclusion
gains a **second conjunct**: Euclid's composed clause as the enunciation states it, register
line 18 of `books/book-ii/census/REQUIRED_SOURCE_CLAUSES.tsv` — `∀ T, NTimes 2 T R → SumOf S [S₁, S₂, T]`, the square on the whole equal to the two squares on the pieces together with twice the rectangle contained by the pieces (`Book2.tex:259-261`).  The cell-granular
first conjunct is byte-identical to `ecc14f7`'s and remains the statement's spatial content;
nothing is removed, no list is permuted.  The composed clause is proved by
`Elements.BookII.prop_II_4_composed` (`Elements/BookII/ComposedSums.lean`) through the transport principle
of `Elements/BookII/RectTransport.lean` (`sumOf_rectOn_of_figEq`): the exhibited square is cut
along its own side at the points the cells' measures lay off [Props. 1.44, 1.3, II.1], so the
dissection is of the square itself — **application of areas is used as machinery, and is said
to be**.  That route consumes `[ElemAreaCN5 P]` (uniqueness of the measure, C.N. 5 for figures) and `[ElemAreaHalves P]` (Prop. 1.44), which the canonical
now binds: a **design change measured, not designed** — the two pinned instance-synthesis
controls in `ComposedSums.lean` §3 and `RectTransport.lean` §6 name the missing class at the
former base — recorded in `books/book-ii/repair-v2/RR02_BOUND_BASES.tsv` (row II.4) and in
`books/book-ii/repair-v2/RR25_TRANSPORT_PROGRAMME.md`.  No new class: both have ℂ instances in
`elements-model/`.
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.4"]
theorem prop_II_4 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    [ElemAreaCN5 P] [ElemAreaHalves P]
    (A B C : P) (hcut : CutInto A B [C])
    (S : Fig P) (hS : SqOn S A B)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A C)
    (S₂ : Fig P) (hS₂ : SqOn S₂ C B)
    (R : Fig P) (hR : RectOn R A C C B) :
    SumOf S [S₁, R, R, S₂] ∧
    ∀ T : Fig P, NTimes 2 T R → SumOf S [S₁, S₂, T] :=
  ⟨prop_II_4_construction A B C hcut S hS S₁ hS₁ S₂ hS₂ R hR,
    BookII.prop_II_4_composed A B C hcut S hS S₁ hS₁ S₂ hS₂ R hR⟩

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_4

end Elements
