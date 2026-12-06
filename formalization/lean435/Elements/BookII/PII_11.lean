module

public import Elements.BookII.Vocabulary
public import Elements.BookII.GoldenArea
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.11

> To cut a given straight-line such that the rectangle contained by the whole (straight-line), and
> one of the pieces (of the straight-line), is equal to the square on the remaining piece.
> (`vendor/fitzpatrick/Book02/Book2.tex:881-882`)

II.11 is a *problem*, not a theorem: what is enunciated is that the section can be made, so the
whole content of the enunciation sits in the conclusion, and the conclusion is an existence
claim. Euclid's specimen is `Book2.tex:895-896` — "`AB` has been cut at `H` such as to make the
rectangle contained by `AB` and `BH` equal to the square on `AH`" — and the recapitulation at
`Book2.tex:915-916` closes on "the given straight-line `AB` has been cut at (point) `H`". The
cut point `H` is therefore *produced* by the statement and never received: it is bound by the
`∃` in the conclusion, and there is no binder for it among the premises. Receiving it would
hoist the conclusion into a premise (criterion C4) and leave the enunciated problem unsolved —
a hypothesis "let `AB` be cut at `H` so that …" asserts nothing whatever about a given
straight-line.

The `∃` below binds a *point*, which is the thing Euclid constructs. It is not the ∃-carrier
form that idiom rule 2 rejects: no figure is asserted to exist here, and in particular no figure
that is a sum. The rectangle and the square remain ∀-quantified figures constrained by `RectOn`
and `SqOn` (idiom rule 1), their well-definedness carried by `figEq_rect`; they are quantified
*inside* the `∃` only because they stand on the produced point `H` and so cannot be named before
it exists.

**Row 1 (conclusion) — the construction succeeds for any given straight-line whatsoever, no
condition being imposed on it.** The given straight-line is `A B`, and its only premise is
`hAB : A ≠ B`, which says no more than that `A B` *is* a straight-line (compare
`CutInto A B [] = (A ≠ B)`). Nothing else is assumed: no length or position condition, no
accompanying figure, no exhibited witness. The section is claimed for every straight-line, as
the adjudication requires — "the construction at Book2.tex:890-896 uses nothing about AB beyond
its being a straight-line", and a canonical that established the section "only for
straight-lines satisfying some further condition, or only for one exhibited straight-line,
would leave the enunciated problem unsolved".

**Row 2 (conclusion) — the produced point cuts the given straight-line.** `Btw A H B`, the
first conjunct under the `∃`. This row's adjudication names precisely what is wanted: a point
"which lies on the given straight-line strictly between its endpoints", and "the betweenness is
what makes AH and BH 'the pieces' of the following clause". Following the decision taken at
II.5 — carry exactly the requirements the adjudication enumerates, and not a stronger clause
that says the same thing under the other hypotheses — this is rendered as that single strict
betweenness rather than as `CutInto A B [H]`. The two are equivalent here (`CutInto A B [H]`
unfolds to `Btw A H B ∧ H ≠ B`, and `Btw` is strict, so the second conjunct is already carried
by the first), and `CutInto`'s list machinery earns its keep only for the *n*-ary cuts of II.1;
a single section point is what II.5 renders with `Btw` too. Without this conjunct the area
equality would, as the adjudication warns, "be satisfiable by points outside the segment" and
would not solve Euclid's problem.

**Row 3 (conclusion) — the rectangle contained by the whole and one of the pieces is equal to
the square on the remaining piece.** `∀ R S : Fig P, RectOn R A B B H → SqOn S A H → FigEq R S`,
the second conjunct under the `∃`. `RectOn R A B B H` is the rectangle contained by the *whole*
`A B` and the piece `B H`; `SqOn S A H` is the square on the *remaining* piece `A H`
(`Book2.tex:913`, "the rectangle contained by `AB` and `BH` is equal to the square on `HA`").
Both are pinned to the produced `H`, and `Btw A H B` makes `A H` and `H B` the two distinct
pieces, so the whole cannot silently stand in for a piece, nor one piece for the other:
interchanging them "states a different and generally false thing", and Fitzpatrick's footnote
naming this the Golden Section (`Book2.tex:920-922`) fixes the reading. The vacuity of the
∀-form is discharged by criterion C15-II's non-vacuity witness at ℂ, not by strengthening the
statement into an assertion that `R` and `S` exist.

**Instance base (`B2-RR02`).** `prop_I_47`'s own binder list (`Elements/BookI_46_48.lean:379`):
`[ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS] [ElemAngleArm] [ElemAngleCN5]
[ElemAngles] [ElemParallel] [ElemArea] [ElemAreaHalves]`. That is the base the source chain this
proposition cites is *already* stated at, so binding it invents no assumption; every class named
has a ℂ instance in `elements-model/`. It is also the base below which the construction cannot be
written: `prop_I_46` (`Elements/BookI_43_46.lean:354`) is stated at exactly this list minus the
two area classes, and `prop_I_47` adds those two.
`[ElemDim P]` is separately load-bearing: it is the single class that excludes *both* degenerate
line models of this proposition — the integer line, on which no point lies strictly between `A`
and `B`, and the real line, on which the area clause is vacuous because no `Rect` or `Square`
exists. In each, one line carries every point, so `ElemDim.three_noncollinear` fails
(`books/book-ii/repair-v2/COUNTERMODELS.tsv`, II.11). It excludes the countermodels; it does not
discharge the existential, which is `B2-RR06`'s construction.

**The construction (`B2-RR06`).**  `H` is built — not assumed — in
`Elements/BookII/GoldenSection.lean`, by Euclid's own chain and in his order (author decision
D-9, `books/book-ii/repair-v2/AUTHOR_DECISIONS.md`: the literal source chain through II.6 and
I.47, maximum fidelity to `Book2.tex:890-896`).  `exists_ii11_figure` produces the square
`ABDC` [Prop. 1.46], the bisection of `AC` at `E` [Prop. 1.10], the production of `CA` to `F`
with `EF ≅ BE` [Post. 2, Prop. 1.3], and the section `Btw A H B` with `AH ≅ AF`; its
`Bisects E C A` and `ComposedOf C F A` conjuncts are verbatim `prop_II_6`'s two hypotheses at
the instance Euclid cites, and its `IsRight B A E` conjunct is the right angle he invokes
Prop. 1.47 for.  `exists_ii11_section` adds the two representatives the conclusion quantifies
over — `∃ R, RectOn R A B B H` and `∃ S, SqOn S A H` — so the inner `∀` is non-vacuous.  All
are kernel-checked free of `sorryAx` (`#print axioms`, that file's §5).

**The area equality (`B2-RR08`, closed).**  Euclid's second paragraph (`Book2.tex:898-913`)
runs `prop_II_6` against `prop_I_47` and then splits both sides at `H`.  That is
`Elements/BookII/GoldenArea.lean`'s `prop_II_11_construction`, which carries this theorem's
statement **verbatim** — the binder list, and nothing else, removed — and discharges it from
those two citations and no others, as ruling D-9 requires.  The one step that needed machinery
beyond Book I's propositions is Euclid's *"let the (square) on `AE` have been subtracted from
both"*: the remainder there is his **gnomon**, which is never a part of a `Dissect`, so C.N. 3
cannot be applied to the square on `EF` directly.  It is applied instead to a carrier built by
application of areas (`Elements/BookII/StackedCarrier.lean`, whose §0 records why, and which
adds no class — its base is `prop_I_47_full`'s, i.e. this proposition's own).
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.11"]
theorem prop_II_11 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    (A B : P) (hAB : A ≠ B) :
    ∃ H : P, Btw A H B ∧
      ∀ R S : Fig P, RectOn R A B B H → SqOn S A H → FigEq R S :=
  BookII.prop_II_11_construction A B hAB

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_11

end Elements
