module

public import Elements.BookII.Vocabulary
public import Elements.BookII.RectCut
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.3

> If a straight-line is cut at random, (then) the rectangle contained by the whole
> (straight-line), and one of the pieces (of the straight-line), is equal to the rectangle
> contained by (both of) the pieces, and the square on the aforementioned piece.
> (`vendor/fitzpatrick/Book02/Book2.tex:195-198`)

Euclid's letters from the specimen (`Book2.tex:203-205`) are kept: the cut straight-line is
`AB`, cut at `C`.

**Row 1 (hypothesis) — the straight-line is cut at random at a point between its endpoints.**
`hC : Btw A C B` places `C` strictly between `A` and `B`, as in II.2. This is what makes `AC`
and `CB` the two pieces that abut at `C` and together compose `AB`; without it the identity
below would not correspond to a decomposition of the rectangle on the whole.

**Row 2 (conclusion) — the rectangle on the whole and one piece equals the rectangle on the
two pieces, plus the square on that same piece.** The rectangle contained by the whole `AB`
and the piece `BC` is the ∀-quantified figure `R` with `hR : RectOn R A B B C`; the rectangle
contained by the two pieces `AC` and `CB` is `R'` with `hR' : RectOn R' A C C B`; the square on
`BC` is `S` with `hS : SqOn S B C`. The conclusion `SumOf R [R', S]` says `R` dissects into
parts equal, in order, to `R'` and `S`. The "aforementioned piece" clause is carried by using
`B C` as the second pair of arguments to *both* `RectOn R A B B C` and `SqOn S B C`: the square
is pinned to the very piece (`BC`) that `R` pairs with the whole, not to `AC`.

**Instance base (`B2-RR02`, amended 2026-09-12 under `RR08`).**
`[ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
[ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]` is verbatim the binder list of `prop_I_46`
(`Elements/BookI_43_46.lean:354`), plus `[ElemArea P]`, which `SumOf` needs. It is the base at
which this proposition's own demonstration lives: the chord across the supplied rectangle
(`exists_rect_cut`, `Elements/BookII/RectCut.lean`), whose foot must be **laid off** [Prop. 1.3 —
`[ElemCircleRay P] [ElemCircleCircle P]`] and whose pieces must be **identified** as rectangles
[Props. 1.29, 1.34 — `[ElemParallel P]`]. Under ruling S5 (per-proposition minimal base) a
statement is bound where its own proof lives. `[ElemSAS P]` still carries the well-definedness
weight — without it the universal-angle plane (the shipped ℂ carrier with `AngCong := True`)
satisfies the signature and falsifies the statement, because there `IsRight` collapses to
non-collinearity and `RectOn`/`SqOn` fix side lengths only; `ElemSAS.sas` is false in that plane
(`books/book-ii/repair-v2/COUNTERMODELS.tsv`).

**Why `figEq_rect`'s base does not suffice — measured, not asserted.** The conclusion is a
`Dissect` of a figure the statement only quantifies over, and **no hypothesis names either
endpoint of the chord**; and a quadrilateral with three right angles has a fourth only under
Postulate 5. Euclid spends the same classes: his own demonstration cites Props. 1.46 and 1.31
(`vendor/fitzpatrick/Book02/Book2.tex:207-209`). The same proof term offered at
`figEq_rect`'s base fails on `failed to synthesize ElemCircleRay P`, pinned as a `#guard_msgs`
negative control in `Elements/BookII/RectCut.lean` §6b. **Postulate-5 consumption therefore now
reaches II.1–II.8, II.11 and II.14** — recorded in
`books/book-ii/repair-v2/RR02_BOUND_BASES.tsv` (a design change, not a re-pin) and written up,
with its cost to `[ElemParallel]`-visibility, in
`books/book-ii/repair-v2/RR08_PROOF_PATTERN.md`. No new class: every class named has a ℂ
instance in `elements-model/`.
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.3"]
theorem prop_II_3 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    (A B C : P) (hC : Btw A C B)
    (R : Fig P) (hR : RectOn R A B B C)
    (R' : Fig P) (hR' : RectOn R' A C C B)
    (S : Fig P) (hS : SqOn S B C) :
    SumOf R [R', S] :=
  prop_II_3_construction A B C hC R hR R' hR' S hS

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_3

end Elements
