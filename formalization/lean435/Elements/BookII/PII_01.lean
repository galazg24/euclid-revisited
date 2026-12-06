module

public import Elements.BookII.Vocabulary
public import Elements.BookII.RectCut
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.1

> If there are two straight-lines, and one of them is cut into any number of pieces whatsoever,
> (then) the rectangle contained by the two straight-lines is equal to the (sum of the) rectangles
> contained by the uncut (straight-line), and every one of the pieces (of the cut straight-line).
> (`vendor/fitzpatrick/Book02/Book2.tex:82-83`)

Euclid's uncut straight-line `A` is the segment `A A'` below; the cut straight-line is `B C`.
The statement is *n*-ary: the cut is a list `cs` of section points, and Euclid's own figure
(`Book2.tex:88-89`, "let `BC` be cut, at random, at points `D` and `E`") is the instance
`cs = [D, E]`. Euclid's demonstration is given on that three-piece figure; his enunciation is
not, and the statement below quantifies over the list.

**Row 1 (hypothesis) — two straight-lines, one cut in order and exhaustively.**
`hA : A ≠ A'` gives the uncut straight-line. `hcut : CutInto B C cs` gives the cut one: by the
definition of `CutInto`, each section point lies strictly between the previous one and `C`, so
the points are on `BC`, between its endpoints, and in order along it, and the pieces
`cutPieces B C cs = [(B, c₁), (c₁, c₂), …, (cₖ, C)]` are successively adjacent and together
compose the whole of `BC` (exhaustion is built into the recursion: the last piece always ends
at `C`). A bare set of points would fix neither the order nor the exhaustion; the list does.
The uncut line is not related to `BC` in any way, as the register requires.

**Row 2 (conclusion) — the rectangle on the whole equals the sum of the rectangles on the
pieces, every piece paired with the same uncut line.** The rectangle contained by `AA'` and
`BC` is the ∀-quantified figure `R` with `hR : RectOn R A A' B C`; the rectangles contained
by `AA'` and each piece are the ∀-quantified list `Rs`, pinned to the pieces *positionally* by
`hlen` (as many rectangles as pieces — no piece omitted, none added) and `hRs` (the `i`-th
rectangle is contained by `AA'` and the `i`-th piece — every summand pairs the *same* uncut
line `AA'` with a piece, never a piece with a piece). The conclusion `SumOf R Rs` says that
`R` dissects into parts equal, in order, to the rectangles `Rs`. Here the carrier of the sum is
`R` itself — the diagram exhibits it (`BH`, `Book2.tex:93-103`) — so no further carrier is
quantified. The pairing uses `List.zip` with a length equality because the frozen `Forall2`
is homogeneous and `Rs : List (Fig P)` is paired with `cutPieces B C cs : List (P × P)`.

**Row 3 (conclusion) — any number of pieces whatsoever.** `cs : List P` is an arbitrary list
and the theorem is stated for every such list, so the equality is asserted for a cut into any
number of pieces, not merely for the two section points and three pieces of the figure.
`cs = []` is the uncut case (`CutInto B C [] = (B ≠ C)`), where the "sum" has one summand.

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
Postulate 5. Euclid spends the same classes: his own demonstration cites Props. 1.11, 1.3, 1.31 and 1.34
(`vendor/fitzpatrick/Book02/Book2.tex:93-95`, `:100`). The same proof term offered at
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

@[euclid_canonical "II.1"]
theorem prop_II_1 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    (A A' B C : P) (cs : List P)
    (hA : A ≠ A') (hcut : CutInto B C cs)
    (R : Fig P) (hR : RectOn R A A' B C)
    (Rs : List (Fig P))
    (hlen : Rs.length = (cutPieces B C cs).length)
    (hRs : ∀ q ∈ List.zip Rs (cutPieces B C cs), RectOn q.1 A A' q.2.1 q.2.2) :
    SumOf R Rs :=
  prop_II_1_construction A A' B C cs hA hcut R hR Rs hlen hRs

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_1

end Elements
