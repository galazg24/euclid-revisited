module

public import Elements.BookII.Vocabulary
public import Elements.BookII.RectCut
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.2

> If a straight-line is cut at random, (then) the (sum of the) rectangle(s) contained by the
> whole (straight-line), and each of the pieces (of the straight-line), is equal to the square
> on the whole.
> (`vendor/fitzpatrick/Book02/Book2.tex:142-143`)

**Row 1 (hypothesis) — cut at random, at a point between the endpoints.** `hC : Btw A C B`
gives the cut: `C` lies strictly between `A` and `B`, so `AC` and `CB` are the two pieces and,
by betweenness, together compose `AB`, as the register requires. No further relation between
the pieces is imposed — "at random" forbids assuming one (e.g. bisection) — so `hC` is the only
hypothesis on `C`.

**Row 2 (conclusion) — the rectangle on the whole and one piece, plus the rectangle on the whole
and the other piece, equals the square on the whole.** The first rectangle is contained by the
whole, written as `AB`, and the piece `BC`: `R₁` with `hR₁ : RectOn R₁ A B B C`. The second is
contained by the whole, written as `BA` — the same straight-line, Euclid's other orientation for
it — and the remaining piece `AC`: `R₂` with `hR₂ : RectOn R₂ B A A C`. Both pieces occur, once
each, and each is paired with the whole, never with the other piece. The square on the whole is
`S` with `hS : SqOn S A B`. The conclusion `SumOf S [R₁, R₂]` asserts that `S` dissects into
parts equal, in order, to `R₁` then `R₂`.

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
(`vendor/fitzpatrick/Book02/Book2.tex:152-153`). The same proof term offered at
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

@[euclid_canonical "II.2"]
theorem prop_II_2 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    (A B C : P) (hC : Btw A C B)
    (R₁ : Fig P) (hR₁ : RectOn R₁ A B B C)
    (R₂ : Fig P) (hR₂ : RectOn R₂ B A A C)
    (S : Fig P) (hS : SqOn S A B) :
    SumOf S [R₁, R₂] :=
  prop_II_2_construction A B C hC R₁ hR₁ R₂ hR₂ S hS

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_2

end Elements
