module

public import Elements.BookII.RectGrid
public import Elements.BookII.ComposedSums
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.7

> If a straight-line is cut at random, (then) the sum of the squares on the whole
> (straight-line), and one of the pieces (of the straight-line), is equal to twice the rectangle
> contained by the whole, and the said piece, and the square on the remaining piece.
> (`vendor/fitzpatrick/Book02/Book2.tex:483-486`)

Euclid's whole straight-line is `A B`, cut at `C` (`Book2.tex:491`, "let any straight-line `AB`
be cut, at random, at point `C`"). His specimen (`Book2.tex:491-493`) takes `BC` for "the said
piece", leaving `CA` for "the remaining piece", and the statement below follows that reading:
the said piece is `C B` and the remaining piece is `A C`. No generality is lost — `A` and `B`
are both universally quantified, so the instance with the names exchanged is the other choice of
piece.

The enunciation is gnomon-free: `Gnomon`/`AboutDiagonal` belong to the demonstration
(`Book2.tex:495-515`), not to what is enunciated, and neither appears here.

**Row 1 (hypothesis) — the straight-line is cut at random.** `hC : Btw A C B` is the whole
clause. The register's adjudication names precisely two requirements — the cut point lies
between the two endpoints, and "as in II.2-II.4 the betweenness is required for the
figure-decomposition of the proof (`Book2.tex:511-513`) and for the truth of the identity" —
and strict betweenness carries exactly those: `C` is interior to `AB`, so the two pieces `A C`
and `C B` are both non-degenerate and together compose the whole of `AB`, and neither piece can
collapse or overshoot. Following the block decision, no stronger clause is added that would say
the same thing under the other hypotheses: `CutInto A B [C]` would unfold to
`Btw A C B ∧ C ≠ B`, whose second conjunct strict betweenness already gives, and `ComposedOf A B C`
is by `composedOf_iff_btw` this same proposition under another name. The bare `Btw` is the
weakest clause meeting the adjudication, so it is the one carried.

**Row 2 (conclusion) — the sum of the two squares equals twice the rectangle plus the square on
the remaining piece: the common-refinement form (`B2-RR05`, author ruling 2026-09-12).** The
adjudication isolates four separately droppable clauses, and each has its own binder:

* *the left side is a sum of two squares, on the whole and on one piece* — `hS₁ : SqOn S₁ A B`
  and `hS₂ : SqOn S₂ C B`;
* *the rectangle is contained by the whole and THAT SAME piece* — `hR : RectOn R A B C B`
  repeats the very endpoints `C B` of the square `S₂`;
* *it is taken twice* — `R`'s refinement below occurs twice in the right side's cell list;
* *the final square is on the OTHER piece* — `hS₃ : SqOn S₃ A C`, on `A C` and not on `C B`.

Euclid's figure is II.4's (*"let the square ADEB be described on AB, and let the (rest of) the
figure be drawn"*, `Book2.tex:495-496`): the square on `AB` with its four cells — `DG`, the
square on `AC` (`Book2.tex:506`); the complements `AG` and `GE`, each a rectangle contained by
`AC` and `CB` (II.4, `Book2.tex:281-283`); `CF`, the square on `CB` (`Book2.tex:503`, *"BF (is)
equal to BC"*) — and the rectangle `AF`, contained by `AB` and `BC`, which is `AG` with `CF`
(`Book2.tex:497-499`, *"let the (square) CF be added to both. Thus, the whole (rectangle) AF
…"*). The one cell that is not a designation of the enunciation is received as a ∀-quantified
designated figure, `hX : RectOn X A C C B` (the class of `AG` and `GE`), and the conclusion is
the conjunction

* `SumOf S₁ [S₃, X, X, S₂]` — the square on `AB` is `DG, AG, GE, CF`, the order
  `DiagonalGrid.dissect_cells'` realizes in II.4's letters (`Elements/BookII/CellForms.lean`,
  `ii4_cells_realize`; this conjunct **is** II.4's conclusion on the same figure, with the
  complements designated as II.4 designates them);
* `SumOf R [X, S₂]` — the rectangle contained by `AB` and `BC` is `AG` with `CF`
  (`Book2.tex:498-499`), stated of the ∀-quantified `R` as its own dissection, `R` being a
  `RectOn` representative (`DISCLOSED_DEVIATIONS.md`, entry 2's boundary).

**Why this is the common-refinement form, and what it does not say.** Both sides of the
enunciation refine to one list of designated cells: the left, `S₁` with `S₂`, to
`[S₃, X, X, S₂] ++ [S₂]`; the right, `R` twice with `S₃`, to `[X, S₂] ++ [X, S₂] ++ [S₃]` —
the same five cells, `X` twice, `S₂` twice, `S₃` once. That common refinement is the whole of
Euclid's demonstration: *"AF plus CE is the gnomon KLM, and the square CF"*, *"the gnomon KLM
and the squares BG and GD is the whole of ADEB and CF"* (`Book2.tex:500-513`) regroups the same
cells, and the base has no addition to regroup with. The equation is therefore **carried by the
shared designations** `X`, `S₂`, `S₃` and not by a `FigEq` between two carriers: a conjunct
`∀ L M, SumOf L [S₁, S₂] → SumOf M [R, R, S₃] → FigEq L M` would need the parts of the carriers
`L`, `M` to be refined into the cells, which is dissection transport, not available at
`[ElemArea P]` (`books/book-ii/repair-v2/DISSECT_TRANSPORT.md`); and a conjunct comparing two
carriers of the *same* five-cell list is `figEq_of_sumOf_sumOf` and says nothing. **Disclosed
plainly (entry 5): at cell granularity II.7 is II.4's grid together with II.3's dissection of
the rectangle on the whole and a piece, and its own content is the regrouping, which this base
cannot state as an operation.** `Dissect` is order-rigid (`Axioms.lean:1276`), so the two
lists are written in drawn orders; they are equal as multisets, not as lists, and no permutation
principle is claimed.

**What changed, and why.** Until 2026-09-12 the conclusion was `FigEq L M` between two
∀-quantified carriers, `hL : SumOf L [S₁, S₂]` and `hM : SumOf M [T, S₃]` with `hT : NTimes 2 T
R` — Route β's compose-and-compare shape, recorded as consistent with ruling S1 in entry 2.
Comparing them by C.N. 2 needs a common refinement of the two part lists, and neither carrier's
parts can be refined at `[ElemArea P]`; the shape was certifiable only through a carrier built
by application of areas, the route `B2-RR05` forbids. The entry-2 consistency note for II.7 is
superseded by entry 5. Old and new are incomparable at `[ElemArea P]` by the same mechanism as
II.4's (`RR05_ShapeIncomparability.lean`). Idiom rule 3's "never a repeated summand" is amended
by the author (`STATEMENT-IDIOM.md` §3, 2026-09-12).

**Instance base (`B2-RR02`, amended 2026-09-12 under the `B2-RR05` conclusion repair).**
`[ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
[ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]` is verbatim the binder list of `prop_I_46`
(`Elements/BookI_43_46.lean:354`), plus `[ElemArea P]` for `SumOf`: the base at which II.4's
cells — this proposition's cells — are constructed and identified
(`Elements/BookII/GridOnSquare.lean`), ruling S5. `[ElemSAS P]` still carries the
well-definedness weight (`figEq_rect`). **`[ElemParallel P]` is now bound**: the figure is
drawn with Prop. 1.31 and read with Props. 1.29 and 1.34 (II.4, `Book2.tex:267-279`); the
spread of Postulate-5 consumption to II.4–II.8 is recorded in `DISCLOSED_DEVIATIONS.md` entry 5
and `RR02_BOUND_BASES.tsv`. No new class: every class named has a ℂ instance in
`elements-model/`.

**Amendment, 2026-09-13 (`B2-RR25`, the dissection-transport programme).**  The conclusion
gains a third conjunct: Euclid's composed clause as the enunciation states it, register line
26 of `books/book-ii/census/REQUIRED_SOURCE_CLAUSES.tsv` — `∀ T, NTimes 2 T R → ∀ L, SumOf L
[S₁, S₂] → ∀ M, SumOf M [T, S₃] → FigEq L M`, the two squares on the whole and on the said
piece together equal to twice the rectangle contained by the whole and that piece together with
the square on the remaining piece (`Book2.tex:483-486`).  The two cell-granular conjuncts are
byte-identical to `ecc14f7`'s and remain the statement's spatial content; nothing is removed,
no list is permuted.  The composed clause is proved by `Elements.BookII.prop_II_7_composed`
(`Elements/BookII/ComposedSums.lean`): both carriers `L`, `M` are ∀-supplied and **neither is
dissected** — they are compared as magnitudes on the base `AB` through the measure of
`Elements/BookII/CommonBase.lean` [Prop. 1.44], exactly as II.12's and II.13's comparisons
are (`ObtuseSums.lean`) — **application of areas is used as machinery, and is said to be**.
Because no dissection is produced, no uniqueness of the measure is needed, and the route
consumes only `[ElemAreaHalves P]` (Prop. 1.44's halving), which the canonical now binds:
a **design change measured, not designed** — `ComposedSums.lean` states `prop_II_7_composed`
with `[ElemAreaCN5 P]` explicitly omitted, and `RectTransport.lean` §6's second control names
`[ElemAreaHalves P]` as missing at the former base — recorded in
`books/book-ii/repair-v2/RR02_BOUND_BASES.tsv` (row II.7) and in
`books/book-ii/repair-v2/RR25_TRANSPORT_PROGRAMME.md`.  II.7 is thereby the one proposition of
II.4–II.8 that does **not** bind `[ElemAreaCN5 P]`.  No new class: every class named has a ℂ
instance in `elements-model/`.
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.7"]
theorem prop_II_7 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    [ElemAreaHalves P]
    (A B C : P) (hC : Btw A C B)
    (S₁ S₂ S₃ : Fig P)
    (hS₁ : SqOn S₁ A B) (hS₂ : SqOn S₂ C B) (hS₃ : SqOn S₃ A C)
    (R : Fig P) (hR : RectOn R A B C B)
    (X : Fig P) (hX : RectOn X A C C B) :
    SumOf S₁ [S₃, X, X, S₂] ∧ SumOf R [X, S₂] ∧
    ∀ T : Fig P, NTimes 2 T R →
      ∀ L : Fig P, SumOf L [S₁, S₂] →
      ∀ M : Fig P, SumOf M [T, S₃] → FigEq L M :=
  let h := prop_II_7_construction A B C hC S₁ S₂ S₃ hS₁ hS₂ hS₃ R hR X hX
  ⟨h.1, h.2, BookII.prop_II_7_composed A B C hC S₁ S₂ S₃ hS₁ hS₂ hS₃ R hR X hX⟩

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_7

end Elements
