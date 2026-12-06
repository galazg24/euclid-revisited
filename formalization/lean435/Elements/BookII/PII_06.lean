module

public import Elements.BookII.RectGrid
public import Elements.BookII.ComposedSums
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.6

> If a straight-line is cut in half, and any straight-line added to it straight-on, (then) the
> rectangle contained by the whole (straight-line) with the (straight-line) having being added, and
> the (straight-line) having being added, plus the square on half (of the original straight-line),
> is equal to the square on the sum of half (of the original straight-line) and the (straight-line)
> having been added.
> (`vendor/fitzpatrick/Book02/Book2.tex:409-411`)

The binder names are Euclid's own, from the setting-out at `Book2.tex:416-419`: the original
straight-line is `A B`, cut in half at `C`; the addition is `B D`; and the four straight-lines
the conclusion names are `A D` (the whole with the addition), `D B` (the addition), `C B` (the
half) and `C D` (the half plus the addition).

**Row 1 (hypothesis) — the given straight-line is cut in half.** `hC : Bisects C A B`, which by
definition is `Btw A C B ∧ SegCong A C C B`: `C` lies strictly between the endpoints of `A B`,
and the two pieces it makes are equal. "Half" is therefore one of the two equal pieces of the
figure, never an abstract halving of a magnitude — so `C B` is a straight-line of the figure and
the conclusion's "the square on half (of the original straight-line)" has a referent, and the
equality `A C = C B` used at `Book2.tex:427` is available as the second conjunct.

**Row 2 (hypothesis) — a further straight-line is added to it straight-on.**
`hD : ComposedOf A D B`, which by definition is `Btw A B D`. This carries both clauses packed
into ἐπ' εὐθείας: `Btw` is collinearity *with an order*, so `B D` is collinear with `A B`, and it
extends beyond `B` outward rather than folding back onto `A B` — the original endpoint `B` lies
between the far endpoint `A` of the original and the far endpoint `D` of the addition. Read as
`ComposedOf`, this is exactly "`A D` is composed of `A B` and `B D`", so `A D` is the single
whole-with-the-addition that the conclusion names. Nothing constrains the length of `B D`
relative to `C B` or to `A B`: `D` is any point beyond `B`, as "any straight-line" requires.
Because `Btw` is strict, `A`, `B`, `D` are distinct, and with `hC` so are all four points.

**Row 3 (conclusion) — the rectangle plus the square equals the square, at the granularity of
Euclid's cells (the refined-sum idiom, `B2-RR05`, author ruling 2026-09-12).** The three
magnitudes of the enunciation are ∀-quantified figures constrained by the vocabulary, never
terms built by a rectangle-former: `R` with `hR : RectOn R A D D B` is the rectangle contained by
`A D` and `D B`; `S` with `hS : SqOn S C B` is the square on the half; `T` with
`hT : SqOn T C D` is the square on the half plus the addition. Euclid's figure realizes the
equation on the square `CEFD` on `CD` (`Book2.tex:421-425`): the diagonal `DE`, the parallel
`BG` through `B`, the parallel `KM` through `H`, and the parallel `AK` through `A` — outside the
square — cut `CEFD` into four cells and `AM` into three. The cells of the square: `DM`, the
square on `BD` about the diagonal (*"DM is equal to DB"*, `Book2.tex:431`); the complements `CH`
and `HF`, each a rectangle contained by `CB` and `BD` (`CH` has sides `CB` and `BH = BD`; `HF`
is equal to `CH` by Prop. 1.43 and congruent to it by Prop. 1.34); and `LG`, the square on `CB`
(`Book2.tex:433`). And the rectangle `AM`, which *is* `R`, is `AL` with `CM`, and `CM` is `CH`
with `DM` — Euclid's *"let CM be added to both. Thus, the whole (rectangle) AM is equal to the
gnomon NOP"* (`Book2.tex:429-430`), where `AL` is a rectangle contained by `AC` and `CL = BD`,
hence by `CB` and `BD` through `hC`. The two cells that are not designations of the enunciation
are received as ∀-quantified designated figures, `hX : RectOn X C B B D` (the class of `CH`,
`HF` and `AL`) and `hY : SqOn Y B D` (the class of `DM`), and the conclusion is the conjunction

* `SumOf T [Y, X, X, S]` — the square on `CD` is the four cells: the square on `BD`, the two
  complements, the square on `CB`; in the order the drawn chords realize
  (`DiagonalGrid.dissect_cells`, `Elements/BookII/DiagonalGrid.lean`, read in II.6's letters:
  `DM, HF, CH, LG`);
* `SumOf R [Y, X, X]` — the rectangle contained by `AD` and `DB` is `DM`, `CH`, `AL`: the drawn
  dissection of `AM` by `BG` and `CE` (`exists_half_square_diagram`,
  `Elements/BookII/HalfSquareGrid.lean`, the dissections `AM = AL + CM`, `CM = CH + DM`,
  refined in place), stated of the ∀-quantified `R` as its own dissection, since `R` is a
  `RectOn` representative and the book's boundary (`DISCLOSED_DEVIATIONS.md`, entry 2) dissects
  representatives and compares only hypothesis carriers.

The enunciation's equation `R + S = T` is the identity of the two cell lists, `[Y, X, X]` with
`S` appended against `[Y, X, X, S]`; it is *not* additionally stated as a comparison of carriers,
because that comparison is exactly what needs dissection transport, which `[ElemArea P]` does
not have (`books/book-ii/repair-v2/DISSECT_TRANSPORT.md`). II.5 and II.6 have one figure and one
shape; what differs is only which straight-lines the cells stand on.

**What changed, and why.** Until 2026-09-12 the conclusion was `SumOf T [R, S]`: a **two-part**
dissection of the exhibited square with a part equal to `R`. Euclid never realizes `R` as one
part of `CEFD` — only as the gnomon, an L-shaped figure that can never be a `Dissect` part
(decision D2, `Vocabulary.lean` V18) — so the old shape was certifiable only by strips applied
to a side, the route `B2-RR05` forbids; and the M1 countermodel witness recorded for this
proposition (`COUNTERMODELS.tsv`, II.6: `R = K(3,1)`, a one-part carrier) addressed a binder
shape that no longer exists. Old and new are incomparable at `[ElemArea P]` by the same
mechanism as II.4's (`RR05_ShapeIncomparability.lean`, entry 5). Idiom rule 3's "never a
repeated summand" is amended by the author (`STATEMENT-IDIOM.md` §3, 2026-09-12). The gnomon
still appears nowhere as a figure (D2); its three cells do.

**Instance base (`B2-RR02`, amended 2026-09-12 under the `B2-RR05` conclusion repair).**
`[ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
[ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]` is verbatim the binder list of `prop_I_46`
(`Elements/BookI_43_46.lean:354`), plus `[ElemArea P]` for `SumOf`: the base at which the cells
are constructed and identified (`exists_diagonalGrid_of_square`, `DiagonalGrid.square_cells`,
`exists_half_square_diagram`; `Elements/BookII/GridOnSquare.lean`, `HalfSquareGrid.lean`),
ruling S5. `[ElemSAS P]` still carries the well-definedness weight (`figEq_rect`).
**`[ElemParallel P]` is now bound**: Euclid's demonstration draws three of Prop. 1.31's
parallels and identifies the cells by Props. 1.29 and 1.34 (`Book2.tex:421-425`), so no
conclusion at this figure is provable without Postulate 5; the spread of Postulate-5 consumption
to II.4–II.8 is recorded in `DISCLOSED_DEVIATIONS.md` entry 5 and `RR02_BOUND_BASES.tsv`. No
new class: every class named has a ℂ instance in `elements-model/`.
**Amendment, 2026-09-13 (`B2-RR25`, the dissection-transport programme).**  The conclusion
gains a further conjunct: Euclid's composed clause as the enunciation states it, register
line 24 of `books/book-ii/census/REQUIRED_SOURCE_CLAUSES.tsv` — `SumOf T [R, S]`, the rectangle contained by the whole with the added straight-line and the added straight-line, together with the square on the half, equal to the square on the half with the added straight-line (`Book2.tex:409-411`).  The cell-granular
conjuncts are byte-identical to `ecc14f7`'s and remain the statement's spatial content;
nothing is removed, no list is permuted.  The composed clause is proved by
`Elements.BookII.prop_II_6_composed` (`Elements/BookII/ComposedSums.lean`) through the transport principle
of `Elements/BookII/RectTransport.lean` (`sumOf_rectOn_of_figEq`): the exhibited square is cut
along its own side at the points the cells' measures lay off [Props. 1.44, 1.3, II.1], so the
dissection is of the square itself — **application of areas is used as machinery, and is said
to be**.  That route consumes `[ElemAreaCN5 P]` (uniqueness of the measure, C.N. 5 for figures) and `[ElemAreaHalves P]` (Prop. 1.44), which the canonical
now binds: a **design change measured, not designed** — the two pinned instance-synthesis
controls in `ComposedSums.lean` §3 and `RectTransport.lean` §6 name the missing class at the
former base — recorded in `books/book-ii/repair-v2/RR02_BOUND_BASES.tsv` (row II.6) and in
`books/book-ii/repair-v2/RR25_TRANSPORT_PROGRAMME.md`.  No new class: every class named has a
ℂ instance in `elements-model/`.
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.6"]
theorem prop_II_6 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    [ElemAreaCN5 P] [ElemAreaHalves P]
    (A B C D : P)
    (hC : Bisects C A B) (hD : ComposedOf A D B)
    (R : Fig P) (hR : RectOn R A D D B)
    (S : Fig P) (hS : SqOn S C B)
    (T : Fig P) (hT : SqOn T C D)
    (X : Fig P) (hX : RectOn X C B B D)
    (Y : Fig P) (hY : SqOn Y B D) :
    SumOf T [Y, X, X, S] ∧ SumOf R [Y, X, X] ∧ SumOf T [R, S] :=
  let h := prop_II_6_construction A B C D hC hD R hR S hS T hT X hX Y hY
  ⟨h.1, h.2, BookII.prop_II_6_composed A B C D hC hD R hR S hS T hT X hX Y hY⟩

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_6

end Elements
