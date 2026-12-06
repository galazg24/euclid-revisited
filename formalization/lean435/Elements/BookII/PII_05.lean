module

public import Elements.BookII.RectGrid
public import Elements.BookII.ComposedSums
public import Elements.BookII.UnequalCut
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.5

> If a straight-line is cut into equal and unequal (pieces, then) the rectangle contained by the
> unequal pieces of the whole (straight-line), plus the square on the (difference) between the
> (equal and unequal) pieces, is equal to the square on half (of the straight-line).
> (`vendor/fitzpatrick/Book02/Book2.tex:336-338`)

The straight-line is `A B`; the equal section is `C`, the unequal section `D`. Euclid's specimen
(`Book2.tex:343-345`, "let any straight-line `AB` be cut---equally at `C`, and unequally at `D`
… the rectangle contained by `AD` and `DB`, plus the square on `CD`, is equal to the square on
`CB`") fixes every designation of the enunciation, and the statement below is written on it.
No grid is received: the two cut points are received, and every figure standing on them is a
∀-quantified carrier pinned by `RectOn`/`SqOn`, so nothing decisive about the figure is supplied
and no conclusion is hoisted into a premise.

**Row 1 (hypothesis) — the straight-line is cut in half.** `hC : Bisects C A B`, which by
definition is `Btw A C B ∧ SegCong A C C B`: a point taken strictly between the endpoints, making
the two pieces equal to one another. "Half" is one of those two equal pieces and nothing more —
the right-hand square is the square on `C B` (`hQ` below), not the square on an abstractly halved
magnitude — so the "square on half (of the straight-line)" of `Book2.tex:338` is meaningful
exactly because this row is present, and false without it.

**Row 2 (hypothesis) — a second section point, on Euclid's own side of the bisection.**
`hD : Btw C D B` puts `D` strictly between the bisection point `C` and the endpoint `B`, which
is Euclid's setting-out verbatim (`Book2.tex:343-345`, with the figure of `:347-352` standing on
`CB` and `D` inside it). It gives everything the register asks of this row: `D` lies strictly
between `A` and `B` (with `hC`, by `btw_outer`), so `AD` and `DB` are the two pieces of `AB` and
the rectangle of `hR` is the rectangle of the figure; and `D ≠ C`, so that `CD` is an actual
straight-line and the square on it (`hS`) an actual square. `D ≠ C` is therefore no longer a
separate binder: it is `ne₁₂_of_btw hD`. That the pieces `AD`, `DB` are *unequal* follows as
before — a point between `A` and `B` cutting them equally is the midpoint, and the midpoint is
`C`.

**This row was narrowed on 2026-09-12, and the narrowing is a disclosed repair of a defect this
project introduced.** Until that date the row read `hD : Btw A D B` together with `hDC : D ≠ C`,
which admits `D` on **either** side of `C`. The enunciation `AD·DB + CD² = CB²` is symmetric in
`A` and `B` and is true in both cases; the *cells* of row 3, which are Euclid's own
(`Y : SqOn Y D B`, `X : RectOn X C D D B`), are not. With `D` on `A`'s side of `C` the square on
`DB` is larger than the square on `CB`, and both conjuncts of row 3 are **false over the shipped
ℂ model** — kernel-checked at `A = 0`, `C = 1`, `B = 2`, `D = 1/2` in
`books/book-ii/repair-v2/RR08_II5Countermodel.lean` (`rr08_ii5_check.sh`), where every
designated figure is exhibited, so the hypotheses are satisfied and not vacuous. The defect
entered with the cell-granular conclusion at `ecc14f7`, not with Euclid; the author ruled the
narrowing on 2026-09-12 (`books/book-ii/repair-v2/AUTHOR_DECISIONS.md`), and the general lesson
— a symmetric enunciation with an asymmetric cell rendering — is
`books/book-ii/DISCLOSED_DEVIATIONS.md` entry 7. **The symmetric case is literally this
proposition with `A` and `B` exchanged.** Until 2026-09-16 it was deliberately not separately
rendered; it now is — see the F003 amendment at the end of this note and
`Elements/BookII/UnequalCut.lean`.

**Row 3 (conclusion) — rectangle plus square equals square, at the granularity of Euclid's
cells (the refined-sum idiom, `B2-RR05`, author ruling 2026-09-12).** The three designations of
the enunciation are each carried by a separate binder: `hR : RectOn R A D D B` is the rectangle
contained by the two *unequal* pieces `AD` and `DB` (not by the equal ones); `hS : SqOn S C D`
is the square on the straight-line joining the two points of section; `hQ : SqOn Q C B` is the
square on one of the two equal halves. Euclid's figure realizes the equation on the square
`CEFB` on `CB` (`Book2.tex:347-352`): the diagonal `BE`, the parallel `DG` through `D`, and the
parallel `KM` through `H` cut it into four cells — `DM`, the square on `DB` about the diagonal;
the complements `CH` and `HF`, each a rectangle contained by `CD` and `DB` (*"AH is the
(rectangle contained) by AD and DB. For DH (is) equal to DB"*, `Book2.tex:359-360`, and the
complement is equal to `CH` by Prop. 1.43 and congruent to it by Prop. 1.34); and `LG`, the
square on `CD` (`Book2.tex:361`). Euclid's rectangle `AH`, which *is* `R`, equals the gnomon
`NOP` = `DM` with `CH`, `HF` (`Book2.tex:358`), and the gnomon with `LG` is the whole square
(`Book2.tex:362-364`). The two cells that are not designations of the enunciation are received
as two further ∀-quantified designated figures, `hX : RectOn X C D D B` (the class of `CH` and
`HF`) and `hY : SqOn Y D B` (the class of `DM`), and the conclusion is the conjunction

* `SumOf Q [Y, X, X, S]` — the square on `CB` is the four cells: the square on `DB`, the two
  complements, the square on `CD`; in the order the drawn chords realize
  (`DiagonalGrid.dissect_cells`, `Elements/BookII/DiagonalGrid.lean`, read in II.5's letters:
  `DM, HF, CH, LG`);
* `SumOf R [Y, X, X]` — the rectangle contained by `AD` and `DB` is the gnomon's three cells:
  Euclid's *"the whole (rectangle) AH is equal to the gnomon NOP"* (`Book2.tex:358`), stated of
  the ∀-quantified `R` as its own dissection, since `R` is a `RectOn` representative and the
  book's boundary (`DISCLOSED_DEVIATIONS.md`, entry 2) dissects representatives and compares only
  hypothesis carriers.

The enunciation's equation `R + S = Q` is then the identity of the two cell lists, `[Y, X, X]`
with `S` appended against `[Y, X, X, S]`; it is *not* additionally stated as a comparison of
carriers, because that comparison is exactly what needs dissection transport, which
`[ElemArea P]` does not have (`books/book-ii/repair-v2/DISSECT_TRANSPORT.md`).

**What changed, and why.** Until 2026-09-12 the conclusion was `SumOf Q [R, S]`: a **two-part**
dissection of the exhibited square with a part equal to `R`. Euclid never realizes `R` as one
part of `CEFB` — only as the gnomon, an L-shaped figure that can never be a `Dissect` part
(decision D2, `Vocabulary.lean` V18) — so the old shape was certifiable only by strips applied
to a side, the route `B2-RR05` forbids; and the M1 countermodel witness recorded for this
proposition (`COUNTERMODELS.tsv`, II.5: `R = K(1,3)`, a one-part carrier) addressed a binder
shape that no longer exists. The old and new shapes are incomparable at `[ElemArea P]`, by the
same mechanism as II.4's (`RR05_ShapeIncomparability.lean`, entry 5). Idiom rule 3's "never a
repeated summand" is amended by the author (`STATEMENT-IDIOM.md` §3, 2026-09-12): `X` occurs
twice because the two complements are two cells.

**Instance base (`B2-RR02`, amended 2026-09-12 under the `B2-RR05` conclusion repair).**
`[ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
[ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]` is verbatim the binder list of `prop_I_46`
(`Elements/BookI_43_46.lean:354`), plus `[ElemArea P]` for `SumOf`: the base at which the cells
are constructed and identified (`exists_diagonalGrid_of_square`, `DiagonalGrid.square_cells`,
`exists_half_square_diagram`; `Elements/BookII/GridOnSquare.lean`, `HalfSquareGrid.lean`),
ruling S5. `[ElemSAS P]` still carries the well-definedness weight (`figEq_rect`).
**`[ElemParallel P]` is now bound**: Euclid's demonstration draws three of Prop. 1.31's
parallels and identifies the cells by Props. 1.29 and 1.34 (`Book2.tex:347-352`), so no
conclusion at this figure is provable without Postulate 5; the spread of Postulate-5 consumption
to II.4–II.8 is recorded in `DISCLOSED_DEVIATIONS.md` entry 5 and `RR02_BOUND_BASES.tsv`. No
new class: every class named has a ℂ instance in `elements-model/`.
**Amendment, 2026-09-13 (`B2-RR25`, the dissection-transport programme).**  The conclusion
gains a further conjunct: Euclid's composed clause as the enunciation states it, register
line 21 of `books/book-ii/census/REQUIRED_SOURCE_CLAUSES.tsv` — `SumOf Q [R, S]`, the rectangle contained by the unequal pieces together with the square on the straight-line between the sections equal to the square on the half (`Book2.tex:336-338`).  The cell-granular
conjuncts are byte-identical to `ecc14f7`'s and remain the statement's spatial content;
nothing is removed, no list is permuted.  The composed clause is proved by
`Elements.BookII.prop_II_5_composed` (`Elements/BookII/ComposedSums.lean`) through the transport principle
of `Elements/BookII/RectTransport.lean` (`sumOf_rectOn_of_figEq`): the exhibited square is cut
along its own side at the points the cells' measures lay off [Props. 1.44, 1.3, II.1], so the
dissection is of the square itself — **application of areas is used as machinery, and is said
to be**.  That route consumes `[ElemAreaCN5 P]` (uniqueness of the measure, C.N. 5 for figures) and `[ElemAreaHalves P]` (Prop. 1.44), which the canonical
now binds: a **design change measured, not designed** — the two pinned instance-synthesis
controls in `ComposedSums.lean` §3 and `RectTransport.lean` §6 name the missing class at the
former base — recorded in `books/book-ii/repair-v2/RR02_BOUND_BASES.tsv` (row II.5) and in
`books/book-ii/repair-v2/RR25_TRANSPORT_PROGRAMME.md`.  No new class: every class named has a
ℂ instance in `elements-model/`.
**Amendment, 2026-09-16 (finding `B2-V2-PRIMARY-F003`, design `B2-V2-PR03`, signed clause C4).**
The statement above is unchanged, byte for byte.  What changes is where its third conjunct
comes from and what stands beside it.  `Elements/BookII/UnequalCut.lean` now carries the
enunciation **at its own hypotheses** — `Bisects C A B`, `Btw A D B`, `D ≠ C`, the register's
rows 19-20 verbatim, admitting `D` on either side of `C` — as `BookII.prop_II_5_either_side`,
concluding the composed clause `SumOf Q [R, S]` (register line 21) and naming no cell; the mirror
figure, `D` between `A` and `C`, with *its* cells (`SqOn Y D A`, `RectOn X C D D A`), as
`BookII.prop_II_5_mirror`; and the case handling that joins the two as
`BookII.prop_II_5_cells_either_side`.  The canonical's `SumOf Q [R, S]` is now
`prop_II_5_either_side` at Euclid's orientation (`Btw A D B` by `btw_outer` from `hC` and `hD`,
`D ≠ C` by `ne₁₂_of_btw hD`), so the source-facing member is a value dependency of this theorem
and not a sidecar.  The cell rows keep `Btw C D B`: they are false on the other side
(`RR08_II5Countermodel.lean`) and the mirror's cells are different cells.  The 2026-09-12 rider
that the symmetric case is "not to be attempted" is superseded for this round by the author's
acceptance of PR03's postcondition; its ground stands and is what the mirror makes visible.
No new class.
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.5"]
theorem prop_II_5 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    [ElemAreaCN5 P] [ElemAreaHalves P]
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw C D B)
    (R : Fig P) (hR : RectOn R A D D B)
    (S : Fig P) (hS : SqOn S C D)
    (Q : Fig P) (hQ : SqOn Q C B)
    (X : Fig P) (hX : RectOn X C D D B)
    (Y : Fig P) (hY : SqOn Y D B) :
    SumOf Q [Y, X, X, S] ∧ SumOf R [Y, X, X] ∧ SumOf Q [R, S] :=
  let h := prop_II_5_construction A B C D hC hD R hR S hS Q hQ X hX Y hY
  -- the composed clause is the enunciation at Euclid's orientation  (`UnequalCut.lean`, F003)
  ⟨h.1, h.2,
    BookII.prop_II_5_either_side A B C D hC
      (ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm hD) (ElemPlane.btw_symm hC.1)))
      (Ne.symm (ne₁₂_of_btw hD)) R hR S hS Q hQ⟩

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_5

end Elements
