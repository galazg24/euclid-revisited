module

public import Elements.BookII.Vocabulary
public import Elements.BookII.Quadrature
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.14

> To construct a square equal to a given rectilinear figure.
> (`vendor/fitzpatrick/Book02/Book2.tex:1144`)

II.14 is a *problem*, like II.11, and closes the book. What is enunciated is that the square can
be made, so the whole content of the enunciation sits in the conclusion, and the conclusion is
an existence claim. Euclid's setting-out is `Book2.tex:1146-1147` — "Let `A` be the given
rectilinear figure. So it is required to construct a square equal to the rectilinear figure
`A`" — and the recapitulation at `Book2.tex:1177-1179` closes on "a square — (namely), that
(which) can be described on `EH` — has been constructed, equal to the given rectilinear figure
`A`". The square is therefore *produced* by the statement and never received: its four vertices
are bound by the `∃` in the conclusion, and there is no binder for them among the premises.
Receiving a square and asserting it equal to the given figure would hoist the conclusion into a
premise (criterion C4) and leave the enunciated problem unsolved.

The `∃` below binds the *vertices of the constructed square*, which is the thing Euclid
constructs. It is not the ∃-carrier form that idiom rule 2 rejects: no figure is asserted to be
a sum, and the only figure whose existence is claimed is the one the proposition exists to
build. Nor is it a case for idiom rule 1's ∀-quantified `SqOn S X Y`: that idiom renders "the
square on a *given* straight-line", a figure determined by data already in hand, whereas here
no straight-line is given and the square itself is the output. Euclid's own phrase "that (which)
can be described on `EH`" names the square by the straight-line `EH` he has just produced;
binding the four vertices directly says the same thing without a ∀ over squares on `EH` that
would leave the squareness inside a possibly-vacuous universal — which is exactly the gap
row 2's adjudication warns against.

**Row 1 (hypothesis) — the given figure is a rectilinear figure, and no further restriction is
imposed on it.** The given figure is `F : Fig P` with the single premise
`hF : SimpleRectilinearFig F`. Nothing else is assumed: no convexity, no bound on the number of
sides, no restriction to a triangle or a parallelogram, no exhibited witness. The adjudication
requires exactly this — "neither Euclid's enunciation nor his construction restricts `A` to a
triangle, a convex figure, or a parallelogram; the whole reduction is carried by I.45, which is
stated for an arbitrary rectilinear figure" — and the statement quantifies over every `F`
satisfying the predicate. The one respect in which this row is carried only *up to a disclosed
narrowing* is the predicate itself, recorded in the next paragraph.

**Domain narrowing inherited from Book I — disclosed, not absorbed.** `SimpleRectilinearFig F`
(`elements/Elements/Axioms.lean:1037-1041`) requires (1) `3 ≤ F.length`; (2) `AllDistinct F`;
(3) no three consecutive vertices collinear; (4) pairwise-disjoint non-adjacent edges. Clauses
(3) and (4) are **narrower than Euclid's Def. I.19 as printed** (`Book1.tex:151-153`, "a figure
contained by straight-lines, of any number of sides"): a figure with a straight angle at a vertex
is excluded by (3), and a self-crossing figure is excluded by (4). This narrowing is Book I's,
not II.14's. It is inherited here through `prop_I_45_unconditional`
(`elements/Elements/BookI_45_final.lean:123`), the frozen and accepted rendering of I.45 on which
Euclid's reduction rests (`Book2.tex:1152-1153`), and Book I is frozen, so it cannot be widened
at this gate. Row 1's adjudication says that recording the clause "is what makes a later
narrowing of II.14's domain visible as a defect rather than a convenience"; this paragraph is
that visibility. The narrowing is *not* absorbed by silently reading the predicate as Def. I.19,
and the row is reported as carried on the narrowed domain, with the narrowing named.

**Row 2 (conclusion) — a square is produced: a quadrilateral that is both equilateral and
right-angled (Def. I.22).** `Square A B C D`, the first conjunct under the `∃`. The frozen
`Square` (`BookI_46_48.lean:115`) is precisely Def. I.22: four sides pairwise equal and four
right angles. The adjudication singles this conjunct out as "separable from the equality
conjunct and the one a formalization is likely to leave implicit by naming a figure 'the square
on `EH`' without asserting squareness"; here squareness is asserted outright, of the produced
vertices, and is not hidden inside a `SqOn` on some produced line. Euclid's degenerate branch
(`Book2.tex:1153-1154`, where the I.45 parallelogram already has `BE = ED`) produces a square
too, so the same conjunct is what is claimed in both branches; the statement does not
distinguish them.

**Row 3 (conclusion) — the square produced is equal to the given rectilinear figure.**
`FigEq [A, B, C, D] F`, the second conjunct under the `∃`. `FigEq` is the frozen `ElemArea`
equality of figures in the sense of the Common Notions — the relation the adjudication requires,
"not congruence: the square and the given figure are in general of quite different shape". The
square `[A, B, C, D]` is the very figure asserted square in row 2, so the equality is tied to the
produced square and to the given `F`, as `Book2.tex:1174-1175` concludes ("the rectilinear figure
`A` is also equal to the square (which) can be described on `EH`").

**`ElemCircleChord` is not bound, and is not deferred either.** Euclid's construction draws the
semicircle `BHF` and produces `DE` to meet it at `H` (construction, `Book2.tex:1152-1160`),
reading the meet off the diagram exactly as at I.1; the frozen base carries
`ElemCircleRay.circle_ray` (a ray *from the centre* only) and `ElemCircleCircle.circle_circle`,
and neither covers a line not through the centre, which the perpendicular `DE` is. An earlier
gate recorded that gap as decision D1 in `books/book-ii/book.toml` — a new Block C class,
`ElemCircleChord`, to be declared with its ℂ instance at G5 — and this paragraph previously
announced that binder as pending. **That is superseded.** The author's ruling D-8
(`books/book-ii/repair-v2/AUTHOR_DECISIONS.md`) is that the noncentral meet be *derived* from the
existing Book I foundation, with no new class and no disclosed interface law, and ruling D-7 that
`ElemCircleChord` be reconciled away, the departure recorded under `B2-RR19` rather than silently
passed. The binder list below therefore adds no continuity class beyond the two Book I already
has. The derivation is `Elements/BookII/SemicircleMeet.lean`'s `semicircle_meets_perp_at_noncentral`,
kernel-checked, and it is **consumed** by the proof below rather than left as a separate
obligation: `Elements/BookII/Quadrature.lean`'s `prop_II_14_construction` carries this theorem's
statement **verbatim** — the binder list, and nothing else, removed — and discharges it from
Prop. 1.45, Prop. 1.46, that meet, Prop. 2.5 and Prop. 1.47.  `ElemCircleChord` is bound
nowhere; ruling D-8 stands as ruled.

**The one step that needed machinery beyond Book I's propositions** is Euclid's "let the
(square) on `GE` have been taken from both" (`Book2.tex:1170-1172`): the remainder there is his
**gnomon**, which is never a part of a `Dissect`, so C.N. 3 cannot be applied to the square on
`GH` directly.  It is applied instead to a carrier built by application of areas
(`Elements/BookII/StackedCarrier.lean`, whose §0 records why, and which adds no class — its base
is `prop_I_47_full`'s, i.e. this proposition's own).  II.11 performs the same step for the same
reason; the two share the one theorem.

**Instance base (`B2-RR02`).** `prop_I_47`'s own binder list (`Elements/BookI_46_48.lean:379`):
`[ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS] [ElemAngleArm] [ElemAngleCN5]
[ElemAngles] [ElemParallel] [ElemArea] [ElemAreaHalves]`. That is the base the source chain this
proposition cites is *already* stated at, so binding it invents no assumption; every class named
has a ℂ instance in `elements-model/`. It is also the base below which the construction cannot be
written: `prop_I_46` (`Elements/BookI_43_46.lean:354`) is stated at exactly this list minus the
two area classes, and `prop_I_47` adds those two.
`[ElemAngleArm P]` is separately load-bearing: it excludes the no-right-angle plane, in which
`IsRight` is uninhabited, hence no `Square` exists at all and this existential is false for
reasons that have nothing to do with area (`books/book-ii/repair-v2/COUNTERMODELS.tsv`, II.14).
At this base that plane is not a model: `prop_I_46` constructs a square on any segment, and
`ElemDim` supplies two distinct points, so `∃ A B C D, Square A B C D` is provable outright.
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.14"]
theorem prop_II_14 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    (F : Fig P) (hF : SimpleRectilinearFig F) :
    ∃ A B C D : P, Square A B C D ∧ FigEq ([A, B, C, D] : Fig P) F :=
  BookII.prop_II_14_construction F hF

/-! ## Audit — the canonical closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.prop_II_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_14

end Elements
