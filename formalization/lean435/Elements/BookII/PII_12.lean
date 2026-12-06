module

public import Elements.BookII.Vocabulary
public import Elements.BookII.PerpFoot
public import Elements.BookII.ObtuseSums
public import Elements.BookII.ComposedSums
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.12

> In obtuse-angled triangles, the square on the side subtending the obtuse angle is greater than
> the (sum of the) squares on the sides containing the obtuse angle by twice the (rectangle)
> contained by one of the sides around the obtuse angle, to which a perpendicular (straight-line)
> falls, and the (straight-line) cut off outside (the triangle) by the perpendicular
> (straight-line) towards the obtuse angle.
> (`vendor/fitzpatrick/Book02/Book2.tex:972-977`)

Euclid's setting-out (`Book2.tex:979-983`): `ABC` is the obtuse-angled triangle with the obtuse
angle at `A`, and `BD` is the perpendicular from `B` to `CA` produced, meeting it at `D`. The
side subtending the obtuse angle is `BC`; the sides containing it are `BA` and `AC`; the side
to which the perpendicular falls is `CA`, and the piece cut off outside is `AD`. The points
`A B C D` below are exactly these.

**The foot is constructed, not received (`B2-RR04`).** The earlier statement took `D` as a
parameter and *assumed* both its perpendicularity and its position. The register's Row 2 said
that was "not a weakening, because I.12 supplies the existence independently"; that is only half
true, and the missing half is the whole point — `prop_I_12` (`Elements/BookI_12_22_23.lean`)
concludes `∃ H W, On H l ∧ On W l ∧ W ≠ H ∧ IsRight W H C`, an **on-line** foot, and says nothing
about *where on the line* the foot falls. The exterior clause `Btw C A D` was therefore a
hypothesis with nothing behind it, the same defect `B2-RR06` rejected for II.11's section point.
It is now a **theorem**: `Elements.BookII.exists_perpFootOutside`
(`Elements/BookII/PerpFoot.lean`) produces `D` from the obtuse triangle alone and proves both
conjuncts of `PerpFootOutside A C D B`, kernel-checked at `[propext, Classical.choice,
Quot.sound]`. The statement below carries that existence as its **first conjunct**, discharged by
that theorem, and keeps the old universally quantified content unchanged as its second — so
nothing that was provable before is lost and the vacuity hole is closed. The converse,
`isObtuse_of_perpFootOutside`, proves Row 1's own adjudication (below) rather than asserting
it.

**Row 1 (hypothesis) — the triangle is obtuse-angled, with the obtuse angle at the vertex named
in the conclusion.** This is now the theorem's *only* hypothesis, and its points `A B C` the
only points it takes. `hT : ObtuseTriangle A B C`, i.e. `¬ Collinear A B C ∧ IsObtuse B A C`: the
obtuse angle is `BAC`, at `A`, and `A` is the vertex at which the conclusion's outside piece `AD`
is cut off, so the vertex is the same. This row is `JUSTIFIED_REFORMULATION`; the register's
adjudication reads: *"the obtuseness is a consequence of the other two hypotheses and not an
independent restriction: if the perpendicular from B meets CA produced at D with A lying between
C and D, then angle BAD is an angle of the right-angled triangle BAD other than the right angle,
hence less than a right-angle, and angle BAC, its supplement, is therefore greater than a
right-angle … A canonical which states the perpendicularity and the position of the foot but
omits the word 'obtuse-angled' therefore proves Euclid's proposition over a domain that coincides
with his … What would be a defect, and is not licensed by this row, is any NARROWING below
Euclid's class of obtuse-angled triangles. This row requires individual human sign-off."* The
licence is to *omit*; omission needs human sign-off, and nothing is gained by using it. The
statement therefore carries the clause **as written**, and no reformulation is invoked.

Under `B2-RR04` the relation between this row and Rows 2–3 has **reversed**, and the register's
own adjudication is now a theorem in both directions. Rows 2–3 are no longer hypotheses standing
beside this one; they are *derived from* it (`exists_perpFootOutside`). Conversely the
adjudication's own argument — "if the perpendicular from B meets CA produced at D with A lying
between C and D, then … angle BAC … is greater than a right-angle" — is
`isObtuse_of_perpFootOutside` (`Elements/BookII/PerpFoot.lean`), proved. The two descriptions of
Euclid's domain therefore provably coincide: obtuse-angled triangles, and triangles in which the
perpendicular from `B` falls outside beyond `A`, are the same class. Nothing is narrowed and
nothing is redundant.

**Row 2 — a perpendicular from the vertex opposite the obtuse angle to the side produced,
making right angles with it.** The second conjunct of `PerpFootOutside A C D B`,
namely `IsRight B D C`: `BD` meets the line `CD` (which is `CA` produced, by the first conjunct)
at right angles at `D`. This is the right angle the proof uses twice through I.47
(`Book2.tex:995-997`).

**Row 3 — the foot lies outside, on the side produced beyond the obtuse vertex, so the piece
cut off abuts the obtuse angle.** The first conjunct of `PerpFootOutside A C D B`, namely
`Btw C A D`: `A` lies strictly between `C` and `D`, so `D` is on `CA` produced beyond `A`,
outside the triangle, and the outside piece `AD` shares the vertex `A` with the obtuse angle.
This is the clause the figure makes look automatic; without it the proof's appeal to II.4 with
`CD` cut at `A` (`Book2.tex:988-990`) is unavailable, and the foot on the other side would give
II.13's form. It is **proved**, not assumed: `exists_perpFootOutside` derives it from the obtuse
angle at `A` by I.12, I.16 and I.17 — were the foot at `A`, the angle at `A` would itself be
right; were it anywhere on the ray `A → C`, the angle at `A` would be an angle of a right-angled
triangle other than its right angle, hence acute.

**The shape of the statement.** Two conjuncts, and the second is the old statement unchanged.
The first, `∃ D, PerpFootOutside A C D B`, is the construction (proved, not admitted). The
second quantifies over **every** foot satisfying `PerpFootOutside A C D B` and, for each, over
every figure representative — so the claim is not narrowed to the one foot the first conjunct
happens to produce, and this statement is strictly stronger than the one it replaces, which had
`D` and the figures as parameters and asserted nothing about existence. (The `∀ D` is what keeps
it stronger; uniqueness of the foot is true but is not available in this base, so it is not
relied on.)

**The figures.** Following idiom rule 1, every "square on" and "rectangle contained by" is a
∀-quantified figure with a predicate: `S` is the square on the subtending side `BC` (`SqOn S B
C`); `S₁` and `S₂` are the squares on the containing sides `BA` and `AC`; `R` is the rectangle
contained by the whole side `CA` to which the perpendicular falls and the outside piece `AD`
(`RectOn R C A A D`) — the register's Row 4 note: *"the whole side CA … and the outside piece AD
— not AC and AB, and not the subtending side"*. "Twice the rectangle" is `T` with `NTimes 2 T R`
(idiom rule 3). "The (sum of the) squares on the sides containing the obtuse angle" is a quantity
the diagram never exhibits as one figure, so by decision D7 it is a ∀-quantified carrier `Q` with
`SumOf Q [S₁, S₂]`. Row 4 additionally designates the three squares Euclid's proof names but the
enunciation does not — `S_CD` on `CD`, `S_AD` on `AD`, `S_DB` on `DB` (`Book2.tex:987-998`) —
each by idiom rule 1, each ∀-quantified inside Row 4's own conjunct so that Row 5 does not
become vacuous where no such square is supplied.

**Row 4 (conclusion) — the square on the subtending side equals the two squares together with
twice the rectangle, at the granularity of the figures Euclid's own proof cites.** The first
conclusion conjunct states Euclid's `Book2.tex:997-998` — *"the square on CB is equal to the
(sum of the) squares on CA and AB, and twice the rectangle contained by CA and AD"* — as the
**refined-sum cell identity** of `books/book-ii/DISCLOSED_DEVIATIONS.md` entry 5, over the three
auxiliary squares his proof names, `S_CD` on `CD`, `S_AD` on `AD` and `S_DB` on `DB`:

```lean
SumOf S [S_CD, S_DB] ∧ SumOf S_CD [S₂, R, R, S_AD] ∧ SumOf S₁ [S_AD, S_DB]
```

— which are, in order, his three citations: Prop. 1.47 on the right-angled triangle `BDC`
(*"the (square) on CB is equal to the (sum of the squares) on CD and DB. For the angle at D
(is) a right-angle"*, `:995-997`); Prop. 2.4 on `CD` cut at `A` (*"the (square) on DC is thus
equal to the (sum of the) squares on CA and AD, and twice the rectangle contained by CA and
AD"*, `:987-990`), in `prop_II_4`'s own drawn cell order; and Prop. 1.47 on `BDA` (*"the
(square) on AB (is) equal to the (sum of the squares) on AD and DB"*, `:997-998`). The
enunciation's equation is then the identity of the two cell multisets — `{S₂, R, R, S_AD}`
together with `S_DB` against `{S₂, R, R}` together with `{S_AD, S_DB}` — and is **not**
additionally stated as a `FigEq` between carriers, which is exactly what would need dissection
transport (`Elements/BookII/DissectTransport.lean`). This conjunct does not mention `Q` or `T`;
it is the plain equality on its own, and stays true whether or not the comparison is kept.

**Why the shape changed (`B2-RR05`'s mechanism, at II.12).** Until 2026-09-12 this row read
`SumOf S [S₁, S₂, T]` — the square on `BC` dissected into three parts respectively equal to the
square on `BA`, the square on `AC`, and the carrier `T`. Its stated justification
(`DISCLOSED_DEVIATIONS.md` entry 2) was that *"`S` is Euclid's own exhibited square, not a
hypothesis carrier"*. **Euclid exhibits no square at II.12.** The setting-out draws `BD` by
Prop. 1.12 and nothing else (`Book2.tex:983-985`); the proposition's construction-citation count
is zero where II.4's is three (`books/book-ii/repair-v2/rr03_ii12_row4_recheck.py`, Q1). So the
old row asked for a three-part dissection of a figure no drawn chord divides, with not one of
its three parts a cell of anything drawn — and even granting Prop. 1.47's own chord in the
square on `BC`, that chord gives **two** parts where the row needs three, its split is never the
row's root split, and the one part that could be refined is a rectangle on `BC` that is equal to
but **never congruent to** the square on `CD`, so refining it is dissection transport and not a
re-identification (`ibid.`, Q2/Q3, exact rational arithmetic over seven admissible
configurations, with a negative control that reports REALIZABLE for the replacement shape's own
first clause). The shape above is realized instead — in these orders, by these chords —
by `Elements.ii12_cells_realize` (`Elements/BookII/ObtuseCells.lean`), kernel-checked at
`[propext, Classical.choice, Quot.sound]`, the II.12 counterpart of `ii4_cells_realize`.

**The two shapes are incomparable, and this is a reading change, not a weakening.** Neither
implies the other at `[ElemArea P]`: the old shape's three-part dissection of `S` yields no
dissection of `S_CD` (that would be transport, refuted at `[ElemArea]` by
`DissectTransportCM.not_transportConvex`), and the new shape's nested dissections yield no
three-part dissection of `S` (same reason, in the other direction). Under II.12's own geometric
hypotheses both are true in the shipped ℂ model `[inference: `FigEq` is `farea` equality there
and both area identities hold]`, so no model over ℂ separates the two *propositions*; what
changes is which figures the conclusion is about. This is the same class of change as entry 5's
for II.4–II.8 and is disclosed with them.

**Row 5 (conclusion) — the square on the subtending side is greater than the sum of the two
squares, and greater by exactly the twice-rectangle.** The second conclusion conjunct,
`ExceedsBy Q T S`, is by definition (`Elements/BookII/Vocabulary.lean`, V12, in its Route β form
— `B2-RR03`, decision S1 / D-6, ruled 2026-09-11)
`(∀ W, SumOf W [Q, T] → FigEq S W) ∧ (∀ W, SumOf W [Q, T] → FigLt Q W)`: "`S` exceeds `Q` by
`T`". Its first conjunct identifies the excess as `T`, twice the rectangle — `S` is equal to
every figure composed of `Q` and `T`; its second is the strict comparison of magnitudes the
enunciation asserts — `Q` is less than every such figure — the two things Row 5's adjudication
says the equality row does not carry. `Q` here is the D7 carrier of "the (sum of the) squares",
since the compared quantity is a sum and not an exhibited figure. **Nothing in this conjunct
dissects `Q`, `S` or `T`**: only the composed figure `W`, which its own antecedent supplies, is
ever dissected. The comparison predicates have this one shape — `FallsShortBy` is the same
relation read from the other side (`fallsShortBy_iff_exceedsBy`) — so II.12 and II.13 carry the
same rendering of "greater by" and "less by". The earlier `SumOf S [Q, T] ∧ FigLt Q S` dissected
the square `S` twice more, each time into a part equal to the arbitrary carrier `Q`; it was not
false in ℂ (`S` is convex, so a chord parallel to a side realizes any area), and the dissection
reading still implies the present one (`exceedsBy_of_sumOf`). The change here is for consistency
with II.13, where the same shape applied to the carrier `L` *is* false in ℂ (`PII_13.lean`, "Why
the shape changed").

**Why two conjuncts (idiom rule 4).** Rows 4 and 5 are two true statements about the one
configuration, asserted by Euclid one line apart (`Book2.tex:997-999`). Either is carryable
without the other: the equality does not by itself say `Q` is *less than* `S` — that is C.N. 5's
content, and `exceedsBy_strict` derives `¬ FigEq S Q` from Row 5, one realized `W₀` and
`cn5_fig`, which is why `[ElemAreaCN5 P]` is bound below — and `ExceedsBy` relates `S` to the
carrier `Q` rather than to the three summands. Their agreement (re-associating `[S₁, S₂, T]` as
`[Q, T]`) is a lemma about `Dissect` and C.N. 2, not a definitional identity, and is the proof's
business. Collapsing them into one is how Book I lost I.34's second statement, so both stand.
Row 4 now carries the refined-sum cell idiom II.4–II.8 carry (`DISCLOSED_DEVIATIONS.md` entry
5) — every dissected whole is a square one of Euclid's own citations constructs, and never a
hypothesis carrier — while Row 5, whose compared figure is the carrier `Q`, takes Route β's
compose-and-compare form. Both idioms obey the one boundary
`books/book-ii/repair-v2/COUNTERMODELS.md` §1 draws (M2): *never redissect a hypothesis
carrier.* Row 4 used to be defended on the other side of that boundary, as a dissection of an
exhibited square; there being no exhibited square at II.12, it is now on the same side as Row 5.
Recorded in `books/book-ii/DISCLOSED_DEVIATIONS.md`, entry 2 (addendum) and entry 6.

**Instance base (`B2-RR02`, amended by `B2-RR04`).** Three layers, each with its own reason.

*The well-definedness layer.* `[ElemDim P] [ElemSAS P] [ElemAngles P] [ElemArea P]` — verbatim
the binder list of `figEq_rect` (`Elements/BookII/Vocabulary.lean`), the well-definedness lemma
every Book II statement depends on. Binding it here is not a strengthening: it closes the gap
between where the designations `RectOn`/`SqOn` are *used* and where they are *proved* to name one
magnitude. `[ElemSAS P]` is what carries the weight — without it the universal-angle plane (the
shipped ℂ carrier with `AngCong := True`) satisfies the signature and falsifies the statement,
because there `IsRight` collapses to non-collinearity and `RectOn`/`SqOn` fix side lengths only.
`ElemSAS.sas` is false in that plane, so it is not a model of this signature
(`books/book-ii/repair-v2/COUNTERMODELS.tsv`).

*The strictness layer.* `[ElemAreaCN5 P]`: the comparison conjunct unfolds through `FigLt`, and
`FigLt` has no content without C.N. 5 for figures — `cn5_fig` *is* `¬ FigLt F F`, definitionally
(`Elements/Axioms.lean`, `ElemAreaCN5`). Without it the collapse model in which every `FigEq`
holds satisfies the comparison for every pair of figures, which is a predicate name, not a claim.

*The construction layer (`B2-RR04`, new).* `[ElemCircleRay P] [ElemCircleCircle P]
[ElemAngleArm P] [ElemAngleCN5 P]`, which with `[ElemDim P] [ElemSAS P] [ElemAngles P]` is
**exactly `prop_I_12`'s own binder list** (`Elements/BookI_12_22_23.lean`) and also
`prop_I_16`'s and `prop_I_17`'s (`Elements/BookI_16_18.lean`). The first conjunct is the
perpendicular of I.12 together with the position argument of I.16/I.17, so it cannot be stated
below that base; this is not an arbitrary strengthening but **the base of the very proposition
Euclid cites here** — II.12's citation list is I.12, II.4, I.47
(`handoff/book-ii-repair-v2/evidence/construction/book_ii_source_spec.md`). Recorded in
`books/book-ii/repair-v2/RR02_BOUND_BASES.tsv`, whose II.12 row this amends with its reason.

*The measurement layer (`B2-RR08`, 2026-09-12 — a **design change**, not a re-pin).*
`[ElemParallel P] [ElemAreaHalves P]`.  Until this stream the list stopped at the three layers
above, and this file carried in their place a paragraph *reporting* that it could not: the
row-4 realization `ii12_cells_realize` consumes `prop_I_47_full`'s classes, and no
demonstration of rows 4 and 5 had been found that did not.  The finding is now **closed, not
re-reported.**  `Elements.BookII.prop_II_12_construction` (`Elements/BookII/ObtuseSums.lean`)
proves the whole conclusion, kernel-checked at `[propext, Classical.choice, Quot.sound]`, and
it consumes exactly these two further classes, at two places and no others:

* **Row 4 needs Prop. 1.47 on the square the caller supplies.**  `ii12_cells_realize` produces
  Euclid's *drawn* square (`∃ S`); this statement quantifies over **every** square on `BC`
  (`∀ S`), and a square merely *equal* to a dissected one is not dissected — that is
  `TransportConvex`, refuted at `[ElemArea P]` (`Elements/BookII/DissectTransport.lean`).
  `Elements.BookII.i47_sumOf_of_sqOn` (`Elements/BookII/CommonBase.lean` §5) closes that gap
  by locating the chord's foot through the **measure** and laying it off on the supplied
  square's own side [Prop. 1.3] — the manoeuvre `ii4_cells_of_sqOn` already performs for II.4.
  Its existence half is Prop. 1.44, application of areas, hence Post. 5 and the bracketed
  halves.
* **Row 5 needs two sums of the same six magnitudes compared in two different orders.**
  `Dissect` is order-rigid, so no lemma in the tree reorders a sum; the comparison descends
  instead to segment arithmetic on one straight-line (`Elements/BookII/CommonBase.lean`),
  whose existence half is the same Prop. 1.44.  Nothing in row 5 dissects `Q`, `S` or `T`.

The list above is now character-for-character `prop_I_47_full`'s
(`Elements/BookI_47_assembly.lean:362`) together with `[ElemAreaCN5 P]` — that is, verbatim
what `prop_II_11` and `prop_II_14` bind, plus the strictness layer.  The widening is
**measured**, not designed: the demonstration exists and these two classes are what it
consumes.  `books/book-ii/repair-v2/RR02_BOUND_BASES.tsv`'s II.12 row records it as a design
change.  Every class named has a ℂ instance in `elements-model/` at HEAD; no class is added.

**That reportable base finding, closed (`B2-RR08`, 2026-09-12).**  Where this paragraph
previously reported an open gap — "a base amendment is a design change requiring a pinned
negative control showing failure at the current base; no such control exists … so the finding
is **reported**" — the gap is closed in the only way ruling S5 permits: by *proving the
proposition* and then binding what the proof consumes.  The measurement is the demonstration
itself (`Elements/BookII/ObtuseSums.lean`), not a countermodel, and no countermodel is claimed
here: nothing below asserts that rows 4 and 5 are **unprovable** at the narrower base, only
that the demonstration this repository carries is not available there.  `[UNVERIFIED]` beyond
that.  `books/book-ii/repair-v2/RR03_II12_ROW4.md` §5, which raised the finding, is answered by
`i47_sumOf_of_sqOn`; the `∀`/`∃` gap it names is closed **without** narrowing Row 4 — the
narrowing was offered to the author and declined on 2026-09-12, and the statement below is
byte-for-byte the one that was declined, save its binder line.

**Amendment, 2026-09-13 (`B2-RR25`, the dissection-transport programme).**  Row 4 gains a
second conjunct beside its three-citation form: Euclid's composed equality as his proof states
it, register line 42 of `books/book-ii/census/REQUIRED_SOURCE_CLAUSES.tsv` —
`SumOf S [S₁, S₂, T]`, *"the square on CB is equal to the (sum of the) squares on CA and AB,
and twice the rectangle contained by CA and AD"* (`Book2.tex:997-998`), the shape entry 6
restated at the granularity of the three citations and which `DISSECT_TRANSPORT.md` §3 found
to have the II.4 mechanism.  The three-citation conjunct and Row 5 are byte-identical to
`c23bda3`'s; nothing is removed.  The composed conjunct is proved by
`Elements.BookII.prop_II_12_composed` (`Elements/BookII/ComposedSums.lean`) through the
transport principle of `Elements/BookII/RectTransport.lean`: the exhibited square on `BC` is
cut along its own side at the points the three citations' measures lay off [Props. 1.44, 1.3,
II.1], so the dissection is of the square itself — **application of areas is used as machinery,
and is said to be**.  The route consumes `[ElemAreaCN5 P]` and `[ElemAreaHalves P]`, **both of
which this canonical already binds**: no binder moves, and `RR02_BOUND_BASES.tsv`'s II.12 row
is unamended.  Recorded in `books/book-ii/repair-v2/RR25_TRANSPORT_PROGRAMME.md`.
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.12"]
theorem prop_II_12 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    [ElemAreaCN5 P] [ElemAreaHalves P]
    (A B C : P)
    (hT : ObtuseTriangle A B C) :
    (∃ D : P, PerpFootOutside A C D B) ∧
    ∀ D : P, PerpFootOutside A C D B →
      ∀ S : Fig P, SqOn S B C →
      ∀ S₁ : Fig P, SqOn S₁ B A →
      ∀ S₂ : Fig P, SqOn S₂ A C →
      ∀ R : Fig P, RectOn R C A A D →
      ∀ T : Fig P, NTimes 2 T R →
      ∀ Q : Fig P, SumOf Q [S₁, S₂] →
      (∀ S_CD : Fig P, SqOn S_CD C D →
        ∀ S_AD : Fig P, SqOn S_AD A D →
        ∀ S_DB : Fig P, SqOn S_DB D B →
          SumOf S [S_CD, S_DB] ∧ SumOf S_CD [S₂, R, R, S_AD] ∧ SumOf S₁ [S_AD, S_DB]) ∧
      SumOf S [S₁, S₂, T] ∧
      ExceedsBy Q T S := by
  refine ⟨BookII.exists_perpFootOutside hT, ?_⟩
  intro D hpf S hS S₁ hS₁ S₂ hS₂ R hR T₀ hT₀ Q hQ
  obtain ⟨row4, row5⟩ := BookII.prop_II_12_construction hT.1 hpf hS hS₁ hS₂ hR hT₀ hQ
  exact ⟨row4, BookII.prop_II_12_composed hT.1 hpf hS hS₁ hS₂ hR hT₀ hQ, row5⟩

end Elements
