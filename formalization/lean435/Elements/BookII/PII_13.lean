module

public import Elements.BookII.Vocabulary
public import Elements.BookII.PerpFoot
public import Elements.BookII.ObtuseSums
public meta import Elements.Meta.Canonical

@[expose] public section


/-!
# Proposition II.13

> In acute-angled triangles, the square on the side subtending the acute angle is less than the
> (sum of the) squares on the sides containing the acute angle by twice the (rectangle) contained
> by one of the sides around the acute angle, to which a perpendicular (straight-line) falls, and
> the (straight-line) cut off inside (the triangle) by the perpendicular (straight-line) towards
> the acute angle.
> (`vendor/fitzpatrick/Book02/Book2.tex:1060-1065`)

The letters follow Euclid's setting-out (`Book2.tex:1070-1072`, "Let `ABC` be an acute-angled
triangle, having the angle at (point) `B` acute. And let `AD` be drawn from point `A`,
perpendicular to `BC`. I say that the square on `AC` is less than the (sum of the) squares on
`CB` and `BA` by twice the rectangle contained by `CB` and `BD`"). The acute angle named is the
one at `B`; the side subtending it is `AC`; the sides containing it are `CB` and `BA`; the side
to which the perpendicular falls is `BC`, and the piece cut off inside, towards `B`, is `BD`.

**The foot is constructed, not received (`B2-RR04`).** The earlier statement took `D` as a
parameter and *assumed* both its perpendicularity and its position. That is now a **theorem**:
`Elements.BookII.exists_perpFootInside` (`Elements/BookII/PerpFoot.lean`) produces `D` from the
triangle and the acuteness at `B` and at `C` alone, and proves both conjuncts of
`PerpFootInside A B C D` — the interior position included — kernel-checked at
`[propext, Classical.choice, Quot.sound]`. The statement below carries that existence as its
**first conjunct**, discharged by that theorem, and keeps the old content unchanged as its
second, now universally quantified over every such foot. This is exactly `PII_12.lean`'s shape;
§"Why the packaging changed" below records what had to be ruled before it was available.

**Row 1 (hypothesis) — the triangle is acute-angled, and the vertex named is one at which an
acute angle stands. `JUSTIFIED_REFORMULATION`.** This row is *not* translated clause-for-clause.
The enunciation says "acute-angled triangles", which by Def. I.21 means all three angles acute
(`AcuteTriangle A B C` in the vocabulary); the statement below instead takes
`hABC : ¬ Collinear A B C` (a genuine triangle), `hB : IsAcute A B C` (the angle at `B`, the one
Euclid names, is acute) and `hC : IsAcute A C B` (the angle at `C` is acute), leaving the angle
at `A` **unrestricted** — so the theorem proved is still strictly stronger than the enunciation.
This is the rendering licensed by the register, whose `adjudication` reads, verbatim:

> 'In acute-angled triangles, the square on the side subtending the acute angle...'
> (Book2.tex:1060-1061); Def. I.21 (Book1.tex:159-161) defines an acute-angled triangle as one
> 'having three acute angles'. Euclid's own setting-out, however, assumes only 'Let ABC be an
> acute-angled triangle, having the angle at (point) B acute' (Book2.tex:1070), and his
> demonstration (Book2.tex:1074-1083) uses nothing beyond the acuteness at B and the position of
> the foot D. The class {angle at B acute, foot of the perpendicular from A lying between B and
> C} strictly contains Euclid's class of acute-angled triangles - a triangle with an obtuse angle
> at A can still have both B and C acute and the foot inside - so a canonical stating the weaker
> hypothesis proves everything the enunciation asserts and more, and the substitution is
> content-preserving with no omitted extent. This row is JUSTIFIED_REFORMULATION for that
> reason; stating the full Def. I.21 condition is equally faithful. What is NOT licensed is
> narrowing below Euclid's acute-angled triangles. This row requires individual human sign-off.

Why this form rather than `AcuteTriangle` (`Vocabulary.lean:309`): the register licenses either,
and the register's own example of what the weaker hypothesis buys is *precisely* the case kept
here — "a triangle with an obtuse angle at A can still have both B and C acute and the foot
inside". `{¬ Collinear A B C, IsAcute A B C, IsAcute A C B}` is strictly weaker than
`AcuteTriangle A B C`: every acute-angled triangle in Def. I.21's sense satisfies it, and a
triangle obtuse at `A` with both `B` and `C` acute satisfies it and is excluded by the
enunciation's ordinary reading. So nothing below Euclid's class is excluded — the narrowing the
register forbids does not occur — and the disclosed deviation is that the statement additionally
covers triangles with an **obtuse angle at `A`** whose foot `D` falls inside `BC`, which the
enunciation does not assert. `IsAcute A B C` is the angle at the middle letter `B`, the one
Euclid names; `IsAcute A C B` is the angle at `C`; the acuteness of the angle at `A` is *not*
assumed, and is genuinely unconstrained. The row's `required_signature` stays as its G1 English;
it is not given a stage-2 Lean clause.

**Correction, `B2-REC-F020`, re-measured.** The paragraph above previously read "an obtuse angle
at `A` **or at `C`**". The `C` branch is **false**, and it is false by theorem rather than by
coordinates: `Elements.BookII.isAcute_of_perpFootInside` (`Elements/BookII/PerpFoot.lean`) proves
that `PerpFootInside A B C D` — the bound hypothesis of the second conjunct below, with no angle
hypothesis at all — entails `IsAcute A B C ∧ IsAcute A C B`. An interior foot makes the angle at
`C` an angle of the right-angled triangle `ADC` other than its right angle at `D`, hence acute
[I.17]. So no configuration admitted by this statement has an obtuse angle at `C`, and the domain
of the theorem is exactly: **the angles at `B` and at `C` acute, the angle at `A` unrestricted**.
That is also what the repair scope records
(`handoff/book-ii-repair-v2/scope/REPAIR_REQUIREMENTS_FINAL.tsv`, `B2-RR10`: "intended
interior-foot domain has B,C acute, A unrestricted"), and what
`handoff/book-ii-repair-v2/scope/CONSTRUCTION_POSTCONDITIONS_FINAL.tsv`'s II.13 row records from
the other side ("at intended geometry internal foot forces B,C acute, A may vary"). The sentence
is corrected, not detensed: the claim it now makes was re-derived, per `CLAUDE.md` rule R7.9.

The same theorem shows that `hB` and `hC` are both **redundant** inside the second conjunct —
given `PerpFootInside A B C D` they are consequences of the interior position, not independent
restrictions — so carrying them there neither narrows nor widens the domain; they are carried
because the enunciation names the one at `B` and because the first conjunct needs both. In the
**first** conjunct they are not redundant: they are exactly what makes the existence true, and
`isAcute_of_perpFootInside` is the proof that no weaker angle hypothesis could make it true.

**Row 2 (hypothesis) — a perpendicular is drawn from the vertex opposite the named acute angle
to the side around it, making right angles with it.** The perpendicular is `AD`, from `A`
(opposite the acute angle at `B`) to `BC`, and its foot is the point `D`; the right angle at the
foot is `IsRight A D B`, the second conjunct of `PerpFootInside A B C D` (which unfolds to
`Btw B D C ∧ IsRight A D B`). This row is no longer a hypothesis standing beside Row 1: it is
*derived from* Row 1 by `exists_perpFootInside`, which is the first conjunct below. It remains
stated, as the bound hypothesis of the second conjunct, because that conjunct quantifies over
**every** interior foot and not only over the one the construction produces.

**Row 3 (hypothesis) — the foot of the perpendicular lies inside, between the endpoints of the
side to which it falls.** This is `Btw B D C`, the first conjunct of the same
`PerpFootInside A B C D`: `D` lies strictly between `B` and `C`, so the piece `BD` cut off by the
perpendicular lies inside the triangle and abuts the acute angle at `B`. The register calls this
"the single clause distinguishing II.13's configuration from II.12's", and it is proved, not read
off the picture: `exists_perpFootInside` kills the three other orders `ElemPlane.btw_total`
allows, by I.16 and I.17 on the right-angled triangles `ADB` and `ADC`. The two conjuncts of
`PerpFootInside` are exactly the two requirements of Rows 2 and 3, in the vocabulary's own
argument order (`A` the vertex, `B C` the side, `D` the foot); no further condition rides on it.

**The figures.** Under idiom rule 1 every square and rectangle is a ∀-quantified figure, and all
of them are now quantified inside the conclusion. `S₁` with `SqOn S₁ C B` and `S₂` with
`SqOn S₂ B A` are the squares on the sides containing the acute angle; `T` with `SqOn T A C` is
the square on the side subtending it; `R` with `RectOn R C B B D` is the rectangle contained by
the whole side `CB` to which the perpendicular falls and the inside piece `BD` — the containing
straight-lines the register singles out. "Twice the rectangle" is `R₂` with `NTimes 2 R₂ R`
(idiom rule 3): `R₂` dissects into exactly two parts, each equal to `R`. Euclid's demonstration
(`Book2.tex:1074-1083`) draws none of these figures; it proceeds through II.7 and I.47 on the
segments, so — as in II.9 and per decision D7 (idiom rule 2) — the "(sum of the) squares on `CB`
and `BA`" has no carrier in the diagram and is the ∀-quantified figure `L` with
`SumOf L [S₁, S₂]`: any figure that dissects into parts equal, in order, to the two squares. The
∃-carrier form is rejected as asserting a figure Euclid never constructs; the ∀-form's vacuity is
discharged by criterion C15-II's non-vacuity witness at ℂ, not by an existence clause here.

The right-hand side of the equality, "the square on `AC` together with twice the rectangle", is
likewise no exhibited figure. Under Route β (`B2-RR03`, decision S1 / D-6, ruled 2026-09-11) it
is the figure *composed* of `T` and `R₂` — any `W` with `SumOf W [T, R₂]` — and the carrier `L`
is **compared** with it as a magnitude, never dissected a second time.

**Rows 4 and 5 (conclusion) — the plain equality AND the strict comparison, as two conjuncts.**
The conclusion is `FallsShortBy L R₂ T`, "`T` falls short of `L` by `R₂`", which is *by
definition* (`Elements/BookII/Vocabulary.lean`, V12) the conjunction

* `∀ W, SumOf W [T, R₂] → FigEq L W` — **row 4, the plain equality**: the sum of the squares on
  `CB` and `BA` (the carrier `L`) is equal to every figure composed of the square on `AC` and
  twice the rectangle contained by `CB` and `BD`. This is the sentence Euclid asserts at
  `Book2.tex:1080-1082`, "Thus, the (sum of the squares) on `CB` and `BA` is equal to the
  (square) on `AC`, and twice the (rectangle contained) by `CB` and `BD`".
* `∀ W, SumOf W [T, R₂] → FigLt T W` — **row 5, the strict comparison**: the square on `AC` is
  less than every such composed figure. Together with row 4, which identifies the defect as
  exactly `R₂`, this is the enunciation's "is less than … by twice the (rectangle)"
  (`Book2.tex:1060-1065`, restated `1085-1090`, drawn `1082-1083`). The conjunct is derivable
  from its own antecedent (`figLt_of_sumOf_pair`: `T` is a part of `W`); it is carried as a
  stated clause all the same — the I.34 failure mode the register names on both rows — and its
  *strictness* is C.N. 5's: `fallsShortBy_strict` gives `¬ FigEq L T` from row 4, one realized
  `W₀` and `cn5_fig`, which is why `[ElemAreaCN5 P]` is bound below.

**Why the shape changed (`B2-RR03`).** The earlier `FallsShortBy L R₂ T` unfolded to
`SumOf L [T, R₂] ∧ FigLt T L`, and both conjuncts demanded a dissection of the arbitrary carrier
`L`. Both are **false in the shipped ℂ model**. The equality: with `A = (0, 48/25)`,
`B = (−14/25, 0)`, `C = (11/25, 0)`, `D = (0, 0)` and `L` the hexagon `[(0,0), (−1,1/3),
(3,1/3), (2,0), (4,−1), (−2,−1)]` — whose only two-part dissection has areas `{1, 4}` — every
hypothesis held and no dissection of `L` into areas `{97/25, 28/25}` existed, although Euclid's
`97/25 + 28/25 = 1 + 4` is true (`books/book-ii/repair-v2/COUNTERMODELS.md`, II.13). The
comparison: with `B = (0,0)`, `C = (1,0)`, `D = (98/1201, 0)`, `A = (98/1201, 2400/1201)`
(`CB² = 1`, `BA² = 4`, `AC² = 5809/1201`) and `L` the L-shaped hexagon `[(0,0), (1,0), (3,−1),
(3,2), (1,1), (0,1)]`, cut into areas `1` and `4` along `(1,0)–(1,1)`, every hypothesis holds
and `FigLt T L` fails, because every convex part of every dissection of `L` has area at most
`19/4 < 5809/1201` (`books/book-ii/repair-v2/rr03_witness_recheck.py`). Under the repaired form
both configurations satisfy the conclusion, and so does every other carrier: the conclusion
depends on `L` only through its `FigEq`-class (`eqSum_congr`), which its `SumOf` hypothesis fixes
wherever `FigEq` is additive over `Dissect`. RR03 outcome **(B)**, Euclid's point configuration
retained (`books/book-ii/repair-v2/RR03_WITNESS_OUTCOMES.tsv`). The dissection reading implies
this one (`fallsShortBy_of_sumOf`), so nothing provable before is lost. Both ℂ witnesses have
`B` and `C` acute — they are configurations of the new binders too, so the Route β repair is not
weakened by the relaxation recorded below.

The two conjuncts are separately true statements about one configuration and either is
carryable without the other; the vocabulary wraps them as `FallsShortBy` precisely so that
neither can be dropped as "not the real content". The argument order is `FallsShortBy Q Z F`
with `F` the thing that falls short, `Q` what it falls short of, and `Z` the defect: here
`F = T`, `Q = L`, `Z = R₂`. `ExceedsBy` is *not* the shape of II.13 (it is II.12's, and
`fallsShortBy_iff_exceedsBy` records that the two are one relation read from either side);
II.13's subtending square is the smaller figure.

**Why the packaging changed, and what had to be ruled first (author ruling S2, amended
2026-09-12).** The original S2 ruling (`books/book-ii/repair-v2/AUTHOR_DECISIONS.md`,
2026-09-11, Fabian Januszewski) bound `hB : IsAcute A B C` alone and no acuteness at `C`. At
*those* binders the first conjunct below would have been **false**: `isAcute_of_perpFootInside`
proves that an interior foot forces the angle at `C` to be acute as well, so for a triangle acute
at `B` and obtuse at `C` there is **no** `D` with `PerpFootInside A B C D`, and
`∃ D, PerpFootInside A B C D` did not follow from the hypotheses. `PII_12.lean` could take the
existential shape because `ObtuseTriangle A B C` *does* entail its exterior foot
(`exists_perpFootOutside`); II.13 could not, and the resulting asymmetry was disclosed rather
than resolved by an implementation choice.

On **2026-09-12** the author relaxed S2 to bind `{B acute, C acute, A unrestricted}`. That domain
is still strictly weaker than `AcuteTriangle`, so II.13 still claims more than Fitzpatrick's "In
acute-angled triangles…" and the strengthening the original ruling wanted to preserve is
preserved; it is not the narrowing S2 forbids. It is also the domain both handoff scope documents
independently name as intended (`REPAIR_REQUIREMENTS_FINAL.tsv` `B2-RR10`;
`CONSTRUCTION_POSTCONDITIONS_FINAL.tsv` II.13, quoted above), and the exact antecedent of the
already-proved `exists_perpFootInside`. With `hC` bound, the existence conjunct is a theorem and
the asymmetry with II.12 disappears. Recorded in `books/book-ii/repair-v2/AUTHOR_DECISIONS.md`
("S2 — … **amended 2026-09-12**") and disclosed in `books/book-ii/DISCLOSED_DEVIATIONS.md`
(entry 1's 2026-09-12 addendum, entry 3's supersession note, and entry 4).

**The shape of the statement.** Two conjuncts, and the second is the old statement unchanged
except that its foot and figures are now universally quantified rather than parameters. The
first, `∃ D, PerpFootInside A B C D`, is the construction (proved, not admitted). The second
quantifies over **every** foot satisfying `PerpFootInside A B C D` and, for each, over every
figure representative — so the claim is not narrowed to the one foot the first conjunct happens
to produce, and this statement is strictly stronger than the one it replaces at the same angle
hypotheses, which had `D` and the figures as parameters and asserted nothing about existence.
(The `∀ D` is what keeps it stronger; uniqueness of the foot is true but is not available in this
base, so it is not relied on.)

**Instance base (`B2-RR02`, amended by `B2-RR04` and by S2's 2026-09-12 amendment).** Three
layers, each with its own reason — verbatim `PII_12.lean`'s three, for the same reasons.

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

*The construction layer (`B2-RR04`, new here as of the S2 amendment).* `[ElemCircleRay P]
[ElemCircleCircle P] [ElemAngleArm P] [ElemAngleCN5 P]`, which with `[ElemDim P] [ElemSAS P]
[ElemAngles P]` is **exactly `prop_I_12`'s own binder list**
(`Elements/BookI_12_22_23.lean`) and also `prop_I_16`'s and `prop_I_17`'s
(`Elements/BookI_16_18.lean`). The first conjunct is the perpendicular of I.12 together with the
position argument of I.16/I.17, so it cannot be stated below that base; this is not an arbitrary
strengthening but **the base of the very proposition Euclid cites here** — II.13's citation list
is I.12, II.7, I.47 (`handoff/book-ii-repair-v2/evidence/construction/book_ii_source_spec.md`).
It is the same layer `PII_12.lean` gained under `B2-RR04`, for the same construction.
`books/book-ii/repair-v2/RR02_BOUND_BASES.tsv`'s II.13 row is amended with this reason.

*The measurement layer (`B2-RR08`, 2026-09-12 — a **design change**, not a re-pin).*
`[ElemParallel P] [ElemAreaHalves P]`.  Until this stream the list stopped at the three layers
above and this file said, in their place, that this enunciation names no parallels and nothing
in the construction of the foot needs Post. 5.  Both halves of that remain true of the
*construction*; what was not true, and could not be known until the proposition was proved, is
that they are enough for the *conclusion*.  `Elements.BookII.prop_II_13_construction`
(`Elements/BookII/ObtuseSums.lean`) proves it, kernel-checked at `[propext, Classical.choice,
Quot.sound]`, and consumes exactly these two further classes at two places:

* **Prop. 1.47 on the squares the caller supplies.**  Rows 4 and 5 need the square on `BA` and
  the square on `AC` divided by the perpendicular's own chord, and this statement quantifies
  over **every** such square; a square merely *equal* to a dissected one is not dissected —
  `TransportConvex`, refuted at `[ElemArea P]` (`Elements/BookII/DissectTransport.lean`).
  `Elements.BookII.i47_sumOf_of_sqOn` (`Elements/BookII/CommonBase.lean` §5) closes that by
  locating the chord's foot through the **measure** and laying it off on the supplied square's
  own side [Prop. 1.3].  Its existence half is Prop. 1.44, application of areas, hence Post. 5
  and the bracketed halves.
* **The comparison.**  `L` and the composed figure `W` are sums of the same six magnitudes in
  two different orders — `{sq CD, X, X, sq DB}` with `{sq DB, sq DA}` against `{sq DC, sq DA}`
  with two copies of `{X, sq DB}` — and `Dissect` is order-rigid, so no lemma in the tree
  reorders a sum.  The comparison descends instead to segment arithmetic on one straight-line
  (`Elements/BookII/CommonBase.lean`), where the reordering is C.N. 3 for straight-lines; its
  existence half is the same Prop. 1.44.  Nothing in the conclusion dissects `L`, `T` or `R₂`.

The list above is now character-for-character `prop_I_47_full`'s
(`Elements/BookI_47_assembly.lean:362`) together with `[ElemAreaCN5 P]` — verbatim what
`prop_II_11` and `prop_II_14` bind, plus the strictness layer — and identical to `PII_12.lean`'s,
as the three layers above already were.  The widening is **measured**, not designed: the
demonstration exists and these two classes are what it consumes.  No countermodel is offered and
none should be read in: nothing here asserts the conclusion is *unprovable* at the narrower
base, only that the demonstration this repository carries is not available there.
`[UNVERIFIED]` beyond that.  `books/book-ii/repair-v2/RR02_BOUND_BASES.tsv`'s II.13 row records
it as a design change.  Every class named has a ℂ instance in `elements-model/` at HEAD; no
class is added.
-/

namespace Elements

variable {P : Type u} [ElemPlane P]

open ElemArea

@[euclid_canonical "II.13"]
theorem prop_II_13 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    [ElemAreaCN5 P] [ElemAreaHalves P]
    (A B C : P)
    (hABC : ¬ Collinear A B C) (hB : IsAcute A B C) (hC : IsAcute A C B) :
    (∃ D : P, PerpFootInside A B C D) ∧
    ∀ D : P, PerpFootInside A B C D →
      ∀ S₁ : Fig P, SqOn S₁ C B →
      ∀ S₂ : Fig P, SqOn S₂ B A →
      ∀ T : Fig P, SqOn T A C →
      ∀ R : Fig P, RectOn R C B B D →
      ∀ R₂ : Fig P, NTimes 2 R₂ R →
      ∀ L : Fig P, SumOf L [S₁, S₂] →
      FallsShortBy L R₂ T := by
  refine ⟨BookII.exists_perpFootInside hABC hB hC, ?_⟩
  intro D hpf S₁ hS₁ S₂ hS₂ T hT R hR R₂ hR₂ L hL
  exact BookII.prop_II_13_construction hABC hpf hS₁ hS₂ hT hR hR₂ hL

end Elements
