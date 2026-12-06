module

public import Elements.BookI_16_18
public import Elements.BookI_19_21
public import Elements.BookI_12_22_23

@[expose] public section


/-!
# Book I, Propositions 18 and 21

Stage E10.  This file closes the two gaps left by stages E7 (I.18) and E8 (I.21).

* `prop_I_18` — **PROVED**.  The greater side subtends the greater angle.
* Prop. 1.21 was **PROVED, entire, at stage E24**: `prop_I_21`
  (`Elements/BookI_39_40.lean`), from its sides clause `prop_I_21_sides` (same file, E24)
  and its angle clause `prop_I_21_angle` (`Elements/BookI_21_24_25.lean`, E12).  None of
  the three is stated or assumed in *this* file, which is stage E10, and nothing here depends
  on them.  E10's diagnosis of why the proposition looked blocked is kept under "What is not
  here" — **both of its blockers were wrong when they were written**, and that is boxed and
  argued there rather than quietly deleted.

Nothing here carries `[ElemParallel P]` — the Post.-5-neutrality invariant for I.1–I.28 —
and that is checkable from the signatures.  Everything quantifying over triangles carries
`[ElemDim P]`.  No `axiom` command, no `sorry`, no metric, no segment addition.

## How I.18 was unblocked

`REPORT-E7.md` §5 recorded three routes and three obstacles.  The route taken here is E7's
own third suggestion — reflection across the isosceles triangle by SAS — and its stated
obstacle, **outer transitivity of betweenness**, is discharged as a local theorem
(`btw_outer`) from `btw_total`, `btw_asymm` and the already-proved `btw_inner`.  It needs
no new assumption.

Consequently I.18 is proved **without** either of the two principles E7 named as blocking
Euclid's own route:

* no *right-hand substitution* in `AngLt` (`AngLt … → AngCong … → AngLt …`), and
* no *transitivity* of `AngLt`.

Euclid chains `∠ACB < ∠ADB ≅ ∠ABD < ∠ABC`, and both chain links are unavailable here.  The
proof below never forms the middle term as a comparison at all.  Instead it takes the
*witness* delivered by I.16 — a ray from `D` interior to `∠ADB` naming a copy of `∠ACB` —
runs it down to the side `AB` by **crossbar**, and reflects the resulting point across the
isosceles triangle `ABD` (`AB ≅ AD`) with SAS.  The reflected point `W'` lies on `AD`, hence
on `AC` by outer transitivity, hence interior to `∠ABC`; and SAS says it names a copy of
`∠ACB` on the arm `BA`.  That *is* `∠ACB < ∠ABC` by the definition of `AngLt`.  The
isosceles congruence of I.5 is not invoked separately — the single SAS that reflects the
witness carries it.

**Liveness finding — CORRECTED.**  This paragraph used to claim that `prop_I_18` is the
*first* consumer of `ElemAngles.crossbar` and that the field had had no consumer since stage
E0.  **Both are false.**  `ElemAngles.crossbar` was first consumed at stage **E6** by
`prop_I_7_dichotomy` (`Elements/BookI_07.lean`, called in its own proof), with two further
uses in that same file; `prop_I_7`'s "Consumes" paragraph totals them as "crossbar, three
times".  `Elements/BookI_07.lean` is strictly upstream of this file
(`BookI_18_21 ← BookI_16_18 ← BookI_07`), so those uses precede this one in every sense.
`Elements/BookI_16_18.lean`'s liveness note (stage E7) carried the same error, and now
corrects itself in place.

What survives, and is the defensible version of the claim: `DESIGN.md` §7's ledger
re-designated crossbar "I.12? I.20 ff.?" at E5 and E7 recorded that I.16/I.17 finish without
it, and **I.18 is the first *numbered proposition* whose own argument wants crossbar
essentially** — `AngLt`'s witness is an arbitrary interior *point*, and only crossbar converts
an interior ray into a point of the opposite side, where SAS can reach it.  I.7 consumes it
in auxiliary dichotomy lemmas, not in the shape I.18 needs.

`ElemAngles.post_4` still has no consumer *at this stage*; it acquired one at stage E14,
`prop_I_31` (`Elements/BookI_30_34.lean`).

## What I.18 pays for downstream

I.18 was the last unproved link under I.19 and I.20, and I.20 was the last unproved link
under `TriIneqHyp`, which I.22 and I.23 consume.  **Two** named hypotheses therefore fall
here — `I18Hyp` (discharged by `i18Hyp` below) and `TriIneqHyp` (by `triIneqHyp` below) — and
with them five *conditional statements* become unconditional
(`prop_I_19_unconditional`, `prop_I_20_unconditional`, `prop_I_20_of_sss`,
`prop_I_23_of_sss`, `prop_I_12_of_sss` below).  (The old wording said "three named
hypotheses" and then listed seven declarations, conflating the two kinds; only the first two
are `abbrev …Hyp` declarations.)  That leaves
`SSSHyp` (Prop. 1.8, underivable in this base — `docs/PLAN-I7-I8.md` §6) as the only open
assumption of the I.16–I.23 block.  (`EquidistOffLineHyp` stood beside it until stage V4,
when WS-E2 discharged it in place; see `Elements/BookI_Equidist.lean` §0.)

## The designation of I.19 and I.20 — and the assumption trade it makes

**[STAGE-V6 NOTE (WS-B2), controlling for everything below.]**  The `i18` parameter no
longer exists anywhere: `Elements/BookI_19_21.lean` now discharges it in place through
`i18Hyp_order` (`EuclidOrderI8.lesser_side_lesser_angle`, proved below that file), so
`prop_I_19`/`prop_I_20`/`prop_I_20_exists` are binder-free and this file's §3 forms are
plain re-exports.  The trade arithmetic below — and the "family member keeps the narrower
footprint" claim — is the **stage-E10 record**: the narrower footprints it describes were
given up at V6, when the witness's own `[ElemAngleArm P]`/`[ElemAngles P]` entered those
signatures (with `sss` already gone since WS-B1).  It is kept verbatim as the provenance
record of the designation decision.

**The decision.**  `prop_I_19_unconditional` and `prop_I_20_unconditional` (§3 below) are the
**selected public statements of Props. 1.19 and 1.20**, and are what the English edition
prints.  `prop_I_19` and `prop_I_20` (`Elements/BookI_19_21.lean`) remain as documented family
members with live consumers; they are not the primaries.  This closes audit action item
A-P1-01 (finding V2-R-001, "selected primaries assume the repository I.18 statement").

**There is no circularity, and there never was.**  `prop_I_18` is proved below, from I.16,
I.5-by-way-of-SAS, crossbar and `btw_outer`; nothing in that proof reaches I.19 or I.20.  The
`i18` parameter survives in `Elements/BookI_19_21.lean` for one reason: **this file imports
that one**, so the discharge has to be stated here.  It is an import-order artefact, not a
mathematical dependency.

**The trade, stated in full, because by raw count it goes the wrong way.**  Compare the
signatures as Lean prints them:

* `prop_I_19` — `[ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleCN5 P]`, and one named hypothesis, `i18 : I18Hyp P`.
* `prop_I_19_unconditional` — those six classes **plus `[ElemAngleArm P]` and
  `[ElemAngles P]`**, and **one** named hypothesis, `sss : SSSHyp P`.

So the re-designation **removes one named hypothesis and adds one, and widens the class
footprint by two classes**.  Counting binders it is now a wash, and the class widening is the
whole of the price.  That is the honest arithmetic and it is not glossed here.

*(Stage-E8 record, kept: as designated, `prop_I_19_unconditional` took **two** named
hypotheses, `sss : SSSHyp P` and `bis : EquidistOffLineHyp P`, so the trade then went the
wrong way by raw count — which is what the paragraphs below argue about.  Stage V4's WS-E2
discharged `EquidistOffLineHyp` for the whole development; the argument is left standing
because it is the reason the designation was made, and it did not depend on that second
hypothesis surviving.)*

**The justification is about the kind of assumption, not the number.**  `I18Hyp` is
*proposition-shaped* debt: Prop. 1.18 — a theorem this development proves, twenty lines
below — received back as a premise.  That is precisely the form of debt that hides a
proposition dependency from a declaration-level dependency graph, since the graph sees a
`Prop`-valued argument and not an edge to `prop_I_18`.  The audit makes exactly this point
about I.48 (finding V2-R-005), where I.47-shaped dissection content enters as a hypothesis and
is invisible to declaration-edge counts.  `SSSHyp` and `EquidistOffLineHyp`, by contrast, are
this development's two standing debts: declared, scoped, carried by most primaries of Book I
already, and reported in every public count.  Carrying them at I.19 and I.20 adds no new
*kind* of debt, only further instances of one already disclosed everywhere.  Trading a
concealed proposition dependency for disclosed standing ones is a gain in what a signature
discloses, which is the whole discipline of this development — and the class widening is the
price, paid openly.  (After WS-E2 only `SSSHyp` is left of the two.)

**"Unconditional" means free of `I18Hyp`, and nothing more.**  It does **not** mean
assumption-free, and nothing printed anywhere may let it read that way.
`prop_I_19_unconditional` and `prop_I_20_unconditional` each assume `SSSHyp` (Prop. 1.8,
underivable in this base — `docs/PLAN-I7-I8.md` §6), and each carries eight instance classes.  Read as "assumption-free", the suffix would be a worse overclaim than
the one this designation removes.

**The class widening, disclosed exactly** (read off `#check`, not reconstructed).
`prop_I_18` consumes `[ElemAngles P]` for crossbar and `[ElemAngleArm P]` for arm-invariance,
so discharging `i18` pushes both into the consumer's signature:

* I.19 gains **two** classes, `[ElemAngleArm P]` and `[ElemAngles P]` — `prop_I_19` carries
  neither.
* I.20 gains **one**, `[ElemAngles P]` — `prop_I_20` and `prop_I_20_exists` already carry
  `[ElemAngleArm P]` on their own account, for the arm-invariance step that renames `∠ADC`
  as `∠BDC`.

That is a genuine widening of what I.19 and I.20 consume, not a bookkeeping detail, and
keeping `prop_I_19`/`prop_I_20` in the family is what keeps the narrower footprint on the
record.

## What is not here — Proposition 1.21

Prop. 1.21 (on a triangle `ABC` with `D` inside, `BD + DC < BA + AC` and `∠BDC > ∠BAC`) was
**PROVED at stage E24**, `prop_I_21` (`Elements/BookI_39_40.lean`); its angle clause was
already `prop_I_21_angle` (`Elements/BookI_21_24_25.lean`) at stage E12, two stages after
this one.  Neither is stated or assumed in *this* file.

E10's verdict sentence here read that the proposition is "again passed over", and stage E8's
two blockers were re-examined against what had landed since — "one has narrowed and one has
not moved".  The re-examination follows unchanged, because it is the origin of a finding.

> **BOTH BLOCKERS BELOW WERE WRONG WHEN THEY WERE WRITTEN — flagged, not silently
> rewritten.**  Neither was overtaken by machinery E10 lacked; both routes were open at E10,
> and this file imports every ingredient.
>
> *The angle clause* is said below to need "the uniqueness half of angle transfer"
> (Hilbert III.4), because moving a witness interior to `∠BEC` into `∠BDC` demands a
> congruent copy "with a nameable arm".  **Refuted at stage E12**: `angLt_trans`
> (`Elements/BookI_21_24_25.lean`) is a theorem, and that file's header states the
> error exactly — **uniqueness is needed only to *recognise* a witness one is handed; it is
> not needed to *build* one.**  The witness is rebuilt: crossbar to the base, segment
> transfer onto the arms of the target angle, C.N. 2 for segments to carry the crossbar
> point across, SAS to read the copied angle off.  Crossbar and arm-invariance are fields;
> `segment_transfer` is in `Elements/BookI.lean`; `exists_part_of_segCong` is in
> `Elements/BookI_19_21.lean`, which this file imports directly.
>
> *The sum clause* is said below to need "an ordered-magnitude layer on segments modulo
> congruence — `DESIGN.md` §5.5's Book V seam".  **Refuted at stage E24**:
> `Elements/BookI_39_40.lean`'s header calls that judgement **"too pessimistic"**, and its
> §1 discussion gives the accounting — the clause "costs **no new principle whatever**: C.N. 2, C.N. 3,
> Prop. 1.20 and uniqueness of transfer, all already in the base".  The mistake was in the
> *rendering*, not the mathematics: the two sums were read as laid along **different** rays,
> which would indeed want an ordered magnitude.  Laid out from the **same point `B`** —
> produce `BA` to `F` with `AF ≅ AC`, produce `BD` to `G` with `DG ≅ DC` — the clause is
> literally `SegLt B G B F`, whose own definition is Euclid's "the less is equal to a part of
> the greater" and needs no common ray.  Euclid's two "add equals to both sides" steps become
> one comparison settled on a single ray and one settled by **subtraction** (C.N. 3).
>
> What survives in both is the description of *Euclid's own* proof — the two applications of
> I.16 chained through `∠BEC`, and the three-term sum `BA + AE + EC` with its two additions.
> Those are accurate.  The inference drawn from them, that the clauses are therefore
> unreachable on this base, is what is wrong.  The E10 diagnosis follows unchanged and is
> otherwise unreviewed.  Its source is `docs/REPORT-E10.md` §5, which is the historical
> record and was not edited; `Elements/BookI_19_21.lean`'s header (stage E8) is where the same
> reading was first written down.

**Angle clause — unchanged, and now precisely located.**  Euclid produces `BD` to meet `AC`
at `E`, then chains two applications of I.16: `∠BEC > ∠BAC` and `∠BDC > ∠BEC`.  This is
*transitivity of `AngLt`*, which `ElemAngleCN5` deliberately withholds (its doc-comment
argues at length that transitivity is strictly stronger than the assumed asymmetry).  The
trick that unblocked I.18 does **not** transfer.  There, the middle term was an angle of an
*isosceles* triangle, so the transport of the witness was an instance of SAS with an
explicit correspondence.  Here the middle term `∠BEC` sits in no congruence at all: to move
a witness interior to `∠BEC` into `∠BDC` one needs to know that `∠BEC` has a congruent copy
inside `∠BDC` *with a nameable arm*, which is Hilbert III.4's uniqueness clause.  I.23 as
proved here supplies existence only, and its `DISCLOSED NARROWING` says exactly why: (CC)
returns two intersection points with no way to name one, so neither side-of-line nor
uniqueness is available.  **I.21's angle clause needs the uniqueness half of angle transfer,
not its existence half.**  That is the sharpened form of E8's blocker.

**Sum clause — narrowed, still blocked.**  E8 said the sum clause was unwritable.  It is
now writable: `SumSegGt` (`Elements/BookI_12_22_23.lean`) renders "two taken together exceed
a third" without addition, and the four-slot analogue "two taken together are less than two
taken together" is a routine variant of it.  What is still missing is what E8 identified
correctly: Euclid's proof adds equals to both sides of an inequality *twice*, and chains
through a **three**-term sum (`BA + AE + EC`).  `SumSegGt` is a two-term layout; the one
piece of additive monotonicity this base has, `diff_lt_of_sum_gt`, subtracts from a two-term
sum and does not iterate.  Supplying the chain means an ordered-magnitude layer on segments
modulo congruence — `DESIGN.md` §5.5's Book V seam — or a hypothesis that is essentially the
proposition.  Neither is this stage's business, and inventing segment addition is forbidden.

So I.21 waits on: (a) uniqueness of angle transfer, and (b) a segment-magnitude layer.  Both
are structural, both are recorded elsewhere as deliberate omissions, and neither is a defect
of this file.

*End of the stage-E10 text.*  It waited on neither: (a) fell at E12 and (b) at E24, each
without a new principle.  Prop. 1.21 is `prop_I_21`, in `Elements/BookI_39_40.lean`.
-/

namespace Elements

universe u

/-! ############################################################################
    # §1  Outer transitivity of betweenness
    ############################################################################ -/

section Order

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY.  **Outer transitivity of betweenness** (Hilbert's Theorem 3).  From `Btw A X D`
and `Btw A D C` follows `Btw A X C`: a point inside an initial part of a segment is inside
the whole.  Euclid: diagrammatic throughout, and the *only* thing that stood between stage
E7 and Prop. 1.18 (`REPORT-E7.md` §5).

Proof: `A`, `X`, `C` lie on one line (`A ≠ D` identifies the two lines of the hypotheses),
and `X ≠ C` because `btw_inner` would otherwise give `Btw X D X`.  Line trichotomy
(`btw_total`) leaves three placements, and `btw_inner` plus `btw_asymm` kill the other two:
`Btw X A C` would force `Btw X A D`, contradicting `Btw A X D`; `Btw A C X` would force both
`Btw C X D` and `Btw X C D`.

No new assumption: `btw_total`, `btw_asymm`, `btw_symm`, `line_unique` and the derived
`btw_inner`.  `[ElemDim P]` is inherited from `btw_inner`.
-/
theorem btw_outer [ElemDim P] {A X D C : P} (h₁ : Btw A X D) (h₂ : Btw A D C) :
    Btw A X C := by
  have hAX : A ≠ X := ne₁₂_of_btw h₁
  have hAD : A ≠ D := ne₁₂_of_btw h₂
  have hAC : A ≠ C := ne₁₃_of_btw h₂
  have hXC : X ≠ C := by
    intro he
    rw [← he] at h₂
    exact absurd rfl (ne₁₃_of_btw (btw_inner h₁ h₂))
  obtain ⟨g, hAg, hXg, hDg⟩ := ElemPlane.btw_collinear h₁
  obtain ⟨m, hAm, hDm, hCm⟩ := ElemPlane.btw_collinear h₂
  have hmg : m = g := ElemPlane.line_unique hAD hAm hDm hAg hDg
  have hCg : On C g := hmg ▸ hCm
  rcases ElemPlane.btw_total hAg hXg hCg hAX hXC hAC with h | h | h
  · exact h
  · -- `Btw X A C`: then `Btw X A D`, contradicting `Btw A X D` by asymmetry
    exact absurd h₁ (ElemPlane.btw_asymm
      (ElemPlane.btw_symm (btw_inner (ElemPlane.btw_symm h₂) (ElemPlane.btw_symm h))))
  · -- `Btw A C X`: then `Btw C X D` and `Btw X C D` together
    exact absurd (btw_inner h h₁)
      (ElemPlane.btw_asymm (ElemPlane.btw_symm (btw_inner h₂ h)))

end Order

/-! ############################################################################
    # §2  Proposition 1.18
    ############################################################################ -/

section Eighteen

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.18.**

> "In any triangle, the greater side subtends the greater angle."

For a genuine triangle `ABC` with `AB` less than `AC`, the angle at `B` is greater than the
angle at `C`.  Stated in exactly the shape `I18Hyp` (`Elements/BookI_19_21.lean`) asks for,
so that it discharges I.19's and I.20's named hypothesis verbatim.

**Euclid's construction, followed.**  `SegLt A B A C` *is*, by definition, a point `D` with
`Btw A D C` and `AB ≅ AD` — Euclid's "let `AD`, equal to `AB`, have been cut off from `AC`,
the greater" [Prop. 1.3], already packaged in the hypothesis.  Join `BD`.  In the triangle
`BCD` the side `CD` produced beyond `D` reaches `A`, so `∠ADB` is its exterior angle and
exceeds the interior and opposite `∠BCD` [Prop. 1.16, adjacent clause]; and `∠BCD` is
`∠ACB` renamed, because `D` lies on the ray `C→A` [arm-invariance].

**Where this proof leaves Euclid, and why it is not a weakening.**  Euclid finishes
`∠ACB < ∠ADB ≅ ∠ABD < ∠ABC` — a chain needing right-hand substitution in `AngLt` and
transitivity of `AngLt`, neither of which this base grants (`ElemAngleCN5`'s doc-comment
refuses both).  Here the chain is never formed.  `∠ACB < ∠ADB` hands over a *witness*: a
point `X` interior to `∠ADB` with `∠ACB ≅ ∠ADX`.  Crossbar runs the ray `D→X` down to a
point `W` strictly inside the side `AB`, and arm-invariance renames `∠ADX` as `∠ADW`.  Now
reflect: lay `AW` off along `AD` [Prop. 1.3 — legitimate because `AW < AB ≅ AD`], giving
`W'` with `Btw A W' D`.  The triangles `ABW'` and `ADW` have `AB ≅ AD`, `AW' ≅ AW` and the
same angle at `A` (both are `∠BAD`, by arm-invariance on each arm), so SAS gives
`∠ABW' ≅ ∠ADW ≅ ∠ACB`.  Finally `Btw A W' D` and `Btw A D C` give `Btw A W' C`
[`btw_outer`], so `W'` is interior to `∠ABC`.  A point interior to `∠ABC`, on the arm `BA`,
naming a copy of `∠ACB`: that is the definition of `AngLt A C B A B C`.

The conclusion is Euclid's, in full strength and on a definite arm.  What differs is the
route, and it differs precisely in order to avoid assuming what Euclid's route would need.

**Consumes**: `[ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS] [ElemAngleArm]
[ElemAngleCN5] [ElemAngles]`, and the named hypothesis `sss` — inherited from Prop. 1.16,
which bisects a side by Prop. 1.10.  `[ElemAngles]` is new here and is for crossbar alone;
see the file header's liveness finding.  `[ElemAngleCN5]` arrives at stage V4 with WS-E2's
discharge of `EquidistOffLineHyp`, through `equidist_off_line`; before that this proposition
threaded a second named hypothesis, `bis`, instead.  **Not** consumed: `[ElemParallel]`.
-/
theorem prop_I_18 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C : P} (hnc : ¬ Collinear A B C) (hlt : SegLt A B A C) :
    AngLt A C B A B C := by
  -- the cut-off point is the witness of `AB < AC`  [Prop. 1.3, already in the hypothesis]
  obtain ⟨D, hADC, hABAD⟩ := hlt
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hAD : A ≠ D := ne₁₂_of_btw hADC
  have hDC : D ≠ C := ne₂₃_of_btw hADC
  -- the line `AC`, carrying `D`; `B` is off it
  obtain ⟨g, hAg, hCg⟩ := ElemPlane.post_1 hAC
  have hDg : On D g := onMid_of_btw hADC hAg hCg
  have hBg : ¬ On B g := fun h => hnc ⟨g, hAg, h, hCg⟩
  have hnABD : ¬ Collinear A B D := fun ⟨l, hAl, hBl, hDl⟩ =>
    hBg (ElemPlane.line_unique hAD hAl hDl hAg hDg ▸ hBl)
  have hnBCD : ¬ Collinear B C D := fun ⟨l, hBl, hCl, hDl⟩ =>
    hBg (ElemPlane.line_unique (Ne.symm' hDC) hCl hDl hCg hDg ▸ hBl)
  -- `∠BCD < ∠ADB`  [Prop. 1.16, adjacent clause, on `BCD` with `CD` produced to `A`]
  have h16 : AngLt B C D A D B :=
    prop_I_16_adjacent hnBCD (ElemPlane.btw_symm hADC)
  -- `∠ACB ≅ ∠DCB`  [arm-invariance: `D` is on the ray `C→A`]
  have harmC : AngCong A C B D C B :=
    ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hADC)) hDC
  have h16' : AngLt A C B A D B :=
    angLt_congr_left h16 (angCong_flip_left (angCong_symm harmC))
  -- the witness of `∠ACB < ∠ADB`
  obtain ⟨X, hXint, hXcong⟩ := h16'
  -- crossbar: the ray `D→X` meets the side `AB` at `W`
  -- NOT the first consumer of `crossbar` — that is `prop_I_7_dichotomy`
  -- (`Elements/BookI_07.lean`, stage E6).  This is the first *numbered proposition*
  -- whose own argument wants crossbar essentially; see the file header.
  obtain ⟨W, hAWB, hDXW⟩ := ElemAngles.crossbar hXint
  have hAW : A ≠ W := ne₁₂_of_btw hAWB
  obtain ⟨n, hAn, hBn⟩ := ElemPlane.post_1 hAB
  have hWn : On W n := onMid_of_btw hAWB hAn hBn
  have hDn : ¬ On D n := fun h => hnABD ⟨n, hAn, hBn, h⟩
  have hWD : W ≠ D := fun he => hDn (he ▸ hWn)
  -- `∠ADX` is `∠ADW`  [arm-invariance along the ray `D→X`]
  have harmD : AngCong A D X A D W :=
    angCong_flip_right (angCong_flip_left (ElemAngleArm.arm (Y := A) hDXW hWD))
  have hADW : AngCong A C B A D W := angCong_trans' hXcong harmD
  -- lay `AW` off along `AD`: it lands strictly inside, since `AW < AB ≅ AD`  [Prop. 1.3]
  have hltWD : SegLt A W A D :=
    segLt_congr_greater ⟨W, hAWB, segCong_refl A W⟩ hABAD hAD
  obtain ⟨W', hAW'D, hAW'AW⟩ := prop_I_3 hAW hltWD
  have hAW' : A ≠ W' := ne₁₂_of_btw hAW'D
  have hAW'C : Btw A W' C := btw_outer hAW'D hADC
  have hW'g : On W' g := onMid_of_btw hAW'C hAg hCg
  -- the two triangles of the reflection
  have hnABW' : ¬ Collinear A B W' := fun ⟨l, hAl, hBl, hW'l⟩ =>
    hBg (ElemPlane.line_unique hAW' hAl hW'l hAg hW'g ▸ hBl)
  have hnADW : ¬ Collinear A D W := fun ⟨l, hAl, hDl, hWl⟩ =>
    hDn (ElemPlane.line_unique hAW hAl hWl hAn hWn ▸ hDl)
  -- the included angle at `A` is `∠BAD` read two ways  [arm-invariance on each arm]
  have s1 : AngCong D A B W' A B :=
    ElemAngleArm.arm (onRay_of_btw_mid hAW'D) (Ne.symm' hAW')
  have s2 : AngCong B A D W A D :=
    ElemAngleArm.arm (onRay_of_btw_mid hAWB) (Ne.symm' hAW)
  have hangA : AngCong B A W' D A W :=
    angCong_trans' (angCong_flip_left (angCong_flip_right (angCong_symm s1)))
      (angCong_flip_right s2)
  -- SAS on `ABW' ↔ ADW`  [Prop. 1.4]
  have hsas := ElemSAS.sas hnABW' hnADW hABAD hAW'AW hangA
  have hABW' : AngCong A C B A B W' := angCong_trans' hADW (angCong_symm hsas.2.1)
  -- `W'` is interior to `∠ABC`, because it lies strictly inside the side `AC`
  have hint : InteriorAngle A B C W' :=
    interiorAngle_symm (interiorAngle_of_btw (fun h => hnc h.perm₂₃) hAW'C)
  exact ⟨W', hint, hABW'⟩

/--
**Prop. 1.18 in the shape `Elements/BookI_19_21.lean` asks for.**  Through V5 this term
discharged the `i18` parameter of `prop_I_19`, `prop_I_20` and `prop_I_20_exists` at their
call sites; as of V6/WS-B2 those binders are gone — discharged in place by
`Elements.i18Hyp_order` (`EuclidOrderI8.lesser_side_lesser_angle`, the Euclid-order route)
— so this form is kept as the record that `prop_I_18` yields the same content.
-/
theorem i18Hyp [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    : I18Hyp P :=
  fun hnc hlt => prop_I_18 hnc hlt

end Eighteen

/-! ############################################################################
    # §3  What I.18 discharges downstream
    ############################################################################ -/

section Downstream

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.20 — THE SELECTED PRIMARY.**  The triangle inequality in the laying-out
rendering of stage E8.  Through V5 this was `prop_I_20_exists` "with the `i18` hypothesis
discharged" (and, until WS-B1, carrying `sss`); as of V6/WS-B2 `prop_I_20_exists` itself
carries no binder, so this is a plain re-export under the designated public name.
`_unconditional` means **free of `I18Hyp`**, and nothing more; the historical trade is set
out in this file's header, "The designation of I.19 and I.20".  `prop_I_20` and
`prop_I_20_exists` (`Elements/BookI_19_21.lean`) and `prop_I_20_of_sss` below are the
family members.
-/
theorem prop_I_20_unconditional [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C : P}
    (hnc : ¬ Collinear A B C) :
    ∃ D : P, Btw B A D ∧ SegCong A D A C ∧ SegLt B C B D :=
  prop_I_20_exists hnc

/--
**Proposition 1.19 — THE SELECTED PRIMARY.**  The converse of I.18.  Through V5 this was
`prop_I_19` "with the `i18` hypothesis discharged" (and, until WS-B1, carrying `sss`); as
of V6/WS-B2 `prop_I_19` itself carries no binder, so this is a plain re-export under the
designated public name.  `_unconditional` means **free of `I18Hyp`**, and nothing more;
the historical trade is set out in this file's header, "The designation of I.19 and I.20".
`prop_I_19` remains as a family member with live consumers; it is not the primary.
-/
theorem prop_I_19_unconditional [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C : P}
    (hnc : ¬ Collinear A B C) (hgt : AngLt A C B C B A) :
    SegLt A B A C :=
  prop_I_19 hnc hgt

/-- **Prop. 1.20 (the laying-out form with the point `D` given).**  A FAMILY MEMBER, the
companion of the selected primary `prop_I_20_unconditional`: that one produces the
laying-out point, this one takes any such point as given.  Since V6/WS-B2 both are plain
re-exports (`prop_I_20`'s former `i18` hypothesis is discharged in place).  The edition
prints both, since neither alone says what Euclid's I.20 says. -/
theorem prop_I_20_of_sss [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P}
    (hnc : ¬ Collinear A B C) (hD : Btw B A D) (hAD : SegCong A D A C) :
    SegLt B C B D :=
  prop_I_20 hnc hD hAD

/--
**`TriIneqHyp` is a THEOREM.**  The named hypothesis that `prop_I_23` and `prop_I_12`
(`Elements/BookI_12_22_23.lean`) carried through V5 — "for a triangle `XYZ`, the two sides
at `X` taken together exceed the side opposite `X`" — falls straight out of I.20's
laying-out form.

**HISTORICAL since V6/WS-B2, and NOT the canonical discharge witness.**  This derivation
runs through `prop_I_20_unconditional`, i.e. through I.20, so supplying it to I.12 would
put I.20 into I.12's transitive closure — the discharge choice
`PROOF_ORDER_RECONCILIATION.tsv` (row I.12→I.20) forbids.  The canonical binders were
removed at V6 and discharged in place by `Elements.triIneqHyp_order`
(`Elements/BookI_12_22_23.lean`), proved from `EuclidOrderI8.sumSegGt_of_triangle` with
numbered closure `{I.1, I.2, I.3, I.5, I.7}`.  This theorem is kept as the record that
Euclid's own I.20 does yield the fact.

The two renderings of "taken together" reconcile exactly, which is the point: `SumSegGt`
asks for *some* straight-line cut into a part congruent to each summand and exceeding the
third side, and `prop_I_20_exists` produces one — the line `Y→X→D` of Euclid's own I.20
construction, cut at `X`.  No addition, no magnitude, and no fresh assumption.
-/
theorem triIneqHyp [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    : TriIneqHyp P := by
  intro X Y Z hnc
  obtain ⟨D, hD, hcong, hlt⟩ := prop_I_20_unconditional hnc
  exact ⟨Y, X, D, hD, segCong_refl Y X, hcong, hlt⟩

/-- **Prop. 1.23 (angle transfer) — HISTORICAL RE-EXPORT.**  Through V5 this was "the
canonical `prop_I_23` with its `tri` hypothesis discharged" (through `triIneqHyp` above,
i.e. through I.20).  As of V6/WS-B2 the canonical `prop_I_23` carries no `tri` binder — it
is discharged in place by `triIneqHyp_order`, the Euclid-order route — so this form is now
a plain re-export, kept for its consumers and as the record of the old name. -/
theorem prop_I_23_of_sss [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A R C D E : P} (hAR : A ≠ R) (hnc : ¬ Collinear D C E) :
    ∃ F G : P, OnRay A R F ∧ ¬ Collinear A F G ∧ AngCong D C E F A G :=
  prop_I_23 hAR hnc

/-- **Prop. 1.12 (the perpendicular from a point to a line) — HISTORICAL RE-EXPORT.**
Through V5 this was "the canonical `prop_I_12` with its `tri` hypothesis discharged"
(through `triIneqHyp` above, i.e. through I.20 — which is precisely the discharge choice
V6/WS-B2 forbids for I.12, `PROOF_ORDER_RECONCILIATION.tsv` row I.12→I.20).  As of V6 the
canonical `prop_I_12` discharges the side-sum fact in place by `triIneqHyp_order`
(Euclid-order route, closure `{I.1, I.2, I.3, I.5, I.7}`), so this form is now a plain
re-export whose closure contains no I.20 content. -/
theorem prop_I_12_of_sss [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {l : Line P} {C : P} (hCl : ¬ On C l) :
    ∃ H W : P, On H l ∧ On W l ∧ W ≠ H ∧ IsRight W H C :=
  prop_I_12 hCl

end Downstream

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else; the semantic guard is `Elements/Model.lean`. -/

/-- info: 'Elements.btw_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms btw_outer

/-- info: 'Elements.prop_I_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_18

/-- info: 'Elements.i18Hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i18Hyp

/-- info: 'Elements.triIneqHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triIneqHyp

/--
info: 'Elements.prop_I_23_of_sss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_I_23_of_sss

/--
info: 'Elements.prop_I_19_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_I_19_unconditional

/--
info: 'Elements.prop_I_20_of_sss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_I_20_of_sss

/--
info: 'Elements.prop_I_12_of_sss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_I_12_of_sss

end Elements
