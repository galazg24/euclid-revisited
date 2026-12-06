module

public import Elements.BookI
public import Elements.EuclidOrderI8.SideAngle

@[expose] public section


/-!
# Book I, Propositions 19–21

Stage E8.

* `prop_I_19` — **PROVED** (from the then-pending I.18, as a named hypothesis): in a
  triangle, the greater angle is subtended by the greater side.
* `prop_I_20` — **PROVED** (same hypothesis): the triangle inequality, rendered without
  segment addition; see "How `taken together` is rendered" below.
* Prop. 1.21 was **PROVED, entire, at stage E24**: `prop_I_21`
  (`Elements/BookI_39_40.lean`), from its sides clause `prop_I_21_sides` (same file, E24)
  and its angle clause `prop_I_21_angle` (`Elements/BookI_21_24_25.lean`, E12).  None of
  the three is stated or assumed in *this* file, which is stage E8, and nothing here depends
  on them.  This file is where the two blockers were first diagnosed; **both diagnoses were
  wrong when they were written**, and "What is not here, and why" now says so in place,
  keeping the E8 argument intact.

## DESIGNATION — the two theorems below are NOT the selected primaries for I.19 and I.20

Stage E10 proved Prop. 1.18 (`prop_I_18`, `Elements/BookI_18_21.lean`) and discharged the
`i18` parameter of both theorems below (`prop_I_19_unconditional` and
`prop_I_20_unconditional`, same file).  **Those discharged forms are the selected public
statements of I.19 and I.20, and are what the English edition prints.**  The two theorems in
this file are retained as *family members* — they have live internal consumers
(twice inside `prop_I_21_angle`, `Elements/BookI_21_24_25.lean`, and, through `prop_I_20_exists`,
`Elements/BookI_12_22_23.lean`), and their weaker class footprint is worth keeping visible.

**Why the `i18` parameter was still here through V5 — and is now GONE (V6, WS-B2).**  Not
because of any circularity, and not because I.18 was in doubt.  `Elements/BookI_18_21.lean`
*imports* this file; a Lean declaration cannot call one that is defined downstream of it.
The parameter was a **file-ordering artefact**, and the discharge lived one file later
precisely because that is where `prop_I_18` is.  Nothing in the proofs below depends on
I.18's content in any way Euclid's own I.19 does not.  At V6 the artefact was removed:
`EuclidOrderI8.lesser_side_lesser_angle` (T11c, `Elements/EuclidOrderI8/SideAngle.lean`)
proves exactly `I18Hyp`'s statement *below* this file in the import DAG, so `i18Hyp_order`
discharges the three binders in place — at the disclosed price of `[ElemAngleArm P]` and
`[ElemAngles P]` joining the signatures (the witness's own footprint).

**A caution about the `_unconditional` suffix.**  It means *free of `I18Hyp`*.  It does not
mean assumption-free: those forms assume `SSSHyp` — one named hypothesis traded for one, and
for two until stage V4's WS-E2 discharged `EquidistOffLineHyp` — and carry more classes than
the theorems here (I.19 gains
`[ElemAngleArm P]` and `[ElemAngles P]`; I.20 gains `[ElemAngles P]`).  The trade is written
out in full in the header of `Elements/BookI_18_21.lean`, section "The designation of I.19 and
I.20".

Nothing in this file carries `[ElemParallel P]` — the Post.-5-neutrality invariant for
I.1–I.28 — and that is checkable from the four signatures below.  Everything that
quantifies over triangles carries `[ElemDim P]`.

## The segment-comparison toolkit this stage had to build first

Euclid's I.19 is a trichotomy argument: "`AC` is not less than `AB`, nor equal to it, so it
is greater".  The trichotomy of segment comparison is *not* in this base, and it is not
immediate, because the comparison relation `SegLt` is defined by an interior witness
(`SegLt A B C D := ∃ E, Btw C E D ∧ SegCong A B C E`) and nothing so far transports such a
witness across a congruence.  Three lemmas supply it:

* `exists_part_of_segCong` — a part of a segment has a corresponding part in any congruent
  segment.  **This is the second consumer of the Block A field `cn2_seg` (C.N. 2 for
  segments)** — the first is `supplements_cong` (`Elements/BookI_13_15.lean`, which calls
  `cn2_seg` inside its own proof, stage E3), which this file's claim of primacy overlooked.  `DESIGN.md` §7's liveness
  ledger had the field waiting for the I.35 area block, and it is that prediction that failed:
  C.N. 2 was consumed at I.13 and again here, long before any area arithmetic.  What *is*
  first here is the use that makes segment **comparison** well defined on congruence classes.
* `segLt_congr_right` — the right-hand substitution `AB < CD → CD ≅ EF → AB < EF`.  Note
  the contrast with angles, where the corresponding substitution is *underivable* and
  deliberately unassumed (`ElemAngleCN5`'s doc-comment): segments have C.N. 2 in its
  collinear form, angles have no angle-C.N. 2 in this base.
* `segLt_trichotomy` — exactly one of `AB < CD`, `AB ≅ CD`, `CD < AB` holds (the
  exclusivity half is already `seg_asymm`/`not_segLt_of_segCong`; this is the exhaustive
  half).  `DESIGN.md` §3 flagged that "after I.3, general comparison trichotomy is
  derivable"; this is that derivation, and it consumes the two continuity classes only
  through `segment_transfer`.

## How "two sides taken together" is rendered in I.20 — the design question of this stage

There is no addition of segments in this base: no magnitude, no monoid, and `cn2_seg` is
only a *congruence* of collinear wholes, not a sum operation.  So "`BA` and `AC` taken
together are greater than `BC`" cannot be written `BA + AC > BC`.

**The rendering chosen is Euclid's own construction, kept as the statement.**  His proof
produces the sum as a single straight-line: `BA` is produced beyond `A` to a point `D` with
`AD ≅ AC`, and the whole line `BD` *is* "`BA` and `AC` taken together" — laid end to end
along one line, which is precisely what Euclid's "taken together" means for straight-lines.
The theorem then reads

> for every `D` with `Btw B A D` and `AD ≅ AC`:  `BC < BD`.

Two points about this rendering, disclosed rather than buried:

1. It is a **universally quantified** statement over the laying-out point `D`, not a
   statement about one chosen `D`; together with `prop_I_20_exists` (which produces such a
   `D`, so the statement is not vacuous) it says everything the numeric form says.  It is
   *stronger* than an existential rendering would be.
2. It is **not weaker** than the numeric form: any two segments congruent to `BA` and `AC`
   laid end to end from `B` give a `D` satisfying the hypotheses, because the layout point
   is determined up to identity (transfer uniqueness, `onRay_cong_unique`).  What it does
   not do is give a *term* `BA + AC` that could be compared with a third sum without a
   common vertex — and that is exactly the expressive gap that was thought to kill I.21
   below.  **It does not**: I.21's two sums *can* be given a common vertex, and stage E24
   gives them one.  See the box in "What is not here, and why".

## What is not here, and why (no `sorry`, no silent weakening)

Prop. 1.21 was **PROVED, entire, at stage E24** — `prop_I_21`
(`Elements/BookI_39_40.lean`), from `prop_I_21_sides` (same file) and `prop_I_21_angle`
(`Elements/BookI_21_24_25.lean`, stage E12).  It is not stated or assumed in *this* file,
which is stage E8; nothing below is a hypothesis standing in for it, and there is no `sorry`
and no silent weakening.

**This section is the origin of the repository's most-propagated wrong diagnosis, and is kept
for that reason.**  Its verdict sentence read that Prop. 1.21 is passed over because "both of
its clauses are blocked, each for a reason that is a finding rather than an accident".  The
two reasons are indeed findings — but findings of *error*: both were wrong at the time of
writing, not overtaken later.  `docs/REPORT-E10.md` §5 repeats the sum-clause reason,
`Elements/BookI_18_21.lean` (stage E10) repeats it again, and
`Elements/BookI_21_24_25.lean`'s §"Disclosed narrowing" (stage E12) repeats it a third time; all three now carry the
correction, and this is where it started.

> **BOTH BLOCKERS BELOW WERE WRONG WHEN THEY WERE WRITTEN — flagged, not silently
> rewritten.**
>
> *The sum clause.*  The text below says the two sums must be compared while sharing
> "neither vertex nor ray", so that closing the clause needs `x < y → x + z < y + z` and
> hence "an ordered-magnitude structure on segments modulo congruence", `DESIGN.md` §5.5's
> Book V seam.  **Refuted at stage E24.**  `Elements/BookI_39_40.lean`'s header calls this
> judgement **"too pessimistic"**, and its §1 discussion gives the accounting: the clause "costs **no
> new principle whatever**: C.N. 2, C.N. 3, Prop. 1.20 and uniqueness of transfer, all
> already in the base".  All four were in the base at stage E8 — they are `cn2_seg`,
> `cn3_seg`, `prop_I_20` in this very file, and `onRay_cong_unique`.
>
> **The mistake was in the *rendering*, not in the mathematics.**  The premise "two
> *different* rays" is false, and it is false by choice of construction rather than by any
> new machinery.  Lay both sums out from the **same point `B`**: produce `BA` beyond `A` to
> `F` with `AF ≅ AC`, and produce `BD` beyond `D` to `G` with `DG ≅ DC`.  Then `BF` is
> "`BA` and `AC` taken together", `BG` is "`BD` and `DC` taken together", both issue from
> `B`, and the clause is literally `SegLt B G B F` — whose own definition is Euclid's "the
> less is equal to a part of the greater", needing no common ray and no magnitude.  This is
> the *same* end-to-end rendering §"How `taken together` is rendered" defends for I.20; what
> the paragraph above got wrong is only its own claim that the rendering "does not survive
> the chain".
>
> **What replaces "add equals to both sides".**  Euclid's two additions become one comparison
> settled on a single ray (Prop. 1.20 in triangle `EDC`, plus uniqueness of transfer) and one
> settled by **subtraction**, C.N. 3 — not addition at all.  So the three-term sum
> `BA + AE + EC` described below is a correct account of *Euclid's* proof and simply is not
> the proof that was needed.
>
> *The angle clause.*  The text below says it needs transitivity of `AngLt`, which is refused
> because it "demands transporting an interior ray into a congruent angle, i.e. angle
> transfer (Hilbert III.4)" and so must wait for I.23.  The dependence on I.23 is real; the
> conclusion is not.  **Refuted at stage E12**: `angLt_trans`
> (`Elements/BookI_21_24_25.lean`) is a theorem, and that file's header names the
> error — **III.4-uniqueness is needed only to *recognise* a witness one is handed; it is
> not needed to *build* one.**  The witness is rebuilt by crossbar, segment transfer onto the
> arms, C.N. 2 for segments, and SAS.  What survives is the observation that I.21 is the
> first proposition of Book I whose own argument wants the principle this track withholds
> until I.23 — E12 is after I.23, and takes it by the honest door.
>
> The stage-E8 text follows unchanged and is otherwise unreviewed.

The E8 diagnosis, verbatim:

*The sum clause* (`BD` and `DC` are together less than `BA` and `AC`) needs to compare two
sums **neither of which shares a vertex-and-ray with the other**: Euclid's proof chains
three comparisons (`BA + AE > BE`, then `+EC` on both sides, then `EC + ED > DC`, then
`+BD`), and each "add the same to both" step is a C.N.-2-on-comparisons move —
`x < y → x + z < y + z` — for which this base has no vehicle at all.  The end-to-end
rendering used for I.20 does not survive the chain: laying `BD` and `DC` end to end from
`B` and laying `BA` and `AC` end to end from `B` produce points on two *different* rays,
and comparing them needs transfer plus the missing monotonicity, i.e. an ordered-magnitude
structure on segments modulo congruence.  That structure is `DESIGN.md` §5.5's Book V
seam (`Magnitude₀`), and it is deliberately not built here.  Stating I.21's sum clause with
the apparatus available would have meant either inventing a segment-addition primitive —
forbidden — or a hypothesis so large as to be the proposition itself.

*The angle clause* (`∠BDC` is greater than `∠BAC`) needs **transitivity of `AngLt`**:
Euclid gets it by two applications of I.16 (`∠BDC > ∠BEC` and `∠BEC > ∠BAC`) and then
chains.  `ElemAngleCN5` assumes *asymmetry* of `AngLt` and its own doc-comment records, at
length, why transitivity is refused: it is strictly stronger, and it demands transporting an
interior ray into a congruent angle, i.e. angle transfer (Hilbert III.4) — which Euclid
**proves** at I.23 and which this track must therefore not assume.  So I.21's angle clause
is not merely unproved here; it is the first proposition of Book I that *wants* the
principle this base is designed to withhold until I.23.  It additionally consumes I.16 and
a crossbar-driven construction of the point `E` in which `BD` produced meets `AC`.

Recorded for the stage that has I.23 and a segment-magnitude layer.

*End of the stage-E8 text.*  The stage that has I.23 is E12 and closed the angle clause; the
segment-magnitude layer was never built and was never needed, and E24 closed the sum clause
without it.  Prop. 1.21 entire is `prop_I_21`, in `Elements/BookI_39_40.lean`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## The named hypothesis (lesson-L5 protocol: NOT a field, NOT an axiom) -/

/--
**Prop. 1.18, PENDING — taken as a named hypothesis, not assumed as a field.**

> "In any triangle, the greater side subtends the greater angle."

Stated in the shape the proofs below consume: in the triangle `ABC`, if the side `AB` is
less than the side `AC` then the angle `∠ACB` (which `AB` subtends) is less than the angle
`∠ABC` (which `AC` subtends).  The non-collinearity premise is Def. 1.19's "triangle",
exactly as in `ElemSAS.sas`.

This is Euclid's own I.18, which he *proves* (from I.5 and I.16); it is a hypothesis here
only because I.18 was not yet available in this repository when this file was written.
**No `axiom` command is used anywhere in this file, and no field is added to
`Elements/Axioms.lean`.**

**STATUS — DISCHARGED, and as of V6 the parameter is gone too.**  This paragraph used to
say that when I.18 landed, "every occurrence of `i18` below is discharged by `prop_I_18`
and the parameter disappears".  The first half happened at stage E10; the second could not
happen *from that direction* — `i18Hyp` (`Elements/BookI_18_21.lean`) lives in a file that
imports this one, which is why V5 still carried the binders as an import-order artefact.
V6/WS-B2 removed them from the other direction: `i18Hyp_order` below discharges the
hypothesis from `EuclidOrderI8.lesser_side_lesser_angle`, which is proved *below* this
file.  `I18Hyp` was never an open debt of this development; now it is not a binder either.
The abbreviation is kept as the type of the discharge witnesses.
-/
abbrev I18Hyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {A B C : P}, ¬ Collinear A B C → SegLt A B A C → AngLt A C B A B C

/-! ## `i18Hyp_order` — the V6/WS-B2 discharge, from the Euclid-order I.8 module

The doc-comment above records that `I18Hyp` survived in the signatures below as an
import-order artefact: its discharge `i18Hyp` (via `prop_I_18`) lives in
`Elements/BookI_18_21.lean`, which imports this file.  V6/WS-B2 removes the artefact:
`EuclidOrderI8.lesser_side_lesser_angle` (`Elements/EuclidOrderI8/SideAngle.lean`, T11c)
states exactly `I18Hyp`'s defining quantifier, is proved on the proposition-order-pure
route with numbered closure `{I.1, I.2, I.3, I.5, I.7}`, and sits *below* this file in the
import DAG — so the three binders below are discharged in place and the parameter is gone.
The price, disclosed: the witness needs `[ElemAngleArm P]` and `[ElemAngles P]`, so the
signatures below lose the narrower class footprint the old `i18`-parameter forms recorded
(see the header's DESIGNATION section). -/

/--
**`I18Hyp` — discharged, from the Euclid-order `EuclidOrderI8.lesser_side_lesser_angle`.**

`I18Hyp`'s defining quantifier is syntactically that theorem's statement, so this is the
theorem under the abbreviation's name — `ASSEMBLY_OF_PROVED_RESULTS`, not new mathematics.
Positioned here, above `prop_I_19`/`prop_I_20`/`prop_I_20_exists`, each of their former
`i18` parameters is replaced by an application of this constant.
-/
theorem i18Hyp_order [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] : I18Hyp P :=
  EuclidOrderI8.lesser_side_lesser_angle

/-- info: 'Elements.i18Hyp_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i18Hyp_order

/-! ## The segment-comparison toolkit -/

/--
AUXILIARY.  **A part of a segment has a corresponding part in any congruent segment.**

If `G` lies inside `CD` and `CD ≅ EF`, then some `H` lies inside `EF` with `CG ≅ EH`.

**Euclid** never states this and never needs to: for him "the less is equal to a part of the
greater" is a relation between magnitudes, and magnitudes congruent to congruent magnitudes
are the same magnitude.  Formally it is the step that makes comparison well defined on
congruence classes, and it is where **C.N. 2 for segments (`cn2_seg`) is first used for
*comparison*** — not, as this line used to say, where it gets its first consumer at all; that
was `supplements_cong` (`Elements/BookI_13_15.lean`) at stage E3.

Proof: transfer `CG` onto the ray `E→F` [`segment_transfer`], giving `H`.  If `H = F` then
`CG ≅ CD` against C.N. 5 (`not_segCong_of_btw`).  If `H` fell *beyond* `F`, lay `FH` off
beyond `D` on the production of `CD` [Post. 2 + transfer], giving `K` with `Btw C D K`;
C.N. 2 applied to `E,F,H` and `C,D,K` gives `EH ≅ CK`, hence `CG ≅ CK`, hence `G = K` by
uniqueness of transfer on the ray — but `Btw C G D` and `Btw C D G` cannot both hold.
-/
theorem exists_part_of_segCong [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {C G D E F : P} (hEF : E ≠ F) (hCGD : Btw C G D) (hcong : SegCong C D E F) :
    ∃ H : P, Btw E H F ∧ SegCong C G E H := by
  have hCG : C ≠ G := ne₁₂_of_btw hCGD
  have hCD : C ≠ D := ne₁₃_of_btw hCGD
  obtain ⟨H, hHray, hHE, hHcong⟩ := segment_transfer (P := P) hEF hCG
  rcases hHray with h | h | h | h
  · exact absurd h hHE
  · -- `H = F`: then `CG ≅ CD`, against C.N. 5
    exact absurd (ElemPlane.segCong_trans (h ▸ hHcong) (segCong_symm hcong))
      (not_segCong_of_btw hCGD)
  · exact ⟨H, h, segCong_symm hHcong⟩
  · -- `H` beyond `F`: lay `FH` off beyond `D`, and C.N. 2 forces `G = K`
    have hFH : F ≠ H := ne₂₃_of_btw h
    obtain ⟨Z, hZ⟩ := ElemPlane.btw_extend hCD
    obtain ⟨K, hKray, hKD, hKcong⟩ := segment_transfer (P := P) (ne₂₃_of_btw hZ) hFH
    have hCDK : Btw C D K := btw_of_onRay_extend hZ hKray hKD
    have hEHCK : SegCong E H C K :=
      ElemPlane.cn2_seg h hCDK (segCong_symm hcong) (segCong_symm hKcong)
    have hGK : G = K :=
      onRay_cong_unique hCD (onRay_of_btw_mid hCGD) (onRay_of_btw hCDK)
        (Ne.symm' hCG) (Ne.symm' (ne₁₃_of_btw hCDK))
        (ElemPlane.segCong_trans hHcong hEHCK)
    exact absurd (hGK ▸ hCDK) (not_btw_acb hCGD)

/--
AUXILIARY.  **Right-hand substitution in segment comparison.**  `AB < CD` and `CD ≅ EF`
give `AB < EF`.

Contrast with angles: the corresponding right-hand substitution for `AngLt` is
**underivable and deliberately unassumed** (see `ElemAngleCN5`'s doc-comment).  The
asymmetry between the two kinds is real and is exactly C.N. 2: segments have it in Euclid's
collinear form (`cn2_seg`), angles do not have it in this base at all.
-/
theorem segLt_congr_right [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D E F : P} (hEF : E ≠ F) (hlt : SegLt A B C D) (hc : SegCong C D E F) :
    SegLt A B E F := by
  obtain ⟨G, hG, hAG⟩ := hlt
  obtain ⟨H, hH, hGH⟩ := exists_part_of_segCong hEF hG hc
  exact ⟨H, hH, segCong_trans' hAG hGH⟩

/--
**Trichotomy of segment comparison — the exhaustive half, DERIVED.**

Of two genuine straight-lines, either the first is less than the second, or they are equal,
or the second is less than the first.  The *exclusivity* half is already the Block B field
`seg_asymm` (`segLt_asymm`, `not_segLt_of_segCong`); this is the half Euclid takes for
granted whenever he argues "it is neither less nor equal, therefore greater" — the shape of
I.19's proof.

`DESIGN.md` §3 records that "after Prop. 1.3, general comparison trichotomy is derivable";
this theorem is that derivation.  It consumes the two continuity classes only through
`segment_transfer` (Prop. 1.2 + (CR)), and `segLt_congr_right` above.
-/
theorem segLt_trichotomy [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D : P} (hAB : A ≠ B) (hCD : C ≠ D) :
    SegLt A B C D ∨ SegCong A B C D ∨ SegLt C D A B := by
  obtain ⟨X, hXray, hXC, hXcong⟩ := segment_transfer (P := P) hCD hAB
  rcases hXray with h | h | h | h
  · exact absurd h hXC
  · exact Or.inr (Or.inl (segCong_symm (h ▸ hXcong)))
  · exact Or.inl ⟨X, h, segCong_symm hXcong⟩
  · exact Or.inr (Or.inr (segLt_congr_right hAB ⟨D, h, segCong_refl C D⟩ hXcong))

/-! ## Proposition 1.19 -/

/--
**Proposition 1.19.**

> "In any triangle, the greater angle is subtended by the greater side."

In the triangle `ABC`, if the angle at `C` is less than the angle at `B`, then the side
`AB` (which subtends the angle at `C`) is less than the side `AC` (which subtends the angle
at `B`).

**Euclid's proof, followed exactly** — trichotomy against I.5 and I.18.  `AB` is either
less than, equal to, or greater than `AC` [`segLt_trichotomy`].  If equal, the base angles
are equal [I.5] and an angle cannot be both equal to and less than another
[`not_angLt_of_angCong`, i.e. C.N. 5 for angles].  If greater, then the angle at `B` is
less than the angle at `C` [I.18], and two angles cannot each be less than the other
[`ElemAngleCN5.angLt_asymm`].  So `AB` is less than `AC`.

**Consumes I.18's content** — this proposition is I.18's converse and Euclid's proof of it
is precisely a reduction to I.18, so the *dependence* is his, not an artefact.  Through V5
the content arrived as the named hypothesis `i18`; since V6/WS-B2 it is supplied in place
by `i18Hyp_order` (the Euclid-order witness), and the binder — together with the smaller
class footprint that taking I.18 as a premise bought (no `[ElemAngleArm P]`, no
`[ElemAngles P]`) — is gone; see the header's DESIGNATION section.

**FAMILY MEMBER, not the selected primary for I.19.**  The public I.19 is
`prop_I_19_unconditional` (`Elements/BookI_18_21.lean`), now a plain re-export of this
theorem; that is the form the English edition prints.  This one is kept because it has live
consumers (twice inside `prop_I_21_angle`, `Elements/BookI_21_24_25.lean`).  See this
file's header, "DESIGNATION", and the header of `Elements/BookI_18_21.lean`.
-/
theorem prop_I_19 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C : P}
    (hnc : ¬ Collinear A B C) (hgt : AngLt A C B C B A) :
    SegLt A B A C := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  rcases segLt_trichotomy (P := P) hAB hAC with h | h | h
  · exact h
  · -- `AB ≅ AC`: I.5 makes the two angles equal  [C.N. 5 for angles]
    exact (not_angLt_of_angCong
      (angCong_symm (ElemPlane.angCong_trans (ElemPlane.angCong_rev A B C)
        (prop_I_5 hnc h))) hgt).elim
  · -- `AC < AB`: I.18's content in the triangle `ACB` reverses the inequality  [asymmetry;
    -- Euclid-order witness since V6/WS-B2, formerly the `i18` parameter]
    have hlt : AngLt A B C A C B := i18Hyp_order (fun hc => hnc hc.perm₂₃) h
    exact (ElemAngleCN5.angLt_asymm
      (angLt_congr_left hlt (ElemPlane.angCong_rev A B C)) hgt).elim

/-! ## Proposition 1.20 — the triangle inequality -/

/--
**Proposition 1.20 (the triangle inequality).**

> "In any triangle, two sides taken together in any way are greater than the remaining
> one."

**Rendered without segment addition** (this file's header section "How `taken together` is
rendered" is the full disclosure): for the triangle `ABC`, let `BA` be produced beyond `A`
to *any* point `D` with `AD ≅ AC` — so that the single straight-line `BD` is `BA` and `AC`
laid end to end, which is what "taken together" means for straight-lines.  Then `BC < BD`.
`prop_I_20_exists` below produces such a `D`, so the statement is not vacuous.

**Euclid's proof, followed exactly**: the triangle `ACD` is isosceles by construction, so
`∠ACD ≅ ∠ADC` [I.5]; `∠DCB` is greater than its part `∠DCA` [C.N. 5 in configuration,
`angLt_of_btw`]; `∠ADC` and `∠BDC` are the same angle because `D`, `A`, `B` lie on one ray
from `D` [arm-invariance]; so in the triangle `BCD` the angle at `D` is less than the angle
at `C`, whence `BC < BD` [I.19].

Consumes `[ElemAngleArm P]` for the last-but-one step — the same arm-invariance that I.5's
under-base clause, I.13 and I.16 consume — and, through I.19, I.18's content (supplied in
place by `i18Hyp_order` since V6/WS-B2; `[ElemAngles P]` entered the signature with that
witness, where through V5 it was needed only downstream, through I.18).

**FAMILY MEMBER, not the selected primary for I.20.**  The public I.20 is
`prop_I_20_unconditional` (`Elements/BookI_18_21.lean`), the existence form (now a plain
re-export of `prop_I_20_exists`); `prop_I_20_of_sss` re-exports this universally-quantified
form.  Both are printed by the English edition; this one is kept for its consumers.  See
this file's header, "DESIGNATION".
-/
theorem prop_I_20 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C D : P}
    (hnc : ¬ Collinear A B C) (hD : Btw B A D) (hAD : SegCong A D A C) :
    SegLt B C B D := by
  obtain ⟨g, hBg, hAg, hDg⟩ := ElemPlane.btw_collinear hD
  have hBD : B ≠ D := ne₁₃_of_btw hD
  have hAD' : A ≠ D := ne₂₃_of_btw hD
  have hCg : ¬ On C g := fun hCg => hnc ⟨g, hAg, hBg, hCg⟩
  have hnBDC : ¬ Collinear B D C := fun ⟨l, hBl, hDl, hCl⟩ =>
    hCg (ElemPlane.line_unique hBD hBl hDl hBg hDg ▸ hCl)
  have hnACD : ¬ Collinear A C D := fun ⟨l, hAl, hCl, hDl⟩ =>
    hCg (ElemPlane.line_unique hAD' hAl hDl hAg hDg ▸ hCl)
  -- `∠ACD ≅ ∠ADC`  [I.5 on the isosceles triangle `ACD`]
  have h5 : AngCong A C D A D C := prop_I_5 hnACD (segCong_symm hAD)
  -- `∠ADC ≅ ∠BDC`  [arm-invariance: `B` is on the ray `D→A`]
  have harm : AngCong A D C B D C :=
    ElemAngleArm.arm (onRay_of_btw (ElemPlane.btw_symm hD)) hBD
  -- `∠DCA < ∠DCB`  [C.N. 5 in configuration: `A` lies on the base `BD`]
  have hpart : AngLt D C A D C B := angLt_of_btw hnBDC hD
  -- substitute the congruent angle on the *lesser* side  [derived left substitution]
  have hangle : AngLt B D C D C B :=
    angLt_congr_left hpart
      (angCong_trans' (ElemPlane.angCong_rev D C A) (angCong_trans' h5 harm))
  exact prop_I_19 (fun hc => hnBDC hc.perm₂₃) hangle

/--
**Proposition 1.20, existence of the laid-out point** — so that `prop_I_20` is not vacuous.

Given the triangle `ABC` there is a `D` with `Btw B A D` and `AD ≅ AC`: produce `BA` beyond
`A` [Post. 2] and transfer `AC` onto the production [`segment_transfer`].  By uniqueness of
transfer on a ray such a `D` is unique, so `prop_I_20`'s universally quantified form and
this existential form say the same thing.
-/
theorem prop_I_20_exists [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C : P}
    (hnc : ¬ Collinear A B C) :
    ∃ D : P, Btw B A D ∧ SegCong A D A C ∧ SegLt B C B D := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨Z, hZ⟩ := ElemPlane.btw_extend (Ne.symm' hAB)
  obtain ⟨D, hDray, hDA, hDcong⟩ := segment_transfer (P := P) (ne₂₃_of_btw hZ) hAC
  have hBAD : Btw B A D := btw_of_onRay_extend hZ hDray hDA
  exact ⟨D, hBAD, hDcong, prop_I_20 hnc hBAD hDcong⟩

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom` and `sorry` reaching these theorems, and
nothing else; the semantic guard is `Elements/Model.lean`.  The **Post.-5-neutrality**
invariant is enforced by the class boundary and is readable off the signatures above:
no theorem in this file takes `[ElemParallel P]`. -/

/-- info: 'Elements.exists_part_of_segCong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_part_of_segCong

/-- info: 'Elements.segLt_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segLt_trichotomy

/-- info: 'Elements.prop_I_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_19

/-- info: 'Elements.prop_I_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_20

/-- info: 'Elements.prop_I_20_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_20_exists

end Elements
