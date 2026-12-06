module

public import Elements.BookI_13_15
public import Elements.EuclidOrderI8.Midpoint

@[expose] public section


/-!
# The perpendicular-bisector non-degeneracy — `EquidistOffLineHyp`, resolved

`Elements/BookI_09_12.lean` isolated, at stage E5, as a named hypothesis (the declaration
now lives in §0 of this file),

```lean
abbrev EquidistOffLineHyp (P) [ElemPlane P] : Prop :=
  ∀ {U V X Y : P}, U ≠ V → X ≠ Y →
    SegCong U X U Y → SegCong V X V Y → ¬ Collinear U V X
```

("two distinct points each equidistant from `X` and `Y` are not in a straight-line with
`X`").  `docs/REPORT-E17.md` §4.1 records it as **UNKNOWN**, not traceable to Prop. 1.8, and
with all three of its documented escape routes (I.7, I.16, I.20) closed as circular.  It was
carried by **33 of the 48** propositions of Book I — 84 binder sites — and was the largest
single piece of hypothesis debt in the development.

**STAGE V4 (work stream WS-E2): IT IS CARRIED BY NONE OF THEM.**  Binder sites 84 → 0;
conditional propositions 33 → 0.  The hypothesis was *applied* — as opposed to threaded — at
exactly four places, in two auxiliaries of `Elements/BookI_09_12.lean`
(`exists_equidist_between`, `prop_I_9_aux`).  Both now call `equidist_off_line` below
directly: in that configuration the two apexes of the equilateral triangle are off the line
that carries the two base points, so all four of its non-degeneracy side conditions are
one-liners.  Everything else was mechanical threading.  The declaration of the abbreviation
itself moved here (§0) so that `BookI_09_12` can import this file.  The price, disclosed and
machine-measured: **fourteen** declarations gain instance binders — twelve of them exactly
`[ElemAngleCN5 P]` (Euclid's C.N. 5 for angles, an axiom-base class, not a named hypothesis),
`prop_I_9_apex` also `[ElemSAS P]`, and the auxiliary `prop_I_9_aux` five — and **one** new
forward proof-order edge appears, the proposition pair **I.9 → I.14** (`docs/WS-E2-REPORT.md`);
`equidist_off_line`'s `Btw U X V` case realises the same route for `prop_I_10`, so the pair
**I.10 → I.14** also appears at this stage, undisclosed in the WS-E2 report by name but present
in `tools/forward-edges.ledger` from V4 onward.

**REPAIRED at V6/WS-C** (`docs/PLAN-V6.md` §Phase O2, item C.1): `equidist_between_absurd`
below (§1) — the sole realiser of both pairs — is rebased onto the public
`EuclidOrderI8.equidist_between_absurd` (`Elements/EuclidOrderI8/Midpoint.lean`), an
independent reproof of the same step whose own numbered-dependency closure contains no
proposition ≥ I.9. Canonical `Elements.prop_I_9` and `Elements.prop_I_10` no longer reach
I.14 through `exists_equidist_between`/`equidist_off_line`; `tools/forward-edges.ledger` no
longer carries either pair.

**The statement-level question below is untouched, and nothing in the development depends on
it any more.**

**This file settles the geometric content, and the answer is a split.**

1. `equidist_off_line` — **the geometric content is a THEOREM**, proved outright from
   Props. 1.5, 1.13/1.14 and the order lemmas, with *four non-degeneracy side conditions*
   `U ≠ X`, `V ≠ X`, `U ≠ Y`, `V ≠ Y`.  It uses neither `SSSHyp` nor Prop. 1.16 nor
   Prop. 1.20, so nothing is circular.

2. `equidistOffLineHyp` — the hypothesis **as stated** follows from those four side
   conditions, and the four follow from **one** degeneracy convention,

   ```lean
   abbrev SegNondegHyp (P) [ElemPlane P] : Prop := ∀ {O T : P}, SegCong O O O T → O = T
   ```

   "a segment congruent to a null segment is null" — equivalently, *the centre of a circle
   does not lie on that circle*.

3. `EquidistOffLineHyp` is **claimed to be NOT derivable as stated**, and the obstruction is
   exactly `SegNondegHyp` — an equivalence that is now machine-checked in *both* directions:
   `equidistOffLineHyp` (§3) and `Elements.segNondegHyp_of_equidistOffLineHyp`
   (`Elements/BookI_09_12.lean`).

   **DISPUTED, and flagged as such** (PLAN-V4 decision D3(iv); the corrected wording is an
   author decision and is not made here).  The semantic-necessity argument recorded in
   `docs/REPORT-E18.md` §3 and reproduced immediately below is defective:
   `docs/WS-E3-FEASIBILITY.md` §1.5 shows that `ElemCircleCircle` is **not** untouched by the
   proposed `SegCong` change — `Circle.Mem`, `Circle.Inside` and `Circle.Outside` are all
   *defined from* `SegCong` (`Elements/Axioms.lean`), and the circle-circle field fails in
   the proposed interpretation.  What the argument establishes is at most non-derivability
   from the base *minus* `ElemCircleCircle`.  The argument is reproduced unaltered below;
   whether `SegNondegHyp` is derivable **from** `ElemCircleCircle` is an open question, and
   `docs/WS-E2-REPORT.md` §5 records where it stands.  Nothing in this development turns on
   the answer.

   `ElemCircleRay`'s doc-comment in `Elements/Axioms.lean` (the paragraph on
   the `Y ≠ K.center` clause) already discloses the hole in so many words:
   a "circle point at the centre" would make the degenerate `SegCong O O O T` inhabited,
   *"about which no axiom here says anything"* — which is why `ElemCircleRay` carries the
   clause `Y ≠ K.center`.  The semantic necessity argument is recorded in
   `docs/REPORT-E18.md` §3: interpret `SegCong A B C D` in the Cartesian plane as
   `|AB| = |CD| ∨ (A = B ∧ |CD| = 1) ∨ (C = D ∧ |AB| = 1)`.  Every Block A/B/C field
   survives — each of `cn2_seg`, `cn3_seg`, `seg_asymm` and `ElemSAS.sas` has a `Btw` or
   `¬ Collinear` premise that forces both of its segments non-degenerate, so none of them
   ever sees the fudged pairs — while `EquidistOffLineHyp` fails at `U = X` with `|UY| = 1`.

`SegNondegHyp` was therefore reported as a **candidate axiom** (a Block A clause, not a new
geometric assumption), on the strength of its being the only route to discharging the 33
conditional propositions.  **Stage V4 withdraws that motivation**: WS-E2 discharged all 33
without it, so `SegNondegHyp` has no consumer in the development at all.  It survives here
solely as the statement of what the residual question *is*; adding it to
`Elements/Axioms.lean` is neither done nor needed (the author declined the candidacy at V4
— PLAN-V4 A1).  Its only appearance is in `equidistOffLineHyp` below, which
is retained as documentation of the statement-level reduction.
(The earlier wording named `equidist_off_line` as the first consumer; that theorem does not
take `SegNondegHyp` at all — it is proved outright.)
**No `axiom` command is used in this file and no field is added to `Elements/Axioms.lean`.**

## The proof of `equidist_off_line`

Assume `U`, `V`, `X` all lie on a line `m`.

* **`Y` on `m`.**  From `UX ≅ UY` and line trichotomy, `Btw X U Y` (the two other
  placements are `not_segCong_of_btw`); likewise `Btw X V Y`.  So `U` and `V` both lie on
  the ray `X→Y`, and `btw_or_btw_of_onRay` orders them, say `X, U, V, Y`.  Then
  `XU < XV ≅ YV` and `YV < YU ≅ XU` — two applications of C.N. 5 in its definitional
  "whole exceeds the part" form, re-based by `segLt_congr_left` — and `segLt_asymm` closes.

* **`Y` off `m`, `X` outside `UV`** (say `Btw X U V`).  Prop. 1.5 twice gives
  `∠UXY ≅ ∠UYX` and `∠VXY ≅ ∠VYX`; arm-invariance identifies `∠UXY` with `∠VXY` (the arms
  `XU` and `XV` are the *same ray*), so `∠XYU ≅ ∠XYV`.  But `U` is interior to `∠XYV`
  (`angLt_of_btw`), so `∠XYU < ∠XYV`.  `not_angLt_of_angCong` closes.

* **`Y` off `m`, `X` between `U` and `V`.**  This is the case in which the exterior-angle
  route would be circular; the mathematical content is the converse of I.13, Euclid's
  Prop. 1.14.  Produce `UY` beyond `Y` to `E`.  `supplements_cong` (the working content of
  I.13) turns `∠UXY ≅ ∠UYX` into `∠YXV ≅ ∠XYE`; Prop. 1.5 on the other triangle turns
  `∠YXV` into `∠XYV`; so `∠XYV ≅ ∠XYE`.  `U` and `V` are separated by the line `XY` (they
  are separated *at* `X`), so the Prop.-1.14 content concludes `Btw U Y V` — putting `Y` on
  `m` after all, against hypothesis.  **As of V6/WS-C** this last step is discharged not by
  calling `Elements.prop_I_14` but by delegating (`equidist_between_absurd` below, §1) to
  the public `EuclidOrderI8.equidist_between_absurd`, whose own T1/T2 reproof of I.13/I.14's
  content carries no numbered dependency at all — see `Elements/EuclidOrderI8/Midpoint.lean`
  and `Elements/EuclidOrderI8/Supplements.lean`.

**Consumes**: Prop. 1.5; the I.13/I.14 content, via the unnumbered `EuclidOrderI8` T1/T2
reproof (V6/WS-C) rather than `Elements.prop_I_14`; `btw_inner`, `segLt_congr_left`,
`btw_or_btw_of_onRay`, `not_segCong_of_btw`, `angLt_of_btw`, `not_angLt_of_angCong`.
Classes `[ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS] [ElemAngleArm]
[ElemAngleCN5]`.  **No `SSSHyp`, no Prop. 1.16, no Prop. 1.20, no `[ElemParallel]`.**
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §0  The hypothesis, as stated

`EquidistOffLineHyp` was declared at stage E5 in `Elements/BookI_09_12.lean`, next to
`SSSHyp`.  **Stage V4 (work stream WS-E2) moved the declaration here, verbatim**, so that
`BookI_09_12` can *import this file* and call `equidist_off_line` directly at the only two
declarations that ever applied the hypothesis (`exists_equidist_between` and
`prop_I_9_aux`).  The abbreviation itself is unchanged, and it remains in scope everywhere
it was, since `BookI_09_12` now re-exports it.  See `docs/WS-E2-REPORT.md`. -/

/--
**The perpendicular-bisector non-degeneracy — a named hypothesis, and a FINDING of stage
E5; NO LONGER APPLIED ANYWHERE in the development as of stage V4.**

> If `U` and `V` are two distinct points each of which is equally distant from the two
> distinct points `X` and `Y`, then `X` does not lie on the straight-line `UV`.

**What Euclid does instead**: he reads it off the diagram, without remark, at I.9 ("let the
equilateral triangle `DEF` have been constructed upon `DE` … and let `AF` have been joined";
that `A`, `D`, `F` are *not* in a straight-line is never argued) and at I.10 (that the join
of the two circle intersections cuts `AB` *strictly inside* is likewise diagrammatic).
Formally the two steps are the same step, and this is it.

**Why it was a hypothesis at stage E5, and what changed.**  Its content is that the locus of
points equidistant from `X` and `Y` misses `X`.  The three routes stage E5 could see — I.7,
I.16, I.20 — were all unavailable or circular *at that stage*.  `equidist_off_line` (§2
below) proves the geometric content outright from Props. 1.5, 1.13 and 1.14, at the price of
four non-degeneracy side conditions; and at both of the development's two application sites
those four side conditions are immediate from the local configuration (the two apexes are
off the line that carries the two base points).  **Stage V4 therefore rewrote both sites and
deleted the binder from every proposition that carried it.**

**The abbreviation is retained, unapplied**, because the *statement-level* fact it names is
still open: `EquidistOffLineHyp P` as written — with no non-degeneracy premises — does not
follow from `equidist_off_line`, and reduces exactly to `SegNondegHyp` (§3).  Nothing in the
development now depends on that question.

**HISTORICAL (V6, work stream WS-B5)** — formally retired from the completion surface.
`handoff/book-i-v6-completion/audit/NAMED_HYPOTHESIS_RECONCILIATION.tsv` classifies this
hypothesis `MODEL_ONLY_NO_CANONICAL_CONSUMER`, and the classification is machine-verified:
`tools/consumer-counts.baseline` records exactly one binder site, zero numbered-proposition
carriers, and the sole carrier is `Elements.segNondegHyp_of_equidistOffLineHyp`
(`Elements/BookI_09_12.lean`) — the equivalence theorem, i.e. this pair's own documentation
apparatus.  The declaration survives **as documentation only**: it names the open
statement-level question above, anchors the two-directional equivalence with `SegNondegHyp`,
the model satisfiability proof (`elements-model/ElementsModel/Hypotheses.lean`,
`equidistOffLineHyp_model`) and the elaborated-signature guard (`BookI_09_12.lean`,
§"Elaborated-signature guards").  It is not part of the Book I completeness claim
(`COMPLETENESS_CRITERION.md` C1–C13 + O1), and no canonical proposition may (re)acquire this
binder — `tools/consumer_counts.py --check` goes red if one does.  See
`docs/definition-fidelity-register/README.md` §"Retired hypotheses".
-/
abbrev EquidistOffLineHyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {U V X Y : P}, U ≠ V → X ≠ Y →
    SegCong U X U Y → SegCong V X V Y → ¬ Collinear U V X

/-! ## §1  The three impossible configurations -/

section Configs

variable [ElemDim P]

/-- AUXILIARY.  **`U` equidistant from `X` and `Y`, all three in a straight-line, forces
`Btw X U Y`.**  Line trichotomy leaves three placements and `not_segCong_of_btw` kills the
two in which `X` and `Y` fall on the same ray out of `U`. -/
private theorem btw_of_equidist {U X Y : P} (hUX : U ≠ X) (hUY : U ≠ Y) (hXY : X ≠ Y)
    (hcol : Collinear U X Y) (hU : SegCong U X U Y) : Btw X U Y := by
  obtain ⟨l, hUl, hXl, hYl⟩ := hcol
  rcases ElemPlane.btw_total hUl hXl hYl hUX hXY hUY with h | h | h
  · exact absurd hU (not_segCong_of_btw h)
  · exact h
  · exact absurd (segCong_symm hU) (not_segCong_of_btw h)

/-- AUXILIARY.  **Two distinct midpoints are impossible.**  With `X, U, V, Y` in that order
along a line and both `U` and `V` equidistant from `X` and `Y`: `XU < XV ≅ YV` and
`YV < YU ≅ XU`, against `seg_asymm`.  Pure C.N. 5; no transfer, no magnitude. -/
private theorem two_midpoints_absurd {U V X Y : P}
    (hXVY : Btw X V Y) (hU : SegCong U X U Y) (hV : SegCong V X V Y)
    (hXUV : Btw X U V) : False := by
  have hUVY : Btw U V Y := btw_inner hXUV hXVY
  have h1 : SegLt X U X V := ⟨U, hXUV, segCong_refl X U⟩
  have h2 : SegLt Y V Y U := ⟨V, ElemPlane.btw_symm hUVY, segCong_refl Y V⟩
  have cU : SegCong X U Y U := segCong_flip_right (segCong_flip_left hU)
  have cV : SegCong Y V X V := segCong_symm (segCong_flip_right (segCong_flip_left hV))
  exact segLt_asymm (segLt_congr_left cU h1) (segLt_congr_left cV h2)

variable [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P]

/-- AUXILIARY.  **`X` cannot lie outside the segment `UV` with `Y` off the line.**  Prop. 1.5
twice, arm-invariance once, and C.N. 5 for angles. -/
private theorem equidist_outside_absurd {U V X Y : P}
    (hncUXY : ¬ Collinear U X Y) (hncVXY : ¬ Collinear V X Y)
    (hU : SegCong U X U Y) (hV : SegCong V X V Y) (hXUV : Btw X U V) : False := by
  have hVX : V ≠ X := fun he => ne₁₃_of_btw hXUV he.symm
  have h5U : AngCong U X Y U Y X := prop_I_5 hncUXY hU
  have h5V : AngCong V X Y V Y X := prop_I_5 hncVXY hV
  have harm : AngCong U X Y V X Y := ElemAngleArm.arm (onRay_of_btw hXUV) hVX
  have t1 : AngCong U Y X V Y X :=
    angCong_trans' (angCong_trans' (angCong_symm h5U) harm) h5V
  have hcong : AngCong X Y U X Y V :=
    angCong_trans' (angCong_trans' (ElemPlane.angCong_rev X Y U) t1)
      (ElemPlane.angCong_rev V Y X)
  exact not_angLt_of_angCong hcong (angLt_of_btw hncVXY (ElemPlane.btw_symm hXUV))

variable [ElemCircleRay P] [ElemCircleCircle P]

/-- AUXILIARY.  **`X` cannot lie between `U` and `V` with `Y` off the line.**  The case the
exterior-angle route cannot reach without circularity.

**Rebased at V6/WS-C** (`docs/PLAN-V6.md` §Phase O2, item C.1): stage E5/V4 discharged this
by `Prop. 1.14` directly, which created the canonical forward pairs **I.9 → I.14** and
**I.10 → I.14** (both propositions reach this declaration through `exists_equidist_between`
below and `equidist_off_line` above).  This now delegates to the newly public
`EuclidOrderI8.equidist_between_absurd` (`Elements/EuclidOrderI8/Midpoint.lean`), an
independently derived reproof of the identical step (T2, `straight_ray_recognition`, whose
own numbered-dependency closure is empty — see that file) rather than a renamed call to
`prop_I_14`.  Neither canonical `Elements.prop_I_9` nor `Elements.prop_I_10` reaches I.14
through this route any longer; see `tools/forward-edges.ledger`. -/
private theorem equidist_between_absurd {U V X Y : P} {m : Line P}
    (hUm : On U m) (hVm : On V m) (hXm : On X m) (hYm : ¬ On Y m)
    (hncUXY : ¬ Collinear U X Y) (hncVXY : ¬ Collinear V X Y)
    (hU : SegCong U X U Y) (hV : SegCong V X V Y) (hUXV : Btw U X V) : False :=
  EuclidOrderI8.equidist_between_absurd hUm hVm hXm hYm hncUXY hncVXY hU hV hUXV

end Configs

/-! ## §2  The theorem -/

section Main

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P]

/--
**The geometric content of `EquidistOffLineHyp`, PROVED.**

> If `U` and `V` are two distinct points each of which is equally distant from the two
> distinct points `X` and `Y`, then `X` does not lie on the straight-line `UV`.

The four `≠` side conditions are the *non-degeneracy of the four segments named in the
premises* — `U ≠ X`, `U ≠ Y`, `V ≠ X`, `V ≠ Y` — and nothing else.  Each of them is a
consequence of `SegNondegHyp` below (§3); none is a geometric restriction.

This does **not** consume `SSSHyp`, Prop. 1.16 or Prop. 1.20, so `docs/REPORT-E17.md`
§4.1's circularity is avoided.
-/
theorem equidist_off_line {U V X Y : P} (hUV : U ≠ V) (hXY : X ≠ Y)
    (hUX : U ≠ X) (hUY : U ≠ Y) (hVX : V ≠ X) (hVY : V ≠ Y)
    (hU : SegCong U X U Y) (hV : SegCong V X V Y) : ¬ Collinear U V X := by
  rintro ⟨m, hUm, hVm, hXm⟩
  by_cases hYm : On Y m
  · -- `Y` too lies on `m`: `U` and `V` are two distinct midpoints of `XY`
    have bU : Btw X U Y := btw_of_equidist hUX hUY hXY ⟨m, hUm, hXm, hYm⟩ hU
    have bV : Btw X V Y := btw_of_equidist hVX hVY hXY ⟨m, hVm, hXm, hYm⟩ hV
    rcases btw_or_btw_of_onRay hXY (onRay_of_btw_mid bU) (onRay_of_btw_mid bV)
      hUX hVX hUV with hb | hb
    · exact two_midpoints_absurd bV hU hV hb
    · exact two_midpoints_absurd bU hV hU hb
  · -- `Y` off `m`: the three placements of `X` against `U`, `V`
    have hncUXY : ¬ Collinear U X Y := fun ⟨l, hUl, hXl, hYl⟩ =>
      hYm (ElemPlane.line_unique hUX hUl hXl hUm hXm ▸ hYl)
    have hncVXY : ¬ Collinear V X Y := fun ⟨l, hVl, hXl, hYl⟩ =>
      hYm (ElemPlane.line_unique hVX hVl hXl hVm hXm ▸ hYl)
    rcases ElemPlane.btw_total hUm hVm hXm hUV hVX hUX with h | h | h
    · exact equidist_outside_absurd hncVXY hncUXY hV hU (ElemPlane.btw_symm h)
    · exact equidist_outside_absurd hncUXY hncVXY hU hV (ElemPlane.btw_symm h)
    · exact equidist_between_absurd hUm hVm hXm hYm hncUXY hncVXY hU hV h

/-! ## §3  What is left: one degeneracy convention -/

/--
**The residue of `EquidistOffLineHyp`, isolated — a named hypothesis, per lesson L5.**

> A straight-line equal to a null "straight-line" is itself null.

Equivalently, by `Circle.Mem`: **the centre of a circle does not lie on that circle.**

This is *not* a geometric assumption.  `Elements/Axioms.lean` already discloses the gap
verbatim at `ElemCircleRay` (the clause `Y ≠ K.center`): "a circle point at the centre would
make the degenerate `SegCong O O O T` inhabited, about which no axiom here says anything".
Euclid excludes it by Def. 1.4 — a straight-line has two distinct ends — and every one of
this base's Block A/B fields dodges it by carrying a `Btw` or `¬ Collinear` premise.

It is claimed **not derivable**: see the file header, item 3, for the interpretation that is
said to satisfy every existing field and refute it — and for why that claim is **disputed**
(`docs/WS-E3-FEASIBILITY.md` §1.5: the interpretation does not satisfy `ElemCircleCircle`).
It was reported as a candidate Block A clause in `docs/REPORT-E18.md`; the candidacy was
**declined** at V4 by author decision (PLAN-V4 A1), it is deliberately **not** added to
`Elements/Axioms.lean`, and as of stage V4 nothing in this development consumes it.

**HISTORICAL (V6, work stream WS-B5)** — formally retired from the completion surface,
alongside `EquidistOffLineHyp` above (see that doc-comment's HISTORICAL paragraph; the two
are equivalent and stand or fall together).  `MODEL_ONLY_NO_CANONICAL_CONSUMER` per
`handoff/book-i-v6-completion/audit/NAMED_HYPOTHESIS_RECONCILIATION.tsv`, machine-verified:
`tools/consumer-counts.baseline` records exactly one binder site, zero numbered-proposition
carriers, and the sole carrier is `Elements.equidistOffLineHyp` below — again the
equivalence apparatus itself.  Retained as the named statement of the residual (disputed)
non-derivability question and as the subject of `segNondegHyp_model`
(`elements-model/ElementsModel/Hypotheses.lean`); not part of the Book I completeness claim,
and `tools/consumer_counts.py --check` goes red if any canonical proposition acquires it.
See `docs/definition-fidelity-register/README.md` §"Retired hypotheses".
-/
abbrev SegNondegHyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {O T : P}, SegCong O O O T → O = T

/--
**`EquidistOffLineHyp` reduces to `SegNondegHyp`.**

Every proposition of Book I that carried `bis : EquidistOffLineHyp P` could therefore
replace it by `SegNondegHyp P`.  **No proposition carries either, as of stage V4**: WS-E2
discharged the hypothesis at its two application sites instead, which is strictly better —
this reduction only ever exchanged one binder for another.  The theorem is retained as the
statement-level record, and `Elements.segNondegHyp_of_equidistOffLineHyp` supplies the
converse, making the two **equivalent**.
-/
theorem equidistOffLineHyp (hnd : SegNondegHyp P) : EquidistOffLineHyp P := by
  intro U V X Y hUV hXY hU hV
  have hUX : U ≠ X := by rintro rfl; exact hXY (hnd hU)
  have hUY : U ≠ Y := by rintro rfl; exact hXY (Eq.symm (hnd (segCong_symm hU)))
  have hVX : V ≠ X := by rintro rfl; exact hXY (hnd hV)
  have hVY : V ≠ Y := by rintro rfl; exact hXY (Eq.symm (hnd (segCong_symm hV)))
  exact equidist_off_line hUV hXY hUX hUY hVX hVY hU hV

end Main

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else; the semantic guard is `Elements/Model.lean`. -/

/--
info: 'Elements.equidist_off_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms equidist_off_line

/--
info: 'Elements.equidistOffLineHyp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms equidistOffLineHyp

end Elements
