module

public import Elements.I8Derivation

@[expose] public section


/-!
# Proposition 1.8 (SSS) — the NEUTRAL statement (V4 record), and the discharged hypotheses

> **[V5, WS-I8 — read this first.]**  This file no longer declares `Elements.prop_I_8`.
> The canonical proposition moved to `Elements/BookI_08_euclid_order.lean`, where it is
> proved in **Euclid order** — closure exactly `{I.1, I.2, I.3, I.5, I.7}` — closing audit
> finding **V4-SRC-002**.  The V4 derivation below is **retained**, verbatim in content and
> unconditional as it always was, under the name **`prop_I_8_neutral_v4`**: a documented
> secondary record, exactly as `prop_I_8_parallel` is retained in
> `Elements/BookI_transfer.lean`.  Nothing else in this file changed; §2's discharged
> hypotheses and §3's unconditional consumer witnesses still come from the V4 chain, and are
> what the rest of Book I consumes.  See `docs/REPORT-WS-I8.md` and `docs/PLAN-V5.md` §3.
>
> Read the paragraphs below as the V4-stage record they are: where they say "canonical",
> they mean *canonical at V4*.

This file is the V4 integration layer for the neutral I.8 derivation.  It contains no
mathematics of its own: every declaration below is a one-line re-statement, in the
`Elements` namespace and under the project's naming rule, of a theorem proved in the
six-module chain

```
Elements.CopiedCrossbar  →  Elements.NeutralAngleCN  →  Elements.AngCBADB
                         →  Elements.NeutralMidpoint →  Elements.TriIneqNeutral
                         →  Elements.I8Derivation
```

which was ported verbatim (imports only) from `handoff/neutral-i8-v4/proof/`.

## What changed at V4

`Elements/BookI_08.lean` proves `SSSHyp ⟺ AngleTransferHyp` over the base and stops there;
`Elements/BookI_transfer.lean` discharges `AngleTransferHyp` **with Postulate 5**
(`angleTransfer_side_controlled`, whence `prop_I_8_parallel`/`sssHyp_parallel`).  Until V4
the neutral status of `AngleTransferHyp` over this base was recorded as **open**
(`docs/NOTE-I8.md` §1.3).

It is open no longer.  `I8Derivation.angleTransferNeutral` derives side-controlled angle
transfer from the eight neutral classes

```
[ElemPlane] [ElemDim] [ElemCircleRay] [ElemCircleCircle]
[ElemSAS] [ElemAngleArm] [ElemAngleCN5] [ElemAngles]
```

with **no `[ElemParallel]`** and **no named hypothesis**, by dropping a perpendicular that
always exists neutrally (`I8Derivation.prop_I_12'`) instead of erecting one and hoping it
meets.  Everything in this file follows.

## What this file lands

| declaration | content |
|---|---|
| `prop_I_8_neutral_v4` | Prop. 1.8 (SSS) outright, by the V4 neutral route — **retained record**; the canonical unqualified `Elements.prop_I_8` is now `Elements/BookI_08_euclid_order.lean`'s |
| `angleTransferNeutral` | `AngleTransferHyp P`, discharged |
| `sssHyp_neutral` | `SSSHyp P`, discharged |
| `triIneqHyp_neutral` | `TriIneqHyp P`, discharged |
| `angSumCongrHyp_neutral` | `AngSumCongrHyp P`, discharged |
| `i18Hyp_neutral` | `I18Hyp P`, discharged |

and, as machine-checked witnesses that the discharge really does unconditionalise the
consumers, the fully hypothesis-free forms of I.10, I.12, I.16, I.18 and I.20 (§3).

## The discharge mechanism, and why the binders upstream stay

`SSSHyp` and its companions are `abbrev`s consumed as **explicit** binders
(`(sss : SSSHyp P)`), not as instance-implicit class arguments — see
`tools/README.md` §4.4 and `docs/NOTE-I8.md` §2.  There is therefore no instance to
register: a consumer is discharged by *applying* it to `sssHyp_neutral`, which is what §3
does and what any downstream caller now does.

The binders upstream cannot be deleted, and this is a fact about the import graph, not a
choice.  The neutral derivation genuinely consumes I.10, I.12, I.14, I.15, I.16, I.18,
I.19, I.20 and I.26 (rebuilt neutrally where the target's own versions are conditional), so
`Elements.I8Derivation` sits at the *top* of the Book I module DAG.  Deleting the `sss`
binder from, say, `prop_I_12` would make `Elements/BookI_12_22_23.lean` import
`Elements/I8Derivation.lean`, which imports it back.  The acyclic arrangement — conditional
propositions upstream, one unconditional discharge layer downstream — is the only one Lean
admits, and it is also the arrangement that keeps the *conditional* facts visible, which is
what `docs/NOTE-I8.md` §2 argued for.

## What is NOT discharged

`ApexHyp` and `SquareLtHyp` are untouched by this work.

`EquidistOffLineHyp` was untouched by it too, and this paragraph used to record that the 33
propositions carrying it remained conditional on it, because it is "**not derivable as
stated**" (`Elements/BookI_Equidist.lean` §3).  **Stage V4's WS-E2 removed those 33
conditionals by a different route**: not by deriving the hypothesis, but by discharging its
only two *applications* through the unconditional theorem `equidist_off_line`.  The binder
count is 84 → 0; see `docs/WS-E2-REPORT.md`.  The statement-level question is untouched and
is now known to be *exactly* the question about `SegNondegHyp`
(`Elements.segNondegHyp_of_equidistOffLineHyp`), whose published non-derivability argument is
disputed (`docs/WS-E3-FEASIBILITY.md` §1.5).  Nothing in the development depends on it.

The V4 claim is exactly: *the I.8 debt is paid*, not *Book I is unconditional*.
-/

universe u

namespace Elements

variable {P : Type u} [ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]

/-! ## §1  Proposition 1.8 — the V4 neutral route, retained -/

/--
**Proposition 1.8 — the V4 neutral derivation, retained as a secondary record.**

> "If two triangles have two sides equal to two sides, respectively, and also have the base
> equal to the base, then they will also have equal the angles encompassed by the equal
> straight-lines."

FULL, and NEUTRAL.  No named hypothesis, no `[ElemParallel]`: the assumption bundle is the
eight classes of the neutral base and nothing else.  This was the canonical `Elements.prop_I_8`
at V4, and everything the V4 audit certified about it still holds; it is renamed rather than
deleted because the fact it records — *that this proposition is reachable neutrally by
Hilbert's route* — is worth keeping, and because deleting a certified proof to make room for
a better one destroys evidence.

**Why it is no longer canonical (V5, WS-I8).**  This route is order-*impure*: its proof term
genuinely cites I.10, I.12, I.14, I.15, I.16, I.18, I.19, I.20 and I.26, which is why
`Elements.I8Derivation` sits at the top of the Book I DAG.  Audit finding V4-SRC-002 named
that as the controlling qualification on V4's Book I claim.  `Elements.prop_I_8`
(`Elements/BookI_08_euclid_order.lean`) now proves the same statement with numbered closure
exactly `{I.1, I.2, I.3, I.5, I.7}`.

Four routes to one proposition, each recording a different fact about the base:

| declaration | pays with | numbered closure |
|---|---|---|
| `Elements.prop_I_8` | nothing beyond the eight classes | `{I.1, I.2, I.3, I.5, I.7}` |
| `prop_I_8_neutral_v4` (this) | nothing beyond the eight classes | reaches I.26 |
| `prop_I_8_parallel` (`Elements/BookI_transfer.lean`) | Postulate 5 | reaches I.15 |
| `prop_I_8_of_angle_transfer` (`Elements/BookI_08.lean`) | `AngleTransferHyp` | `{I.1, I.2, I.5, I.7}` |

Euclid's own argument is by superposition and is not formalisable; the route taken here is
Hilbert's (Satz 18) with `prop_I_7` supplying the uniqueness, resting on a neutrally
available angle transfer rather than on an axiom asserting it.
-/
theorem prop_I_8_neutral_v4 {A B C D E F : P}
    (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hAB : SegCong A B D E) (hAC : SegCong A C D F) (hBC : SegCong B C E F) :
    AngCong B A C E D F :=
  I8Derivation.prop_I_8_neutral hABC hDEF hAB hAC hBC

/-! ## §2  The discharged named hypotheses

Each of these is the exact `abbrev` that `elements/` threads through its consumers, proved
from the neutral base alone.  Supplying one of them to a consumer removes that binder from
the consumer's signature; §3 does so for the five propositions whose *only* named
hypotheses are in this list. -/

/-- **`AngleTransferHyp` (Hilbert III.4, existence half) — discharged NEUTRALLY.**  This is
the declaration that closes `docs/NOTE-I8.md` §1.3's open question. -/
theorem angleTransferNeutral : AngleTransferHyp P :=
  I8Derivation.angleTransferNeutral

/- **`SSSHyp` — REPOSITIONED at V6, WS-B1.**  Through V5 this file declared
`sssHyp_neutral : SSSHyp P` here, discharged from the V4 neutral chain
(`I8Derivation.sssHyp_neutral`) — one of the two routes that "either discharge proves the
same `SSSHyp P`" once referred to.  At V6 that route was retired: `I8Derivation` imports
`BookI_12_22_23`/`BookI_46_48`/`BookI_transfer`, so it sits at the top of the Book I module
DAG and this declaration could never be imported by any of the 96 `sss`-carrying consumers
without closing a cycle — which is exactly why V5 left the consumer binders threaded
(`docs/PLAN-V5.md` §4).  `Elements.sssHyp_neutral` now lives at `Elements/BookI_08_sss.lean`,
positioned *below* every consumer, re-derived from the canonical Euclid-order
`Elements.prop_I_8` (closure `{I.1, I.2, I.3, I.5, I.7}`) rather than from this chain; see
that file's header and `docs/PLAN-V6.md` WS-B1.  Nothing else in this file changed:
`angleTransferNeutral` and the rest of §2 below are still the V4 chain's. -/

/-- **`TriIneqHyp` (Prop. 1.20, the triangle inequality) — discharged NEUTRALLY.**  The
target's own route to I.20 runs through the conditional I.10/I.16/I.18;
`Elements/TriIneqNeutral.lean` rebuilds that chain on `NeutralMidpoint.prop_I_10_neutral`
and needs neither `SSSHyp` nor `EquidistOffLineHyp`. -/
theorem triIneqHyp_neutral : TriIneqHyp P :=
  TriIneqNeutral.triIneqHyp_neutral

/-- **`I18Hyp` (Prop. 1.18) — discharged NEUTRALLY.** -/
theorem i18Hyp_neutral : I18Hyp P :=
  TriIneqNeutral.i18Hyp_neutral

/-- **`AngSumCongrHyp` (C.N. 2 for angles) — discharged NEUTRALLY**, by the copied-crossbar
linearisation of `Elements/CopiedCrossbar.lean`. -/
theorem angSumCongrHyp_neutral : AngSumCongrHyp P :=
  NeutralAngleCN.angSumCongr_neutral

/-- **`CopiedCrossbar.AngDiffCongrHyp` (C.N. 3 for angles) — discharged NEUTRALLY.**

Disclosure: `AngDiffCongrHyp` is a named hypothesis *introduced* by the neutral I.8 chain
(`Elements/CopiedCrossbar.lean`); it is not one of the twelve the V3 development carried.
It is discharged here and is threaded by nothing outside the chain, so it adds no
assumption to the development — but it is a new entry in
`tools/named-hypotheses.baseline` and is disclosed for that reason. -/
theorem angDiffCongrHyp_neutral : CopiedCrossbar.AngDiffCongrHyp P :=
  NeutralAngleCN.angDiffCongr_neutral

/-! ## §3  Consumers that become unconditional

These are the propositions whose named-hypothesis binders are *entirely* within §2's list.
They are stated here rather than edited in place because the import graph forbids the edit
(see the header); the `_neutral` suffix marks the discharged form, not a partial one.

Propositions that also carry `ApexHyp` or `SquareLtHyp` are not listed: discharging `sss`
there shortens their signature but does not make them unconditional, and this file makes no
claim it cannot check.  (`EquidistOffLineHyp` was a third such blocker until stage V4's
WS-E2 discharged it; the list below is *not* re-derived here — extending it is WS-G's
business, not this file's.) -/

/-- **Prop. 1.10 (bisecting a segment) — unconditional.**  `prop_I_10` carries `(sss)`; this
form carries none, because `Elements/NeutralMidpoint.lean` reaches the midpoint without
`SSSHyp`.  (`prop_I_10` carried `(sss) (bis)` when this was written; stage V4's WS-E2
discharged `bis` there too, by the same `equidist_off_line` route this file's witness uses.)
-/
theorem prop_I_10_neutral {A B : P} (hAB : A ≠ B) :
    ∃ D : P, Btw A D B ∧ SegCong A D D B :=
  NeutralMidpoint.prop_I_10_neutral hAB

/-- **Prop. 1.12 (dropping a perpendicular) — unconditional.**  `prop_I_12` carried `(sss)
(tri)` through V5; V6/WS-B1 removed `sss` and V6/WS-B2 removed `tri` (discharged in place
by `triIneqHyp_order`, the Euclid-order route — **not** by this file's
`triIneqHyp_neutral`, whose derivation reaches I.20 and is therefore forbidden as I.12's
witness, `docs/PLAN-V6.md` WS-B2).  This form is now a plain re-export, kept for the V4
neutral-route record. -/
theorem prop_I_12_neutral {l : Line P} {C : P} (hCl : ¬ On C l) :
    ∃ H W : P, On H l ∧ On W l ∧ W ≠ H ∧ IsRight W H C :=
  prop_I_12 hCl

/-- **Prop. 1.16 (the exterior angle) — unconditional.**  `prop_I_16` carries
`(sss) (bis)`; `Elements/TriIneqNeutral.lean` rebuilds both halves without either. -/
theorem prop_I_16_neutral {A B C D : P} (hnc : ¬ Collinear A B C) (hD : Btw B C D) :
    AngLt B A C A C D ∧ AngLt A B C D C A :=
  ⟨TriIneqNeutral.prop_I_16_remote_neutral hnc hD,
   TriIneqNeutral.prop_I_16_adjacent_neutral hnc hD⟩

/-- **Prop. 1.18 (the greater side subtends the greater angle) — unconditional.** -/
theorem prop_I_18_neutral {A B C : P} (hnc : ¬ Collinear A B C) (hlt : SegLt A B A C) :
    AngLt A C B A B C :=
  TriIneqNeutral.prop_I_18_neutral hnc hlt

/-- **Prop. 1.20 (the triangle inequality) — unconditional.**  `prop_I_20` carried `(i18)`
through V5; V6/WS-B2 removed the binder (discharged in place by `i18Hyp_order`, the
Euclid-order route), so this form is now a plain re-export, kept for the V4 neutral-route
record. -/
theorem prop_I_20_neutral {A B C D : P} (hnc : ¬ Collinear A B C) (hD : Btw B A D)
    (hAD : SegCong A D A C) : SegLt B C B D :=
  prop_I_20 hnc hD hAD

/-! ## Audit

Guard scope, per lesson L4: `#print axioms` detects `axiom`/`sorry` reaching a theorem and
nothing else.  It does **not** detect a surviving named hypothesis — that is an ordinary
function parameter — so the neutrality claims are checked separately, by the `#guard_msgs`-ed
`#check`s below, which print the *fully elaborated* type of each declaration.  Read those:
no `SSSHyp`, no `AngleTransferHyp`, no `TriIneqHyp`, no `EquidistOffLineHyp`, and no
`ElemParallel` occurs in any of them.

The transitive closure of `prop_I_8_neutral_v4` is audited separately and mechanically by
`tools/lean/I8DependencyAudit.lean`; its V4 output is recorded in `docs/WS-A-REPORT.md`, and
its V5 re-run — alongside the Euclid-order canonical `Elements.prop_I_8` — in
`docs/REPORT-WS-I8.md`. -/

/-- info: 'Elements.prop_I_8_neutral_v4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_8_neutral_v4

/-- info: 'Elements.angleTransferNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angleTransferNeutral

/-- info: 'Elements.sssHyp_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sssHyp_neutral

/-- info: 'Elements.triIneqHyp_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triIneqHyp_neutral

/-- info: 'Elements.i18Hyp_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i18Hyp_neutral

/-- info: 'Elements.angSumCongrHyp_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angSumCongrHyp_neutral

/-- info: 'Elements.angDiffCongrHyp_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angDiffCongrHyp_neutral

/-- info: 'Elements.prop_I_10_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_10_neutral

/-- info: 'Elements.prop_I_12_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_12_neutral

/-- info: 'Elements.prop_I_16_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_16_neutral

/-- info: 'Elements.prop_I_18_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_18_neutral

/-- info: 'Elements.prop_I_20_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_20_neutral

/-! ### The neutrality guards

These are the checks that matter, and they are checked, not asserted: each prints the fully
elaborated type of the declaration, so a surviving named hypothesis or a smuggled
`[ElemParallel P]` would change the guarded string and fail the build. -/

/--
info: @prop_I_8_neutral_v4 : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C D E F : P},
  ¬Collinear A B C → ¬Collinear D E F → SegCong A B D E → SegCong A C D F → SegCong B C E F → AngCong B A C E D F
-/
#guard_msgs in
#check @prop_I_8_neutral_v4

/--
info: @sssHyp_neutral : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P], SSSHyp P
-/
#guard_msgs in
#check @sssHyp_neutral

/--
info: @angleTransferNeutral : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P], AngleTransferHyp P
-/
#guard_msgs in
#check @angleTransferNeutral

/--
info: @triIneqHyp_neutral : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P], TriIneqHyp P
-/
#guard_msgs in
#check @triIneqHyp_neutral

/--
info: @prop_I_12_neutral : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {l : Line P} {C : P},
  ¬On C l → ∃ H W, On H l ∧ On W l ∧ W ≠ H ∧ IsRight W H C
-/
#guard_msgs in
#check @prop_I_12_neutral

end Elements
