module

public import Elements.BookI_08_euclid_order

@[expose] public section


/-!
# `SSSHyp` — the named hypothesis for Prop. 1.8, and its unconditional discharge

**[V6, WS-B1.]**  This file is the new home of the named hypothesis `SSSHyp` (moved
verbatim, doc-comment included, from `Elements/BookI_09_12.lean`, its stage-E5 birthplace)
and of the public discharge witness `sssHyp_neutral : SSSHyp P` (moved and **re-derived**
from `Elements/BookI_08_neutral.lean`, where it used to be proved from the V4 neutral chain
`I8Derivation.sssHyp_neutral`).

## Why the move, and why the re-derivation

`SSSHyp` was declared at `BookI_09_12.lean` because that is where I.9–I.12 first needed it,
at a stage before I.8 itself was available.  A discharge witness existed from stage V4
onward (`Elements/BookI_08_neutral.lean:168`), but it could not be used to remove any of the
96 `sss` binders it was meant to retire: `I8Derivation` — its proof route — imports
`BookI_12_22_23`, `BookI_46_48` and `BookI_transfer`, so it sits at the *top* of the Book I
module DAG (see that file's header).  Importing it from `BookI_09_12.lean`, or from any
other `sss`-carrying file, would close a cycle.

`Elements/BookI_08_euclid_order.lean` proves the same statement — `Elements.prop_I_8` — by a
different, **proposition-order-pure** route whose numbered closure is exactly
`{I.1, I.2, I.3, I.5, I.7}` and which imports nothing past `Elements.BookI_07`.  `SSSHyp`'s
defining quantifier is *exactly* `prop_I_8`'s statement (compare the two below), so
`sssHyp_neutral` here is simply `prop_I_8` under the abbreviation's name — no new
mathematics, per `docs/PLAN-V6.md` WS-B1.  Repositioned this way, the witness sits **below**
every one of I.9–I.48's `sss`-carrying declarations, so each of them can now discharge its
own binder by applying `sssHyp_neutral` directly instead of taking `sss` as a parameter.

The old `Elements.sssHyp_neutral` (`I8Derivation`-based) is retired from
`Elements/BookI_08_neutral.lean`; that file's `prop_I_12_neutral` witness (§3) now calls the
canonical `Elements.prop_I_12` with no `sss` argument, since `prop_I_12` no longer takes one.
Nothing about the V4 neutral-route record (`prop_I_8_neutral_v4`, `angleTransferNeutral`,
`triIneqHyp_neutral`, `i18Hyp_neutral`, `angSumCongrHyp_neutral`) changes: this file touches
only `SSSHyp`'s carrier and its consumers, per `docs/PLAN-V6.md` WS-B1's scope.

Acceptance (WS-B1): no canonical Book I signature carries `sss`; canonical I.8's own closure
(`Elements.prop_I_8`, `BookI_08_euclid_order.lean`) remains exactly `{I.1, I.2, I.3, I.5,
I.7}` plus interfaces — untouched by this file, which only *applies* it.
-/

universe u

namespace Elements

variable {P : Type u} [ElemPlane P]

/-! ## `SSSHyp` — moved verbatim from `Elements/BookI_09_12.lean` -/

/--
**Prop. 1.8 (SSS) as a named hypothesis — stage-E5 relic, retained for consumers' shape.**

> "If two triangles have two sides equal to two sides, respectively, and have the base equal
> to the base, then they will also have equal the angles encompassed by the equal
> straight-lines."

Stated in the shape stage-E5's proofs consumed: the angle at the **first** vertex of each
triple.  Both non-collinearity premises are Def. 1.19's "triangle", exactly as in
`ElemSAS.sas` (stronger premises = weaker hypothesis).

This is Euclid's own I.8, proved by him from I.7.  It was carried as an explicit parameter
by I.9–I.48 (except I.45) from stage E5 until stage V6, when `sssHyp_neutral` below —
positioned, at last, below every consumer — discharged all 96 of those binders
(`docs/PLAN-V6.md` WS-B1).  The abbreviation itself is kept, unchanged, because it is still
the type of `sssHyp_neutral` and because deleting a definition nothing type-checks against
is not this workstream's business.
-/
abbrev SSSHyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {A B C D E F : P}, ¬ Collinear A B C → ¬ Collinear D E F →
    SegCong A B D E → SegCong A C D F → SegCong B C E F → AngCong B A C E D F

/-! ## `sssHyp_neutral` — repositioned below all consumers, re-derived from Euclid-order I.8 -/

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/--
**`SSSHyp` — discharged, from the canonical Euclid-order `Elements.prop_I_8`.**

`SSSHyp`'s defining quantifier is syntactically `prop_I_8`'s statement, so this is `prop_I_8`
itself under the abbreviation's name — `ASSEMBLY_OF_PROVED_RESULTS`, not new mathematics.
Positioned here, below `BookI_09_12.lean` and everything after it, every one of I.9–I.48's
former `sss` parameters is replaced by an application of this constant; see the file header.
-/
theorem sssHyp_neutral : SSSHyp P := prop_I_8

/-- info: 'Elements.sssHyp_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sssHyp_neutral

end Elements
