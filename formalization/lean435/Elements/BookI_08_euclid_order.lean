module

public import Elements.EuclidOrderI8.Main

@[expose] public section


/-!
# Proposition 1.8 (SSS) — the canonical statement, in EUCLID ORDER

This file is the V5 integration layer for the Euclid-order I.8 proof.  It contains no
mathematics of its own: the single theorem below is a one-line re-statement, in the
`Elements` namespace and under the project's naming rule, of `EuclidOrderI8.Main`'s
research theorem, which is proved by the twelve-module chain

```
Elements.EuclidOrderI8.Toolkit   →  Supplements  →  EarlyASA  →  Crossbar  →  AngleCN
                                 →  SameBase     →  Midpoint  →  SideAngle →  TriangleSum
                                 →  CircleCut    →  Perpendicular          →  Main
```

ported **byte-for-byte** (not one character changed, imports included) from
`handoff/i8-euclid-order-v5/proof/`; the SHA-256 of every module is recorded in that
package's `SHA256SUMS` and `PROVENANCE.md`, and the ported copies reproduce them exactly.

## What changed at V5

At V4 the canonical `Elements.prop_I_8` was proved by the *neutral* route
(`Elements.I8Derivation`, landed by `Elements/BookI_08_neutral.lean`).  That route is
unconditional and Postulate-5-free — it paid the I.8 debt — but it is **not
proposition-order faithful**: it genuinely consumes I.10, I.12, I.14, I.15, I.16, I.18,
I.19, I.20 and I.26, so `Elements.I8Derivation` sits at the *top* of the Book I module DAG.
That is audit finding **V4-SRC-002**.

This file moves the canonical proposition to the bottom of the DAG instead.  Its chain
imports `Elements.BookI_07` and nothing else from the development, and the complete
numbered Book I dependency set of the proof term is exactly

```
{I.1, I.2, I.3, I.5, I.7}
```

— no I.4 (the proof calls the field `ElemSAS.sas` directly rather than the proposition
named for it), no I.6, no I.n with n ≥ 9, no `ElemParallel`/Postulate 5, and no
`SSSHyp`/`AngleTransferHyp` binder anywhere in the closure.  That is what "Euclid order"
means here: proposition-order purity in the accepted audit sense.  It is **not** a claim of
historical identity with Euclid's own argument, whose superposition step is not
formalisable; step 3 of the proof — where I.7 collapses the constructed apex onto `C` — is
where Euclid superposes, and I.7 is what he cites there.

## What the V4 route becomes

Nothing is deleted.  `Elements/BookI_08_neutral.lean` retains the V4 derivation under the
name `prop_I_8_neutral_v4`, exactly as `Elements/BookI_transfer.lean` retains the
Postulate-5 route under `prop_I_8_parallel`: three independent proofs of one proposition,
each recording a different fact about the base.  Everything else that file lands —
`angleTransferNeutral`, `sssHyp_neutral`, `triIneqHyp_neutral`, `i18Hyp_neutral`,
`angSumCongrHyp_neutral`, `angDiffCongrHyp_neutral`, and the five unconditional consumer
witnesses — is untouched and still comes from the V4 chain.

Consumer rewiring is deliberately **out of scope** at V5 (`docs/PLAN-V5.md` §4): the
`SSSHyp` binders threaded through Book I could now be simplified away, but that is a large
change with no bearing on the order-purity claim, and it is scheduled as a V6 candidate.
Every downstream consumer of `prop_I_8` typechecks unchanged.

## Provenance and the accepted qualifications

The proof was developed against frozen V4 commit `67fb7ac`, independently audited by Codex,
independently resolution-checked by Claude, and accepted — with qualifications — by the
audit lead (`handoff/i8-euclid-order-v5/audit/resolution/HUMAN_ACCEPTANCE.md`).  Four of
those qualifications are load-bearing for how this file may be described, and are restated
here so that they travel with the code:

1. **The angle copy is generic, not specialised.**  `EuclidOrderI8.angle_copy_for_I8` is
   `private` and stated for the I.8 configuration, but its proposition is *definitionally*
   the generic side-controlled `Elements.AngleTransferHyp`.  It is **derived**, from the
   perpendicular-dropping toolkit, with the same exact early dependency set — it is not
   assumed, and the abbrev `Elements.AngleTransferHyp` is never mentioned by the chain.
2. **No strict-weakness claim.**  Angle transfer must **not** be described as "strictly
   weaker" than I.8: over this eight-interface base the two are *mutually derivable*
   (`Elements/BookI_08.lean` proves both directions).  What is new here is a
   proposition-*order* statement — angle transfer is available from {I.1, I.2, I.3, I.5,
   I.7} alone — not a strength comparison.
3. **The port is `ARCHITECTURE_CONFIRMED_WITH_FORMAL_REPAIRS`, not a relocation.**  The
   proof-discovery architecture survived formalisation, but the implementation required
   nontrivial formal restructuring: statement reshaping, binder removal, factoring,
   dependency redirection and inlining.
4. **The T13 qualification is representational only** — radius nonzeroness is packaged in
   constructed `Circle` values.  No mathematical gap was found.

Attribution discipline (handoff checklist item 20): Euclid-order-ness must not be attributed
to V5 in publication until the focused independent V5 regression audit of the *integrated*
tree passes.  This file is that integration; the audit is still outstanding.
-/

universe u

namespace Elements

variable {P : Type u} [ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]

/--
**Proposition 1.8.**

> "If two triangles have two sides equal to two sides, respectively, and also have the base
> equal to the base, then they will also have equal the angles encompassed by the equal
> straight-lines."

FULL, NEUTRAL, and in **Euclid order**.  No named hypothesis, no `[ElemParallel]`: the
assumption bundle is the eight classes of the neutral base and nothing else — and, unlike
every earlier route to this statement, the *proof term* cites no proposition later than
I.7.  Its complete numbered Book I dependency set is `{I.1, I.2, I.3, I.5, I.7}`.

The route: copy `∠EDF` onto the ray `A→B` on `C`'s side (a derived, side-controlled angle
transfer, built by dropping a perpendicular — never assumed); cut off `AC* ≅ DF` along the
copied arm; apply `ElemSAS.sas`; observe that `C*` and `C` are equidistant from both `A` and
`B` and lie on one side of `AB`; and let **I.7** identify them.  That last step is Euclid's
superposition step, and I.7 is the proposition he cites at it.

Compare the two retained alternative routes to the same statement, kept because the facts
they record about the base are worth keeping:

* `prop_I_8_neutral_v4` (`Elements/BookI_08_neutral.lean`) — the V4 canonical proof:
  unconditional and Postulate-5-free, but order-impure (it consumes I.10–I.26);
* `prop_I_8_parallel` (`Elements/BookI_transfer.lean`) — pays with Postulate 5;
* `prop_I_8_of_angle_transfer` (`Elements/BookI_08.lean`) — conditional on
  `AngleTransferHyp`, and the source of the SSS ⟺ angle-transfer equivalence.

None of them is called here: `EuclidOrderI8.Main` inlines the body of
`prop_I_8_of_angle_transfer` rather than applying it, precisely so that
`Elements.AngleTransferHyp` does not enter the closure.
-/
theorem prop_I_8 {A B C D E F : P}
    (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hAB : SegCong A B D E) (hAC : SegCong A C D F) (hBC : SegCong B C E F) :
    AngCong B A C E D F :=
  EuclidOrderI8.prop_I_8_euclid_order hABC hDEF hAB hAC hBC

/-! ## Audit

Guard scope, per lesson L4: `#print axioms` detects `axiom`/`sorry` reaching a theorem and
nothing else.  It does **not** detect a surviving named hypothesis — that is an ordinary
function parameter — and it is blind to proposition order.  Three separate mechanisms cover
the three claims:

* **trust** — the `#print axioms` guard below;
* **the type** — the `#guard_msgs`-ed `#check` below, which prints the *fully elaborated*
  signature, so a smuggled `[ElemParallel P]` or a surviving hypothesis binder would change
  the guarded string and fail the build;
* **proposition order** — a property of the proof *term*, which no `#print`/`#check` can
  see.  It is established mechanically by `tools/lean/I8DependencyAudit.lean`
  (`#i8_audit Elements.prop_I_8`), whose output is recorded in `docs/REPORT-WS-I8.md`, and
  independently by `tools/forward_edges.py`. -/

/-- info: 'Elements.prop_I_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_8

/--
info: @prop_I_8 : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C D E F : P},
  ¬Collinear A B C → ¬Collinear D E F → SegCong A B D E → SegCong A C D F → SegCong B C E F → AngCong B A C E D F
-/
#guard_msgs in
#check @prop_I_8

end Elements
