# DESIGN — the *Elements* track (`elements/`)

The binding design document for the Lean 4 formalization of Euclid's *Elements*, following
Fitzpatrick's Greek–English edition (`vendor/fitzpatrick`, pinned submodule).  Stage E0
(this document's first edition) built the foundation and settled the segment-transfer
question.  Stage E1a (second edition: §§1.2, 2, 4, 5, 6, 7 updated; see REPORT-E1a) added
I.4 (SAS as the Block C surrogate for C.N. 4, class `ElemSAS`), I.5, and closed the
all-True-`AngCong` hole.  Spec implemented: `workflow/08-foundation-design.md` ("doc 08");
scope plan: `workflow/07-scope-per-book.md`; empirical rules:
`workflow/00-lessons-learned.md`.

Re-run `cd elements && rm -rf .lake/build && lake build` yourself before citing anything
here as more current than your own verification.

---

## §0. The headline result of stage E0

**Segment transfer is a theorem of this track, not an axiom.**

The sibling track (`lean/`) assumes Hilbert III.1 with uniqueness
(`OrderedPlane.segment_construction`).  Euclid proves it — I.2 places a segment at a point,
I.3 cuts off the lesser from the greater, both from I.1 (two circles) — and so does this
track: `Elements/BookI.lean` proves `prop_I_1`, `prop_I_2`, `prop_I_3`,
`segment_transfer` (III.1 existence) and `segment_transfer_unique` (III.1 uniqueness),
with no `sorry` and no axiom added to close a proof.

The scorecard, doc 08 §6.5's table as actually cashed:

| | `lean/` (existing) | `elements/` (this track) |
|---|---|---|
| segment transfer, general | **axiom** (`segment_construction`) | **theorem** (`segment_transfer`, via I.2) |
| transfer at a circle's own centre | subsumed by the axiom | **axiom** (CR), `ElemCircleRay` — strictly weaker |
| circle–circle intersection | axiom | axiom (CC), `ElemCircleCircle` — unchanged |
| uniqueness of transfer | axiom clause, Block C | **theorem** (`segment_transfer_unique`), from ray trichotomy + C.N. 5; consumes **no continuity** |
| (M7) `dist = 0 ↔ eq`, (M8) additivity | axioms, Block B | **deleted** / replaced by C.N. 2 in congruence form (`cn2_seg`), Block A |
| distance function in the signature | `dist : P → P → Len P` | **absent** |
| comparison exclusivity (M1-half) | axiom on `Len P` (Block B `lt_trichotomy`/`lt_irrefl`) | **one Block B field**, `seg_asymm` — see §3, the stage's second finding |

Net: strictly weaker and better-provenanced, *with one honest counterweight* — the
congruence relations need their own axioms (C.N. fields, `seg_asymm`), which the old base
got for free from `dist` being a function.  Doc 08 §6.5 predicted the counterweight; §3
below records the one place it underestimated it.

## §1. Architecture

### 1.1 Package layout and the zero-dependency rule

```
elements/
  lean-toolchain          leanprover/lean4:v4.31.0  (pinned, same as lean/)
  lakefile.toml           no [[require]] — ZERO external dependencies
  Elements.lean           root module; imports everything incl. Model (guard-the-guard: §6)
  Elements/
    Prelude.lean          classical glue (byContra, by_contra, Ne.symm') — nothing else
    Axioms.lean           EVERY assumption of the track, in 6 classes; nothing else asserts
    Basic.lean            congruence calculus, Post. 3 as a theorem, C.N. 5 consequences
    Order.lean            plane-separation + ray toolkit (all proved)
    BookI.lean            I.1, I.2, I.3, segment_transfer(+unique)
    Model.lean            the ruler ℤ semantic guard + Empty instances + probes
```

Zero dependencies for the same reason as `lean/`: an `import Mathlib` would put `Real` and
several thousand simp-lemmas in scope, and no reader could tell by inspection which
assumptions a proof consumed.  The Mathlib-based 2-D model is a **later, separate consumer
package**, exactly as `model/` consumes `lean/` (§6.3).

Tactic policy: core Lean only (`obtain`, `rcases`, `by_cases`, `rw`, `refine`, `exact`,
`intro`, `show`, `unfold`); `omega`/`decide` **only** inside `Model.lean`, where concrete
integer arithmetic genuinely is the tool.

### 1.2 The class chain

```
ElemPlane P            primitives (Line, On, Btw, SegCong, AngCong) + Post. 1, Post. 2,
                       Hilbert II order, Pasch, two_sides, C.N. 1/2/3 + seg_asymm for
                       segments, C.N. 1 for angles, the two notation conventions
   │  (definitions: Collinear, OnRay, SameSide, Sep, SegLt, InteriorAngle, AngLt,
   │   Circle/Mem/Inside/Outside, Equilateral, IsRight, Parallel)
   ├─ ElemDim P        three non-collinear points                     [Block C]
   ├─ ElemAngles P     Post. 4, crossbar                              [Block A + C]
   ├─ ElemSAS P        SAS (I.4), the surrogate for C.N. 4            [Block C]
   ├─ ElemParallel P   Post. 5 — ALONE, so Post.-5-neutrality of I.1–I.28 is
   │                   machine-checkable from signatures              [Block A]
   ├─ ElemCircleRay P     (CR) circle meets ray from its own centre   [Block C]
   └─ ElemCircleCircle P  (CC) circle–circle continuity               [Block C]
```

`ElemSAS` is separate from `ElemAngles` for the same reason (CR)/(CC) are separate:
consuming the superposition surrogate and consuming Post. 4/crossbar remain
distinguishable in signatures, and the ruler instantiates `ElemSAS` (vacuously) while
`ElemDim` it cannot.

Why granular: a theorem's signature states which kind of assumption it consumed
(`prop_I_1 : [ElemPlane] [ElemDim] [ElemCircleRay] [ElemCircleCircle]`, and visibly *not*
`[ElemParallel]`).  Why (CR)/(CC) are separate *classes*, not two fields of one: the ruler
model satisfies (CR) genuinely and **refutes** (CC) (`Model.ruler_refutes_circle_circle`),
so a joint class would have no non-trivial instance and (CR) would lose its semantic guard;
also doc 08 §8.1 requires per-field consumer tracking because (CC) ⊢ (CR) is open.

`class ... : Prop` is used for every class except `ElemPlane` (which carries the `Line`
type and cannot be a `Prop`).

### 1.3 No metric, and what replaces it

There is no `dist`, no `Len`, no `Ang`, no numeric anything.  Comparison of segments is the
four-place relation `SegCong` plus the *defined* `SegLt A B C D := ∃ E, Btw C E D ∧
SegCong A B C E` (Euclid's "the less equals a part of the greater").  Circles are
centre + through-point (**collapsing compass** — the disclosed reading of Post. 3's
διαστήματι; under the transferring reading I.2 is pointless and §0 evaporates; see
`Circle`'s doc-comment).  `Circle.Inside`/`Circle.Outside` are witnessed `SegLt`
comparisons against the radius segment, not magnitude inequalities.

## §2. The three blocks — full inventory at stage E0

Every assumption, its home, its Euclid reference.  (`✓` = consumed by some theorem at E0;
`—` = stated, no consumer yet; the liveness discipline of lesson L3 is §7.)

### Block A — Euclid's own

| Field | Euclid | Live |
|---|---|---|
| `ElemPlane.post_1` | Post. 1 | ✓ |
| `ElemPlane.btw_extend` | Post. 2 (ordinal reading, DISCLOSED strengthening) | ✓ |
| `post_3` — **a theorem**, `Elements/Basic.lean` | Post. 3 (content = `Circle.mk`) | ✓ |
| `ElemAngles.post_4` | Post. 4 | — (first: I.11/I.13) |
| `ElemParallel.post_5` | Post. 5 (supplement form, DISCLOSED DEVIATION) | — (first: I.29) |
| C.N. 1 | `segCong_trans`, `angCong_trans` | ✓ |
| C.N. 2 (segments, collinear form = Hilbert III.3) | `cn2_seg` | — (first: I.35-area block / seg-arithmetic) |
| C.N. 3 (segments, collinear form) | `cn3_seg` | ✓ (I.2) |
| C.N. 4 | **not formalizable as stated** (superposition); its SAS surrogate is the Block C class `ElemSAS` (added E1a, WITHOUT the area clause — disclosed in `prop_I_4`); its "notational" shadow warrants `segCong_rev`/`angCong_rev`; its area shadow awaits the FigEq layer (§5.4) | n/a |
| C.N. 5 | **derived** (`cn5_not_segLt_self`, `not_segLt_of_segCong`) from `seg_asymm` | ✓ |

C.N. 1 in its "equals of the same thing" shape; reflexivity/symmetry/transitivity of both
congruences are theorems (`Elements/Basic.lean`), not fields.

### Block B — one member (and that it is non-empty for segments is a stage finding, §3)

| Field | Content | Provenance |
|---|---|---|
| `ElemPlane.seg_asymm` | `SegLt A B C D → SegLt C D A B → False` (inlined) | the exclusivity half of (M1) magnitude trichotomy; Euclid uses it silently at I.2 (`Btw D A L` read off the diagram); no C.N. covers it; doc 08 §2 Block B item 1 is where it was predicted to live |

### Block C — ours, each with its stated reason

| Field | Content / reason | Live |
|---|---|---|
| primitives `Line On Btw SegCong AngCong` | Defs. 1.1–1.8 do not denote | ✓ |
| `line_unique` | used tacitly by Euclid (Fitzpatrick's I.1 footnote records the cognate assumption); Hilbert I.2 | ✓ |
| `line_two_points` | Hilbert I.3a; consumed by `sameSide_trans` (collinear case) | ✓ |
| `btw_symm btw_ne btw_collinear btw_total btw_asymm` | Hilbert II.1–II.3; Euclid has no order axioms | ✓ |
| `pasch` | Hilbert II.4; consumed by `sameSide_trans_noncol` | ✓ |
| `two_sides` | plane separation "at most two sides"; carried over per doc 08 §4.1 | — (first: I.5–I.7 configurations) |
| `segCong_rev`, `angCong_rev` | notation conventions (`AB = BA`, `∠ABC = ∠CBA`); Euclid uses silently from I.1 | ✓ / ✓ |
| `ElemDim.three_noncollinear` | forced by the order toolkit (aux-line constructions), not by any Book I statement; Hilbert I.3b | ✓ |
| `ElemAngles.crossbar` | doc 08 §4.1 carry-over; Euclid diagrammatic | — (first: I.5 ff.) |
| `ElemCircleRay.circle_ray` (CR) | Euclid's tacit circle-meets-ray, three uses in I.2–I.3; = transfer at a circle's own centre | ✓ |
| `ElemCircleCircle.circle_circle` (CC) | Fitzpatrick's own "additional postulate" footnote at I.1 | ✓ |
| `ElemSAS.sas` (E1a) | surrogate for C.N. 4; Euclid proves I.4 by superposition, which this language cannot state (no motions); Fitzpatrick's footnote at I.4 ("should be counted as an additional postulate"); Hilbert III.5; **also the closer of the all-True-`AngCong` hole** (first field with `AngCong` in hypothesis position and a `SegCong` conclusion; probe `Model.sas_excludes_trivial_angCong`) | ✓ (I.4, I.5) |

## §3. The `seg_asymm` finding (what doc 08 §6.2 missed)

Doc 08 §6.2 claims (CC) and (CR) are "the exact continuity inputs" of I.1–I.3.  Implemented,
that is one field short: Euclid's I.2 applies C.N. 3 *knowing from the diagram* that `A`
falls between `D` and `L`.  Excluding `Btw D L A` formally is precisely the two-sided
exclusivity of segment comparison at a common origin: `Btw D L A` gives `SegLt D G D A`
(witness `L` on the ray `DA`), the construction gives `SegLt D A D G` (witness `B` on the
*other* ray `DB`), and refuting the conjunction requires transporting a witness across rays
— which *is* transfer, i.e. what I.2 is proving.  So it is assumed: `seg_asymm`, Block B.
Its diagonal instance is C.N. 5, so C.N. 5 costs nothing extra; uniqueness of transfer
(§0) is derived from the same field.

**Open (flagged, honest status)**: independence of `seg_asymm` from the remaining base is
*believed but not proved* — no countermodel has been constructed.  Also open: after I.3,
general comparison trichotomy is derivable, and it should be checked whether the *general*
`seg_asymm` could then be replaced by a weaker diagonal-only field plus theorems.  Doing
that now would be circular (the theorems need I.2, which needs the field).

## §4. Naming convention

| Euclid | Lean |
|---|---|
| Proposition I.4 | `prop_I_4` (later books: `prop_V_12`, `prop_X_1`) |
| Postulate 3 | `post_3` (theorem) / `post_1`… (fields) |
| Common Notion 2, per kind | `cn2_seg` (later `cn2_ang`, `cn2_fig`) |
| Definition 1.15 | carried by doc-comments of `Circle`/`Circle.Mem` (defs are named idiomatically: `Circle`, `IsRight`, `Equilateral`, `Parallel`) |
| auxiliary lemmas | no Euclid number; doc-comment starts `AUXILIARY` |

Citations in doc-comments are by Euclid number (`Post. 3`, `C.N. 5`, `Prop. 1.2`,
`Def. 1.15`) — never by line number into any mutable file (lesson L7).

Disposition of Book I definitions at E0: Defs. 1.1–1.7 primitives (do not denote);
1.8/1.9 carried by `AngCong`'s indexing + `IsRight`'s non-collinearity conjunct; 1.10
`IsRight`; 1.11/1.12 (obtuse/acute) deferred to their consumers (I.11 ff.) via `AngLt`;
1.13/1.14 (boundary/figure) not formalized — no Book I proposition consumes them as such;
1.15/1.16 `Circle`/`Circle.Mem`; 1.17/1.18 (diameter, semicircle) deferred to Book III's
stage; 1.19 carried as explicit non-collinearity in statements; 1.20 `Equilateral`
(isosceles: carried at E1a as the bare hypothesis `SegCong A B A C` of `prop_I_5` — no
named def, since nothing but I.5's statement consumes the word; scalene deferred); 1.21
deferred; 1.22 (square etc.) deferred to I.46's stage; 1.23 `Parallel`.

## §5. What is NOT built — the documented seams

1. **SAS: RESOLVED at E1a** (`ElemSAS`, `prop_I_4`) — **without** Euclid's area clause,
   because no figure-equality primitive exists yet.  **Standing obligation for the I.6
   stage**: Euclid uses I.4's area clause at I.6; re-prove I.6 via angles (the old
   track's route) or bring the FigEq layer — a decision, not an accident (doc 08 §5.3).
   SSS is still to be *attempted* via I.7→I.8 before falling back to a field (doc 08 §5.3).
2. **Angle C.N. 2/3** (adjacent-angle additivity/subtractivity) — first consumer I.13;
   their configuration shape must be settled against I.13's actual proof, not guessed.
   Note: Euclid's own proof of I.5 already consumes angle-C.N. 3-in-configuration; E1a
   sidestepped it via Pappus, so I.13 remains the shaping consumer.
3. **AngCong arm-invariance** (relational analogue of the old `angle_ray_invariant`) —
   **CONFIRMED FORCED at E1a**, exactly as predicted: Euclid's under-base clause of I.5
   is unprovable without it.  Handled by the L1/L5 protocol: isolated as the named
   hypothesis `arm` of `prop_I_5_under_base`, proved sufficient there, NOT yet a field.
   The stage that sees its full consumer set (I.7, I.8, …) decides its final form and
   promotes it centrally; until then every consumer must thread the hypothesis.
3a. **Angle-comparison exclusivity** (`AngLt` asymmetry; diagonal = C.N. 5 for angles;
   the angle analogue of `seg_asymm`) — deliberately NOT added at E1a although it was
   considered as an alternative closer of the `AngCong` hole (SAS already closes it, and
   L15 forbids consumer-less fields).  First expected consumer: I.6/I.7 ("the less to
   the greater, which is absurd").
4. **Figure equality / area** (`FigEq`, C.N. 1–5 on figures, `Divides` and its producers)
   — Book I's area block (I.35 ff.); doc 08 §5.4 design stands; budget per doc 07.
5. **Ratio and proportion** — Book V's business (`Magnitude₀`, `nsmul`, `HasRatio` as
   hypothesis, heterogeneous `SameRatio`), doc 08 §3.4.  *Nothing* in `elements/` mentions
   ratio; the seam is: Book V is a standalone theory over a to-be-defined `Magnitude₀`,
   with `Seg P` (segments mod congruence) receiving its instance as a *theorem* once I.3's
   comparison toolkit exists.
6. **General line–circle continuity** (line not through the centre) — Book III's third
   continuity field (doc 08 §8.1); do not add before III.1 demands it.
7. **Solid geometry** (`ElemSpace`, planes, space separation) — Book XI's stage; doc 08 §7.
   Standing constraint honoured here: no `ElemPlane` field quantifies over "all points"
   where "all points of the plane" would differ.
8. **Tooling port** (`#sweep`-style proof-term closure tools of `lean/tools/`) — a later
   stage; at E0 the Post.-5 invariant is enforced by the `ElemParallel` class boundary,
   which is stronger than a sweep for now (there is no way to consume Post. 5 without
   writing `[ElemParallel P]`).
9. **The 2-D model package** (Cartesian plane over an ordered field, Mathlib, separate
   lakefile) — the stage that discharges the joint-satisfiability caveat of §6.

## §6. The semantic guard, and its honest limits

### 6.1 What guards what

`Elements/Model.lean`, imported by the root module, so `lake build` always elaborates it:

* **Ruler ℤ** (`Model.rulerPlane` + `ElemCircleRay Int` + vacuous `ElemAngles`,
  `ElemParallel`): the order, incidence and segment-congruence fields — including
  `seg_asymm`, `cn2_seg`, `cn3_seg`, and (CR) with real intersection witnesses — are
  **guarded non-vacuously**: they become false-able statements about integers, and an
  unsatisfiable edit turns the build red semantically.
* **Refutation theorems**: `ruler_no_dim`, `ruler_refutes_circle_circle` — the ruler
  *cannot* satisfy `ElemDim` or (CC); recorded as theorems so the coverage claim is
  machine-checked rather than asserted.
* **`Empty` instances** (`ElemPlane Empty`, `ElemCircleCircle Empty`): wholly vacuous;
  establish only that (CC)'s class is not self-contradictory in isolation.
* **Degenerate probes** (lesson L2): `seg_asymm_excludes_trivial_segCong` — all-`True`
  `SegCong` violates `seg_asymm`, so the base excludes trivial congruence.
  `sas_excludes_trivial_angCong` (E1a) — all-`True` `AngCong` makes SAS's statement
  refutable over the ℤ×ℤ grid interpretation (a probe interpretation, NOT a model: Pasch
  fails on it), so E0's named `AngCong` hole is **closed**; the probe's statement mirrors
  `ElemSAS.sas` and must be kept in sync by hand (drift risk recorded in `Model.lean`).
  The ruler keeps its all-`True` `AngCong` and instantiates `ElemSAS` vacuously.

### 6.2 The honest limit — read before quoting any consistency claim

Fields with **no non-vacuous model in this repository at E1a**:
`three_noncollinear`, `post_4`, `crossbar`, `post_5`, `pasch`, `two_sides`,
`circle_circle`, and (new at E1a) `sas` — the grid probe checks its *statement* has
content against trivial `AngCong`, not that it is satisfiable; the ruler satisfies it
only vacuously.  Consequently **nothing here establishes that the exact bundle I.1–I.3
consume (`ElemPlane + ElemDim + ElemCircleRay + ElemCircleCircle`) — still less the
I.4/I.5 bundle with `ElemSAS` — is jointly satisfiable.**  Until the 2-D model package lands, the joint consistency rests on the paper
argument that the Euclidean plane satisfies the base (all seven fields hold there, and
their *metric* forms are already machine-validated over ℂ in `model/` for the old track —
bounded risk, not discharged risk).  Absence of a derivation of `False` is weak evidence
and is not reported as strong evidence.

### 6.3 Guard-the-guard

`Model.lean` is elaborated only because `Elements.lean` imports it.  There is no CI in this
repository yet; until there is, the check is manual:
`grep -q 'import Elements.Model' elements/Elements.lean`.  When CI lands, add that line
plus `grep -rnE '^\s*axiom\b|sorry'` (expected hits: prose in doc-comments only, currently
6, enumerated in REPORT-E0).

## §7. Liveness ledger (lesson L3), stage E1a

`two_sides` gained its first consumer at E1a, exactly as predicted:
`onRay_of_btw_of_btw` (`Order.lean`), consumed by `prop_I_5_under_base`.

**Liveness FINDING (per this section's own rule)**: `crossbar`'s designated first
consumer was "I.5 ff.", and **I.5 is now done without consuming it** — Pappus' route (base
clause) and Euclid's construction-based route (under-base clause) never take a ray into an
angle's interior.  `crossbar` remains in the base as a doc-08 §4.1 carry-over, with its
expected first consumer moved to the I.9/I.10 bisection block (where the old track's
proofs consume it); if *that* stage also finishes without it, deletion must be tabled.

Remaining zero-consumer fields: `cn2_seg` (segment arithmetic / I.35 area block; Euclid's
stated C.N. 2, Block A completeness keeps it), `post_4` (I.11/I.13), `crossbar` (see
above), `post_5` (I.29).  Rule unchanged: a designated proposition done without its
consumer is a finding, not a shrug.

## §8. Open questions

1. **(CC) ⊢ (CR)?**  Open, inherited from doc 08 §6.3/§8.1.  Kept as separate classes so
   the answer, when it comes, is a deletion or a theorem — not a restructuring.
2. **Independence of `seg_asymm`** from the rest of the base (§3): countermodel wanted.
3. **Post. 5's supplement form** must be validated against I.29's actual proof when that
   stage runs; the field has no consumer yet, so an error in it is currently undetectable
   by any build (this is exactly why doc 07 warns statements-without-consumers are risky —
   flagged rather than hidden).
4. **`prop_I_2`'s degenerate case** (`A = B`, resolved by `L := C`): Fitzpatrick's footnote
   says Euclid handles one case of several; our case split is disclosed in the doc-comment.
   Whether later consumers need the stronger "L on a prescribed side" form is for the I.22
   stage to discover.
5. **(E1a) Arm-invariance's final form** — one-sided (as the `arm` hypothesis of
   `prop_I_5_under_base`) or two-sided, and with which side conditions — is open until its
   full consumer set (I.7, I.8, …) is visible; promotion to a field is the coordinator's
   decision per the L1 protocol (§5.3).
6. **(E1a) Probe drift** — `Model.sas_excludes_trivial_angCong` mirrors `ElemSAS.sas`'s
   statement by hand; an edit to the field does not turn the probe red by itself.  A
   sweep-grade sync check belongs to the tooling stage (§5.8).
