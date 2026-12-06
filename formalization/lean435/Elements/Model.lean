module

public import Elements.BookI

@[expose] public section


/-!
# The semantic guard: an inhabited model

**Why this file exists** (lesson L4, the most expensive lesson of the sibling track): a
green build, zero `sorry`, zero `axiom` commands and a clean `#print axioms` sweep are all
compatible with an axiom base from which `False` is derivable.  An inconsistent typeclass
is invisible to `#print axioms` *by construction* — the inconsistency lives in the instance
arguments.  **The only mechanism that can catch an unsatisfiable class field is an
instance — a model.**  This file is that instance, and the root module imports it so that
`lake build` always elaborates it.

## The ruler model, and the coverage ledger

The model is the "ruler": the integers on one line.  `Btw` is strict integer betweenness,
`SegCong a b c d` is `a − b = ±(c − d)` (equality of differences up to sign — this is a
*definition inside the model*, not a distance function in the theory; the theory's
signature has no metric for it to leak into), `AngCong` is trivially true.

Per doc 05, every class **of the base** is labelled below.  The three area classes
(`ElemArea`, `ElemAreaCN5`, `ElemAreaHalves`) are not in this table; they are labelled in
`Elements/Area.lean`'s own guard ledger, which is where their instances live.  The three
tiers:

| Class | Ruler status | Tier |
|---|---|---|
| `ElemPlane` — incidence, order fields, `pasch`, `two_sides`, C.N. fields, `seg_asymm` | instance below | order/congruence fields **guarded non-vacuously** (real witnesses: `ruler_btw`, `ruler_segCong`, and `seg_asymm`/`cn2`/`cn3` have genuinely inhabitable hypotheses); `pasch`, `two_sides` **vacuously** (no non-collinear triple, no off-line point) |
| `ElemCircleRay` (CR) | instance below, **genuine** — real intersection witnesses on the ray | guarded non-vacuously |
| `ElemDim` | **unsatisfiable on the ruler** (`ruler_no_dim`) | **not guarded** by this file |
| `ElemAngleArm` (stage E2) | instance below | **no guard at all** — the ruler's `AngCong` is all-`True`, so the field's conclusion is `True`; `dotAngleArm` says the same of the one-point model |
| `ElemAngleCN5` (stage E2) | instance below, **vacuous** (`AngLt` uninhabited on the ruler) | its real semantic content is *negative*: it **refutes** `dotPlane` (`dot_no_cn5_ang`) — the first purely angular field to do so |
| `ElemAngles`, `ElemParallel` | instances below | guarded **only vacuously** (every hypothesis mentions a non-collinear configuration or a genuine side, which the ruler lacks) |
| `ElemSAS` | instance below | **vacuous on the ruler and on `Empty`, but NOT on `Unit`**: `dotSAS` has fully inhabited premises (`dot_sas_premises_inhabited`), because `Line Unit = Empty` makes `Collinear` the empty relation. That non-vacuity is *degenerate* — the conclusion there is all-`True` — so it supports nothing; it marks a boundary. The non-vacuous statement-level check is the grid probe `sas_excludes_trivial_angCong`. (This row used to be merged with the one above and read "guarded only vacuously", which `dot_sas_premises_inhabited` below contradicts.) |
| `ElemCircleCircle` (CC) | **FALSE on the ruler** (`ruler_refutes_circle_circle`) | **two** instances below, one on `Empty` and `dotCircleCircle : ElemCircleCircle Unit`, and `circle_circle` is **vacuous in both** — over `Empty` there are no points, over `Unit` there are no circles (`through ≠ center` is unsatisfiable). So the field is still guarded only vacuously. Note the distinction: `dotCircleCircle` is a component of the one-point **model** of §"THE ONE-POINT MODEL", which as a whole is *not* vacuous (`ElemSAS`'s premises are fully inhabited there, `dot_sas_premises_inhabited`) — vacuity here is a property of this one field, not of the interpretation carrying it |

**The honest statement of the least-supported surface** (doc 05 demands it by name): the
fields with no non-vacuous model anywhere in this repository are
`ElemDim.three_noncollinear`, `ElemAngles.post_4`, `ElemAngles.crossbar`,
`ElemParallel.post_5`, `ElemPlane.pasch`, `ElemPlane.two_sides`,
`ElemCircleCircle.circle_circle`, and — added at stage E2 — `ElemAngleArm.arm` and
`ElemAngleCN5.cn5_ang`.  **`ElemSAS.sas` was on this list at stage E1a and left it at the
stage-E1 audit**: `dotSAS` satisfies it with inhabited premises.  That model is
degenerate (all-`True` conclusion) and supports nothing, so `sas`'s *content* still rests on
the grid probe below, which checks the statement has content against trivial `AngCong` rather
than satisfiability — but "no non-vacuous model" is no longer the right description of it.  For `cn5_ang` the position is
better than "unguarded" in one direction only: it has no non-vacuous *positive* model here,
but it is the field that **refutes** the one-point model (`dot_no_cn5_ang`), so it demonstrably
constrains interpretations.  For `arm` there is no such consolation: both models satisfy it
with an all-`True` `AngCong`.  A genuinely two-dimensional model (the Cartesian plane
over an ordered field, Mathlib-based, as a separate consumer package exactly like the old
track's `model/`) is the designated later stage that closes this; the metric forms of all of
them are already validated there for the old track, so the risk is bounded but **not
discharged**.  (This sentence used to say "all seven".  That was the stage-E0 roster; the
list above has had nine entries since stage E2 added `arm` and `cn5_ang`.)  In particular: nothing in this file establishes that
`ElemPlane + ElemDim + ElemCircleRay + ElemCircleCircle` — the exact bundle Props. I.1–I.3
consume — is *jointly* satisfiable.  Until the 2-D model lands, I.1–I.3 are theorems of a
base whose joint consistency rests on the paper argument that the Euclidean plane satisfies
it.  (This is the same epistemic position the old track was in before its `model/` landed,
stated here so nobody reads the ruler as more than it is.)

**A further model, kept as a NEGATIVE guard.**  (Not the second: the `Empty` carrier below
already gives a wholly vacuous `ElemPlane` instance.)  `dotPlane` (the one-point interpretation,
final section of this file) is a full model of
`ElemPlane + ElemSAS + ElemCircleRay + ElemCircleCircle + ElemParallel` in which both
congruences are all-`True` and `ElemSAS`'s premises are inhabited.  It exists to mark the
**exact boundary** of what SAS excludes (F-1), and it refutes `ElemDim` and `ElemAngles`.
It is not there to support the base; it is there to stop a future stage over-claiming.

## Degenerate-interpretation probes (lesson L2)

* `seg_asymm_excludes_trivial_segCong`: the all-`True` interpretation of `SegCong` **with
  real betweenness** fails `seg_asymm` — machine-checked below.  So the Block B field is
  doing real work: it forbids "everything is congruent to everything" **whenever
  betweenness is inhabited** (which `btw_extend` forces as soon as two distinct points
  exist).  It does *not* forbid it outright: see the one-point model below, where `Btw` is
  uninhabited, `SegCong` is all-`True`, and `seg_asymm` holds.  (F-1b.)
* **The E0 `AngCong` hole — NARROWED at stage E1a by SAS, but NOT closed.**  Corrected at
  the stage-E1 audit (F-1); the earlier wording here claimed closure and was false.  SAS
  refutes all-`True` `AngCong` in every interpretation that *already contains* two genuine
  triangles with pairwise equal legs and unequal included angles — the grid probe exhibits
  such a pair — but **not** in the base alone: `dotPlane` below is a one-point *model* of
  `ElemPlane + ElemSAS + (CR) + (CC) + ElemParallel` with `AngCong ≡ True` and `sas`'s
  premises inhabited.  It is excluded by `ElemDim`, by `ElemAngles.crossbar` and — since
  stage E2 — by `ElemAngleCN5` (`dot_no_cn5_ang`), and by nothing else in the base.  (Earlier
  wording here said "only `ElemDim` and `ElemAngles.crossbar`", which predates E2; the
  correctly scoped version of that sentence is in `dotAngleArm`'s doc-comment.)  The history:
  at E0 the all-`True`
  interpretation of `AngCong` satisfied every angle axiom (each had `AngCong` only in
  conclusion position, or was pure-`AngCong` transitivity), and the ruler instance itself
  uses it — the hole was real, the exact analogue of the old track's all-zero-area hole
  (L2).  `ElemSAS.sas` is the first field with `AngCong` in *hypothesis* position and a
  `SegCong` conclusion: under all-`True` `AngCong` it asserts "triangles with pairwise
  equal legs have equal bases", refuted below over the integer grid
  (`sas_excludes_trivial_angCong`).  The ruler cannot host that probe (its SAS instance
  is vacuous — no non-collinear triple — which is also why the ruler keeps its
  all-`True` `AngCong` and its instance survives unchanged); the grid ℤ×ℤ is a **probe
  interpretation only, NOT a model of the base** (Pasch fails on it: integer lines cross
  at non-integer points).  Like E0's probe, this one is statement-level: it must be kept
  in sync with `ElemSAS.sas`'s shape BY HAND — if that field is weakened or deleted, the
  probe does not turn red on its own; the audit grep for `sas` in this file is the
  backstop.
-/

namespace Elements
namespace Model

/-- Strict betweenness on the integer ruler. -/
def RBtw (a b c : Int) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

/-- Segment congruence on the ruler: equal differences up to sign. -/
def RCong (a b c d : Int) : Prop := a - b = c - d ∨ a - b = d - c

/-- The ruler: the integers on a single line.  Genuine (non-vacuous) for the incidence,
order and segment-congruence fields; vacuous for `pasch`/`two_sides` (no non-collinear
triple exists to instantiate them). -/
instance rulerPlane : ElemPlane Int where
  Line := Unit
  On _ _ := True
  Btw := RBtw
  SegCong := RCong
  AngCong _ _ _ _ _ _ := True
  post_1 _ := ⟨(), trivial, trivial⟩
  line_unique _ _ _ _ _ := rfl
  line_two_points _ := ⟨0, 1, by omega, trivial, trivial⟩
  btw_symm := by intro A B C h; unfold RBtw at h ⊢; omega
  btw_ne := by intro A B C h; unfold RBtw at h; omega
  btw_collinear _ := ⟨(), trivial, trivial, trivial⟩
  btw_extend := by
    intro A B h
    exact ⟨B + (B - A), by unfold RBtw; omega⟩
  btw_total := by intro A B C l _ _ _ h1 h2 h3; unfold RBtw; omega
  btw_asymm := by intro A B C h h'; unfold RBtw at h h'; omega
  pasch := by intro A B C l hnc _ _ _ _; exact absurd ⟨(), trivial, trivial, trivial⟩ hnc
  two_sides := by intro l A B C hA _ _ _ _; exact absurd trivial hA
  segCong_rev := by intro A B; unfold RCong; omega
  segCong_trans := by intro A B C D E F h h'; unfold RCong at h h' ⊢; omega
  cn2_seg := by
    intro A B C A' B' C' hb hb' h h'
    unfold RBtw at hb hb'; unfold RCong at h h' ⊢; omega
  cn3_seg := by
    intro A B C A' B' C' hb hb' h h'
    unfold RBtw at hb hb'; unfold RCong at h h' ⊢; omega
  seg_asymm := by
    intro A B C D E F h1 h2 h3 h4
    unfold RBtw at h1 h3; unfold RCong at h2 h4; omega
  angCong_rev _ _ _ := trivial
  angCong_trans _ _ := trivial

/-- (CR) holds on the ruler with **real witnesses**: the circle with centre `c` through `t`
meets the ray from `c` towards `X` at the point of the ray at signed distance `±(t − c)`.
This is the semantic guard for `ElemCircleRay` — and it exercises every disjunct of
`OnRay`, including the historically load-bearing `X = B` one. -/
theorem ruler_circle_ray (c t X : Int) (_ht : t ≠ c) (hX : X ≠ c) :
    ∃ Y : Int, (Y = c ∨ Y = X ∨ RBtw c Y X ∨ RBtw c X Y) ∧ Y ≠ c ∧ RCong c Y c t := by
  have hx : c < X ∨ X < c := by omega
  have ht' : c < t ∨ t < c := by omega
  rcases hx with hx | hx <;> rcases ht' with ht' | ht'
  · exact ⟨t, by unfold RBtw; omega, by omega, by unfold RCong; omega⟩
  · exact ⟨c + (c - t), by unfold RBtw; omega, by omega, by unfold RCong; omega⟩
  · exact ⟨c - (t - c), by unfold RBtw; omega, by omega, by unfold RCong; omega⟩
  · exact ⟨t, by unfold RBtw; omega, by omega, by unfold RCong; omega⟩

/-- The (CR) instance for the ruler — genuine, not vacuous. -/
instance : ElemCircleRay Int where
  circle_ray := by
    intro K X hX
    obtain ⟨c, t, ht⟩ := K
    exact ruler_circle_ray c t X ht hX

/-- The angle layer is satisfied **vacuously** on the ruler: `IsRight` and `InteriorAngle`
both require non-collinear configurations, which do not exist. -/
instance : ElemAngles Int where
  post_4 := by
    intro A B C D E F h _
    exact absurd ⟨(), trivial, trivial, trivial⟩ h.1
  crossbar := by
    intro A B C D h
    exact absurd trivial ((h.1 () trivial trivial).1)

/-- Arm-invariance holds on the ruler **for a degenerate reason**: `AngCong` is the
all-`True` relation there, so the field's conclusion is `True`.  Recorded, not celebrated —
this is *no* guard for `ElemAngleArm`; see the least-supported-surface list above. -/
instance : ElemAngleArm Int where
  arm := by intro V X Y X' _ _; trivial

/-- C.N. 5 for angles holds on the ruler **vacuously**: `InteriorAngle` demands `SameSide`,
which demands a point off a line, and every point of the ruler is on every line — so `AngLt`
is uninhabited.  (Same reason `ElemAngles.crossbar` is vacuous here.)  The non-vacuous
statement about this field is the *negative* one, `dot_no_cn5_ang` below. -/
instance : ElemAngleCN5 Int where
  angLt_asymm := by
    intro _ _ _ _ _ _ hlt _
    obtain ⟨W, hint, -⟩ := hlt
    exact absurd trivial ((hint.1 () trivial trivial).1)

/-- SAS is satisfied **vacuously** on the ruler: every triple is collinear, so the
non-collinearity premises are never met.  Note what this does and does not guard: the
ruler keeps its all-`True` `AngCong` and still carries `ElemSAS`, so the ruler alone
cannot detect the `AngCong` degeneracy — the statement-level grid probe
`sas_excludes_trivial_angCong` below is what does. -/
instance : ElemSAS Int where
  sas := by
    intro A B C D E F hnc _ _ _ _
    exact absurd ⟨(), trivial, trivial, trivial⟩ hnc

/-- Post. 5 is satisfied **vacuously** on the ruler: `SameSide` demands a point off a
line, and there is none. -/
instance : ElemParallel Int where
  post_5 := by
    intro g h i Pp Q A B D _ _ _ _ _ _ _ _ _ _ hss _ _ _
    exact absurd trivial hss.1

/-- `ElemDim` is **unsatisfiable** on the ruler: every triple is collinear.  So the ruler
guards nothing about `three_noncollinear`; recorded in the coverage ledger above. -/
theorem ruler_no_dim (h : ElemDim Int) : False := by
  obtain ⟨A, B, C, -, -, -, hnc⟩ := h.three_noncollinear
  exact hnc ⟨(), trivial, trivial, trivial⟩

/-- **(CC) is FALSE on the ruler** — not merely unguarded.  The circles centre `0` through
`2` and centre `3` through `6` satisfy every hypothesis of `circle_circle` (the point `0`
of the second circle is the first circle's centre; its point `6` is outside, witness `2`),
but the conclusion demands a common point off the line of centres, and the ruler has no
point off any line.  This is why (CC) lives in its own class: a class joining (CR) and
(CC) would have no ruler instance, and (CR) would lose its non-vacuous guard. -/
theorem ruler_refutes_circle_circle (h : ElemCircleCircle Int) : False := by
  have h20 : (2 : Int) ≠ 0 := by decide
  have h63 : (6 : Int) ≠ 3 := by decide
  -- the point 0 of the second circle is inside the first (it is its centre) …
  have hmem0 : (⟨3, 6, h63⟩ : Circle Int).Mem 0 := by
    show RCong 3 0 3 6; unfold RCong; omega
  -- … and its point 6 is outside the first, witnessed by 2:
  have hmem6 : (⟨3, 6, h63⟩ : Circle Int).Mem 6 := by
    show RCong 3 6 3 6; unfold RCong; omega
  have hout : (⟨0, 2, h20⟩ : Circle Int).Outside 6 := by
    refine ⟨2, ?_, ?_⟩
    · show RBtw 0 2 6; unfold RBtw; omega
    · show RCong 0 2 0 2; unfold RCong; omega
  obtain ⟨C, D, M, -, -, -, -, hC, -, -, -⟩ :=
    h.circle_circle (⟨0, 2, h20⟩ : Circle Int) (⟨3, 6, h63⟩ : Circle Int)
      (l := ()) (by show (0 : Int) ≠ 3; decide) trivial trivial
      ⟨0, hmem0, Or.inl rfl⟩ ⟨6, hmem6, hout⟩
  exact hC trivial

/-! ## The wholly-vacuous guard for (CC)

Over the `Empty` carrier every class is satisfied because there is nothing to talk about.
**Read this for exactly what it establishes and no more**: the `ElemCircleCircle` *class
by itself* is not self-contradictory.  It says nothing about joint satisfiability with
`ElemDim` (which `Empty` cannot satisfy — it demands points), and it would not catch a
defect in (CC)'s statement.  Labelled per doc 05: wholly vacuous. -/

instance : ElemPlane Empty where
  Line := Empty
  On e _ := e.elim
  Btw e _ _ := e.elim
  SegCong e _ _ _ := e.elim
  AngCong e _ _ _ _ _ := e.elim
  post_1 {A} := A.elim
  line_unique {A} := A.elim
  line_two_points l := l.elim
  btw_symm {A} := A.elim
  btw_ne {A} := A.elim
  btw_collinear {A} := A.elim
  btw_extend {A} := A.elim
  btw_total {A} := A.elim
  btw_asymm {A} := A.elim
  pasch {A} := A.elim
  two_sides {l} := l.elim
  segCong_rev A := A.elim
  cn2_seg {A} := A.elim
  cn3_seg {A} := A.elim
  seg_asymm {A} := A.elim
  segCong_trans {A} := A.elim
  angCong_rev A := A.elim
  angCong_trans {A} := A.elim

/-- Wholly vacuous: there are no circles over `Empty`. -/
instance : ElemCircleCircle Empty where
  circle_circle K := K.center.elim

/-- Wholly vacuous: there are no points over `Empty`.  Establishes only that `ElemSAS`'s
class is not self-contradictory in isolation. -/
instance : ElemSAS Empty where
  sas {A} := A.elim

/-! ## Non-vacuity witnesses (the instance is not satisfied by emptiness) -/

/-- Betweenness is genuinely inhabited on the ruler. -/
theorem ruler_btw : Btw (0 : Int) 1 2 := Or.inl (by omega)

/-- Segment congruence is genuinely inhabited, non-trivially: `[0,1] ≅ [3,4]`. -/
theorem ruler_segCong : SegCong (0 : Int) 1 3 4 := Or.inl (by omega)

/-- And genuinely refutable: `[0,1] ≇ [0,2]` — congruence on the ruler is not the
all-`True` relation. -/
theorem ruler_segCong_ne : ¬ SegCong (0 : Int) 1 0 2 := by
  intro h
  rcases h with h | h <;> omega

/-- **Transfer, witnessed end to end on the ruler**: `segment_transfer` cannot be run on
the ruler (it consumes `ElemDim`), but its (CR) engine can: the circle centre `0` through
`-5` meets the ray `0 → 1` at `5`.  Exercises the theorem chain on a concrete instance. -/
theorem ruler_transfer_witness :
    ∃ Y : Int, OnRay (0 : Int) 1 Y ∧ Y ≠ 0 ∧ SegCong (0 : Int) Y 0 (-5) := by
  refine ⟨5, ?_, ?_, ?_⟩
  · show (5 : Int) = 0 ∨ (5 : Int) = 1 ∨ RBtw 0 5 1 ∨ RBtw 0 1 5
    unfold RBtw; omega
  · decide
  · show RCong 0 5 0 (-5)
    unfold RCong; omega

/-! ## Degenerate-interpretation probe (lesson L2) -/

/-- **The all-`True` `SegCong` is excluded by `seg_asymm` — given inhabited betweenness.**
The field's statement, under the trivial congruence interpretation *and the ruler's real
`Btw`*, is refutable.  So the one Block B field genuinely constrains models: "everything
congruent to everything" is not a model of this base **whenever betweenness is inhabited**,
which `btw_extend` forces as soon as the carrier has two distinct points.

**The qualification is not decorative** (stage-E1 audit, F-1b; the earlier unqualified
wording here was false): `dotPlane` below has `SegCong ≡ True`, an uninhabited `Btw`, and
satisfies `seg_asymm`.  (Contrast the named `AngCong` hole in the file docstring.) -/
theorem seg_asymm_excludes_trivial_segCong :
    ¬ ∀ (A B C D E F : Int), RBtw C E D → True → RBtw A F B → True → False := by
  intro h
  have h1 : RBtw 0 1 2 := by unfold RBtw; omega
  exact h 0 2 0 2 1 1 h1 trivial h1 trivial

/-! ## Degenerate-interpretation probe for `AngCong` (stage E1a; closes REPORT-E0's
named hole)

The probe interpretation is the integer grid ℤ×ℤ: segment congruence is equality of
*squared* lengths (a definition inside the probe, exactly as `RCong` is inside the
ruler), collinearity is a vanishing cross product.  **The grid is NOT a model of the
base** — Pasch fails on it (integer lines cross at non-integer points) — and no instance
is (or could be) declared for it; it exists solely to make SAS's hypotheses *inhabitable
by a genuine triangle*, which the ruler cannot do.  This is the same statement-level
probe technique as `seg_asymm_excludes_trivial_segCong` above.  The statement below must
mirror `ElemSAS.sas`'s shape, with `AngCong` replaced by `True`; keep it in sync by hand. -/

/-- Squared length on the grid — the probe's `SegCong`. -/
def GCong (a b c d : Int × Int) : Prop :=
  (a.1 - b.1) * (a.1 - b.1) + (a.2 - b.2) * (a.2 - b.2)
    = (c.1 - d.1) * (c.1 - d.1) + (c.2 - d.2) * (c.2 - d.2)

/-- Collinearity on the grid, by cross product — the probe's `Collinear`. -/
def GCol (a b c : Int × Int) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)

/-- **The all-`True` `AngCong` is excluded by SAS**: `ElemSAS.sas`'s statement, with
`AngCong` read as the trivial relation and the other primitives read in the grid, is
refutable — witnessed by the triangles `(0,0),(1,0),(0,5)` and `(0,0),(1,0),(3,4)`,
whose legs are pairwise equal (squared lengths `1` and `25`) while their bases are not
(`26` vs `20`).  So the base with SAS forbids "every angle equals every angle": the
axiom that closes REPORT-E0 §6's named hole is doing real semantic work.  (Contrast:
before E1a, `AngCong := True` satisfied every field's statement in every
interpretation.) -/
theorem sas_excludes_trivial_angCong :
    ¬ ∀ (A B C D E F : Int × Int), ¬ GCol A B C → ¬ GCol D E F →
        GCong A B D E → GCong A C D F → True →
        GCong B C E F ∧ True ∧ True := by
  intro h
  have hbase :=
    (h (0, 0) (1, 0) (0, 5) (0, 0) (1, 0) (3, 4)
      (by unfold GCol; decide) (by unfold GCol; decide)
      (by unfold GCong; decide) (by unfold GCong; decide) trivial).1
  revert hbase
  unfold GCong
  decide

/-! ## THE ONE-POINT MODEL — a PERMANENT NEGATIVE GUARD (stage E1 audit, finding F-1)

**Read this before believing the `AngCong` hole is closed.**

Everything below is a genuine `instance`, not a probe: the one-point interpretation is a
**model** of `ElemPlane + ElemSAS + ElemCircleRay + ElemCircleCircle + ElemParallel` in
which `AngCong` *and* `SegCong` are the all-`True` relations.  Carrier `Unit`; `Line` is
`Empty`, so `On` and `Btw` are uninhabited and `Collinear` is the **empty** relation —
which means `¬ Collinear` holds of every triple and `ElemSAS.sas`'s premises are *fully
inhabited* (`dot_sas_premises_inhabited`).  **`dotPlane` and `dotSAS` are not vacuous**, and
that is the whole point of them.  Be precise about the scope: the other three instances of
this section — `dotCircleRay`, `dotCircleCircle`, `dotParallel` — *are* vacuous, and each is
labelled so at its own declaration.  "This instance is not vacuous" was written of `sas` and
must not be read as a claim about the one-point interpretation field by field.

**What it establishes.**  `ElemSAS` refutes all-`True` `AngCong` only in interpretations
that *already contain* two genuine triangles with pairwise equal legs and unequal included
angles (the grid probe above exhibits such a pair).  Nothing in the base entails that such
triangles exist, so the base **alone** does not refute all-`True` `AngCong`.  This model is
the exact boundary of that claim.

**What excludes it.**  `ElemDim` (`dot_no_dim`), `ElemAngles.crossbar`
(`dot_no_angles`) and, since stage E2, `ElemAngleCN5` (`dot_no_cn5_ang`) — and nothing else
in the base.  (The two-item version of this list is the stage-E1 one and is stale wherever it
still appears unscoped.)  This is why `prop_I_4` and `prop_I_5`
carry `[ElemDim P]`: without it, their assumption bundle is `[ElemPlane][ElemSAS]`, of
which this is a model, and Euclid's I.4/I.5 would hold here for wholly degenerate reasons.

**Do not delete this section, and do not let a future stage instantiate a theorem about
angles at `[ElemPlane][ElemSAS]` alone.**  The project has been bitten three times by a
degenerate reading (the old track's all-zero-area hole, the E0 `AngCong` hole, and this
one); a probe is a statement-level check, whereas this is a model, and only a model can
adjudicate a satisfiability claim. -/

/-- The one-point interpretation, as an `ElemPlane`: no lines at all, so incidence, order
and `Collinear` are uninhabited; both congruences are all-`True`. -/
instance dotPlane : ElemPlane Unit where
  Line := Empty
  On _ l := l.elim
  Btw _ _ _ := False
  SegCong _ _ _ _ := True
  AngCong _ _ _ _ _ _ := True
  post_1 := by intro A B h; exact absurd rfl h
  line_unique := by intro A B l m h _ _ _ _; exact absurd rfl h
  line_two_points := by intro l; exact Empty.elim l
  btw_symm := by intro A B C h; exact False.elim h
  btw_ne := by intro A B C h; exact False.elim h
  btw_collinear := by intro A B C h; exact False.elim h
  btw_extend := by intro A B h; exact absurd rfl h
  btw_total := by intro A B C l _ _ _ _ _ _; exact Empty.elim l
  btw_asymm := by intro A B C h _; exact False.elim h
  pasch := by intro A B C l _ _ _ _ _; exact Empty.elim l
  two_sides := by intro l A B C _ _ _ _ _; exact Empty.elim l
  segCong_rev := by intro A B; trivial
  segCong_trans := by intro A B C D E F _ _; trivial
  cn2_seg := by intro A B C A' B' C' _ _ _ _; trivial
  cn3_seg := by intro A B C A' B' C' _ _ _ _; trivial
  seg_asymm := by intro A B C D E F h _ _ _; exact False.elim h
  angCong_rev := by intro A B C; trivial
  angCong_trans := by intro A B C D E F G H I _ _; trivial

/-- **`ElemSAS` holds here NON-vacuously** — its conclusion is all-`True`, and (see
`dot_sas_premises_inhabited`) so are its premises. -/
instance dotSAS : ElemSAS Unit where
  sas := by intro A B C D E F _ _ _ _ _; exact ⟨trivial, trivial, trivial⟩

/-- Vacuous: `Circle Unit` is uninhabited (`through ≠ center` is unsatisfiable). -/
instance dotCircleRay : ElemCircleRay Unit where
  circle_ray := by intro K; exact absurd rfl K.ne

/-- Vacuous: `Circle Unit` is uninhabited. -/
instance dotCircleCircle : ElemCircleCircle Unit where
  circle_circle := by intro K; exact absurd rfl K.ne

/-- Vacuous: there are no lines. -/
instance dotParallel : ElemParallel Unit where
  post_5 := by intro g; exact Empty.elim g

/-- With `Line := Empty`, `Collinear` is the empty relation: **every** triple of points is
a genuine triangle in the sense of Def. 1.19's `¬ Collinear` side condition.  This is the
load-bearing fact — it is what makes `dotSAS` non-vacuous. -/
theorem dot_noncollinear (A B C : Unit) : ¬ Collinear A B C := by
  rintro ⟨l, -, -, -⟩; exact Empty.elim l

/-- Every angle is congruent to every angle here. -/
theorem dot_angCong_trivial (A B C D E F : Unit) : AngCong A B C D E F := trivial

/-- Every segment is congruent to every segment here. -/
theorem dot_segCong_trivial (A B C D : Unit) : SegCong A B C D := trivial

/-- **`ElemSAS.sas` is inhabited here, not vacuous**: a full set of premises exists.  So
this is not the usual "the axiom holds because nothing satisfies its hypotheses" escape —
SAS is genuinely asserted, and all-`True` `AngCong` genuinely survives it. -/
theorem dot_sas_premises_inhabited :
    ∃ A B C D E F : Unit, ¬ Collinear A B C ∧ ¬ Collinear D E F ∧
      SegCong A B D E ∧ SegCong A C D F ∧ AngCong B A C E D F :=
  ⟨(), (), (), (), (), (), dot_noncollinear () () (), dot_noncollinear () () (),
    trivial, trivial, trivial⟩

/-- `ElemDim` is **refuted**: `Unit` has no two distinct points.  This is the class that
kills the one-point reading, which is why `prop_I_4`/`prop_I_5` carry it. -/
theorem dot_no_dim (h : ElemDim Unit) : False := by
  obtain ⟨A, B, -, hAB, -, -, -⟩ := h.three_noncollinear
  exact hAB rfl

/-! ### The stage-E2 angle-comparison layer, checked against this model

The negative guard for the two new fields, stated per field because their statuses
**differ** — which is exactly why they are two classes and not one (see `Axioms.lean`). -/

/-- **`ElemAngleArm` is SATISFIED here, and that is the honest bad news.**  `AngCong` is
all-`True` on `Unit`, so arm-invariance's conclusion is `True` and the field cannot see the
degeneracy.  Arm-invariance therefore excludes **nothing** that the base did not already
exclude; it is a naming convention, not a constraint, and it stays on the
least-supported-surface list until the 2-D model lands.  Do not read "we promoted `arm` to
a field" as "`arm` now has semantic support". -/
instance dotAngleArm : ElemAngleArm Unit where
  arm := by intro V X Y X' _ _; trivial

/-- **`ElemAngleCN5` is REFUTED here — the stage-E2 negative guard, and a genuine gain.**

With `Line := Empty`, `InteriorAngle` is *vacuously satisfied by every point* (its two
conjuncts quantify over an empty type), and `AngCong` is all-`True`; so `AngLt X Y Z X Y Z`
is **inhabited**, and "no angle is less than itself" fails outright.  Note what this does
that no earlier field did: before stage E2, the one-point all-`True`-`AngCong` reading was
excluded only by `ElemDim` (dimension) and `ElemAngles.crossbar` (order).  C.N. 5 for
angles is the **first purely angular assumption in the base to refute it**, and it does so
with no dimension hypothesis at all.

This is a *model*, not a probe: `dotPlane` and `dotSAS` are instances, so the refutation is
a satisfiability claim, not a statement-level check.  That distinction is the project's
hardest-won lesson (L2/L4) and is the reason the new fields were kept out of `ElemPlane`:
had `cn5_ang` been made an `ElemPlane` field, `dotPlane` would have ceased to compile and
the permanent negative guard would have been spent to buy the very field it now certifies. -/
theorem dot_no_cn5_ang (h : ElemAngleCN5 Unit) : False :=
  h.angLt_asymm (a := ()) (b := ()) (c := ()) (d := ()) (e := ()) (f := ())
    ⟨(), ⟨by intro l; exact Empty.elim l, by intro m; exact Empty.elim m⟩, trivial⟩
    ⟨(), ⟨by intro l; exact Empty.elim l, by intro m; exact Empty.elim m⟩, trivial⟩

/-- `AngLt` is genuinely inhabited here — the load-bearing fact behind `dot_no_cn5_ang`,
stated separately so that "the field is refuted" cannot be mistaken for "the field is
vacuous". -/
theorem dot_angLt_self : AngLt () () () () () () :=
  ⟨(), ⟨by intro l; exact Empty.elim l, by intro m; exact Empty.elim m⟩, trivial⟩

/-- `ElemAngles` is **refuted**, via `crossbar`: the interior condition is vacuously met
(there are no lines), but the conclusion demands an inhabited betweenness. -/
theorem dot_no_angles (h : ElemAngles Unit) : False := by
  obtain ⟨_X, hbtw, -⟩ :=
    h.crossbar (A := ()) (C := ()) (B := ()) (D := ())
      ⟨by intro l; exact Empty.elim l, by intro m; exact Empty.elim m⟩
  exact False.elim hbtw

/-! ## Audit -/

/-- info: 'Elements.Model.rulerPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rulerPlane

/-- info: 'Elements.Model.ruler_refutes_circle_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ruler_refutes_circle_circle

/-- info: 'Elements.Model.ruler_transfer_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ruler_transfer_witness

/-- info: 'Elements.Model.sas_excludes_trivial_angCong' does not depend on any axioms -/
#guard_msgs in
#print axioms sas_excludes_trivial_angCong

/-- info: 'Elements.Model.dotPlane' does not depend on any axioms -/
#guard_msgs in
#print axioms dotPlane

/-- info: 'Elements.Model.dot_no_dim' does not depend on any axioms -/
#guard_msgs in
#print axioms dot_no_dim

/-- info: 'Elements.Model.dot_no_cn5_ang' does not depend on any axioms -/
#guard_msgs in
#print axioms dot_no_cn5_ang

end Model
end Elements
