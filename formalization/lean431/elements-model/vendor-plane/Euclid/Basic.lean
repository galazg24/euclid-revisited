/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : lean/Euclid/Basic.lean   (in this repository)
Taken at      : commit 5bbcab7949a463e84dca42579c475a8ce4a1a732
Vendored on   : 2026-08-04

This is a verbatim snapshot of the file named above.  The only difference from the
source is this header; not one character of any declaration, statement or proof was
changed.  It exists so that the package `elements-model` (track 2) builds with no
reference whatever to track 1 — see `elements-model/VENDORED.md`.

DO NOT PATCH THIS FILE.  If the source changes and the change is wanted here, the file
is RE-VENDORED (recopied wholesale, header regenerated with the new commit), never
edited in place.  A local edit silently forks the snapshot from its source and makes
this header a lie.
-/

import Euclid.Axioms

/-!
# First consequences of the axioms — and the smoke test

This file has two jobs.

1. **Smoke test.**  It proves, with real proofs and no `sorry`, that the axiom base of
   `Euclid.Axioms` is *usable* and *not vacuous*: that points exist, that distinct points
   exist, that lines exist, that betweenness is inhabited, and that the book's own first
   corollary (`cor:circle_through_point`) goes through unchanged.  A base that could not do
   this would be worthless however elegant it looked.
2. **Audit.**  The `#guard_msgs`-wrapped `#print axioms` commands at the end are
   machine-checked assertions that these theorems depend on **no** project-local `axiom` —
   at most on Lean's own `propext`, `Classical.choice`, `Quot.sound`, and in fact on none of
   even those.  If anyone ever adds an `axiom` command to this development and it reaches one
   of these theorems, the build goes red.  Every later file must end with the same check for
   its headline theorem.

Naming follows the convention fixed in DESIGN.md: an English `\label{kind:foo_bar}` becomes
the Lean name `foo_bar`.
-/

namespace Euclid

universe u

section Neutral

variable {P : Type u} [NeutralPlane P]

/-! ## Distances -/

/-- (M7).  Distinct points are at nonzero distance. -/
theorem dist_ne_zero {A B : P} (h : A ≠ B) : dist A B ≠ 0 :=
  fun h0 => h ((NeutralPlane.dist_eq_zero_iff A B).mp h0)

/-- (M7).  Distinct points are at *positive* distance — the form the book uses in the proof of
`cor:circle_through_point`. -/
theorem dist_pos {A B : P} (h : A ≠ B) : (0 : Len P) < dist A B :=
  Magnitude.zero_lt _ (dist_ne_zero h)

/-- A point is at distance `0` from itself. -/
theorem dist_self (A : P) : dist A A = (0 : Len P) :=
  (NeutralPlane.dist_eq_zero_iff A A).mpr rfl

/-! ## Betweenness

The three lemmas below are the ones every later betweenness argument starts from. -/

/-- If `B` lies between `A` and `C`, the three points are pairwise distinct. -/
theorem ne₁₂_of_btw {A B C : P} (h : Btw A B C) : A ≠ B := (NeutralPlane.btw_ne h).1

/-- If `B` lies between `A` and `C`, then `B ≠ C`. -/
theorem ne₂₃_of_btw {A B C : P} (h : Btw A B C) : B ≠ C := (NeutralPlane.btw_ne h).2.1

/-- If `B` lies between `A` and `C`, then `A ≠ C`. -/
theorem ne₁₃_of_btw {A B C : P} (h : Btw A B C) : A ≠ C := (NeutralPlane.btw_ne h).2.2

/--
**Smoke test (Block B + Block C together).**  "The whole is greater than the part", in its
geometric form: if `B` lies between `A` and `C`, then `|AB| < |AC|`.

This is the step the book makes silently at `werkzeuge.tex:218` and `:448`.  Its proof uses
(M8) (`dist_add`, Block B), the strictness of betweenness (`btw_ne`, Block C), (M7)
(`dist_eq_zero_iff`, Block B) and (M4)+(M5) via `Magnitude.lt_add_of_ne_zero`.  Nothing of the
book's own six axioms is involved — which is exactly the point of separating the blocks.
-/
theorem dist_lt_of_btw {A B C : P} (h : Btw A B C) : dist A B < dist A C := by
  have hsum : dist A B + dist B C = dist A C := NeutralPlane.dist_add h
  have hne : dist B C ≠ 0 := dist_ne_zero (ne₂₃_of_btw h)
  have hlt : dist A B < dist A B + dist B C := Magnitude.lt_add_of_ne_zero _ hne
  rw [hsum] at hlt
  exact hlt

/-- Betweenness is irreflexive in the middle argument, in the strong sense that `Btw A B C`
and `Btw B A C` cannot both hold.  This is `btw_asymm` restated; together with `btw_symm` and
`btw_total` it gives the book's implicit "exactly one of three points lies between the other
two". -/
theorem not_btw_of_btw {A B C : P} (h : Btw A B C) : ¬ Btw B A C :=
  NeutralPlane.btw_asymm h

/-! ## Circles

`def:circle` and the book's `ax:circle_existence`. -/

/--
**`ax:circle_existence` — proved, not assumed.**

> "For every *point* and every *positive radius* there is a *circle* with that radius and that
> point as its *center*."

In the book this is Axiom 3.  Here it is a theorem: `def:circle` makes a circle nothing more
than a center together with a radius, so the axiom's content is discharged by the
representation.  It is stated anyway, under its book name, so that later files can cite it
exactly as the book does — and so that an auditor can see that we did not quietly assume it.
-/
theorem circle_existence (M : P) (r : Len P) (hr : r ≠ 0) :
    ∃ K : Circle P, K.center = M ∧ K.radius = r :=
  ⟨⟨M, r, hr⟩, rfl, rfl⟩

/--
**`cor:circle_through_point`.**

> "Let `A` and `B` be distinct points.  Then there is a circle with center `A` that contains
> `B`, namely the circle with center `A` and radius `|AB|`."

The book's proof, formalized step for step: `|AB|` is positive by (M7) of
`ax:magnitude_arithmetic`; `ax:circle_existence` supplies the circle `K` with center `A` and
radius `|AB|`; by `def:circle`, `K` consists of all points at distance `|AB|` from `A`; and
`B` is such a point.
-/
theorem circle_through_point {A B : P} (h : A ≠ B) :
    ∃ K : Circle P, K.center = A ∧ K.Mem B :=
  ⟨⟨A, dist A B, dist_ne_zero h⟩, rfl, rfl⟩

end Neutral

section BookAxioms

variable {P : Type u} [NeutralPlane P] [EuclidPlane P]

/-! ## Non-vacuity

Everything in this section exists to rule out the degenerate reading in which the axioms hold
because there is nothing to talk about. -/

/-- **Smoke test.**  There are two distinct points.  From `ax:three_noncollinear_points`. -/
theorem exists_two_distinct_points : ∃ A B : P, A ≠ B := by
  obtain ⟨A, B, _C, hAB, _, _, _⟩ := EuclidPlane.three_noncollinear_points (P := P)
  exact ⟨A, B, hAB⟩

/-- **Smoke test.**  There is a line, and it carries two distinct points.
From `ax:three_noncollinear_points` and `ax:line_through_two_points`. -/
theorem exists_line : ∃ (l : Line P) (A B : P), A ≠ B ∧ On A l ∧ On B l := by
  obtain ⟨A, B, hAB⟩ := exists_two_distinct_points (P := P)
  obtain ⟨l, ⟨hA, hB⟩, _⟩ := EuclidPlane.line_through_two_points hAB
  exact ⟨l, A, B, hAB, hA, hB⟩

/-- **Smoke test.**  Betweenness is inhabited: some point really does lie between two others.
From `ax:three_noncollinear_points` and the Block C extension axiom.  Without this the whole
of Block C could be satisfied by taking `Btw` to be identically false. -/
theorem exists_btw : ∃ A B C : P, Btw A B C := by
  obtain ⟨A, B, hAB⟩ := exists_two_distinct_points (P := P)
  obtain ⟨C, hC⟩ := NeutralPlane.btw_extend hAB
  exact ⟨A, B, C, hC⟩

/-- **Smoke test.**  The order relation on lengths is inhabited: there really are two lengths
one of which is smaller than the other.  Combines `exists_btw` with `dist_lt_of_btw`, hence
Block A, Block B and Block C at once. -/
theorem exists_lt_len : ∃ x y : Len P, x < y := by
  obtain ⟨A, B, C, h⟩ := exists_btw (P := P)
  exact ⟨dist A B, dist A C, dist_lt_of_btw h⟩

/-! ## The line through two points -/

/-- `ax:line_through_two_points`, uniqueness half, in the form later files will use: two lines
through the same two distinct points are the same line. -/
theorem line_unique {A B : P} (h : A ≠ B) {l m : Line P}
    (hAl : On A l) (hBl : On B l) (hAm : On A m) (hBm : On B m) : l = m := by
  obtain ⟨n, _, huniq⟩ := EuclidPlane.line_through_two_points h
  rw [huniq l hAl hBl, huniq m hAm hBm]

/-! ## Lines are infinite -/

/--
**Smoke test (`ax:line_infinite` in usable form).**  Given two distinct points `A`, `B` there
is a point `C` with `|AB| < |AC|` — the segment `AB` can be beaten.

The proof chains Axiom 1 (to produce the line `AB` at all) with Axiom 2, which is exactly how
the book uses "every line is infinitely long".
-/
theorem segment_can_be_exceeded {A B : P} (h : A ≠ B) :
    ∃ C : P, dist A B < dist A C := by
  obtain ⟨l, ⟨hA, hB⟩, _⟩ := EuclidPlane.line_through_two_points h
  obtain ⟨C, _, hC⟩ := EuclidPlane.line_infinite l A B hA hB
  exact ⟨C, hC⟩

/-! ## Right angles -/

/--
**`rem:right_angles_exist`, formalized.**

> "The force of `ax:right_angles_equal` is that 'a right angle' is a single, well defined
> magnitude, and hence that 'two right angles' is one too."

If two angle magnitudes `ρ`, `ρ'` are both magnitudes of right angles, they are equal.  This
is what makes the phrase "two right angles" in `ax:parallel_postulate` denote something
definite, and it is the reason that axiom may take `ρ` as a hypothesis instead of naming a
constant.
-/
theorem right_value_unique {ρ ρ' : Ang P} (h : RightValue ρ) (h' : RightValue ρ') : ρ = ρ' := by
  obtain ⟨A, B, C, hr, rfl⟩ := h
  obtain ⟨A', B', C', hr', rfl⟩ := h'
  exact EuclidPlane.right_angles_equal hr hr'

-- FIX-FINAL-8: deleted `two_right_angles_unique {ρ ρ'} (h : RightValue ρ) (h' : RightValue ρ') :
-- ρ + ρ = ρ' + ρ'` — zero consumers anywhere in the project. `ax:parallel_postulate` and its
-- consumers thread a single right-angle witness `ρ` throughout (see `Euclid.ParallelPostulate`
-- in `Angles.lean`) rather than comparing two independently-obtained ones, so this corollary of
-- `right_value_unique` was never actually needed. `by rw [right_value_unique h h']` reconstructs
-- it in one line if a later stage does need it.

end BookAxioms

section Realisability

variable {P : Type u} [NeutralPlane P]

/-! ## Realised angles (audit finding F2)

The two layers — the abstract magnitude algebra `Ang P`, and the predicate `Realised` picking
out which magnitudes actually occur as angles — are kept apart on purpose.  The lemmas below
are the *entire* stock of closure facts about `Realised` this development has.  In particular
there is **no** lemma `Realised x → Realised y → Realised (x + y)`, and there must not be: the
book reasons from the boundedness of angles ("therefore β cannot exist as an angle",
`werkzeuge.tex:341`), which such a lemma would refute. -/

/-- Every angle at a vertex is realised.  (The trivial direction.) -/
theorem realised_angle (A B C : P) : Realised (angle A B C) := ⟨A, B, C, rfl⟩

/-- The magnitude of a right angle is realised. -/
theorem realised_of_rightValue {ρ : Ang P} (h : RightValue ρ) : Realised ρ := by
  obtain ⟨A, B, C, _, hρ⟩ := h
  exact ⟨A, B, C, hρ⟩

/--
**The only closure fact about `Realised` we have, and deliberately so.**

A sum of two angles is realised *when the configuration realises it* — when one ray lies in the
interior of the angle spanned by the other two.  Nothing here, and nothing anywhere else in the
development, licenses the step from `Realised x` and `Realised y` to `Realised (x + y)`.  So
"two right angles" `ρ + ρ` is a magnitude that need not be an angle, exactly as the book has it.
-/
theorem realised_add_of_interior [OrderedPlane P] {A B C D : P} (h : InteriorAngle A C B D) :
    Realised (angle A C D + angle D C B) := by
  rw [OrderedPlane.angle_add h]
  exact realised_angle A C B

end Realisability

section AngleOrder

variable {P : Type u} [NeutralPlane P] [OrderedPlane P]

/-! ## Angle order at a vertex

The gap ledger's "`D` strictly between `A` and `B` implies ray `CD` lies between rays `CA` and
`CB`, hence `∠ACD < ∠ACB`", and the angle subtraction `∠BCA = ∠BCD − ∠ACD`. -/

omit [OrderedPlane P] in
/-- A ray into the interior of an angle does not lie on either arm's line: `D`, `C`, `B` are
not collinear.  Uses `ax:line_through_two_points` to name the line `CB`. -/
theorem not_collinear_of_interior [EuclidPlane P] {A B C D : P} (hCB : C ≠ B)
    (h : InteriorAngle A C B D) : ¬ Collinear D C B := by
  obtain ⟨m, ⟨hCm, hBm⟩, _⟩ := EuclidPlane.line_through_two_points hCB
  have hDm : ¬ On D m := (h.2 m hCm hBm).1
  intro hc
  obtain ⟨l, hD, hC, hB⟩ := hc
  have hlm : l = m := line_unique hCB hC hB hCm hBm
  exact hDm (hlm ▸ hD)

/--
**Smoke test (Block A + Block C, angle order).**  If `D` lies in the interior of `∠ACB`, then
`∠ACD < ∠ACB`.

This is the ledger's load-bearing angle-order fact.  Its proof chains
`ax:line_through_two_points` (Block A) with `angle_add` and `angle_ne_zero` (Block C) and
"the whole is greater than the part" (Block B, derived).  Note that no *new* assumption is
needed for the strictness: it comes from `angle_ne_zero` plus `Magnitude.lt_add_of_ne_zero`.
-/
theorem angle_lt_of_interior [EuclidPlane P] {A B C D : P} (hCB : C ≠ B)
    (h : InteriorAngle A C B D) : angle A C D < angle A C B := by
  have hz : angle D C B ≠ 0 :=
    OrderedPlane.angle_ne_zero (not_collinear_of_interior hCB h)
  have hlt : angle A C D < angle A C D + angle D C B :=
    Magnitude.lt_add_of_ne_zero _ hz
  rw [OrderedPlane.angle_add h] at hlt
  exact hlt

/--
**Angle subtraction is well defined.**  The ledger's `∠BCA = ∠BCD − ∠ACD`.

The book subtracts angles at `werkzeuge.tex:120` with nothing to justify it.  Here subtraction
is not an assumption at all: `angle_add` (Block C) fixes the sum, and uniqueness of the
difference is the *derived* `Magnitude.sub_unique`.  So whatever `z` completes `∠ACD` to
`∠ACB` is forced to be `∠DCB`.
-/
theorem angle_sub_unique {A B C D : P} (h : InteriorAngle A C B D) {z : Ang P}
    (hz : angle A C D + z = angle A C B) : z = angle D C B :=
  Magnitude.sub_unique hz (OrderedPlane.angle_add h)

/-- **Smoke test (segment transfer).**  A length can be laid off from any point along any ray:
given `A ≠ B` and a nonzero length `r`, some point sits at distance `r` from `A` on the ray
`AB`.  This is `OrderedPlane.segment_construction` in the form the constructions use, and it is
a geometric *existence* statement — it says nothing about suprema or cuts in `Len P`. -/
theorem exists_point_at_distance {A B : P} (h : A ≠ B) {r : Len P} (hr : r ≠ 0) :
    ∃ X : P, OnRay A B X ∧ dist A X = r := by
  obtain ⟨X, hX, _⟩ := OrderedPlane.segment_construction r h hr
  exact ⟨X, hX⟩

end AngleOrder

/-! ## Audit

The following are machine-checked assertions that this development introduces **no axioms of
its own**.  `#print axioms` lists everything a declaration ultimately rests on; for every
theorem of this project the answer must be a subset of Lean's own three, `propext`,
`Classical.choice` and `Quot.sound`.  The assumptions of the book live in the *hypotheses*
(`[EuclidPlane P]`), where an auditor can see them, and never in this list.

If someone adds an `axiom` command anywhere in `Euclid/`, one of these `#guard_msgs` fails and
the build goes red. -/

-- FIX-FINAL-7: `circle_existence` — the Block A axiom-as-theorem (`ax:circle_existence`,
-- see §4.3 of DESIGN.md) — was unguarded while its corollary `circle_through_point` was not.
/-- info: 'Euclid.circle_existence' does not depend on any axioms -/
#guard_msgs in
#print axioms circle_existence

/-- info: 'Euclid.circle_through_point' does not depend on any axioms -/
#guard_msgs in
#print axioms circle_through_point

/-- info: 'Euclid.dist_lt_of_btw' does not depend on any axioms -/
#guard_msgs in
#print axioms dist_lt_of_btw

/-- info: 'Euclid.exists_line' does not depend on any axioms -/
#guard_msgs in
#print axioms exists_line

/-- info: 'Euclid.right_value_unique' does not depend on any axioms -/
#guard_msgs in
#print axioms right_value_unique

/-- info: 'Euclid.byContra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byContra

/-- info: 'Euclid.angle_lt_of_interior' does not depend on any axioms -/
#guard_msgs in
#print axioms Euclid.angle_lt_of_interior

/-- info: 'Euclid.realised_add_of_interior' does not depend on any axioms -/
#guard_msgs in
#print axioms Euclid.realised_add_of_interior
