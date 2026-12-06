/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : lean/Euclid/Order.lean   (in this repository)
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

import Euclid.Basic

/-!
# Order on a ray: segment transfer and its consequences

Module 4 of the chain in `DESIGN.md` §6.  Everything here is **proved**; this file adds no
assumptions.  (FIX-FINAL-3: was "§5" — off by one since DESIGN.md's §0 post-mortem section was
inserted; the module chain is §6 in the current DESIGN.md.)

Its purpose is to discharge, as theorems, several appeals that the gap ledger for
`latex/04-thales-pythagoras.tex` classified as needing new axioms.  They do not: they follow
from `OrderedPlane.segment_construction` together with the betweenness axioms already in
`NeutralPlane`.  Specifically:

* ledger gap **#8** (`04:854`) — "laying off `|AB|` inside `|PQ|`, **and that `P'` lies
  *strictly* inside" — the strictness is `exists_btw_of_dist_lt` below, derived;
* unmarked appeal **U-5** (`04:447–449`) — "`D` and `F` lie on the same side of `A = E` at the
  same distance, so `D = F`", i.e. *uniqueness* of segment transfer — this is
  `segment_transfer_unique` below, derived, because `segment_construction` was stated with a
  uniqueness clause from the start.

Recording them here means the axiom base does not grow to cover them.
-/

namespace Euclid

universe u

section Rays

variable {P : Type u} [NeutralPlane P]

/-- A point between the endpoints lies on the ray. -/
theorem onRay_of_btw {A B X : P} (h : Btw A B X) : OnRay A B X :=
  Or.inr (Or.inr (Or.inr h))

/-- A point of the open segment lies on the ray. -/
theorem onRay_of_btw_mid {A B X : P} (h : Btw A X B) : OnRay A B X :=
  Or.inr (Or.inr (Or.inl h))

-- FIX-FINAL-8: deleted `onRay_origin (A B : P) : OnRay A B A := Or.inl rfl` — zero consumers
-- anywhere in the project (the origin case `X = A` of `OnRay` is handled inline via `Or.inl`
-- wherever it's actually needed, e.g. inside `exists_far_point`'s case split). One-liner to
-- restore if a later stage wants it back.

/-- **The defining point lies on its own ray.**  `OnRay A B B` — this is the disjunct whose
absence made the axiom base inconsistent (AUDIT-L1 §2, F-1 CRITICAL): without it,
`OrderedPlane.segment_construction` at `r = dist A B` had no possible witness.  See
`FIXLOG-INCONSISTENCY.md`. -/
theorem onRay_self (A B : P) : OnRay A B B := Or.inr (Or.inl rfl)

/--
**Ledger gap #8, strictness half — derived, not assumed.**

A point of the ray `AB` that is nearer to `A` than `B` is, and is not `A` itself, lies
*strictly between* `A` and `B`.

The book asserts this whenever it lays off a shorter length inside a longer segment
(`lem:square_area_monotone`, `04:854`).  It needs no axiom: the ray has only four kinds of
point, and the other three are excluded by the distance hypotheses (`X = A` by `hXA`; `X = B`
because it would make `hlt` irreflexive) and by `dist_lt_of_btw`.
-/
theorem btw_of_onRay_of_dist_lt {A B X : P} (h : OnRay A B X) (hXA : X ≠ A)
    (hlt : dist A X < dist A B) : Btw A X B := by
  rcases h with rfl | rfl | hb | hb
  · exact absurd rfl hXA
  · exact absurd hlt (Magnitude.lt_irrefl _)
  · exact hb
  · exact absurd (dist_lt_of_btw hb) (Magnitude.lt_asymm hlt)

end Rays

section Transfer

variable {P : Type u} [NeutralPlane P] [OrderedPlane P]

/--
**Unmarked appeal U-5 (`04:447–449`) — derived, not assumed.**

*Uniqueness* of segment transfer: two points of the ray `AB` at the same nonzero distance from
`A` coincide.  The ledger correctly observes that this is a different fact from *existence*;
here it is free, because `OrderedPlane.segment_construction` was stated with its uniqueness
clause from the beginning.
-/
theorem segment_transfer_unique {A B X Y : P} (hAB : A ≠ B) {r : Len P} (hr : r ≠ 0)
    (hX : OnRay A B X) (hdX : dist A X = r) (hY : OnRay A B Y) (hdY : dist A Y = r) : X = Y := by
  obtain ⟨_, _, huniq⟩ := OrderedPlane.segment_construction r hAB hr
  rw [huniq X hX hdX, huniq Y hY hdY]

/--
**Ledger gap #8 — derived, not assumed.**

A length strictly shorter than `|AB|` can be laid off *strictly inside* the segment `AB`.

This is the step `lem:square_area_monotone` needs ("laying off `|AB|` inside `|PQ|`, and that
`P'` lies strictly inside"), and the step `thm:square_construction` and Pythagoras part 2 need
when they lay off a length on a perpendicular.  Existence comes from
`OrderedPlane.segment_construction`; the *strict betweenness* comes from
`btw_of_onRay_of_dist_lt`.  No new assumption is involved.
-/
theorem exists_btw_of_dist_lt {A B : P} (hAB : A ≠ B) {r : Len P} (hr : r ≠ 0)
    (hlt : r < dist A B) : ∃ X : P, Btw A X B ∧ dist A X = r := by
  obtain ⟨X, ⟨hray, hdist⟩, _⟩ := OrderedPlane.segment_construction r hAB hr
  have hXA : X ≠ A := by
    intro h
    rw [h, dist_self] at hdist
    exact hr hdist.symm
  exact ⟨X, btw_of_onRay_of_dist_lt hray hXA (by rw [hdist]; exact hlt), hdist⟩

end Transfer

section AngleRange

variable {P : Type u} [NeutralPlane P] [OrderedPlane P]

/-! ## The angle magnitude range: `4R` must exist in the algebra

`REPORT-T3.md` §4 settles the question left open by audit finding F2, in both directions.

* **The algebra must reach `4R`.**  `prop:four_angles_four_right` *states* a sum equal to four
  right angles, and the side-reduction step of
  `prop:same_side_interior_two_right_implies_parallel` forms `4R` and subtracts `2R` from it.
  Both are hard dependencies.  So `Ang P` must be large enough to contain `R + R + R + R`.
  It is: `Magnitude` is closed under addition, unconditionally.  **Nothing needs `8R` or
  beyond**, and nothing needs order-completeness or divisibility past (M1)–(M6).
* **Nothing needs angles to be bounded.**  This is the good news for the F2 design.  The one
  site that reasons *from* boundedness in the German (`werkzeuge.tex:341`, "Deshalb kann β als
  Winkel nicht existieren") does not do so in the English:
  `prop:straight_angle_forces_equal_lines` runs entirely inside the magnitude algebra and uses
  only **positivity of `β`** — our `OrderedPlane.angle_ne_zero` — via "the whole is greater than
  the part".

So the split stands exactly as designed: the *algebra* is unbounded, and `Realised` is not
closed under addition, so `2R` and `4R` exist as magnitudes without being angles. -/

/-- A doubled nonzero magnitude is nonzero. -/
theorem add_self_ne_zero {M : Type u} [Magnitude M] {x : M} (hx : x ≠ 0) : x + x ≠ 0 := by
  intro h
  have h1 : (0 : M) < x := Magnitude.zero_lt x hx
  have h2 : x < x + x := Magnitude.lt_add_of_ne_zero x hx
  have h3 : (0 : M) < x + x := Magnitude.lt_trans h1 h2
  rw [h] at h3
  exact Magnitude.lt_irrefl 0 h3

/--
**The magnitude range the development needs is available.**  For a non-degenerate angle `ρ`,
the magnitudes `2ρ` and `4ρ` exist and `2ρ < 4ρ`.

With `ρ` a right angle this is "two right angles are less than four right angles", the lower
bound `REPORT-T3.md` §4.1 places on the angle magnitude type.  Note what is *not* claimed:
that `2ρ` or `4ρ` is a **realised** angle.  See `Euclid.Realised` and DESIGN.md §3.
-/
theorem two_lt_four_angle {A B C : P} (h : ¬ Collinear A B C) :
    (angle A B C + angle A B C) <
      (angle A B C + angle A B C) + (angle A B C + angle A B C) :=
  Magnitude.lt_add_of_ne_zero _ (add_self_ne_zero (OrderedPlane.angle_ne_zero h))

end AngleRange

section Continuity

variable {P : Type u} [NeutralPlane P] [OrderedPlane P]

omit [OrderedPlane P] in
/-- The center of a circle is strictly inside it.  Immediate from `radius_ne_zero`, but it is
the hypothesis `prop:perpendicular_through_point` needs at `03:234`. -/
theorem inside_center (K : Circle P) : K.Inside K.center := by
  show dist K.center K.center < K.radius
  rw [dist_self]
  exact Magnitude.zero_lt _ K.radius_ne_zero

/--
**Ledger appeal `03:234` — derived from the continuity axiom, not separately assumed.**

> "the circle `M` meets the line `g` through its own center, in **two** points"

`prop:perpendicular_through_point` uses exactly this.  It is the general line–circle continuity
axiom applied at the center, which `inside_center` shows is always strictly inside.
-/
theorem circle_meets_line_through_center [ContinuityPlane P] (K : Circle P) (l : Line P)
    (h : On K.center l) :
    ∃ Y Z : P, On Y l ∧ On Z l ∧ K.Mem Y ∧ K.Mem Z ∧ Btw Y K.center Z :=
  ContinuityPlane.circle_line_two_points K l h (inside_center K)

end Continuity

/-! ## Audit -/

/-- info: 'Euclid.btw_of_onRay_of_dist_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms btw_of_onRay_of_dist_lt

/-- info: 'Euclid.exists_btw_of_dist_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms exists_btw_of_dist_lt

/-- info: 'Euclid.two_lt_four_angle' does not depend on any axioms -/
#guard_msgs in
#print axioms two_lt_four_angle

/-- info: 'Euclid.circle_meets_line_through_center' does not depend on any axioms -/
#guard_msgs in
#print axioms circle_meets_line_through_center

end Euclid
