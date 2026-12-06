import Euclid.Axioms

/-!
# Models — machine-checked consistency for a sub-hierarchy, and the regression guard

This file exists because of AUDIT-L1 finding **F-1 (CRITICAL)**: the axiom base was provably
inconsistent — `[NeutralPlane P] [OrderedPlane P] [EuclidPlane P] → False` had an eight-line
proof — and **none** of the safeguards listed in DESIGN.md §4.2 caught it.  `#print axioms`
cannot catch an inconsistent *class* (the `False` proof reported "does not depend on any
axioms"), and the non-vacuity smoke tests in `Basic.lean` are conditional on the same classes,
so they were satisfied by the inconsistent set too.  **The only mechanical defence against an
inconsistent class hierarchy is an instance.**  This file supplies the instances that can be
supplied with zero external dependencies, and documents precisely which classes remain
uncovered and why.

## What is proved here

1. **`Magnitude ℕ`** — the magnitude axioms (M1)–(M6) + `zero_lt` are absolutely consistent.

2. **The ruler model `ℤ`** — `NeutralPlane ℤ`, `OrderedPlane ℤ`, `CongruencePlane ℤ`:
   all points of `ℤ` on a single line, `Btw` the genuine strict betweenness of the integer
   order, `dist a b = |a − b| : ℕ`, all angles the trivial magnitude `0`.  This model is
   **inhabited and metrically non-degenerate**: betweenness really holds between points,
   distances really add, and — the point of the exercise — `segment_construction` is **really
   proved**, witness and uniqueness clause both.

   *This instance is the regression guard for F-1.*  Before the repair of `OnRay`
   (`Axioms.lean`), `segment_construction` was unsatisfiable over `ℤ` exactly as over every
   other nontrivial structure: for `r = dist A B` its witness must be `B` itself, and the
   broken ray did not contain `B`.  If the `X = B` disjunct of `OnRay` is ever dropped again,
   `rulerOrdered` below stops compiling and `lake build` goes red.  No `#print axioms`
   incantation can do this; an inhabited model can.

3. **The empty model** — `NeutralPlane Empty`, `OrderedPlane Empty`, `CongruencePlane Empty`,
   `ContinuityPlane Empty`: every field is vacuous over the empty point type.  This proves the
   four classes are *jointly* consistent in the absolute sense (an instance exists), which is
   worth having on record — but it is a **weak** guarantee, and the docstring of
   `continuity_fragment_consistent` below says exactly how weak.

## What is NOT proved here, and why

* **`EuclidPlane` has no instance in this file.**  Its `three_noncollinear_points` rules out
  both models above (the empty model has no points; the ruler has all points collinear), and
  `line_infinite` + Axiom 1 force every model of `EuclidPlane` to be infinite with genuinely
  two-dimensional incidence.  The cheapest zero-dependency model would be `ℚ × ℚ` with taxicab
  distance and a degenerate-angle convention — possible in principle, but it requires
  constructing the ordered field `ℚ` and proving Pasch and plane separation over it from
  scratch, a project of several thousand lines.  A *full* model (with `OrderedPlane`'s
  `angle_ne_zero` and `angle_add` non-vacuous) additionally needs a genuine angle measure,
  i.e. a Euclidean field and an `arccos`-like function — realistically Mathlib territory.
  Consequence: **every theorem carrying `[EuclidPlane P]` remains conditional on a consistency
  claim that is argued on paper (DESIGN.md §4.4) but not machine-checked.**

* **`ContinuityPlane` as a whole has only the vacuous instance, but per field the picture is
  better.**  FIX-L23-F8 cut the class from five fields to two; the three removed
  (`circle_ray_intersection`, `circle_circle_intersection`, `circle_secant`) had no consumer
  anywhere in the project, and `circle_secant`'s statement survives as the documented-not-assumed
  `Euclid.CircleSecant`.  Of the two that remain, `circle_circle_two_points` is *false* in every
  one-dimensional model (two point-pair "circles" can interleave without sharing a point), so it
  genuinely needs the 2-D model above and is guarded by nothing but the paper argument
  (AUDIT-CONSISTENCY.md F-1/§4.3).  `circle_line_two_points` does **not** need two dimensions: it
  is satisfiable on the inhabited ruler, and proved there below
  (`ruler_circle_line_two_points`).  The removal *improved* this picture — the count of fields
  that no inhabited model satisfies went from two to one, since `circle_circle_intersection` was
  dead **and** unsatisfiable on the ruler.  This is a reduction in *unguarded surface*, not
  progress on consistency: the ruler models the order/metric fragment only, `EuclidPlane` still
  has no instance (see the first bullet), and no field-count argument bears on that.
  The regression guards `ruler_circle_ray_intersection` and `ruler_circle_secant` are kept below
  as free-standing theorems even though their fields are gone.  That is deliberate: the first is
  exactly the second victim of the original F-1 `OnRay` defect ("repaired for free" — see
  `FIXLOG-INCONSISTENCY.md` §6/§7), and it still exercises the `X = B` disjunct of `OnRay`, so it
  still fails to compile if that disjunct is ever dropped again — which the vacuous `Empty`
  instance, satisfied whether or not a field is broken, could never detect.  The vacuous instance
  likewise cannot catch an F-1-style bug in `circle_circle_two_points`: a field unsatisfiable in
  every inhabited model is still trivially satisfiable over `Empty`.  Recorded honestly: only the
  circle–circle field remains guarded by nothing but the paper argument.

* **`EuclidAreaPlane` / `FigurePlane`** require `[EuclidPlane P]` and are therefore uncovered
  for the same reason.

## Honest limits of the ruler guard

The ruler validates the **order/metric fragment** — the betweenness axioms, plane-separation
fields (vacuously: one line, no off-line points), `segment_construction` with uniqueness,
(M7)/(M8) — which is exactly the fragment that was inconsistent.  Its angle fields hold only
trivially (`angle ≡ 0`; `angle_ne_zero`, `angle_add`, `crossbar` are vacuous because nothing
is noncollinear and nothing has an off-line side).  A future inconsistency *purely among the
angle fields in genuinely 2-D configurations* would not be caught here.
-/

namespace Euclid
namespace Model

universe u

/-! ## 1. The magnitude axioms have a model: ℕ -/

/-- **(M1)–(M6) + `zero_lt` are consistent**: the natural numbers satisfy every field of
`Magnitude`.  Machine-checked; no axiom of the class is vacuous here. -/
instance natMagnitude : Magnitude Nat where
  zero := 0
  add_assoc := fun x y z => by omega
  add_comm := fun x y => by omega
  zero_add := fun x => by omega
  lt_trans := fun h h' => by omega
  lt_irrefl := fun x => by omega
  lt_trichotomy := fun x y => by omega
  add_lt_add_iff_right := fun x y z => by omega
  sub_exists := fun {x y} h => ⟨y - x, by omega⟩
  zero_lt := fun x h => by omega

/-! ## 2. The ruler model: ℤ as a single ordered line -/

/-- Betweenness on the ruler: a strictly monotone triple, in either direction.  This is
*genuine* betweenness — strict, symmetric, inhabited — not a degenerate stand-in. -/
def rbtw (a b c : Int) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

theorem rbtw_symm {a b c : Int} (h : rbtw a b c) : rbtw c b a := by
  unfold rbtw at h ⊢; omega

theorem rbtw_ne {a b c : Int} (h : rbtw a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  unfold rbtw at h; omega

theorem rbtw_extend {a b : Int} (h : a ≠ b) : ∃ c, rbtw a b c := by
  refine ⟨if a < b then b + 1 else b - 1, ?_⟩
  unfold rbtw
  split <;> omega

theorem rbtw_total {a b c : Int} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    rbtw a b c ∨ rbtw b a c ∨ rbtw a c b := by
  unfold rbtw; omega

theorem rbtw_asymm {a b c : Int} (h : rbtw a b c) : ¬ rbtw b a c := by
  unfold rbtw at h ⊢; omega

theorem rdist_comm (a b : Int) : (a - b).natAbs = (b - a).natAbs := by omega

theorem rdist_eq_zero_iff (a b : Int) : (a - b).natAbs = 0 ↔ a = b := by omega

theorem rdist_add {a b c : Int} (h : rbtw a b c) :
    (a - b).natAbs + (b - c).natAbs = (a - c).natAbs := by
  unfold rbtw at h; omega

/--
**The heart of the guard: `segment_construction` is really provable on the ruler** — with the
*repaired* `OnRay`.  For `A < B` the unique witness at distance `r` is `A + r`; for `B < A` it
is `A − r`.  When `r = dist A B` that witness **is `B` itself**, which lies on the ray only by
virtue of the `X = B` disjunct restored by the F-1 fix.  Delete that disjunct and this theorem
(and with it `rulerOrdered`) becomes unprovable — that is not a hope, it is how the original
inconsistency was discovered, and it is what makes this instance a regression test.
-/
theorem rseg {A B : Int} (r : Nat) (hAB : A ≠ B) (hr : r ≠ 0) :
    ∃ X : Int, ((X = A ∨ X = B ∨ rbtw A X B ∨ rbtw A B X) ∧ (A - X).natAbs = r) ∧
      ∀ Y : Int, (Y = A ∨ Y = B ∨ rbtw A Y B ∨ rbtw A B Y) → (A - Y).natAbs = r → Y = X := by
  rcases (by omega : A < B ∨ B < A) with h | h
  · refine ⟨A + r, ⟨?_, by omega⟩, fun Y hY hdY => ?_⟩
    · unfold rbtw; omega
    · unfold rbtw at hY; omega
  · refine ⟨A - r, ⟨?_, by omega⟩, fun Y hY hdY => ?_⟩
    · unfold rbtw; omega
    · unfold rbtw at hY; omega

/-- The ruler is a `NeutralPlane`: one line (`Unit`), every point on it, integer betweenness,
`dist a b = |a − b| : ℕ`, trivial angles.  The betweenness/order fields (C.1) and the metric
fields (M7)/(M8) are satisfied *non-vacuously*; the plane-separation fields (C.2) are vacuous
(no point is ever off the one line). -/
instance rulerNeutral : NeutralPlane Int where
  Line := Unit
  Len := Nat
  Ang := Nat
  On := fun _ _ => True
  dist := fun a b => (a - b).natAbs
  angle := fun _ _ _ => 0
  Btw := rbtw
  btw_symm := rbtw_symm
  btw_ne := rbtw_ne
  btw_collinear := fun _ => ⟨(), trivial, trivial, trivial⟩
  btw_extend := rbtw_extend
  btw_total := fun _ _ _ hab hbc hac => rbtw_total hab hbc hac
  btw_asymm := rbtw_asymm
  pasch := fun _ hA _ _ _ => absurd trivial hA
  two_sides := fun hA _ _ _ _ => absurd trivial hA
  angle_symm := fun _ _ _ => rfl
  dist_comm := rdist_comm
  dist_eq_zero_iff := rdist_eq_zero_iff
  dist_add := rdist_add

/-- On the ruler every triple is collinear (there is only one line). -/
theorem ruler_collinear (A B C : Int) : Collinear A B C := ⟨(), trivial, trivial, trivial⟩

/-- On the ruler nothing is ever in the interior of an angle: `SameSide` demands a point off
the line, and there is no off-the-line. -/
theorem ruler_no_interior {A C B D : Int} (h : InteriorAngle A C B D) : False :=
  (h.1 () trivial trivial).1 trivial

/-- The ruler is an `OrderedPlane`.  `segment_construction` — the field that was
**unsatisfiable** before the F-1 repair of `OnRay` — is discharged by `rseg`, witness and
uniqueness clause both.  The angle fields hold trivially or vacuously (see the module
docstring for the honest statement of what that does and does not guard). -/
instance rulerOrdered : OrderedPlane Int where
  crossbar := fun h => (ruler_no_interior h).elim
  angle_add := fun h => (ruler_no_interior h).elim
  angle_ne_zero := fun hnc => (hnc (ruler_collinear _ _ _)).elim
  segment_construction := fun r hAB hr => rseg r hAB hr
  angle_ray_invariant := fun _ _ => rfl

/-- The ruler is a `CongruencePlane` — vacuously: SAS and SSS hypothesise a noncollinear
triple, and the ruler has none. -/
instance rulerCongruence : CongruencePlane Int where
  sas_congruence := fun hnc _ _ _ _ => (hnc (ruler_collinear _ _ _)).elim
  sss_congruence := fun hnc _ _ _ _ => (hnc (ruler_collinear _ _ _)).elim

/-! ### The circle statements that do not need two dimensions, on the inhabited ruler

Found by AUDIT-CONSISTENCY.md F-1/§4.3: the module docstring's "`ContinuityPlane` needs the
2-D model" is true of the *class* only because of its circle–circle field.  The statements
below quantify over a single circle plus a ray/line, which the one-dimensional ruler carries
perfectly well.  `circle_ray_intersection` in particular is the second field the original F-1
`OnRay` defect broke; it was guarded only by the vacuous `Empty` instance below, which cannot
distinguish a broken field from a working one.  These theorems close that gap: were `OnRay` (or
`Btw`) broken again in a way that made any of them unsatisfiable, one of these proofs — not
just `rseg`/`rulerOrdered` — would stop compiling.

**FIX-L23-F8.**  Two of the three statements below are no longer `ContinuityPlane` *fields*:
`circle_ray_intersection` was removed as dead-and-superseded, and `circle_secant` moved to the
documented-not-assumed `Euclid.CircleSecant`.  The theorems are **kept anyway**, deliberately —
`ruler_circle_ray_intersection` remains the sharpest `OnRay` regression guard in the project
(it is the only place where the `X = B` disjunct is exercised against a circle), and
`ruler_circle_secant` is the inhabited-model witness that `CircleSecant` is not vacuous, which
is what a future consumer of that hypothesis will want to know.  A guard is worth keeping on
its own merits even when the field it once guarded is gone. -/

/-- **Regression guard, second F-1 victim.**  A ray from a point strictly inside a circle
meets the circle, on the ruler.  For `X` strictly inside `K` (`|center − X| < radius`), one of
`center + radius` / `center − radius` lies on the ray `XZ` (whichever matches the direction of
`Z` from `X`), and both lie on `K` by construction. -/
theorem ruler_circle_ray_intersection : ∀ (K : Circle Int) {X Z : Int},
    K.Inside X → X ≠ Z → ∃ Y : Int, OnRay X Z Y ∧ K.Mem Y := by
  intro K X Z hIn hXZ
  have hIn' : (K.center - X).natAbs < K.radius := hIn
  rcases (by omega : X < Z ∨ Z < X) with hlt | hgt
  · refine ⟨K.center + (K.radius : Int), ?_, ?_⟩
    · show K.center + (K.radius : Int) = X ∨ K.center + (K.radius : Int) = Z ∨
        rbtw X (K.center + (K.radius : Int)) Z ∨ rbtw X Z (K.center + (K.radius : Int))
      unfold rbtw
      omega
    · show (K.center - (K.center + (K.radius : Int))).natAbs = K.radius
      omega
  · refine ⟨K.center - (K.radius : Int), ?_, ?_⟩
    · show K.center - (K.radius : Int) = X ∨ K.center - (K.radius : Int) = Z ∨
        rbtw X (K.center - (K.radius : Int)) Z ∨ rbtw X Z (K.center - (K.radius : Int))
      unfold rbtw
      omega
    · show (K.center - (K.center - (K.radius : Int))).natAbs = K.radius
      omega

/-- A line through a point `C` on the circle and a point `X` strictly inside meets the circle
again, on the far side of `X` from `C`, on the ruler. `C` is one of `center ± radius`; the
witness `E` is the other one, and `X` (strictly between `center − radius` and `center +
radius`) sits strictly between `C` and `E`. -/
theorem ruler_circle_secant : ∀ (K : Circle Int) {C X : Int},
    K.Mem C → K.Inside X → C ≠ X → ∃ E : Int, K.Mem E ∧ Btw C X E := by
  intro K C X hC hIn _hCX
  have hC' : (K.center - C).natAbs = K.radius := hC
  have hIn' : (K.center - X).natAbs < K.radius := hIn
  rcases (by omega : C = K.center - (K.radius : Int) ∨ C = K.center + (K.radius : Int))
    with hCeq | hCeq
  · refine ⟨K.center + (K.radius : Int), ?_, ?_⟩
    · show (K.center - (K.center + (K.radius : Int))).natAbs = K.radius
      omega
    · show rbtw C X (K.center + (K.radius : Int))
      unfold rbtw
      omega
  · refine ⟨K.center - (K.radius : Int), ?_, ?_⟩
    · show (K.center - (K.center - (K.radius : Int))).natAbs = K.radius
      omega
    · show rbtw C X (K.center - (K.radius : Int))
      unfold rbtw
      omega

/-- A line through a point strictly inside a circle meets it in two points, the interior point
between them, on the ruler.  Since `On` is vacuously `True` here, the two witnesses are simply
`center − radius` and `center + radius`. -/
theorem ruler_circle_line_two_points : ∀ (K : Circle Int) (l : Line Int) {X : Int},
    On X l → K.Inside X →
      ∃ Y Z : Int, On Y l ∧ On Z l ∧ K.Mem Y ∧ K.Mem Z ∧ Btw Y X Z := by
  intro K l X _hOn hIn
  have hIn' : (K.center - X).natAbs < K.radius := hIn
  refine ⟨K.center - (K.radius : Int), K.center + (K.radius : Int), trivial, trivial, ?_, ?_, ?_⟩
  · show (K.center - (K.center - (K.radius : Int))).natAbs = K.radius
    omega
  · show (K.center - (K.center + (K.radius : Int))).natAbs = K.radius
    omega
  · show rbtw (K.center - (K.radius : Int)) X (K.center + (K.radius : Int))
    unfold rbtw
    omega

/-- **Why the circle–circle fields, and only those, need the 2-D model.**  An explicit
counterexample on the ruler (AUDIT-CONSISTENCY.md §4.3): `K` centered `0` radius `10` (points
`{−10, 10}`), `K'` centered `20` radius `15` (points `{5, 35}`).  `5` is strictly inside `K` and
`35` strictly outside it, so `circle_circle_two_points`' hypotheses hold of `K, K'` — yet the
two circles share no point, and the weaker one-point conclusion refuted here is implied by the
two-point one.  So no instance of `ContinuityPlane` (nor of a hypothetical "circle–circle-only"
sub-class) can ever be built over the ruler; this is a genuine obstruction, not merely an
unproved case.  (FIX-L23-F8: the field `circle_circle_intersection`, whose statement this is
verbatim, has been removed as dead; the refutation is retained because it still applies, via
that implication, to the surviving `circle_circle_two_points`.) -/
theorem ruler_refutes_circle_circle :
    ¬ ∀ (K K' : Circle Int), (∃ X : Int, K'.Mem X ∧ K.Inside X) →
      (∃ Y : Int, K'.Mem Y ∧ K.Outside Y) → ∃ Z : Int, K.Mem Z ∧ K'.Mem Z := by
  intro h
  let K : Circle Int := ⟨0, (10 : Nat), by show (10 : Nat) ≠ 0; omega⟩
  let K' : Circle Int := ⟨20, (15 : Nat), by show (15 : Nat) ≠ 0; omega⟩
  have hXin : K'.Mem (5 : Int) ∧ K.Inside (5 : Int) := by
    refine ⟨?_, ?_⟩
    · show ((20 : Int) - 5).natAbs = 15; omega
    · show ((0 : Int) - 5).natAbs < 10; omega
  have hYout : K'.Mem (35 : Int) ∧ K.Outside (35 : Int) := by
    refine ⟨?_, ?_⟩
    · show ((20 : Int) - 35).natAbs = 15; omega
    · show (10 : Nat) < ((0 : Int) - 35).natAbs; omega
  obtain ⟨Z, hZ1, hZ2⟩ := h K K' ⟨5, hXin.1, hXin.2⟩ ⟨35, hYout.1, hYout.2⟩
  have e1 : ((0 : Int) - Z).natAbs = 10 := hZ1
  have e2 : ((20 : Int) - Z).natAbs = 15 := hZ2
  omega

/-! **On making this a real `instance`.**  `ContinuityPlane` (`Axioms.lean`) bundles its fields
into one class parameterized only by `[NeutralPlane P] [OrderedPlane P]`; the theorems above
cannot become a genuine `instance` of `ContinuityPlane Int` because the *same* class also
demands `circle_circle_two_points`, which `ruler_refutes_circle_circle` shows is outright false
on the ruler — no amount of proof effort closes that gap.  FIX-L23-F8 removed the three dead
fields, which brought the class down to two; the remaining split (put `circle_circle_two_points`
in its own class, so that `circle_line_two_points` becomes a real instance boundary check on the
ruler) is still open and is now a **one-field** change.  See `DESIGN.md` §11 and
`FIXLOG-MODEL.md`. -/

/-! ### Non-degeneracy of the ruler — so nobody mistakes it for the empty trick -/

/-- The ruler has two distinct points. -/
theorem ruler_two_points : (0 : Int) ≠ 1 := by omega

/-- Betweenness on the ruler is inhabited. -/
theorem ruler_btw : Btw (0 : Int) 1 2 := Or.inl ⟨by omega, by omega⟩

/-- **The exact configuration that was impossible before the fix**: a point on the ray `AB` at
distance `dist A B` from `A`.  It is `B` itself, via the restored `X = B` disjunct. -/
theorem ruler_lays_off_full_length :
    ∃ X : Int, OnRay 0 5 X ∧ dist (0 : Int) X = dist (0 : Int) 5 :=
  ⟨5, Or.inr (Or.inl rfl), rfl⟩

/--
**Consistency of the ordered fragment, as a theorem.**  No proof of `False` from
`[NeutralPlane P] [OrderedPlane P] [CongruencePlane P]` (uniform in `P`) can exist, because it
would specialize to the ruler.  Contrast AUDIT-L1 §2: with `[EuclidPlane P]` added to the
list, exactly such a proof *did* exist before the F-1 repair.  For the classes involving
`EuclidPlane` no such theorem can currently be given — see the module docstring.
-/
theorem ordered_fragment_consistent :
    ¬ ∀ (P : Type) [NeutralPlane P] [OrderedPlane P] [CongruencePlane P], False :=
  fun h => h Int

/-! ## 3. The empty model — vacuous consistency for the continuity fragment -/

/-- The empty plane.  Every field quantifying over a point is vacuous. -/
instance emptyNeutral : NeutralPlane Empty where
  Line := Unit
  Len := Nat
  Ang := Nat
  On := fun A _ => A.elim
  dist := fun A _ => A.elim
  angle := fun A _ _ => A.elim
  Btw := fun A _ _ => A.elim
  btw_symm := by intro A; exact A.elim
  btw_ne := by intro A; exact A.elim
  btw_collinear := by intro A; exact A.elim
  btw_extend := by intro A; exact A.elim
  btw_total := by intro A; exact A.elim
  btw_asymm := by intro A; exact A.elim
  pasch := by intro A; exact A.elim
  two_sides := by intro l A; exact A.elim
  angle_symm := fun A => A.elim
  dist_comm := fun A => A.elim
  dist_eq_zero_iff := fun A => A.elim
  dist_add := by intro A; exact A.elim

instance emptyOrdered : OrderedPlane Empty where
  crossbar := by intro A; exact A.elim
  angle_add := by intro A; exact A.elim
  angle_ne_zero := by intro A; exact A.elim
  segment_construction := by intro A; exact A.elim
  angle_ray_invariant := by intro A; exact A.elim

instance emptyCongruence : CongruencePlane Empty where
  sas_congruence := by intro A; exact A.elim
  sss_congruence := by intro A; exact A.elim

/-- Every field of `ContinuityPlane` takes a `Circle Empty`, whose center is a point of
`Empty`; there is none. -/
instance emptyContinuity : ContinuityPlane Empty where
  -- FIX-L23-F8: `circle_ray_intersection`, `circle_circle_intersection` and `circle_secant`
  -- were removed from the class as dead; only the two live fields remain to be discharged.
  circle_line_two_points := fun K => K.center.elim
  circle_circle_two_points := fun K => K.center.elim

/--
**Vacuous consistency of the continuity fragment.**  An instance of all four point-classes
exists, so no uniform proof of `False` from them can.  **Read the fine print**: because the
model is empty, this guards only against inconsistencies *in the algebra of the classes
themselves*, not against fields that are unsatisfiable in every inhabited model — the
F-1 defect itself would have sailed straight past this check (the broken
`segment_construction` was vacuously true over `Empty`).  The inhabited guard is
`ordered_fragment_consistent`; nothing inhabited currently guards `ContinuityPlane`.
-/
theorem continuity_fragment_consistent :
    ¬ ∀ (P : Type) [NeutralPlane P] [OrderedPlane P] [CongruencePlane P] [ContinuityPlane P],
        False :=
  fun h => h Empty

/-! ## Audit

-- FIX-FINAL-7: this file had NO `#guard_msgs`/`#print axioms` section at all, despite
-- `Basic.lean:16` promising "every later file must end with the same check" and this file's
-- instances being the project's most important semantic guard (§0/§4.2).  Same pattern as
-- `Basic.lean`'s audit section: every theorem of this project must depend on at most Lean's own
-- three axioms, `propext`, `Classical.choice` and `Quot.sound`, never a project-local `axiom`.
-/

/-- info: 'Euclid.Model.rseg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rseg

/-- info: 'Euclid.Model.ordered_fragment_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ordered_fragment_consistent

/-- info: 'Euclid.Model.continuity_fragment_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuity_fragment_consistent

end Model
end Euclid
