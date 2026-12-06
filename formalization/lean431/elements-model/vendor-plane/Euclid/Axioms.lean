/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : lean/Euclid/Axioms.lean   (in this repository)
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

import Euclid.Prelude

/-!
# The axiomatic base

This file contains **every assumption of the whole development**.  Nothing outside this file
asserts anything; every other file proves theorems *from* what is declared here.

## How to read this file (the provenance blocks)

Every assumption below carries a provenance tag in its comment.  There are exactly three:

* **[BLOCK A]** — an axiom of the book.  Faithful, one Lean field per book axiom, with the
  English statement and its `\label` from `latex/01-axioms.tex` quoted in the doc-comment.
  These are the only assumptions Euclid and the author of the book are responsible for.
* **[BLOCK B]** — magnitude and area arithmetic: `ax:magnitude_arithmetic` and
  `ax:area_addition`.  These are **not in the German original**; the English translator added
  them because the book's proofs add, subtract and compare lengths, angles and areas from the
  first proof onwards without ever saying that this is allowed.  See `rem:magnitudes_are_ours`.
* **[BLOCK C]** — betweenness *existence*, plane separation, angle order, segment transfer,
  SAS, and elementary continuity.  These are **ours**, not the book's and not the translator's.

  Precise statement of the gap, following `AUDIT-A1.md` finding **F3**: segment
  *additivity* — "if `B` lies on the segment `AC` then `|AB| + |BC| = |AC|`" — **is** granted
  by the book, as clause (M8) of `ax:magnitude_arithmetic`, and is therefore [BLOCK B] here.
  What is genuinely missing, and what Block C supplies, is betweenness **existence** and
  **plane separation** (and, as the ledger later showed, angle order at a vertex, segment
  transfer, SAS and circle intersection).  `rem:intersection_gap` as printed overstates the gap
  by saying that no axiom "fixes when one point lies between two others"; the LaTeX is being
  corrected, and this file is built on the corrected reading.

Block C is spread over **four classes**, not one, so that a theorem's signature says which kind
of addition it consumed: `NeutralPlane` (order and separation), `OrderedPlane` (rays, angle
interiors, segment transfer), `CongruencePlane` (SAS instead of superposition),
`ContinuityPlane` (circle intersection — the one the book explicitly declines to make).

## Why the blocks are not in the order A, B, C

They are in the order B, C, A, B, and this is forced, not an accident of presentation:

* The book's **Axiom 2** (`ax:line_infinite`) is glossed by the book itself as "a line is
  longer than every segment" — it is not statable without the order on lengths, i.e. without
  Block B.
* The book's **Axiom 4** (`ax:right_angles_equal`) is not statable at all without betweenness:
  a right angle is *defined* (`def:right_angle`, `def:adjacent_angle`) as an angle equal to one
  of its adjacent angles, and "adjacent" means "obtained by replacing one arm by its opposite
  half-line", which is a betweenness statement.  So Axiom 4 needs Block C.
* The book's **Axiom 5** (`ax:parallel_postulate`) needs Block C twice over: it speaks of the
  interior angles *on one side of* the transversal (`def:interior_angles_same_side`), i.e. of
  plane separation, and it compares their sum with "two right angles", i.e. it needs Block B and
  the right angle of Axiom 4.

That two of the book's six axioms cannot even be *written down* without notions the book never
introduces is itself one of the findings of this formalization, and the file layout makes it
visible rather than hiding it.

## Why classes and not `axiom`

No `axiom` command occurs anywhere in this project.  All assumptions are fields of type classes.
The consequences:

1. Every theorem carries its assumptions in its own signature.  `theorem foo [EuclidPlane P]`
   says "this uses the book's axioms"; `[EuclidAreaPlane P]` says "this additionally uses the
   area axioms".  An auditor reads the signature, not the imports.
2. **It is impossible to prove `False` without noticing.**  A global `axiom` is unconditionally
   available and an inconsistency in it silently poisons every downstream file, with nothing in
   any signature to show for it.  A class field is a hypothesis: the strongest thing an
   inconsistent class can give us is `[EuclidPlane P] → False`, which is a *conditional*
   statement, is honest about being conditional, and is harmless for anything outside the
   development.  In addition, `#print axioms` on any declaration of this project prints at most
   `propext`, `Classical.choice`, `Quot.sound` — Lean's own three.  If a project-local `axiom`
   ever appeared, it would appear there too.  That check is mechanical and is the recommended
   audit step.
3. It leaves the door open to a consistency proof by exhibiting an instance (a model).  See
   DESIGN.md — a model over a concrete ordered field needs Mathlib and is therefore out of
   scope for this zero-import development; the class design is what makes it *possible* later.
-/

namespace Euclid

universe u

/-! ############################################################################
    # BLOCK B (part i) — MAGNITUDES
    #
    #   `ax:magnitude_arithmetic`, items (M1)–(M6).
    #   NOT IN THE GERMAN ORIGINAL.  Added by the English edition because the book
    #   adds lengths (`werkzeuge.tex:90`), subtracts angles (`:120`), compares
    #   lengths (`:131`) and angles (`:448`) with nothing that permits it.
    #   These are Euclid's own common notions, which this book dropped.
    ############################################################################ -/

/--
**[BLOCK B]** `ax:magnitude_arithmetic` (M1)–(M6).

A *magnitude* in Euclid's sense: something that can be compared and added, but never measured.
Lengths are one kind of magnitude, angles are another, areas a third; they are never mixed.

`AUDIT-A1.md` §2 fixes the specification: *per kind, a totally ordered, cancellative,
commutative semigroup with subtraction of smaller from larger — the positive cone of a
naturally-ordered commutative monoid.*  This class **is** that monoid; the positive cone is its
subset `{x | x ≠ 0}`, which `Magnitude.zero_lt` makes the strictly positive part.  Formalizing
the monoid rather than the bare cone avoids a second class and is equivalent: adjoining a least
element to such a cone is a conservative, structure-preserving completion, so nothing about the
non-zero elements can be proved with the zero that could not be proved without it.

There is deliberately **no multiplication, no division, no scalar action, no numeral other than
`0`, no lattice structure, and no order-completeness**.  See DESIGN.md §2 for the full list of
what is *not* assumed (`LinearOrderedField`, Archimedean property, completeness, divisibility,
a metric into `ℝ`), each of which `AUDIT-A1.md` §2 confirms the book does not support.

Fields, matching the book's numbering:

* (M1) `lt_trichotomy` together with `lt_irrefl` and `lt_trans`: for `x`, `y` of the same kind
  exactly one of `x < y`, `x = y`, `y < x` holds.
* (M2) `lt_trans`: `<` is transitive.
* (M3) `add_assoc`, `add_comm`: addition is associative and commutative.  **Audit finding F2
  applies here**: for angles, (M3) read as "the sum of two angles is an angle" strengthens the
  book.  It is *not* read that way.  `Ang P` is the abstract algebra, in which sums always
  exist; whether a magnitude is an *angle* is the separate, derived predicate `Realised`, and
  no axiom of this development closes `Realised` under addition.
* (M4) `add_lt_add_iff_right`: addition respects the order, *and* — since this is an `iff` —
  is cancellative.  Cancellativity is derived, not assumed: see `Magnitude.add_right_cancel`.
* (M5) `sub_exists`: if `x < y` there is a `z` with `x + z = y`.  The book says "exactly one";
  uniqueness is *derived* from (M4), see `Magnitude.sub_unique`, so it is not assumed here.
  The book's gloss "a magnitude is greater than any part of it" is likewise derived, see
  `Magnitude.lt_add_of_ne_zero`.
* (M6) "`2 · x` abbreviates `x + x`" is a definition, not an assumption; see `Magnitude.two`.

**One addition beyond the book.**  A least element `zero` is included, with `zero_add` and
`zero_lt`.  For *lengths* the book demands it: (M7) says `|AB| = 0` iff `A = B`.  For *angles*
and *areas* the book has no zero, and we are giving them one.  This is conservative — adjoining
a least element to a positive ordered cancellative commutative semigroup neither proves nor
refutes anything about the non-zero elements — but it is an addition and is flagged as such.
-/
class Magnitude (M : Type u) extends Add M, LT M where
  /-- The least magnitude.  For lengths this is `|AA|`; for angles and areas it is our addition. -/
  zero : M
  /-- (M3) Addition is associative. -/
  add_assoc : ∀ x y z : M, (x + y) + z = x + (y + z)
  /-- (M3) Addition is commutative. -/
  add_comm : ∀ x y : M, x + y = y + x
  /-- `zero` is neutral. -/
  zero_add : ∀ x : M, zero + x = x
  /-- (M2) `<` is transitive. -/
  lt_trans : ∀ {x y z : M}, x < y → y < z → x < z
  /-- (M1) `<` is irreflexive.  With `lt_trans` this gives asymmetry, so `lt_trichotomy` below
  is a genuine *exactly one*, as the book demands. -/
  lt_irrefl : ∀ x : M, ¬ (x < x)
  /-- (M1) At least one of the three cases holds. -/
  lt_trichotomy : ∀ x y : M, x < y ∨ x = y ∨ y < x
  /-- (M4) Addition respects the order, in both directions.  Cancellativity follows. -/
  add_lt_add_iff_right : ∀ x y z : M, (x + z < y + z) ↔ (x < y)
  /-- (M5) Subtraction exists when it should.  Uniqueness is derived. -/
  sub_exists : ∀ {x y : M}, x < y → ∃ z, x + z = y
  /-- `zero` is strictly least.  Together with (M4) this yields "the whole is greater than the
  part", which is the form the book actually uses. -/
  zero_lt : ∀ x : M, x ≠ zero → zero < x

-- FIX-FINAL-8: deleted `attribute [instance] Magnitude.toAdd Magnitude.toLT` — redundant.
-- `Magnitude extends Add M, LT M`, and Lean 4 automatically registers the projections of a
-- `class ... extends` parent as instances; re-declaring them by hand was a no-op (verified:
-- deleting the line and rebuilding leaves every `+`/`<` elaboration in the project unchanged).

namespace Magnitude

variable {M : Type u} [Magnitude M]

instance : OfNat M (nat_lit 0) := ⟨Magnitude.zero⟩

-- FIX-FINAL-8: deleted `theorem zero_eq : (0 : M) = Magnitude.zero := rfl` — zero consumers
-- anywhere in the project; the two notations are already definitionally equal by the
-- `OfNat` instance just above, so nothing downstream ever needed to `rw` across them.

/-- `zero` is neutral on the right too.  (Added for the area sums of
`04-thales-pythagoras.tex`, which fold over a list of pieces.) -/
theorem add_zero (x : M) : x + 0 = x := by
  rw [Magnitude.add_comm]; exact Magnitude.zero_add x

/-- (M6).  `two x` is the book's `2 · x`: not multiplication by a number, just `x + x`.
There is no scalar action on magnitudes in this development. -/
def two (x : M) : M := x + x

/-- (M4) in the direction "order is preserved". -/
theorem add_lt_add_right {x y : M} (h : x < y) (z : M) : x + z < y + z :=
  (Magnitude.add_lt_add_iff_right x y z).mpr h

/-- (M4) in the direction "order is reflected". -/
theorem lt_of_add_lt_add_right {x y z : M} (h : x + z < y + z) : x < y :=
  (Magnitude.add_lt_add_iff_right x y z).mp h

/-- `<` is asymmetric.  Derived from irreflexivity and transitivity. -/
theorem lt_asymm {x y : M} (h : x < y) : ¬ (y < x) :=
  fun h' => Magnitude.lt_irrefl x (Magnitude.lt_trans h h')

/-- `x < y` implies `x ≠ y`. -/
theorem ne_of_lt {x y : M} (h : x < y) : x ≠ y :=
  fun he => Magnitude.lt_irrefl x (he ▸ h)

/-- **Cancellation.**  Derived from (M4); the book states it as a consequence of (M4) too. -/
theorem add_right_cancel {x y z : M} (h : x + z = y + z) : x = y := by
  rcases Magnitude.lt_trichotomy x y with hlt | heq | hgt
  · exact absurd (h ▸ add_lt_add_right hlt z) (Magnitude.lt_irrefl _)
  · exact heq
  · exact absurd (h ▸ add_lt_add_right hgt z) (Magnitude.lt_irrefl _)

/-- Cancellation on the left. -/
theorem add_left_cancel {x y z : M} (h : x + y = x + z) : y = z :=
  add_right_cancel (by rw [Magnitude.add_comm y x, Magnitude.add_comm z x]; exact h)

/-- **(M5), uniqueness half.**  The book asserts "there is *exactly one* magnitude `z` with
`x + z = y`".  We assume only existence; uniqueness is this theorem. -/
theorem sub_unique {x y z z' : M} (h : x + z = y) (h' : x + z' = y) : z = z' :=
  add_left_cancel (h.trans h'.symm)

/-- **"The whole is greater than the part"** (`ax:magnitude_arithmetic` (M5), second sentence),
derived rather than assumed. -/
theorem lt_add_of_ne_zero (x : M) {z : M} (hz : z ≠ 0) : x < x + z := by
  have h0 : (0 : M) < z := Magnitude.zero_lt z hz
  have h1 : (0 : M) + x < z + x := add_lt_add_right h0 x
  have h2 : (0 : M) + x = x := Magnitude.zero_add x
  rw [h2, Magnitude.add_comm z x] at h1
  exact h1

-- FIX-FINAL-4: deleted `ne_add_of_ne_zero` ("used constantly in the area arguments") and
-- `add_congr` ("in the shape used by the area arguments") — both doc-comments claimed usage
-- that does not exist: `grep -rn` for each name outside this declaration site returns nothing,
-- and `Area.lean`'s `farea_divides` field (the actual (A2) consumer these comments pointed at)
-- is a raw structure field, not a theorem built from either lemma. A doc-comment asserting a
-- consumer that isn't there misdirects an auditor tracing consumption, which is precisely the
-- defect class this project exists to avoid. `add_congr` is `by rw [hx, hy]` in one line and
-- `ne_add_of_ne_zero` is `ne_of_lt (lt_add_of_ne_zero ..)` in one line if either is ever needed.

end Magnitude

/-! ############################################################################
    # PRIMITIVE NOTIONS  (`def:primitive_notions`)
    #
    # "The following notions are primitive: they are not defined, and everything
    #  we know about them is what the axioms say.
    #   - Points and lines, together with 'the point A lies on the line g'.
    #   - The distance |AB| between two points A and B.
    #   - The angle between two lines that meet."
    #
    # We add ONE further primitive, `Btw` — see BLOCK C below.
    ############################################################################ -/

/-! ############################################################################
    # BLOCK C — BETWEENNESS AND PLANE SEPARATION.   *** OUR ADDITION ***
    #
    # Not in the German original and not in the English edition's axiom list.
    # `rem:intersection_gap`: "no axiom states that a line divides the plane into
    # two sides, or fixes when one point lies between two others, although both
    # are used freely from the first proofs onwards."
    # `DEPENDENCIES.md` section 3 lists first uses at werkzeuge.tex:76, :140,
    # :196, :209, :232, :544.
    #
    # The set below is the standard minimal one (Hilbert's order axioms II.1-II.4
    # plus plane separation).  It is deliberately SMALL: the ledger of every
    # appeal the book makes to betweenness is still being compiled, and more will
    # have to be added.  See the marked section at the end of this block.
    #
    # This class also carries (M7) and (M8) of `ax:magnitude_arithmetic`, which
    # are BLOCK B but cannot be stated before `dist` and `Btw` exist; each such
    # field is tagged [BLOCK B] individually.
    ############################################################################ -/

/--
The primitive notions of the book, together with the betweenness / plane-separation axioms
we have to add to make them usable.  This class contains **no axiom of the book**; the book's
six axioms are in `EuclidPlane`, which extends this class.

A *neutral* plane in the sense of "before the parallel postulate", and in fact before all six
of the book's axioms: this is only the ordered-incidence substrate.
-/
class NeutralPlane (P : Type u) where
  /-- Primitive (`def:primitive_notions`): lines. -/
  Line : Type u
  /-- Primitive: the type of lengths/distances.  A magnitude, never a real number. -/
  Len : Type u
  /-- Primitive: the type of angle magnitudes.  Never a number of degrees. -/
  Ang : Type u
  /-- [BLOCK B] Lengths form a magnitude (`ax:magnitude_arithmetic`). -/
  [lenMag : Magnitude Len]
  /-- [BLOCK B] Angles form a magnitude (`ax:magnitude_arithmetic`). -/
  [angMag : Magnitude Ang]
  /-- Primitive (`def:primitive_notions`): "the point `A` lies on the line `g`". -/
  On : P → Line → Prop
  /-- Primitive (`def:primitive_notions`): the distance `|AB|` = the length of the segment `AB`. -/
  dist : P → P → Len
  /-- Primitive (`def:primitive_notions`, `not:basic_notation`): the angle `∠ABC` at `B`.
  Note the book takes the angle *between two lines*; we index it by three points, as the
  book's own notation `∠ABC` does. -/
  angle : P → P → P → Ang

  /-- **[BLOCK C]** Primitive: `Btw A B C` — "`B` lies between `A` and `C`", strictly, so the
  three points are distinct.  Not a notion of the book. -/
  Btw : P → P → P → Prop

  -- ---------------------------------------------------------------- C.1 order on a line
  /-- **[BLOCK C]** Betweenness is symmetric in its outer arguments (Hilbert II.1). -/
  btw_symm : ∀ {A B C : P}, Btw A B C → Btw C B A
  /-- **[BLOCK C]** Betweenness is strict: the three points are pairwise distinct
  (Hilbert II.1). -/
  btw_ne : ∀ {A B C : P}, Btw A B C → A ≠ B ∧ B ≠ C ∧ A ≠ C
  /-- **[BLOCK C]** Points in a betweenness relation are collinear (Hilbert II.1). -/
  btw_collinear : ∀ {A B C : P}, Btw A B C → ∃ l : Line, On A l ∧ On B l ∧ On C l
  /-- **[BLOCK C]** Every segment can be extended beyond its endpoint (Hilbert II.2).
  This is the *ordered* content of the book's `ax:line_infinite`, which the book states only
  metrically; both are kept, in their respective blocks. -/
  btw_extend : ∀ {A B : P}, A ≠ B → ∃ C, Btw A B C
  /-- **[BLOCK C]** Of three distinct collinear points at least one lies between the other two
  (Hilbert II.3, existence half). -/
  btw_total : ∀ {A B C : P} {l : Line}, On A l → On B l → On C l →
    A ≠ B → B ≠ C → A ≠ C → Btw A B C ∨ Btw B A C ∨ Btw A C B
  /-- **[BLOCK C]** At most one of them does (Hilbert II.3, uniqueness half). -/
  btw_asymm : ∀ {A B C : P}, Btw A B C → ¬ Btw B A C

  -- ---------------------------------------------------------------- C.2 plane separation
  /-- **[BLOCK C]** Pasch's axiom (Hilbert II.4): a line entering a triangle through one side
  leaves through another.  This is what the book uses whenever it says a circle or a line
  "must" meet a segment (`werkzeuge.tex:140`, `:196`, `:209`). -/
  pasch : ∀ {A B C : P} {l : Line},
    ¬ (∃ m : Line, On A m ∧ On B m ∧ On C m) →
    ¬ On A l → ¬ On B l → ¬ On C l →
    (∃ X, On X l ∧ Btw A X B) →
    (∃ Y, On Y l ∧ Btw A Y C) ∨ (∃ Z, On Z l ∧ Btw B Z C)
  /-- **[BLOCK C]** A line has exactly *two* sides: if `l` separates `A` from `B` and separates
  `A` from `C`, then it does not separate `B` from `C`.  This is the "same side of `g`" of
  `def:interior_angles_same_side` and of `prop:two_circles_meet_at_most_twice`. -/
  two_sides : ∀ {l : Line} {A B C : P}, ¬ On A l → ¬ On B l → ¬ On C l →
    (∃ X, On X l ∧ Btw A X B) → (∃ Y, On Y l ∧ Btw A Y C) →
    ¬ (∃ Z, On Z l ∧ Btw B Z C)

  -- ------------------------------------------------- C.3 conventions forced by the notation
  /-- **[BLOCK C]** `∠ABC = ∠CBA`.  The book's notation `∠ABC` names "the angle at `B`", which
  presupposes that the order of the two arms is immaterial.  Never stated; used everywhere. -/
  angle_symm : ∀ A B C : P, angle A B C = angle C B A

  -- ------------------------------------------------- (M7),(M8): distance meets betweenness
  /-- **[BLOCK B]** (M7) `|AB| = |BA|`. -/
  dist_comm : ∀ A B : P, dist A B = dist B A
  /-- **[BLOCK B]** (M7) `|AB| = 0` if and only if `A = B`; in particular two distinct points
  are at a positive distance. -/
  dist_eq_zero_iff : ∀ A B : P, dist A B = 0 ↔ A = B
  /-- **[BLOCK B]** (M8) If `B` lies on the segment `AC`, then `|AB| + |BC| = |AC|`.
  Stated for the strict case; the two degenerate cases `B = A`, `B = C` follow from (M7).

  **[Audit F3]** This is segment *additivity*, and it is the book's — clause (M8) of
  `ax:magnitude_arithmetic` — hence [BLOCK B], not [BLOCK C].  It is the one piece of
  betweenness the book does grant.  Betweenness *existence* and plane separation are what
  Block C has to supply. -/
  dist_add : ∀ {A B C : P}, Btw A B C → dist A B + dist B C = dist A C

  -- ------------------------------------------------------------------------------------
  -- *** RESERVED FOR THE BETWEENNESS GAP LEDGER (later stage). ***
  -- The translation agents are compiling a ledger of every appeal the book makes to
  -- betweenness, sides of a line, and interior/exterior of a circle.  When it lands, the
  -- additional order axioms it forces go HERE, each tagged [BLOCK C], each with the
  -- werkzeuge.tex line it is needed for.  Known candidates, deliberately NOT added yet
  -- because we are not yet sure of their exact form:
  --   * the crossbar theorem / "a ray inside an angle meets the opposite side";
  --   * circle-line and circle-circle intersection (`rem:intersection_gap`, G8) — this is a
  --     CONTINUITY axiom and is a genuinely different kind of assumption;
  --   * interior/exterior of a circle (needed by the second half of `thm:thales`);
  --   * segment and angle transfer ("abtragen"), and with it the SAS congruence criterion,
  --     which the book proves by superposition (G9, G10) — superposition is not
  --     axiomatizable in this language and `thm:sas_congruence` will have to become an
  --     explicit assumption in its own block.
  -- ------------------------------------------------------------------------------------

/-- The type of lines of the plane `P`. -/
abbrev Line (P : Type u) [N : NeutralPlane P] : Type u := N.Line
/-- The type of lengths of the plane `P`. -/
abbrev Len (P : Type u) [N : NeutralPlane P] : Type u := N.Len
/-- The type of angle magnitudes of the plane `P`. -/
abbrev Ang (P : Type u) [N : NeutralPlane P] : Type u := N.Ang

instance instMagnitudeLen (P : Type u) [N : NeutralPlane P] : Magnitude (Len P) := N.lenMag
instance instMagnitudeAng (P : Type u) [N : NeutralPlane P] : Magnitude (Ang P) := N.angMag

export NeutralPlane (On dist angle Btw)

/-! ############################################################################
    # DEFINITIONS
    #
    # Everything the book *defines* rather than assumes.  No assumptions here.
    ############################################################################ -/

section Defs

variable {P : Type u} [NeutralPlane P]

/-- `def:collinear` (reserved label, `werkzeuge.tex`): three points lie on a common line. -/
def Collinear (A B C : P) : Prop := ∃ l : Line P, On A l ∧ On B l ∧ On C l

/-- `def:segment` — membership in the segment `AB`.  The book allows `A = B`, in which case
the segment is *degenerate* and consists of the single point `A`; that case is covered by the
first two disjuncts. -/
def OnSeg (A X B : P) : Prop := X = A ∨ X = B ∨ Btw A X B

/-- "`A` and `B` lie on the same side of the line `l`."  The book uses this from
`werkzeuge.tex:196` onwards and never defines it; we define it from betweenness, so that
`two_sides` in BLOCK C is the *only* assumption about sides.  Note that `SameSide` is a
definition, not a primitive. -/
def SameSide (l : Line P) (A B : P) : Prop :=
  ¬ On A l ∧ ¬ On B l ∧ ¬ ∃ X, On X l ∧ Btw A X B

/-- `def:circle`: "A circle is the set of all points that have the same distance to a common
point, called the center.  That common distance is called the radius."

We represent a circle by its center and radius rather than as a set of points.  This is
faithful — by `def:circle` a circle is *determined* by the two — and it has the pleasant
effect of turning the book's `ax:circle_existence` into a theorem (see `Basic.lean`), so that
axiom does no hidden work.  The radius is required to be nonzero, matching
`ax:circle_existence`'s "every **positive** radius". -/
structure Circle (P : Type u) [NeutralPlane P] where
  /-- The center of the circle. -/
  center : P
  /-- The radius of the circle, a length. -/
  radius : Len P
  /-- `ax:circle_existence` speaks of a *positive* radius. -/
  radius_ne_zero : radius ≠ 0

/-- `def:circle`: `X` lies on the circle `K` iff its distance to the center is the radius. -/
def Circle.Mem (K : Circle P) (X : P) : Prop := dist K.center X = K.radius

/-- `def:adjacent_angle` (`% ADDED-T1`, from `werkzeuge.tex:294`): the angles `∠ABC` and
`∠DBC` are *adjacent* when `B` lies between `A` and `D`, i.e. when the two angles share the
arm `BC` and their other two arms are the two halves of the line `AD`.

This is the definition that forces BLOCK C to precede the book's Axiom 4.

**FIX-FINAL-8 (disclosure, not a change).**  This declaration is never consumed — `IsRight`
and `VerticalAngles` below inline `Btw A B D` directly instead of stating `Adjacent A B C D`.
It exists solely to give `def:adjacent_angle` a Lean counterpart, as the naming convention
(DESIGN.md §5) requires of every labelled definition.  `_C` is likewise unused *in the Prop
body*: adjacency of `∠ABC`/`∠DBC` genuinely depends only on `A`, `B`, `D` (the shared arm `BC`
never enters the truth condition), but the argument is kept — and named, underscore-prefixed,
rather than dropped — because it is what makes this declaration's arity match the label's own
four-point statement "the angles `∠ABC` and `∠DBC` are adjacent"; dropping it would sever that
correspondence for no gain, since the Prop itself would be identical either way. -/
def Adjacent (A B _C D : P) : Prop := Btw A B D

/-- `def:right_angle`: "An angle between two lines is a right angle if it is equal to one of
its adjacent angles."  `IsRight A B C` says that the angle `∠ABC` is a right angle. -/
def IsRight (A B C : P) : Prop := ∃ D : P, Btw A B D ∧ angle A B C = angle D B C

/-- "`ρ` is the magnitude of a right angle."  The book's `ax:right_angles_equal` makes this
magnitude unique *if it exists at all*; `rem:right_angles_exist` warns that no axiom so far
guarantees existence.  Statements about right angles are therefore phrased as conditional on
a witness, exactly as the remark demands. -/
def RightValue (ρ : Ang P) : Prop := ∃ A B C : P, IsRight A B C ∧ angle A B C = ρ

/-! ### Realised angles — audit finding **F2 (MAJOR)**

`AUDIT-A1.md` F2: clause (M3) of `ax:magnitude_arithmetic`, read naively, says that the sum of
two angles is again *an angle*.  **That strengthens the book.**  The author argues *from* the
boundedness of angles — `werkzeuge.tex:341`, "Deshalb kann β als Winkel nicht existieren"
("therefore β cannot exist as an angle") — whereas closure under unbounded repetition would
make eight, sixteen, … right angles into angles.

The design keeps the two layers strictly apart:

* **the algebra**: `Ang P` is an abstract `Magnitude`.  Sums always exist *in the algebra*.
  `ρ + ρ` ("two right angles") is a perfectly good element of `Ang P`.
* **realisability**: `Realised ρ` says that `ρ` actually occurs as the angle at some vertex.

**No axiom of this development asserts that realised angles are closed under addition**, and
none asserts that `ρ + ρ` is realised.  So `ρ + ρ` and `ρ + ρ + ρ + ρ` ("two right angles",
"four right angles") are legitimate *magnitudes* that need not be *angles* — which is exactly
the book's position, and lets `werkzeuge.tex:341`-style arguments ("β cannot exist as an
angle") be formalized rather than contradicted.

`Realised` is a **definition**, not a primitive: it is derived from the primitive `angle`.  It
therefore costs nothing in the assumption count. -/

/-- **[Audit F2]** `ρ` is *realised*: some vertex configuration actually has angle `ρ`.

Contrast with membership of `Ang P`, which is mere algebra.  "Two right angles" is an element
of `Ang P`; whether it is `Realised` is not decided by any axiom here, and must not be. -/
def Realised (ρ : Ang P) : Prop := ∃ A B C : P, angle A B C = ρ

/-! ### Rays, and the interior of an angle

Audit finding **F5** notes that `def:adjacent_angle` and `def:interior_angles_same_side` use
"half-line" and "side of a line" without ever defining them, and that `GLOSSARY.md:88` fixes
the English word as **ray**.  Both notions are *defined* here, from `Btw` and `On` alone; no
new primitive is introduced.

Audit finding **F4** notes that `def:primitive_notions` mis-states the angle primitive as "the
angle between two lines that meet" — two lines meeting determine *four* angles, so the phrase
does not denote, and everything downstream needs the ray version.  Our primitive
`angle : P → P → P → Ang` is already the ray version: `angle A B C` is the angle at `B`
between the ray `BA` and the ray `BC`.  F4 therefore requires no change here; it is a defect of
the LaTeX, not of the formalization. -/

/-- `X` lies on the ray from `A` through `B` (`GLOSSARY.md`: *ray*, `Strahl`/`Halbgerade`).
The origin `A` is included; `B` itself is included.

The ray is the standard one, `{A} ∪ {B} ∪ {X | Btw A X B} ∪ {X | Btw A B X}`: the origin, the
defining point, the points strictly between them, and the points strictly beyond `B`.  Since
`Btw` is *strict* (`btw_ne`), the four disjuncts are pairwise exclusive and every one of them
is needed.

**History (AUDIT-L1 §2, finding F-1 CRITICAL).**  This definition originally omitted the
`X = B` disjunct, so the ray did not contain its own defining point, and
`OrderedPlane.segment_construction` at `r = dist A B` demanded a witness that could not exist:
`[NeutralPlane P] [OrderedPlane P] [EuclidPlane P] → False` had an eight-line proof.  The
repair is recorded in `FIXLOG-INCONSISTENCY.md`; the regression guard is the inhabited model
`Euclid/Model.lean`, whose `instance : OrderedPlane Model.Ruler` cannot be built if the
`X = B` disjunct is ever dropped again. -/
def OnRay (A B X : P) : Prop := X = A ∨ X = B ∨ Btw A X B ∨ Btw A B X

/-- `D` lies in the *interior* of the angle `∠ACB`: on the same side of the line `CA` as `B`,
and on the same side of the line `CB` as `A`.

Quantifying over *all* lines through the two points, rather than naming "the" line `CA`, keeps
this definition free of `ax:line_through_two_points`; when that axiom is available the two
readings coincide, because the line is then unique. -/
def InteriorAngle (A C B D : P) : Prop :=
  (∀ l : Line P, On C l → On A l → SameSide l D B) ∧
  (∀ m : Line P, On C m → On B m → SameSide m D A)

/-- `def:parallel`: "Two (distinct) lines are called parallel if they do not meet." -/
def Parallel (g h : Line P) : Prop := g ≠ h ∧ ¬ ∃ X : P, On X g ∧ On X h

/-- Two lines meet. -/
def Meet (g h : Line P) : Prop := ∃ X : P, On X g ∧ On X h

/-- `X` lies strictly inside the circle `K`. -/
def Circle.Inside (K : Circle P) (X : P) : Prop := dist K.center X < K.radius

/-- `X` lies strictly outside the circle `K`. -/
def Circle.Outside (K : Circle P) (X : P) : Prop := K.radius < dist K.center X

end Defs

/-! ############################################################################
    # BLOCK C (part ii) — ORDER AXIOMS THAT NEED RAYS AND ANGLE INTERIORS
    #                     *** OUR ADDITION ***
    #
    # Driven by the gap ledger (translation stage T2), which found seven distinct
    # betweenness / plane-separation appeals in the lines/triangles/isosceles/
    # equilateral/circles material alone and asked for:
    #   (a) betweenness with the usual order axioms      -> BLOCK C part i, above
    #   (b) plane separation / same side of a line       -> BLOCK C part i, above
    #   (c) a CROSSBAR principle                         -> HERE
    # plus angle ordering at a vertex and segment transfer ("abtragen").
    #
    # A SEPARATE CLASS on purpose.  The axioms below need the *defined* notions
    # `OnRay`, `InteriorAngle`, `Collinear`, which cannot be referred to from
    # inside `NeutralPlane`.  Splitting them off also means a theorem's signature
    # records whether it consumed crossbar/angle-order reasoning at all.
    ############################################################################ -/

/--
**[BLOCK C]** The order axioms that speak about rays and about the interior of an angle.
Not in the book; demanded by the gap ledger.

None of these is a completeness or continuity assumption.  `segment_construction` in
particular is an **existence axiom about the geometry** (Hilbert III.1, "laying off a
segment"), *not* a completeness property of the magnitude structure: it says a point exists on
a given ray at a given distance, and says nothing about suprema, cuts or convergence in
`Len P`.  Conflating the two is the failure mode the audit warns about; they are kept apart
here deliberately.
-/
class OrderedPlane (P : Type u) [NeutralPlane P] where
  /-- **[BLOCK C]** *Crossbar.*  A ray from the vertex into the interior of an angle meets the
  opposite side.  Ledger item (c): "D strictly between A and B implies ray CD lies between rays
  CA and CB", and the organizing structure of the two-circles proof. -/
  crossbar : ∀ {A B C D : P}, InteriorAngle A C B D →
    ∃ X : P, Btw A X B ∧ OnRay C D X
  /-- **[BLOCK C]** *Angle addition at a vertex.*  A ray in the interior of an angle splits it
  additively.  This is what the ledger's "angle subtraction, `∠BCA = ∠BCD − ∠ACD`, requires that
  one ray lies between two others" needs; subtraction is then the *derived*
  `Magnitude.sub_unique`, not a further assumption.

  Note what this does **not** say: it does not say that an arbitrary sum of two realised angles
  is realised.  It says that in this one configuration the sum happens to be the realised angle
  `∠ACB`.  See `Realised` and audit finding F2. -/
  angle_add : ∀ {A B C D : P}, InteriorAngle A C B D →
    angle A C D + angle D C B = angle A C B
  /-- **[BLOCK C]** A genuine (non-degenerate) angle is not the zero magnitude.  Needed to turn
  `angle_add` into the strict comparison `∠ACD < ∠ACB` that the ledger asks for.  This is also
  the statement that keeps the adjoined zero of `Ang P` outside the realised angles. -/
  angle_ne_zero : ∀ {A B C : P}, ¬ Collinear A B C → angle A B C ≠ 0
  /-- **[BLOCK C]** *Segment construction / transfer* (Hilbert III.1, the book's "abtragen").
  On the ray from `A` through `B` there is exactly one point at any prescribed nonzero
  distance from `A`.

  This is the ledger's "on segment `AB` longer than `BC` there exists a point at distance
  `|BC|` from `A`" — an **existence axiom about the geometry**, deliberately *not* a
  completeness property of `Len P`.  Compare `ContinuityPlane` below, which is the genuinely
  continuity-flavoured assumption and is kept in its own class for that reason. -/
  segment_construction : ∀ {A B : P} (r : Len P), A ≠ B → r ≠ 0 →
    ∃ X : P, (OnRay A B X ∧ dist A X = r) ∧
      ∀ Y : P, OnRay A B Y → dist A Y = r → Y = X

  /-- **[BLOCK C]** *An angle depends only on the two rays at its vertex.*

  `angle A B C' = angle A B C` whenever `C'` lies on the ray `BC` and is not the vertex.

  Hilbert has no need of this, because for him an angle *is* an unordered pair of rays.  Our
  `angle` is a primitive indexed by three points, as the book's own notation `∠ABC` is
  (`not:basic_notation`), and nothing else ties the two readings together.  Invariance in the
  *first* arm follows from this together with `angle_symm`, so the one-sided form suffices.

  Deliberately **not** stated for `C' = B`: `∠ABB` is not the angle of any configuration and
  nothing should be claimed about it.

  Provenance: **found empirically by stage L1** while formalizing
  `latex/02-lines-triangles.tex`.  Without it `thm:equal_base_angles_isosceles`,
  `thm:equal_angles_equilateral` and `prop:two_circles_meet_at_most_twice` cannot be proved:
  every one of them applies SAS to a triangle whose vertex has been moved along an arm.  L1
  demonstrated sufficiency by hypothesising exactly this statement (`Euclid.Gap.AngleRayInvariant`
  in `Triangles.lean`) and deriving the blocked theorems from it, and necessity by a
  field-by-field argument.  It is an addition of ours, not the book's — the book never remarks
  that `∠ABC` is independent of the choice of points along the arms, and uses it constantly. -/
  angle_ray_invariant : ∀ {A B C C' : P}, OnRay B C C' → C' ≠ B →
    angle A B C' = angle A B C

  -- ------------------------------------------------------------------------------------
  -- *** RESERVED. ***  Ledger section 2 (angles) is still to come.
  -- Additional ray/angle-order axioms they force go HERE, each tagged [BLOCK C] with the
  -- werkzeuge.tex line that needs it.  The class was split off precisely so that it can grow
  -- without restructuring anything above or below it.
  -- ------------------------------------------------------------------------------------

/-! ############################################################################
    # BLOCK C (part iii) — CONGRUENCE: SAS IN PLACE OF SUPERPOSITION
    #                      *** OUR ADDITION ***
    ############################################################################ -/

/--
**[BLOCK C]** The side-angle-side congruence criterion, `thm:sas_congruence`, taken as an
**assumption**.

In the book this is a *theorem*, proved by superposition: "wir können die beiden Dreiecke
aufeinander legen" (`werkzeuge.tex:54`).  `rem:superposition_gap` and `DEPENDENCIES.md` G9
flag that step, and rightly: superposition presupposes rigid motions of the plane, which are
not among the book's axioms, are not among Euclid's, and cannot be formalized in this language
at all — there is no group of isometries here, and no way to state "pick the figure up".

We therefore do what Hilbert did and take SAS as an axiom (his III.5).  The alternatives were
weighed and rejected:

* *Model rigid motions.*  Requires a transformation group acting on `P` preserving `dist` and
  `angle`, plus transitivity assumptions strong enough to move any flag to any flag.  That is a
  large amount of extra machinery, it assumes considerably **more** than SAS does, and none of
  it appears in the book.  See DESIGN.md §6.6.
* *Rely on `ax:area_addition` (A1).*  The audit (F3, caveat 1) notes that (A1) — "figures that
  can be made to coincide have the same area" — is the *area* consequence of superposition.
  It gives equality of areas and nothing about sides or angles, so it does not yield SAS.

The book's superposition argument is preserved as the informal justification; what changes is
that it is recorded as an assumption instead of being passed off as a proof.
-/
class CongruencePlane (P : Type u) [NeutralPlane P] [OrderedPlane P] where
  /-- **[BLOCK C]** `thm:sas_congruence`, as an axiom.  Two triangles with two sides and the
  included angle correspondingly equal are correspondingly equal throughout. -/
  sas_congruence : ∀ {A B C A' B' C' : P},
    ¬ Collinear A B C → ¬ Collinear A' B' C' →
    dist A B = dist A' B' → dist A C = dist A' C' →
    angle B A C = angle B' A' C' →
    dist B C = dist B' C' ∧ angle A B C = angle A' B' C' ∧ angle A C B = angle A' C' B'
  /-- **[BLOCK C]** `thm:sss_congruence`, as an axiom, beside SAS.

  In the book this too is a *theorem*, and its proof is **strictly worse** than the SAS one: it
  uses superposition **and reflection in a line** — "ausserdem laesst sich durch Spiegeln
  erreichen, dass `C` und `F` auf derselben Seite liegen" (`werkzeuge.tex:232`, gap G10,
  `rem:sss_superposition_gap`) — together with `prop:two_circles_meet_at_most_twice`.  That is a
  **free-mobility** assumption.  It is not a consequence of SAS on this route, and reflection is
  strictly stronger than the rigid motion SAS needs.

  SSS is load-bearing, so it cannot simply be dropped: `prop:angle_bisection` ->
  `prop:segment_bisection` -> `prop:exterior_angle_greater`, and
  `prop:perpendicular_through_point` -> `prop:adjacent_angles_two_right`, both route through it
  (`REPORT-T3.md` §3.3).

  The alternative — assuming reflection or free mobility outright — was rejected: it is far
  stronger than needed and would re-derive SAS, so it would *increase* the assumption count
  while making it harder to audit.  Taking SSS as an axiom is the smallest deviation and is
  exactly what the book actually assumes.  Consistent with the SAS decision above: we
  axiomatize what the book proves by superposition, because superposition is not formalizable
  without a theory of rigid motions we deliberately do not have.

  **Known possible reduction.**  SSS *is* derivable from SAS classically (Euclid I.8, via
  `thm:isosceles_base_angles`), so this field may be redundant.  DESIGN.md §10 records the
  status; if the derivation is carried out it will be added as a *theorem* beside this field,
  and the field kept, because an axiom shown to be derivable is better documentation than one
  that is merely suspected to be. -/
  sss_congruence : ∀ {A B C A' B' C' : P},
    ¬ Collinear A B C → ¬ Collinear A' B' C' →
    dist A B = dist A' B' → dist B C = dist B' C' → dist C A = dist C' A' →
    angle A B C = angle A' B' C' ∧ angle B C A = angle B' C' A' ∧ angle C A B = angle C' A' B'

/-! ############################################################################
    # BLOCK C (part iv) — ELEMENTARY CONTINUITY
    #                     *** OUR ADDITION, AND THE MOST DELICATE ONE ***
    ############################################################################ -/

/--
**[BLOCK C]** Circle–line and circle–circle intersection.  `rem:intersection_gap`, gap G8.

> "Nothing among the axioms above guarantees that a circle meets a line, or that two circles
> meet, even when a drawing makes it evident that they must. … repairing it requires a
> continuity axiom that would be out of place here."

The book is right that it is a gap and right that repairing it needs a continuity axiom.  The
ledger confirms that the proofs need it from the very first construction.  So it is assumed —
in **its own class**, so that every theorem which consumes continuity says so in its signature.
That is the whole point: the reader should be able to see at a glance which results of this
development rest on an assumption the book explicitly declines to make.

**What this is not.**  It is *elementary* (circle) continuity, not Dedekind completeness of
`Len P`.  `Len P` remains a bare ordered cancellative monoid with no suprema, no cuts and no
Archimedean property — exactly as `AUDIT-A1.md` §2 requires.  The assumption is a geometric
existence statement about circles, and it is strictly weaker than completeness.

**FIX-L23-F8 — THIS CLASS USED TO HAVE FIVE FIELDS; IT NOW HAS TWO.**  A proof-term
reachability sweep over all 436 declarations of all nine modules (AUDIT-L23 §4) found that
three of the five were consumed by **nothing** anywhere in the project.  Since the entire
design rationale of this class is that *"every theorem which consumes continuity says so in its
signature"*, three dead fields inflated the advertised assumption set of every theorem carrying
`[ContinuityPlane P]` by 60% for zero theorems, which defeats the point.  They are removed.
Their statements are preserved, because they *are* worth documenting — but as documentation,
not as assumptions:

* `circle_ray_intersection` — *"a ray issuing from a point strictly inside a circle meets that
  circle"*, stated on a **named ray** so that the betweenness came out with the point.  It was
  already recorded below as **superseded** by `circle_line_two_points` and "retained for
  compatibility"; the sweep shows the compatibility was with nothing.  Removed.  (It is not
  merely unused but *derivable*: given Axiom 1, take the line through `X` and `Z`, apply
  `circle_line_two_points` to get `Btw Y X W` on it, and note that `Z ≠ X` lies on one of the
  two sides of `X`, so one of `Y`, `W` lies on the ray `XZ`.  Nothing needs this, so it is
  recorded rather than proved.)
* `circle_circle_intersection` — *"two circles meet if one carries a point inside and a point
  outside the other"*.  Subsumed by `circle_circle_two_points` below, which has the same
  hypotheses and a strictly stronger conclusion.  Removed — and this one was the worst case:
  dead **and** false in the only inhabited model the project has
  (`Model.ruler_refutes_circle_circle`), i.e. guarded by nothing but the vacuous `Empty`
  instance, which is the exact shape of the AUDIT-L1 F-1 defect.  Deleting it halves the number
  of fields in this development that no inhabited model satisfies, from two to one.  (That is a
  reduction in *unguarded* surface, not evidence of consistency: `EuclidPlane` still has no
  instance at all, so everything here remains conditional on the paper argument of DESIGN.md
  §4.4.)
* `circle_secant` — kept as a statement, in the *"documented, NOT ASSUMED"* `def … : Prop`
  form this project already uses for `ParallelPostulate`, `DiagonalDivides` and their kin.  See
  `CircleSecant` immediately below.  It was added to this class specifically for part 2 of
  `thm:thales`, which is now proved a different way (lay off and compare — consuming *less*),
  and so has no consumer.  Because circle geometry proper is still ahead of the formalization,
  the statement is the one of the three most likely to be wanted again; a future theorem that
  needs it takes `CircleSecant P` as an explicit hypothesis, which is *better* auditing than a
  class field, not worse.

`Model.lean`'s regression guards `ruler_circle_ray_intersection` and `ruler_circle_secant`
survive the removal unchanged: they are free-standing theorems about `Circle Int`, not instance
fields, and they remain worth keeping — `ruler_circle_ray_intersection` in particular still
exercises the `X = B` disjunct of `OnRay` whose absence once made the base inconsistent.
-/
class ContinuityPlane (P : Type u) [NeutralPlane P] [OrderedPlane P] where
  /-- **[BLOCK C]** *Line–circle continuity*, Hilbert's elementary form.  A line through a point
  strictly inside a circle meets it in **two** points, with the interior point between them.

  Nine appeals in `03-angles.tex` need circle intersection (`REPORT-T3.md` §2.3); this is the
  line half.  It is what `prop:perpendicular_through_point` uses at `03:234` — "the circle `M`
  meets the line `g` through its own center, in two points" — and that instance is immediate,
  because the center is always strictly inside (`Euclid.inside_center`).

  `Btw Y X Z` carries the whole conclusion: `Y ≠ Z` and `Y, Z ≠ X` from `btw_ne`, and the two
  points lie on opposite sides of `X`.

  This field does not mention `OnRay`.  It **superseded** the former field
  `circle_ray_intersection`, which FIX-L23-F8 has since removed as dead; see the class
  doc-comment.  (The `OnRay` defect that once made `circle_ray_intersection` unsatisfiable —
  DESIGN.md §0, AUDIT-L1 F-1 — was repaired long before; see `FIXLOG-INCONSISTENCY.md`, and
  `Model.ruler_circle_ray_intersection`, which is retained as the regression guard for it.) -/
  circle_line_two_points : ∀ (K : Circle P) (l : Line P) {X : P}, On X l → K.Inside X →
    ∃ Y Z : P, On Y l ∧ On Z l ∧ K.Mem Y ∧ K.Mem Z ∧ Btw Y X Z
  /-- **[BLOCK C]** *Circle–circle continuity*, Hilbert's elementary form.  If one circle
  carries a point strictly inside and a point strictly outside another, the two meet in **two**
  points, **one on each side of the line through the centers**.

  This is the circle half of the nine appeals, and the two-point/opposite-sides conclusion is
  what the constructions actually need: `prop:angle_bisection` (`03:131`) needs a *second*
  common point besides the given one, and `prop:segment_bisection` (`03:171`) and
  `prop:perpendicular_through_point` (`03:244`) need the two intersection points to straddle
  the center line, since the line joining them is the bisector or the perpendicular.

  The two *strict* hypotheses are what exclude tangency: in the tangent configurations the
  extreme point of one circle lies exactly *on* the other, so neither "strictly inside" nor
  "strictly outside" is available, and the axiom says nothing.  That is deliberate — the book
  never needs the tangent case, and asserting two points there would be false. -/
  circle_circle_two_points : ∀ (K K' : Circle P) (l : Line P),
    On K.center l → On K'.center l →
    (∃ X : P, K'.Mem X ∧ K.Inside X) → (∃ Y : P, K'.Mem Y ∧ K.Outside Y) →
    ∃ Z W Q : P, K.Mem Z ∧ K'.Mem Z ∧ K.Mem W ∧ K'.Mem W ∧
      ¬ On Z l ∧ ¬ On W l ∧ On Q l ∧ Btw Z Q W

/--
**`circle_secant` — DOCUMENTED, NOT ASSUMED.**  FIX-L23-F8.

*Secant.*  A line through a point `C` **on** a circle and a point `X` strictly **inside** it
meets the circle again, on the far side of `X`.

This was a *field* of `ContinuityPlane` until FIX-L23-F8.  It was added to the class for one
consumer — part 2 of `thm:thales`, which the book proves by producing the *second* intersection
`E` of the line `AC` with the circle `K` (gap ledger §4 item 2) — and that consumer is gone:
`Euclid/Pythagoras.lean` proves the second direction of Thales by laying off and comparing
instead, which consumes strictly less (no continuity field at all).  A proof-term sweep over
the whole project (AUDIT-L23 §4) confirms **zero** consumers.

It is preserved here, in the *"documented, NOT ASSUMED"* form the project already uses for
`ParallelPostulate` and the `Divides` producers, rather than deleted outright: circle geometry
proper is still ahead of the formalization, and this is the exact statement such work would
want.  Taking it as an **explicit hypothesis** at the one or two theorems that turn out to need
it is strictly better auditing than a class field every `[ContinuityPlane P]` signature drags
along invisibly.  As a `def` it is a *definition*, not an assumption: nothing in the
development is conditional on it, and `#print axioms` is unaffected.

Stating the conclusion as `Btw C X E` delivers three things at once: `E ≠ C` and `E ≠ X` from
`btw_ne`, and collinearity from `btw_collinear`, so no separate clauses are needed.

**Chosen for weakness.**  What this statement deliberately does **not** give:
* it does **not** say a line meets a circle in *at most* two points.  Nothing in the ledger
  needs at-most-two — U-5 is uniqueness of *segment transfer*, a different fact, and that is
  `OrderedPlane.segment_construction`.  So at-most-two is not assumed;
* it does **not** give Dedekind completeness, or any completeness, of `Len P`.  `Len P` remains
  a bare ordered cancellative monoid: no suprema, no cuts, no Archimedean property;
* it does **not** give the tangent case, or any statement about lines that miss the interior;
* it does **not** give circle–circle intersection, which is `circle_circle_two_points`.

It is Hilbert-style *elementary* circle continuity, restricted to the one configuration the
book actually uses.

`Model.ruler_circle_secant` proves it of the inhabited ruler `ℤ`, so it is not vacuous and not
self-contradictory.  **Read that for exactly what it says**: the ruler models the *order/metric*
fragment only, it is not a model of `EuclidPlane` (it has no non-collinear triple), and nothing
in this project exhibits a model of `EuclidPlane` at all — see `Euclid/Model.lean` and DESIGN.md
§4.4.  A future consumer of `CircleSecant` inherits that open consistency question along with
everything else carrying `[EuclidPlane P]`.
-/
def CircleSecant (P : Type u) [NeutralPlane P] : Prop :=
  ∀ (K : Circle P) {C X : P}, K.Mem C → K.Inside X → C ≠ X → ∃ E : P, K.Mem E ∧ Btw C X E

/-! ############################################################################
    # BLOCK A — THE AXIOMS OF THE BOOK
    #
    # One field per book axiom.  Euclid's five, plus the author's sixth, exactly
    # as enumerated in `rem:magnitudes_are_ours`:
    #   ax:line_through_two_points, ax:line_infinite, ax:circle_existence,
    #   ax:right_angles_equal, ax:parallel_postulate  (Euclid's)
    #   ax:three_noncollinear_points                  (the author's sixth)
    #
    # NOTHING ELSE BELONGS IN THIS CLASS.
    ############################################################################ -/

/--
**The book's six axioms, and nothing else.**

Layered on top of `NeutralPlane` (which carries the primitives, Block C and (M7)/(M8)) by an
instance parameter rather than by `extends`, so that the Block A / Block C boundary is visible
in the signature of every theorem: `[NeutralPlane P] [EuclidPlane P]`.

The class has **five** fields, not six.  `ax:circle_existence` is absent on purpose — it is a
*theorem* in `Basic.lean`; see the block comment at the end of this class.
-/
class EuclidPlane (P : Type u) [NeutralPlane P] where
  /-- **[BLOCK A] Axiom 1, `ax:line_through_two_points`.**

  > "For any two distinct *points* there is exactly one *line* containing both of them." -/
  line_through_two_points : ∀ {A B : P}, A ≠ B →
    ∃ l : Line P, (On A l ∧ On B l) ∧ ∀ m : Line P, On A m → On B m → m = l

  /-- **[BLOCK A] Axiom 2, `ax:line_infinite`.**

  > "Every *line* is infinitely long."

  The book itself supplies the reading: "A segment therefore always has finite length ... A
  line is *infinitely long* if it is *longer than every segment*."  So: given any segment `AB`
  with both endpoints on `l`, the line `l` carries a point `C` with `|AC| > |AB|`.
  (The equivalent phrasing "a segment can always be extended" is the BLOCK C field
  `btw_extend`; the book offers both as the same axiom, we keep them apart because one is
  metric and one is ordinal.) -/
  line_infinite : ∀ (l : Line P) (A B : P), On A l → On B l →
    ∃ C : P, On C l ∧ dist A B < dist A C

  /-- **[BLOCK A] Axiom 4, `ax:right_angles_equal`.**

  > "All right angles are equal."

  Note that this axiom cannot be stated without BLOCK C: `IsRight` unfolds to a statement
  about betweenness, because `def:right_angle` is given in terms of `def:adjacent_angle`.
  Note also `rem:right_angles_exist`: this axiom says nothing until right angles are known to
  exist, which happens only at `prop:perpendicular_through_point`. -/
  right_angles_equal : ∀ {A B C A' B' C' : P},
    IsRight A B C → IsRight A' B' C' → angle A B C = angle A' B' C'

  /-- **[BLOCK A] Axiom 5, `ax:parallel_postulate`.**

  > "Let `g` and `h` be lines and let `i` be a line that meets `g` and `h`.  If the two
  > interior angles on one side of `i` are together less than two right angles, then `g` and
  > `h` meet."

  Unfolding `def:interior_angles_same_side`: `i` meets `g` at `p` and `h` at `q` with `p ≠ q`;
  a point `a` on `g` and a point `b` on `h`, both off `i` and on the *same side* of `i`, pick
  out the two interior angles `∠a p q` and `∠b q p` on that side.

  Two things are deliberate:
  * The comparison is with `ρ + ρ` for a *given* right-angle magnitude `ρ`, not with an assumed
    constant.  By `rem:right_angles_exist` the phrase "two right angles" denotes nothing until
    a right angle exists; by Axiom 4 it denotes something unique once one does.  So the axiom
    is hypothetical in `ρ`, which is exactly the book's situation.
  * The conclusion is only that `g` and `h` **meet**, with no claim about *on which side*.
    `rem:parallel_postulate_side` records that the book deliberately drops Euclid's stronger
    "on that side", and that the stronger form must not be assumed. -/
  parallel_postulate : ∀ {g h i : Line P} {p q a b : P} {ρ : Ang P},
    RightValue ρ →
    On p g → On p i → On q h → On q i → p ≠ q →
    On a g → On b h → SameSide i a b →
    angle a p q + angle b q p < ρ + ρ →
    Meet g h

  /-- **[BLOCK A] Axiom 6 (the author's), `ax:three_noncollinear_points`.**

  > "There exist at least three points that do not lie on the same line."

  "Three points" is read, as usual in mathematical German and English, as *three distinct*
  points.  The distinctness is not decorative: without it the axiom is satisfied by a single
  point in a plane with no lines at all, and the whole development is vacuous.  This is
  recorded as a reading of the book, not as a further assumption. -/
  three_noncollinear_points : ∃ A B C : P,
    A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ¬ Collinear A B C

  /- **[BLOCK A] Axiom 3, `ax:circle_existence`.**

     > "For every *point* and every *positive radius* there is a *circle* with that radius and
     > that point as its *center*."

     This axiom has **no field**, and that is not an omission.  In the book a circle is a
     *defined* notion (`def:circle`: the set of points at a given distance from a given
     point), and our representation of `Circle` as a center-radius pair makes the axiom's
     content — that such an object exists for every center and every positive radius —
     literally the structure's constructor.  It is therefore *proved*, not assumed, in
     `Basic.lean` as `circle_existence`, and its corollary `cor:circle_through_point` is
     proved there too.  Assuming it as well would be assuming something we can prove, which
     would defeat the point of counting assumptions.

     If a later stage adds a continuity axiom for circle-line / circle-circle intersection
     (`rem:intersection_gap`, gap G8), *that* is the real content the book wanted here, and
     it goes in BLOCK C, not here, because the book does not state it. -/

/-! ############################################################################
    # BLOCK B (part ii) — AREAS
    #
    #   `ax:area_addition`.  NOT IN THE GERMAN ORIGINAL.
    #   Kept in a SEPARATE class from `EuclidPlane` on purpose: a theorem's
    #   signature then shows whether it consumes area reasoning.  `thm:pythagoras`
    #   will read `[EuclidAreaPlane P]`; `thm:isosceles_base_angles` will read
    #   `[EuclidPlane P]`, and an auditor can see at a glance that the isosceles
    #   theorem does not depend on the translator's area additions.
    #
    #   PROVISIONAL.  The book's area arguments (werkzeuge.tex:612-855) have not
    #   been translated yet.  Only the instances of (A1) and (A2) that are
    #   certainly needed are stated; the rest is deferred.  See DESIGN.md.
    ############################################################################ -/

/--
**[BLOCK B]** `ax:area_addition`.  Areas of rectilinear figures.

> (A1) Figures that can be made to coincide have the same area.
> (A2) If a figure is divided into finitely many pieces that do not overlap, its area is the
> sum of the areas of the pieces.

Since no general notion of "rectilinear figure" is available yet, this class states (A1) and
(A2) for the two shapes the book's proofs actually use: the triangle, and the square on a
segment (`\sq{AB}` of `not:basic_notation`).  A later stage will extend it.

**FIX-FINAL-1 (MAJOR).**  This class originally had **eight** fields: `Area`, `[areaMag]`,
`triArea`, `sqArea`, `triArea_congr`, `triArea_rotate`, `triArea_swap`, `triArea_split`.
L3's `Euclid/Area.lean` superseded the triangle-only route with the
general `FigurePlane` class (`farea`, `farea_congr`, `farea_divides`) plus the bridge
`farea_triangle : farea [A,B,C] = triArea A B C`, and three of the fields died as a result:

* `triArea_congr` and `triArea_split` — **deleted**.  Zero consumers anywhere in the project
  (verified independently of the audit: `grep -rn` for each name outside this declaration site
  and the `export` line returns nothing; and, using the methodology `lean/tools/README.md`
  documents — matching `.thmInfo` explicitly against the Lean 4.31 `ConstantInfo.value?` gotcha,
  self-tested to confirm the closure reaches into proof bodies and not just types — a
  module-scoped sweep of all 423 non-internal declarations across all nine `Euclid.*` modules
  found **zero** transitive consumers of either field).  `triArea_congr` is in fact
  *re-derived*, not used: `Area.lean`'s `triArea_congr_of_farea` proves the identical statement
  from `FigurePlane.farea_congr` + `farea_triangle`, without ever invoking this field. This is
  exactly the `ContinuityPlane` 5→2 defect class (FIX-L23-F8): a dead axiom field inflates the
  advertised assumption set of every `[EuclidAreaPlane P]` signature for zero theorems, and here
  it is worse, since neither field was even disclosed as superseded.
* `sqArea` — **deleted**.  Already documented elsewhere as vestigial (`Pythagoras.lean`,
  `REPORT-L3.md` §8) — it has no defining axiom, so no theorem about it was ever provable, and
  the notation `⟨AB⟩²` is instead the independently-defined `sqAreaOf` (`Pythagoras.lean`), which
  does not go through this field.  `REPORT-L3.md` §9 proposed as the fallback, if deletion ever
  proved impossible, a defining axiom `Square A B C D → farea [A,B,C,D] = sqArea (dist A B)`
  retiring `sqAreaOf`; deletion worked cleanly (green build, see `FIXLOG-FINAL-LEAN.md`), so
  that alternative — which would have *added* an axiom — was not needed and was not taken.

`triArea`, `triArea_rotate` and `triArea_swap` are **live** (`triArea` is the LHS of the
`farea_triangle` bridge and is consumed directly by `Pythagoras.lean`; `triArea_rotate`/
`triArea_swap` are consumed by area-relabelling arguments there) and are kept exactly as before
— nothing about them changed.  The class now has **five** fields (`Area`, `[areaMag]`,
`triArea`, `triArea_rotate`, `triArea_swap`), down from eight; see `DESIGN.md` §11 item 3b for
the assumption-inventory record, in the same form as the `ContinuityPlane` 5→2 entry.
-/
class EuclidAreaPlane (P : Type u) [NeutralPlane P] [EuclidPlane P] where
  /-- Areas are a third kind of magnitude, disjoint from lengths and angles. -/
  Area : Type u
  /-- [BLOCK B] Areas form a magnitude (`ax:area_addition`, first sentence). -/
  [areaMag : Magnitude Area]
  /-- The area of the triangle `ABC`. -/
  triArea : P → P → P → Area
  /-- [BLOCK B] The area of a triangle does not depend on how its vertices are listed
  (cyclic shift). -/
  triArea_rotate : ∀ A B C : P, triArea A B C = triArea B C A
  /-- [BLOCK B] The area of a triangle does not depend on how its vertices are listed
  (transposition). -/
  triArea_swap : ∀ A B C : P, triArea A B C = triArea A C B

  -- ----------------------------------------------------------------------------------
  -- *** RESERVED (later stage). ***  Parallelograms, rectangles and squares as figures,
  -- their decompositions, and the (A2) instances that `prop:parallelograms_same_base_equal_area`,
  -- `thm:triangles_same_base_equal_area` and `thm:pythagoras` need.  Nothing is stated here
  -- yet because `04-thales-pythagoras.tex` does not exist yet and guessing the exact shape
  -- would mean assuming more than the book does.
  -- ----------------------------------------------------------------------------------

/-- The type of areas of the plane `P`. -/
abbrev Area (P : Type u) [NeutralPlane P] [EuclidPlane P] [E : EuclidAreaPlane P] : Type u := E.Area

instance instMagnitudeArea (P : Type u) [NeutralPlane P] [EuclidPlane P] [E : EuclidAreaPlane P] :
    Magnitude (Area P) := E.areaMag

export EuclidAreaPlane (triArea)

end Euclid
