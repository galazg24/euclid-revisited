# DESIGN — the Lean 4 formalization of the book

Stage **L0** (Lean architect).  Owns `lean/`.  This document is binding for every later
formalization stage: if you need to deviate from it, say so in your report and update this file
in the same commit.

Companion documents, in `latex/`:

* `01-axioms.tex` — the English edition of the book's axiom chapter.  **The source of truth for
  what the axioms say.**
* `GLOSSARY.md` — binding English terminology and the `\label` convention.
* `DEPENDENCIES.md` — §3 (unstated prerequisites), §4 (reserved labels — the work plan below is
  keyed to it), §7 (the 23 errors and gaps found in the original).
* `AUDIT-A1.md` — the conservativity audit of the axiom chapter (findings F1–F18).
* `REPORT-T4.md` — the gap ledger and area inventory for the Thales/Pythagoras chapter.

---

## 0. RESOLVED DEFECT — `OnRay` was wrong, the axiom base was PROVABLY INCONSISTENT

**Status: FIXED.  History preserved because the failure is instructive.  Full repair record:
`lean/FIXLOG-INCONSISTENCY.md`; independent discovery of the `False` proof: `AUDIT-L1.md` §2.**

`Euclid/Axioms.lean` originally defined

```lean
def OnRay (A B X : P) : Prop := X = A ∨ Btw A X B ∨ Btw A B X      -- WRONG (historical)
```

`B` itself was **not** on the ray `AB`: `X = B` makes the second and third disjuncts
`Btw A B B`, which `btw_ne` forbids, and the first disjunct needs `A = B`.  So `OnRay A B B`
was **false**.  The standard ray is `{A} ∪ {B} ∪ {X | Btw A X B} ∪ {X | Btw A B X}`; the
`X = B` case had been dropped.  The applied fix is the one-disjunct repair:

```lean
def OnRay (A B X : P) : Prop := X = A ∨ X = B ∨ Btw A X B ∨ Btw A B X   -- CURRENT
```

### How bad it was — `False` WAS derived, in eight lines

An earlier revision of this section said "in principle `False` is derivable … Nothing has
derived it."  **Both halves of that sentence became false**: the independent audit of stage L1
(`AUDIT-L1.md` §2) exhibited an eight-line proof of

```
theorem boom (P) [NeutralPlane P] [OrderedPlane P] [EuclidPlane P] : False
```

that compiled against the tree — take two distinct points (`EuclidPlane` supplies them), apply
`OrderedPlane.segment_construction` at `r = dist A B`, and refute all three disjuncts of the
broken ray (`X = A` gives `0 = |AB| ≠ 0`; `Btw A X B` gives `|AX| < |AB|`; `Btw A B X` gives
`|AB| < |AX|`).  The proof reported "**does not depend on any axioms**" under `#print axioms`.

The same revision also said "Nothing else in the development is affected".  That was true of
the *definition* and dangerously misleading about the *consequence*: the inconsistency arises
from combining `OrderedPlane` with `EuclidPlane`, so **every theorem in the project carrying
both instance arguments was vacuously true** — including the two headline theorems of stage
L1, `equal_base_angles_isosceles` (`Triangles.lean`) and `equal_angles_equilateral`.  Until the
fix, they proved nothing.  (They are now proved against the repaired base; their proofs needed
a one-case repair each, no statement was weakened.)

### Why it survived a green build — and what actually guards against it now

The defect was *known and documented here* while the tree stayed 100% green, because none of
§4.2's safeguards can see an inconsistent **class**: `#print axioms` reports nothing (a class
field is a hypothesis, not an `axiom`), and the non-vacuity smoke tests are conditional on the
same classes, so an inconsistent set satisfies them too.  See the corrected §4.2.  The one
mechanism that can catch this bug class is an **instance**, and one now exists:
`Euclid/Model.lean` builds the "ruler" model `ℤ` of `NeutralPlane + OrderedPlane +
CongruencePlane`, in which `segment_construction` is discharged with a real witness.  If the
`X = B` disjunct is ever dropped again, that instance stops compiling and `lake build` goes
red.  (Verified experimentally during the repair: re-breaking `OnRay` reddens `Order.lean`,
`Triangles.lean` *and* `Model.lean`.)

Also repaired at the same time, for the same root cause:
`ContinuityPlane.circle_ray_intersection` was unsatisfiable the same way (the ray missed its
own defining point, so a ray from an interior point could not meet the circle *at* the
defining point when that was the intersection).  With the fixed `OnRay` its intended reading
is restored.  `ContinuityPlane` still has **no inhabited model** in the repository — see
§4.4 — so its fields remain guarded only by the paper argument.

---

## 1. Why zero external dependencies

The project imports **nothing**: no Mathlib, no Batteries, no `aesop`.  `lakefile.toml` has no
`[[require]]` section.

The reason is not purity, it is auditability.  This is a *synthetic axiomatic* development.
Euclid compares and adds magnitudes; he never measures them, and the book is emphatic about it
(`GLOSSARY.md` §7: "Equations between lengths and between angles are **symbolic**… Never
silently introduce degrees, real numbers, or coordinates"; the straightedge "carries no scale…
this distinction is mathematically load-bearing").  An `import Mathlib` would put `Real`, a
complete ordered field, Mathlib's `EuclideanGeometry`, and several thousand `simp` lemmas into
scope.  After that, no reader can tell by inspection which assumptions a given proof consumed.
With zero imports, the assumptions in `Euclid/Axioms.lean` are demonstrably the only ones in
play, and the check is mechanical (§4 below).

The price is paid in `Euclid/Prelude.lean`: 80 lines that re-supply `by_contra`, `not_not` and
four other pieces of classical glue.  That file is deliberately tiny and must stay tiny —
everything in it is trusted surface an auditor has to read.  `push_neg`, `linarith` and `ring`
are not re-implemented and are not needed: there is no ring here, only an ordered cancellative
commutative monoid, and its handful of facts are proved once in `Magnitude` and reused.

---

## 2. Representation

### 2.1 Points, lines, incidence

```lean
class NeutralPlane (P : Type u) where
  Line : Type u
  On   : P → Line → Prop
  ...
```

The **point type is the class parameter**; lines are a *field*, so a plane is `[NeutralPlane P]`
and its lines are `Line P`.  Incidence `On A l` is a primitive relation, exactly as
`def:primitive_notions` demands ("Points and lines, together with the relation 'the point `A`
lies on the line `g`'").

A line is **not** a set of points.  If it were, `On A l` would be `A ∈ l` and lines would
inherit extensionality for free — which is an assumption the book does not make and does not
need.  Keeping `Line` abstract means `ax:line_through_two_points` carries the whole force of
"exactly one line", and no other identification of lines can sneak in.

### 2.2 Distance and angle

```lean
  dist  : P → P → Len
  angle : P → P → P → Ang
```

Both primitive, both landing in *magnitude* types, never in `ℝ` (§3).  `dist A B` is the book's
`|AB|`, which is by `not:basic_notation` the same thing as the length of the segment `AB`; so
segments do not need to be objects at all in order to have lengths.  `angle A B C` is the book's
`∠ABC`, "the angle at `B`".  The book actually takes angles *between two lines*; indexing by
three points is the book's own notation and is strictly more informative, since it records which
half-lines are meant — which is what `def:adjacent_angle` needs.

One convention the book never states but uses everywhere is forced by the notation itself and is
recorded as an assumption: `angle A B C = angle C B A` (`angle_symm`, Block C).

### 2.3 Segments and circles

Neither is a primitive.

* A **segment** is not an object; `OnSeg A X B` ("`X` lies on the segment `AB`") is a predicate,
  defined from betweenness as `X = A ∨ X = B ∨ Btw A X B`.  The degenerate case `A = B`
  permitted by `def:segment` and `not:basic_notation` falls out.
* A **circle** is a `structure` with a `center`, a `radius : Len P` and a proof that the radius
  is nonzero.  `def:circle` says a circle is determined by exactly those two data, so nothing is
  lost, and the representation has the pleasant effect of turning `ax:circle_existence` into the
  structure constructor.  See §4.3.

### 2.4 Congruence

The book has **no congruence primitive**.  "Correspondingly equal" (`entsprechend gleich`,
`GLOSSARY.md` §3) means: corresponding sides equal *in length* and corresponding angles *equal*.
So congruence is a conjunction of `dist`- and `angle`-equations and needs no new primitive:

```lean
-- planned, Euclid/Triangles.lean
def CongruentTriangles (A B C A' B' C' : P) : Prop :=
  dist A B = dist A' B' ∧ dist B C = dist B' C' ∧ dist C A = dist C' A' ∧
  angle A B C = angle A' B' C' ∧ angle B C A = angle B' C' A' ∧ angle C A B = angle C' A' B'
```

This is deliberate.  It keeps segment congruence and angle congruence out of the primitive
signature (Hilbert needs them because he has no magnitudes; the book *does* have magnitudes) and
it means `thm:sas_congruence` is a statement about `dist` and `angle`, not about an opaque
relation.  See §7 for the consequence: SAS is proved in the book *by superposition* and will have
to become an explicit assumption.

### 2.5 Betweenness, rays and sides

`Btw : P → P → P → Prop` is the **one primitive we add** that the book does not have.  It is
strict (the three points are pairwise distinct).  Everything else in this area is *defined*, not
primitive:

```lean
def OnRay (A B X : P) : Prop := X = A ∨ X = B ∨ Btw A X B ∨ Btw A B X
def SameSide (l : Line P) (A B : P) : Prop :=
  ¬ On A l ∧ ¬ On B l ∧ ¬ ∃ X, On X l ∧ Btw A X B
def InteriorAngle (A C B D : P) : Prop :=          -- D is inside the angle ∠ACB
  (∀ l, On C l → On A l → SameSide l D B) ∧ (∀ m, On C m → On B m → SameSide m D A)
```

so that the single axiom `two_sides` is the *only* assumption about sides of a line, and
crossbar the only one about angle interiors.  Fewer primitives, fewer axioms, one thing to
audit.

`OnRay` also discharges audit finding **F5**: `def:adjacent_angle` and
`def:interior_angles_same_side` use "half-line" and "side of a line" without defining either,
and `GLOSSARY.md:88` fixes the English word as *ray*.  Both are defined here, from `Btw` alone.

Audit finding **F4** — `def:primitive_notions` mis-states the angle primitive as "the angle
between two lines that meet", which does not denote, since two meeting lines determine four
angles — needs **no change on the Lean side**: `angle A B C` is already the ray version, the
angle at `B` between ray `BA` and ray `BC`.  F4 is a defect of the LaTeX only.

---

## 3. Magnitudes without ℝ — the crux

Euclid compares and adds magnitudes; he never measures them.  The book says so repeatedly and
the translator's `ax:magnitude_arithmetic` is the first place where what may be *done* with them
is written down.  We take that axiom literally and assume nothing else.

`AUDIT-A1.md` §2 gives the binding specification, and this is what `Magnitude` implements:

> per kind, a **totally ordered, cancellative, commutative semigroup with subtraction of smaller
> from larger** — the positive cone of a naturally-ordered commutative monoid.

We formalize the *monoid* and identify the positive cone as `{x | x ≠ 0}` (`zero_lt` makes it
the strictly positive part).  That is equivalent and avoids a second class; see "the one
addition beyond the book" below for why the adjoined zero is conservative.

```lean
class Magnitude (M : Type u) extends Add M, LT M where
  zero                 : M
  add_assoc            : ∀ x y z, (x + y) + z = x + (y + z)     -- (M3)
  add_comm             : ∀ x y,   x + y = y + x                 -- (M3)
  zero_add             : ∀ x,     zero + x = x
  lt_trans             : ∀ {x y z}, x < y → y < z → x < z       -- (M2)
  lt_irrefl            : ∀ x, ¬ (x < x)                         -- (M1)
  lt_trichotomy        : ∀ x y, x < y ∨ x = y ∨ y < x           -- (M1)
  add_lt_add_iff_right : ∀ x y z, (x + z < y + z) ↔ (x < y)     -- (M4)
  sub_exists           : ∀ {x y}, x < y → ∃ z, x + z = y        -- (M5)
  zero_lt              : ∀ x, x ≠ zero → zero < x
```

In one line: **a linearly ordered, cancellative, commutative monoid with least element `0`, in
which subtraction exists whenever the order permits it.**  Lengths, angles and areas are three
*separate* instances of this class, on three *different* carrier types (`Len P`, `Ang P`,
`Area P`).  They can therefore never be accidentally mixed — adding a length to an angle is a
type error, which is exactly the discipline the book keeps informally.

### What is *derived*, not assumed

The book states these; we prove them, so they are not part of the trusted base:

| Book | Lean | Status |
|---|---|---|
| (M4) "consequently `x+z = y+z` implies `x = y`" | `Magnitude.add_right_cancel` | proved from (M1)+(M4) |
| (M5) "there is **exactly one** `z`" | `Magnitude.sub_unique` | proved from cancellation |
| (M5) "a magnitude is greater than any part of it" | `Magnitude.lt_add_of_ne_zero` | proved from `zero_lt` + (M4) |
| (M6) "`2·x` for `x+x`" | `Magnitude.two` | a *definition*, not an assumption |
| (M1) "**exactly** one of `<`, `=`, `>`" | `lt_trichotomy` + `lt_irrefl` + `lt_trans` | asymmetry proved |

### What is emphatically **NOT** assumed

* **No multiplication, no division, no scalar action, no ring, no field.**  `\sq{AB}` (the area
  of the square on `AB`) is a *function* `sqArea : Len P → Area P`, not a product.  The book
  insists on this ("it is **not** a product until `def:area_numeric`").
* **No Archimedean property.**  Never used by the book; adding it would import content Euclid's
  Elements have only via Eudoxus, and none of the results in scope need it.
* **No completeness / least-upper-bound property.**  This is the assumption that would silently
  hand us circle–line intersection, which the book explicitly does *not* have
  (`rem:intersection_gap`, gap G8).  Assuming it would repair a gap the book has, and would make
  our formalization dishonest about what the book proves.
* **No divisibility (no "halving") as an axiom.**  The book *proves* segment and angle bisection
  (`prop:segment_bisection`, `prop:angle_bisection`) by construction, so a magnitude axiom
  granting halves would make those propositions vacuous.
* **No embedding into `ℝ`, no metric, no coordinates, no degrees.**
* **No triangle inequality on `dist` as an axiom.**  It is a theorem in Euclidean geometry
  (Elements I.20) and must be proved, not assumed.  Only (M8) — `Btw A B C → |AB| + |BC| = |AC|`
  — is assumed, which is the *degenerate* case and is what the book actually uses.

### Angles: the algebra and the realisability layer are separate (audit F2 — MAJOR)

`AUDIT-A1.md` F2 is the single most consequential item for this design.  Clause (M3) of
`ax:magnitude_arithmetic` says two magnitudes of the same kind may be added "giving a magnitude
**of that kind**".  Read naively for angles, that says the sum of two angles is an angle — and
that **strengthens the book**.  The author reasons *from* the boundedness of angles
(`werkzeuge.tex:341`: "Deshalb kann β als Winkel nicht existieren" — "therefore β cannot exist
as an angle"), whereas closure under unbounded repetition makes eight, sixteen, … right angles
into angles.

The design keeps two layers strictly apart:

| | |
|---|---|
| **the algebra** | `Ang P` is an abstract `Magnitude`.  Sums always exist *in the algebra*.  `ρ + ρ` ("two right angles") is a perfectly good element of `Ang P`. |
| **realisability** | `def Realised (ρ : Ang P) : Prop := ∃ A B C, angle A B C = ρ`.  A *definition*, derived from the primitive `angle`; it costs nothing in the assumption count. |

**No axiom of this development closes `Realised` under addition**, and none asserts that `ρ + ρ`
is realised.  So "two right angles" and "four right angles" are legitimate *magnitudes* that need
not be *angles* — exactly the book's position, and it lets `werkzeuge.tex:341`-style arguments be
formalized instead of contradicted.

The **complete** stock of closure facts about `Realised` in the development is three lemmas in
`Basic.lean`: `realised_angle` (an angle at a vertex is realised), `realised_of_rightValue`, and
`realised_add_of_interior` (a sum is realised *when a configuration realises it* — when one ray
lies in the interior of the angle spanned by the other two).  **Adding a general
`Realised x → Realised y → Realised (x + y)` would break the development's fidelity and must be
refused.**  This is a standing instruction to every later stage.

#### How large must the angle magnitude type be? Exactly `4R`.

`REPORT-T3.md` §4 answers this in both directions, and both answers confirm the split.

* **Lower bound: the algebra must reach `4R`.**  `prop:four_angles_four_right` *states* a sum
  equal to four right angles, and the side-reduction step of
  `prop:same_side_interior_two_right_implies_parallel` forms `4R` and subtracts `2R`.  Both are
  hard dependencies, so `Ang P` must contain `R + R + R + R`.  It does — `Magnitude` is closed
  under addition unconditionally.  **Nothing needs `8R` or beyond**, and nothing needs
  order-completeness or divisibility past (M1)–(M6).  `Euclid.two_lt_four_angle` in
  `Order.lean` checks that `2ρ < 4ρ` really is available.
* **Upper bound: none — nothing needs angles to be *bounded*.**  The one site that reasons
  *from* boundedness in the German (`werkzeuge.tex:341`) does not do so in the English:
  `prop:straight_angle_forces_equal_lines` runs entirely inside the magnitude algebra and uses
  only **positivity of `β`**, which is `OrderedPlane.angle_ne_zero`, via "the whole is greater
  than the part".

So `2R` and `4R` must exist as *magnitudes* and need not be *angles* — precisely what the
realisability split delivers.  No change was required.

### Totality of the order — assumed, reluctantly

`lt_trichotomy` makes the order **total**.  Could it be avoided?  No.  `ax:magnitude_arithmetic`
(M1) states it verbatim ("Any two magnitudes `x`, `y` of the same kind satisfy exactly one of
`x<y`, `x=y`, `x>y`"), and the book's proofs use it directly: `prop:exterior_angle_greater` and
`thm:equal_base_angles_isosceles` are trichotomy arguments, and the parallel postulate itself
compares an angle sum with two right angles.  It stays, and it is the strongest single
assumption in Block B.

### The one addition beyond the book: a zero for angles and areas

`Magnitude` has a least element `0`.  For lengths the book demands it — (M7): `|AB| = 0` iff
`A = B`.  For **angles and areas the book has no zero**, and giving them one is our addition.

It is conservative: adjoining a least absorbing-free element to a positive ordered cancellative
commutative semigroup is a standard, structure-preserving completion, and since no axiom and no
theorem in the development ever asserts that a *geometric* angle or area equals `0`, nothing can
be derived about the non-zero elements that could not be derived without it.  It is flagged in
the class doc-comment.  If a later audit objects, the fix is mechanical: split `Magnitude` into
`Magnitude` (positive, no zero, with `lt_add : x < x + z` assumed instead of derived) and
`Magnitude₀ extends Magnitude` (with zero), and use the former for `Ang` and `Area`.  This is
recorded as the intended remedy so nobody has to redesign under time pressure.

---

## 4. `axiom` vs `class`: the decision, and the consistency question

### 4.1 The decision

**No `axiom` command occurs anywhere in this project.**  Every assumption is a *field of a type
class*.  There are **six** classes, one per *kind* of assumption:

| Class | Block | Contains |
|---|---|---|
| `Magnitude M` | B | `ax:magnitude_arithmetic` (M1)–(M6) |
| `NeutralPlane P` | C + B | primitives; betweenness order, Pasch, plane separation; (M7),(M8) |
| `OrderedPlane P` | C | crossbar; angle addition at a vertex; non-degenerate angles are nonzero; segment transfer |
| `CongruencePlane P` | C | **SAS**, in place of the book's superposition proof |
| `ContinuityPlane P` | C | circle–line and circle–circle intersection — the one the book *explicitly declines* to make |
| `EuclidPlane P` | A | **the book's six axioms and nothing else** |
| `EuclidAreaPlane P` | B | `ax:area_addition` |

The granularity is the entire point, and it is not decoration.  Because the classes are separate,
**a theorem's signature says which kind of assumption it consumed**:

* `thm:isosceles_base_angles` will read `[NeutralPlane P] [OrderedPlane P] [CongruencePlane P]
  [EuclidPlane P]` — so a reader sees it rests on SAS but *not* on continuity and *not* on the
  translator's area axioms;
* anything using a circle intersection will carry `[ContinuityPlane P]`, making visible at a
  glance which results depend on the assumption `rem:intersection_gap` says "would be out of
  place here";
* `thm:pythagoras` will additionally carry `[EuclidAreaPlane P]`.

A file-level `axiom` cannot express any of these distinctions.  Lean's unused-section-variable
linter enforces the discipline from the other side: if a theorem carries a class it does not use,
the build warns, so the signatures stay honest automatically.  (`Basic.lean` uses `omit … in`
where a theorem needs less than its section provides.)

`EuclidPlane` takes `[NeutralPlane P]` as an *instance parameter* rather than by `extends`.  This
costs one extra binder at every use site and buys two things: the Block A / Block C boundary
becomes visible in every single theorem statement, and `Line P`, `Len P`, `Ang P` resolve
uniformly inside and outside the class bodies.

### 4.2 How we prevent silently proving `False` — REWRITTEN AFTER FAILURE

**The original version of this section listed three safeguards and claimed they prevented
silently proving `False`.  All three failed.**  The `OnRay` inconsistency (§0, AUDIT-L1 §2)
lived in a 100%-green tree, an eight-line proof of a conditional `False` compiled, and every
mechanism below waved it through.  The honest post-mortem, mechanism by mechanism:

1. **"Assumptions are hypotheses, not facts."**  True, and *irrelevant as a safeguard*.  The
   worst derivable thing is indeed a *conditional* `False` — but a conditional `False` makes
   every theorem sharing those hypotheses worthless while leaving the build green.  Conditional
   inconsistency does not poison other projects; it absolutely poisons this one.  This
   mechanism limits the blast radius; it detects nothing.
2. **"`#print axioms` is a real check."**  For this bug class it is **not a check at all, by
   construction**.  An inconsistent *class* is invisible to `#print axioms`: the audit's
   `False` proof reported "does not depend on any axioms".  What the `#guard_msgs`-wrapped
   `#print axioms` blocks really guarantee is only this: no project-local `axiom` command and
   no `sorry` reaches the guarded theorems.  That is worth keeping, and the guards stay — but
   they must never again be described as protection against inconsistency.
3. **"Non-vacuity is proved."**  The non-vacuity smoke tests in `Basic.lean` are themselves
   conditional on the same classes, so an inconsistent class set satisfies them vacuously.
   They rule out *degenerate models*; they say nothing when there is *no* model.

**The only mechanism that can catch an unsatisfiable class field is an instance — a model.**
That mechanism now exists: `Euclid/Model.lean` (module 4c) supplies machine-checked instances
of `Magnitude` (over `ℕ`) and of `NeutralPlane + OrderedPlane + CongruencePlane` (the
inhabited "ruler" model `ℤ`), plus vacuous `Empty`-instances covering `ContinuityPlane`.  The
ruler instance is a genuine regression test for §0's bug class: re-breaking `OnRay` was tried
during the repair and reddens the build at `Model.lean` on semantic grounds (the
`segment_construction` field becomes unprovable over `ℤ`), independent of any proof-shape
breakage elsewhere.  **Its limits are stated in `Model.lean`'s docstring and §4.4: classes
with no inhabited instance — everything involving `EuclidPlane`, and the continuity fields —
are still guarded by nothing but the paper argument.**

A further, human, mechanism: **`grep -rn '^axiom\|sorry' lean/` must return nothing.**  Put it
in CI.  (It, too, detects only `axiom`/`sorry`, not inconsistency.)

### 4.3 `ax:circle_existence` is proved, not assumed

`EuclidPlane` has **five** fields, not six.  The missing one is Axiom 3.  In the book a circle is
a *defined* notion (`def:circle`: the set of points at a fixed distance from a fixed point), so
once `Circle` is represented as a center-radius pair, "for every point and every positive radius
there is a circle with that radius and that center" is literally the structure constructor.  It
is therefore a **theorem**, `Euclid.circle_existence`, in `Basic.lean`, and `cor:circle_through_point`
is proved from it exactly as the book proves it.  Assuming something we can prove would corrupt
the assumption count, which is the one number this project exists to keep honest.

What the book *wanted* from Axiom 3 — that circles meet lines and other circles — is not in it
and is not derivable; see gap G8 and §6.

### 4.4 Consistency: what is machine-checked, what is paper, what was wrong

**An earlier version of this section asserted flatly that "the axiom set is consistent" and
tabled `OrderedPlane` as satisfied over any ordered field.  Both claims were false at the time
they were written** — the pre-repair `OnRay` (§0) made `OrderedPlane.segment_construction`
unsatisfiable over *every* structure with two distinct points, and `False` was derivable.  The
lesson is baked into the layout of this section: consistency claims below are separated into
**machine-checked** (an `instance` exists in the repository) and **paper** (argued, not
checked), and a paper claim must never again be stated as a fact.

#### Machine-checked (in `Euclid/Model.lean`, zero external dependencies)

| Classes | Model | Strength |
|---|---|---|
| `Magnitude` | `ℕ` | full — every field non-vacuous |
| `NeutralPlane + OrderedPlane + CongruencePlane` | the "ruler" `ℤ`: one line, integer betweenness, `dist a b = \|a − b\|`, trivial angles | **inhabited**; betweenness, (M7)/(M8) and `segment_construction` (witness *and* uniqueness) non-vacuous; angle and separation fields vacuous/trivial |
| `ContinuityPlane`'s `circle_ray_intersection`, `circle_secant`, `circle_line_two_points` | the same ruler `ℤ` | **inhabited**, as free-standing theorems (`Model.ruler_circle_ray_intersection` etc.) — not a class instance, see the caveat below the table |
| the above + full `ContinuityPlane` | `Empty` | vacuous only — proves the classes are jointly instantiable, catches nothing about inhabited satisfiability |

Per AUDIT-CONSISTENCY.md F-1: only `ContinuityPlane`'s two circle–circle fields
(`circle_circle_intersection`, `circle_circle_two_points`) actually require the 2-D model — the
other three are satisfiable on the ruler and are now recorded there, closing the guard gap on
`circle_ray_intersection` (the second field the original `OnRay` defect broke). A genuine
`instance ContinuityPlane Int` still cannot be built — `Model.ruler_refutes_circle_circle`
proves the two circle–circle fields false there — so the three ruler theorems remain
free-standing, not a class instance; see the deferred item in §11.

Corollaries stated as Lean theorems: `Model.ordered_fragment_consistent` (no uniform proof of
`False` from `[NeutralPlane][OrderedPlane][CongruencePlane]` exists) and
`Model.continuity_fragment_consistent` (idem, vacuously, with `ContinuityPlane` added).

#### Paper only — everything involving `EuclidPlane`

`EuclidPlane.three_noncollinear_points` excludes both models above, and
`line_infinite` + Axiom 1 force any model to be infinite and genuinely two-dimensional.  The
intended model remains the Cartesian plane:

* `P := F × F` for an ordered field `F`; lines as triples `(a,b,c)`, `(a,b) ≠ (0,0)`, modulo
  scaling; `Btw` the usual strict betweenness; `dist` Euclidean distance; `angle` unsigned
  angle measure in `[0, π]`; `Len = Ang = Area =` the non-negative elements.
* `NeutralPlane`, `OrderedPlane`, `CongruencePlane`, `EuclidPlane`, `EuclidAreaPlane`: true
  over `F = ℝ` or any Euclidean field (closed under square roots of non-negatives).
* `ContinuityPlane`: **not** over `F = ℚ` (a line through the inside of a circle need not meet
  it); needs a Euclidean field — `ℝ`, or the constructible numbers, which is exactly the
  "compass and straightedge" model.  That `ℚ²` satisfies everything *except* continuity is a
  precise statement of what the book's gap G8 costs.
* **The least-supported fields, named explicitly (AUDIT-CONSISTENCY.md F-2):**
  `ContinuityPlane.circle_circle_intersection` and `ContinuityPlane.circle_circle_two_points`
  are the only two fields in the entire axiom base with **no model at all, inhabited or
  otherwise** — not even the vacuous `Empty` instance carries evidence beyond bare
  joint-instantiability, and `Model.ruler_refutes_circle_circle` shows they are actively false
  on the one-dimensional ruler.  Every other `ContinuityPlane` field now has an inhabited
  witness (`Euclid/Model.lean`); these two rest entirely on the paper argument above.

**One correction to the model sketch, found during the repair** (`FIXLOG-INCONSISTENCY.md`
§3): the convenient convention "`angle X Y Z := 0` when `X = Y` or `Z = Y`" (proposed in
AUDIT-L1 §8) **falsifies `ax:right_angles_equal`**.  Under it, `IsRight A B B` holds for any
`A ≠ B` (take `D` beyond `B`: `∠ABB = 0 = ∠DBB`), so Axiom 4 would force genuine right angles
to equal the degenerate value.  The degenerate convention must assign *opposite rays at the
vertex different values* (e.g. `angle X Y Y := π + θ/2` where `θ` is the direction of
`X − Y`), which keeps `IsRight A B B` false while preserving `angle_symm` and
`angle_ray_invariant` (whose ray hypothesis fixes the direction).  Degenerate angles never
satisfy the hypotheses of `angle_add`/`angle_ne_zero` (they demand off-line points /
non-collinearity), so nothing else is affected.

**What a machine-checked model of the `EuclidPlane` layers would cost, precisely:**

* *Cheapest meaningful step* — `NeutralPlane (ℚ × ℚ) + EuclidPlane (ℚ × ℚ)` with taxicab
  distance and a degenerate-angle convention: needs `ℚ` as an ordered field built from `Int`
  (core Lean has no rational arithmetic lemmas), lines as a quotient by scaling, and real
  analytic proofs of Pasch, `two_sides`, `btw_total`.  Estimated at several thousand lines;
  zero-dependency-compatible in principle.
* *The full stack* (`OrderedPlane` non-vacuous in 2-D, SAS, continuity): needs genuine angle
  measure — a Euclidean field and an `arccos`-like function — i.e. `ℝ`.  That is Mathlib
  territory: the separate `euclid-model/` package remains the plan, unchanged, and it is
  *possible* only because the assumptions are class fields, not `axiom`s.

**Until that lands, every theorem carrying `[EuclidPlane P]` is conditional on a consistency
claim that is argued on paper and not machine-checked.**  After §0, that caveat must be read
as a live risk, not boilerplate: the paper argument failed once.

---

## 5. Naming convention

Fixed and mechanical, so that statement-by-statement correspondence can be checked cheaply.

> **`\label{kind:foo_bar}` in `latex/` ⟼ Lean declaration `Euclid.foo_bar`.**
> The `kind:` prefix (`ax:`, `def:`, `thm:`, `prop:`, `lem:`, `cor:`) is **dropped**; the
> snake_case body is kept **verbatim**.

Examples, all binding:

| English label | Lean |
|---|---|
| `ax:line_through_two_points` | `EuclidPlane.line_through_two_points` |
| `ax:parallel_postulate` | `EuclidPlane.parallel_postulate` |
| `cor:circle_through_point` | `Euclid.circle_through_point` |
| `thm:isosceles_base_angles` | `Euclid.isosceles_base_angles` |
| `prop:vertical_angles_equal` | `Euclid.vertical_angles_equal` |
| `def:parallel` | `Euclid.Parallel` (see below) |
| `eq:pythagorean_identity` | `Euclid.pythagorean_identity` |

Refinements, and the complete list of exceptions:

1. **Axioms live in their class**, so their full name is `EuclidPlane.foo_bar` or
   `NeutralPlane.foo_bar`.  The suffix after the last dot is still exactly the label body.
2. **Definitions that name a `Prop` or a type are `UpperCamelCase`**, per Lean convention:
   `def:parallel → Parallel`, `def:collinear → Collinear`, `def:circle → Circle`,
   `def:right_angle → IsRight`, `def:triangle → Triangle`, `def:isosceles_triangle → Isosceles`,
   `def:square → Square`.  A definition's *label body* still determines the name up to case, and
   each such definition must carry the label in its doc-comment.  The renamings are:
   `def:right_angle → IsRight`, `def:adjacent_angle → Adjacent`,
   `def:interior_angles_same_side` (unfolded inline in `parallel_postulate`, see §5).
3. **Every declaration corresponding to a labelled environment must quote the English statement
   and the `\label` in its doc-comment.**  No exceptions.  This is what makes the audit possible.
4. **Auxiliary lemmas** with no label get descriptive snake_case names and are marked
   `-- AUXILIARY (no label)` so an auditor can skip them.
5. Where the book's statement is *wrong as printed* (gaps G11, G14a, G12, G16, G18, G20, G21 of
   `DEPENDENCIES.md` §7), the Lean statement follows the **corrected** version, keeps the label
   name, and the doc-comment records both the printed text and the correction.
6. **Names that are not the label body, and why** (FIX-L23-F11 — the previous list was
   incomplete, so a `grep` for exceptions gave a false all-clear):
   * `def:vertical_angle → VerticalAngles`, `def:transversal_angles → Transversal`.  Both are
     UpperCamelCase by rule 2; the *number* differs from the label because the Lean `Prop`
     relates a **pair** of vertical angles (hence plural) and holds of a **single** transversal
     line (hence singular).  Renaming either to match the label would misdescribe the arity.
   * **Split results.**  Where one labelled English statement is formalized as two declarations,
     the first keeps the label body and the second gets a descriptive suffix; *both* quote the
     label, and the doc-comments say which half each is.  The complete list:
     `prop:adjacent_angles_two_right` → `adjacent_angles_two_right` + `all_right_of_one_right`;
     `prop:exterior_angle_greater` → `exterior_angle_greater` + `exterior_angle_greater_opposite`;
     `thm:playfair_parallel_postulate` → `playfair_parallel_postulate` (uniqueness) +
     `playfair_parallel_postulate_existence`; `thm:square_construction` → `square_construction` +
     `square_area_unique`; `lem:square_area_monotone` → `square_area_monotone` +
     `square_area_monotone_eq`.
   * `ax:parallel_postulate` additionally has the file-local `Prop` form
     `Euclid.ParallelPostulate` (`Angles.lean`), so that theorems consuming Axiom 5 carry it as
     an explicit hypothesis.  Same pattern: `Euclid.CircleSecant` (`Axioms.lean`),
     `DiagonalDivides`, `FlankDivides`, `CornerSquareDivides`, `SquareTransversalDivides`,
     `NondegenerateAreas` (`Pythagoras.lean`).  Rule 3 applies to all of them.
7. **Deviation flags — the four tokens, and nothing else** (FIX-L23-F11).  A doc-comment that
   departs from the English in any way opens with one of exactly these, in bold, at the start of
   a line, so that `grep -n '\*\*DISCLOSED\|\*\*PROPOSED AXIOM\|\*\*NO ADDED HYPOTHESIS'` over
   `Euclid/` enumerates every deviation in the project:
   * `**DISCLOSED ADDED HYPOTHESIS.**` — the Lean statement carries a hypothesis the English
     does not.  Say whether it is **forced** by the base or a **convenience**, and why.
   * `**DISCLOSED NARROWING.**` — the Lean statement covers fewer cases than the English (a
     degenerate case excluded).  Same obligation.
   * `**DISCLOSED DEVIATION.**` / `**PROOF DEVIATION, DISCLOSED.**` — statement, resp. proof,
     differs in shape from the printed one while proving the same or more.
   * `**PROPOSED AXIOM (n) — … NOT ASSUMED HERE.**` — a `Prop` the development threads as an
     explicit hypothesis and proposes for the base, but does **not** add.
   `**NO ADDED HYPOTHESIS.**` is the optional positive counterpart, used where a reader would
   reasonably expect a deviation and there is none.
   Prose-only disclosure (stage L1's habit) is **not** acceptable: the flag must be greppable.
8. **Cite the LaTeX by `\label`, never by line number** (FIX-L23-F7).  A doc-comment that points
   at the book writes "the proof of `thm:asa_congruence`", not "`03-angles.tex:681`".  Reason:
   the `.tex` files are edited — sometimes *because* of the formalization — and every line
   number in `Angles.lean` was invalidated wholesale by one commit (`673eda3`), while the
   `Pythagoras.lean` ones were wrong when written.  A wrong pointer is worse than none: the
   prose is right, so the reader follows the number and lands on unrelated text, and these
   citations are the audit trail from Lean back to the book.  Labels are stable and the chapters
   already label everything.  Line numbers into `original/` (the untouched German source) are
   fine, because that file never changes.

---

## 6. The module chain (the work plan)

Dependency order.  `→` means `import`.  Each file's "formalizes" column lists the English labels
from `DEPENDENCIES.md` §4 that it is responsible for.  A file is done when every listed label has
a `sorry`-free declaration and the file ends with a `#guard_msgs #print axioms` check.

| # | File | Imports | Formalizes (English labels) |
|---|---|---|---|
| 1 | `Euclid/Prelude.lean` | — | (none; classical glue) |
| 2 | `Euclid/Axioms.lean` | 1 | `def:primitive_notions`, `ax:magnitude_arithmetic`, `ax:area_addition`, `ax:line_through_two_points`, `ax:line_infinite`, `ax:right_angles_equal`, `ax:parallel_postulate`, `ax:three_noncollinear_points`, `def:segment`, `def:circle`, `def:adjacent_angle`, `def:right_angle`, `def:parallel`, `def:collinear` |
| 3 | `Euclid/Basic.lean` | 2 | `ax:circle_existence` (as a theorem), `cor:circle_through_point`, `rem:right_angles_exist` (as `right_value_unique`), non-vacuity |
| 4 | `Euclid/Order.lean` | 3 | **EXISTS.** *No labels* — the ray/segment-transfer toolkit.  Discharges ledger gap #8 (`exists_btw_of_dist_lt`) and unmarked appeal U-5 (`segment_transfer_unique`) as **theorems**, so the axiom base did not grow to cover them. |
| 4b | `Euclid/Area.lean` | 4 | **EXISTS.** *No labels* — `Fig`, `FigCongruent`, and the class `FigurePlane` carrying `ax:area_addition` (A1)/(A2) over general figures plus the `Divides` relation.  See §9 of this document. |
| 4c | `Euclid/Model.lean` | 2 | **EXISTS.** *No labels* — the machine-checked models and the §0 regression guard: `Magnitude ℕ`, the inhabited ruler `ℤ` (`NeutralPlane`/`OrderedPlane`/`CongruencePlane`), the `Empty` instances (`+ ContinuityPlane`).  See §4.2/§4.4. |
| 5 | `Euclid/Lines.lean` | 4 | `prop:two_lines_meet_in_one_point` |
| 6 | `Euclid/Triangles.lean` | 5 | `def:triangle`, `def:congruent_triangles`; `thm:sas_congruence` is **not proved here** — it is the axiom `CongruencePlane.sas_congruence` (§7.6), and this file only packages it against `def:congruent_triangles` |
| 7 | `Euclid/Isosceles.lean` | 6 | `def:isosceles_triangle`, `thm:isosceles_base_angles`, `thm:equal_base_angles_isosceles`, `def:equilateral_triangle`, `thm:equilateral_angles_equal`, `thm:equal_angles_equilateral` (**note gap G11: the printed statement is wrong; formalize the converse**) |
| 8 | `Euclid/Circles.lean` | 7 | `prop:two_circles_meet_at_most_twice` |
| 9 | `Euclid/Congruence.lean` | 8 | `thm:sss_congruence`, `prop:angle_bisection`, `prop:segment_bisection`, `prop:perpendicular_through_point` (**this is where right angles are first shown to exist — `rem:right_angles_exist`**) |
| 10 | `Euclid/Angles.lean` | 9 | `def:vertical_angle`, `prop:adjacent_angles_two_right` (**gap G13: the book's proof begs the question; supply a real one or promote to an assumption and flag it**), `prop:straight_angle_forces_equal_lines` (**gap G14: fix the typo and additionally state uniqueness of the perpendicular, which stage 4 needs**), `prop:vertical_angles_equal`, the four-angles lemma left unproved at `werkzeuge.tex:355` (**gap G15**) |
| 11 | `Euclid/TriangleAngles.lean` | 10 | `prop:exterior_angle_greater`, `thm:asa_congruence` |
| 12 | `Euclid/Transversals.lean` | 11 | `def:transversal_angles`, `prop:parallel_transversal_angles` (**gap G16**), `prop:same_side_interior_two_right_implies_parallel`, `prop:parallel_transitive`, `thm:playfair_parallel_postulate` (**gap G17: the book's construction is unusable — the point `R` is never introduced; reconstruct it**) |
| 13 | `Euclid/AngleSum.lean` | 12 | `thm:triangle_angle_sum` |
| 14 | `Euclid/Thales.lean` | 13 | `thm:thales` (**gap G18, G19: keep the book's midpoint statement, add `cor:thales_circle`**) |
| 15 | `Euclid/Parallelograms.lean` | 14 | `def:parallelogram`, `thm:parallelogram_diagonal`, `prop:parallelograms_same_base_equal_area`, `thm:triangles_same_base_equal_area`, `prop:parallelogram_double_triangle` (**gap G20: the book's proof treats one configuration only; complete the case analysis**) |
| 16 | `Euclid/Squares.lean` | 15 | `def:square`, `thm:square_construction`, `def:square_area_notation` |
| 17 | `Euclid/Pythagoras.lean` | 16 | `thm:pythagoras`, `eq:pythagorean_identity` (**gap G21**) |
| 18 | `Euclid.lean` | all | root module; imports everything |

### 6.1 What was actually built (FIX-L23-F11 — the table above is the PLAN, not the state)

The table is the original work plan and **twelve of its eighteen modules were never created**.
The plan's one-file-per-section granularity did not survive contact with the material: the
chapter-3 results are so tightly interdependent (the bisection/perpendicular/adjacent-angle
cycle in particular, see the routing note at the top of `Angles.lean`) that splitting them
across nine files would have meant either circular imports or an artificial ordering.  What
exists:

| plan modules | actual file | note |
|---|---|---|
| 1, 2, 3, 4, 4b, 4c | as planned | `Prelude`, `Axioms`, `Basic`, `Order`, `Area`, `Model` |
| 6 | `Euclid/Triangles.lean` | as planned; also absorbs 7 (`Isosceles`) |
| **5, 8, 9, 10, 11, 12, 13** | **`Euclid/Angles.lean`** | stage L2.  `Lines`, `Circles`, `Congruence`, `Angles`, `TriangleAngles`, `Transversals`, `AngleSum` are all sections of this one file |
| **14, 15, 16, 17** | **`Euclid/Pythagoras.lean`** | stage L3.  `Thales`, `Parallelograms`, `Squares`, `Pythagoras` are sections of this one file |
| 18 | `Euclid.lean` | as planned |

So the chain is `Prelude → Axioms → Basic → Order → Triangles → Area → Model → Angles →
Pythagoras → Euclid`, nine modules, and `lake build` reports 12 jobs.  **Consequently every
in-code pointer to `Euclid/Lines.lean`, `Euclid/Isosceles.lean`, `Euclid/Circles.lean`,
`Euclid/Congruence.lean`, `Euclid/TriangleAngles.lean`, `Euclid/Transversals.lean`,
`Euclid/AngleSum.lean`, `Euclid/Thales.lean`, `Euclid/Parallelograms.lean` or
`Euclid/Squares.lean` names a file that does not and will not exist.**  Known instances not
fixed in place because their files were out of scope for this pass: `Area.lean:34–35` and
`:190–191` (say `Parallelogram`/`Square` live in `Parallelograms.lean`/`Squares.lean` — they are
at `Pythagoras.lean`'s `Parallelogram` and `Square`) and `Triangles.lean:833, :841` (point at
`Congruence.lean` and `Circles.lean` — read `Angles.lean`).

Sequencing note for the coordinator: files 5–9 depend on the book's chapter 2
(`latex/02-lines-triangles.tex`) and 10–13 on chapter 3, 14–17 on chapter 4.  Formalization of a
file must not start before its English chapter is final, because the Lean statement is keyed to
the English statement, not to the German.

---

## 7. What will NOT be formalized, and why

1. **`thm:regular_ngon_constructible` (Gauss–Wantzel), squaring the circle, angle trisection.**
   The book *states* these without proof (`werkzeuge.tex:806–854`, the expository closing part of
   the Pythagoras section).  They need Galois theory and the transcendence of π — thousands of
   pages away from a synthetic axiomatic development, and unavailable without Mathlib.  Out of
   scope.  They are also, per `DEPENDENCIES.md` §6, used by **no geometric proof in the book**,
   so nothing downstream is lost.
2. **`def:area_numeric` and everything numerical about areas.**  The book introduces the numeric
   area of a square only at the very end, to connect `\sq{AB}` with the arithmetic of Pythagorean
   triples.  Formalizing it means introducing multiplication on magnitudes, i.e. a field, i.e.
   `ℝ`.  It stays symbolic: `sqArea : Len P → Area P` with no multiplicative structure.
3. **`eq:pythagorean_diophantine` and the number-theory asides.**  Same reason; and
   `DEPENDENCIES.md` §6 confirms no geometric proof depends on them.
4. **The closing historical essay on the parallel postulate** (`werkzeuge.tex:856–867`).  It
   contains no theorems.
5. **The introduction and `sec:preliminaries`.**  Motivational prose.
6. **Superposition** (`aufeinanderlegen`) as a *method*.  **DECIDED AND IMPLEMENTED.**  Gaps G9
   and G10: the book proves `thm:sas_congruence` and `thm:sss_congruence` by picking figures up
   and laying them on one another, and by reflecting them.  Neither operation is in the axioms,
   of the book or of Euclid, and neither is formalizable in this language — there is no group of
   isometries here and no way to state "pick the figure up".

   **SAS is taken as an axiom**, `CongruencePlane.sas_congruence`, exactly as Hilbert does
   (his III.5).  The book's superposition argument is preserved in the doc-comment as the
   informal justification; what changes is that it is *recorded as an assumption* rather than
   passed off as a proof.  The alternatives were weighed:

   * *Model rigid motions.*  Needs a transformation group acting on `P` preserving `dist` and
     `angle`, plus transitivity strong enough to move any flag to any flag.  That is a large
     amount of extra machinery, it assumes considerably **more** than SAS does, and none of it
     appears in the book.  **Rejected.**
   * *Rely on `ax:area_addition` (A1).*  `AUDIT-A1.md` F3 caveat 1 notes that (A1) — "figures
     that can be made to coincide have the same area" — is the *area* consequence of
     superposition.  It yields equality of areas and nothing about sides or angles, so it does
     not give SAS.  **Does not work.**

   `thm:sss_congruence` should then be *proved* from SAS where possible; if the book's reflection
   step turns out to be irreducible, it becomes a second field of `CongruencePlane`, and that
   must be reported, not slipped in.
7. **Circle–line and circle–circle intersection** (gap G8, `rem:intersection_gap`).
   **DECIDED AND IMPLEMENTED.**  No axiom of the book yields it, and the ledger confirms the
   proofs need it from the first construction.  It is assumed, as `ContinuityPlane`, in **its own
   class**, so every theorem that consumes continuity says so in its signature — the reader can
   see at a glance which results rest on an assumption the book explicitly declines to make.

   It is *elementary* (circle) continuity, **not** Dedekind completeness of `Len P`: `Len P`
   keeps no suprema, no cuts and no Archimedean property.  Keeping those two apart is the trap
   the audit warns about, and the class boundary is what keeps them apart.  Note the same
   distinction one level down: `OrderedPlane.segment_construction` ("lay off a length on a ray")
   is a *geometric existence* axiom, Hilbert III.1 — it is **not** continuity, and it lives in
   `OrderedPlane`, not `ContinuityPlane`.

---

## 8. Ledger coverage — where each requirement landed

Gap-ledger section 1 (translation stage T2: lines / triangles / isosceles / equilateral /
circles) reported seven betweenness and plane-separation appeals.  Mapping:

| Ledger requirement | Where it landed | Kind |
|---|---|---|
| (a) betweenness with the usual order axioms | `NeutralPlane`: `btw_symm`, `btw_ne`, `btw_collinear`, `btw_extend`, `btw_total`, `btw_asymm` (Hilbert II.1–II.3) | Block C |
| (b) plane separation / same side of a line | `NeutralPlane`: `pasch` (II.4), `two_sides`; `SameSide` is *defined* | Block C |
| (c) crossbar | `OrderedPlane.crossbar` | Block C |
| extending a segment, choosing `D` with `A` between `B` and `D` | `NeutralPlane.btw_extend` + `OnRay` | Block C |
| circle meets line at `E` with `C` between `B` and `E` | `ContinuityPlane.circle_ray_intersection` — stated on a *named ray*, so the betweenness comes out with the point | Block C (continuity) |
| angle subtraction `∠BCA = ∠BCD − ∠ACD`, needing betweenness for **rays** | `OrderedPlane.angle_add` + derived `Magnitude.sub_unique`; packaged as `Basic.angle_sub_unique`.  Subtraction itself is **not** assumed | Block C + derived |
| on `AB` longer than `BC` there exists a point at distance `\|BC\|` from `A` | `OrderedPlane.segment_construction` (Hilbert III.1).  A **geometric existence** axiom, *not* completeness of `Len P` — see §7.7 | Block C |
| `D` between `A` and `B` ⟹ ray `CD` between rays `CA`,`CB`, hence `∠ACD < ∠ACB` | `OrderedPlane.crossbar` + `angle_add` + `angle_ne_zero`; the strict inequality is **proved**, `Basic.angle_lt_of_interior` | Block C + derived |
| "side of line `AB`" organizing the two-circles proof | `SameSide` (defined) + `NeutralPlane.two_sides` | Block C |
| SAS by superposition (`rem:superposition_gap`, G9/G10) | `CongruencePlane.sas_congruence`, as an axiom | Block C |

### Ledger section 2 — the angle range (`REPORT-T3.md`)

42 marked appeals.  **30 of them reduce entirely to what was already there** (crossbar covers
the 6 interiority appeals; ordered angle addition covers all 8 angle appeals; plane separation
+ Pasch cover the 9 side appeals; linear betweenness covers the 9 ray-order appeals).  The rest:

| Requirement | Where it landed | Kind |
|---|---|---|
| circle–circle continuity, two points, one on each side of the centre line (`03:131`, `:171`, `:244`) | `ContinuityPlane.circle_circle_two_points` | Block C (continuity) |
| line–circle continuity (`03:234`, `:997`) | `ContinuityPlane.circle_line_two_points`; the `03:234` instance ("the circle meets the line through its own centre") is **derived**, `Order.circle_meets_line_through_center` | Block C (continuity) |
| segment transfer on a ray, 4 appeals (`03:117`, `:582`, `:665`, `:714`) | `OrderedPlane.segment_construction` — **already present, with uniqueness**; the uniqueness argument is done **once**, as `Order.segment_transfer_unique` | Block C |
| SSS by superposition **and reflection** (`03:72`) | `CongruencePlane.sss_congruence` — see §11 | Block C |
| `lem:angle_transfer_unique` | **derived** from ordered angle addition; **no** angle-transfer-uniqueness primitive was added, as the auditor advised | derived |
| the angle magnitude type must reach `4R` | free — `Magnitude` is closed under addition; checked by `Order.two_lt_four_angle` | §3 |

Explicitly **not** added, per `REPORT-T3.md` §3.4: no Archimedes, no Dedekind, no completeness,
no similarity, no separate straight-angle object, no angle-transfer-uniqueness primitive.

Ledger section 3 (Thales/Pythagoras) is covered in §9.  `OrderedPlane`, `CongruencePlane` and `ContinuityPlane` were split off as separate
classes precisely so that they can grow without restructuring anything else, and both later
ledger sections were absorbed by adding *fields*, with no restructuring at all.

---

## 9. The area layer, and the (A1) decision

`Euclid/Area.lean`.  Driven by `latex/REPORT-T4.md` §1 (the area inventory) and §4 item 2.

### 9.1 The decision on `ax:area_addition` (A1) — stated over METRIC congruence

**This is a deliberate, recorded departure from the printed wording, and it is the right one.**

(A1) as printed reads "figures that can be made to **coincide** have the same area".  That is
*superposition* — the very gap `rem:superposition_gap` records.  But every one of the five
applications of (A1) in `04-thales-pythagoras.tex` has in hand only *correspondingly equal* in
the metric sense of `def:congruent_triangles`: equal corresponding sides and angles, obtained
from SAS/ASA/SSS.

Nothing in this development ever produces a rigid motion, and nothing ever will — there is no
transformation group in the language, by design (§7.6).  So (A1) stated over motions would have
a hypothesis that can never be discharged, and chapter 4 would simply not typecheck.

**Decision: `FigurePlane.farea_congr : FigCongruent F G → farea F = farea G`,** where

```lean
def FigCongruent (F G : Fig P) : Prop :=
  F.length = G.length ∧ ∀ p ∈ F.zip G, ∀ q ∈ F.zip G, dist p.1 q.1 = dist p.2 q.2
```

i.e. *all* corresponding pairwise distances agree.  Notes on the strength:

* For **triangles** this is exactly SSS-congruence, which is exactly what the chapter's five
  applications supply.  `figCongruent_triangle` is the introduction rule, and
  `triArea_congr_of_farea` checks that the general (A1) really does recover the triangle-only
  reading (`triangles with correspondingly equal sides have equal area`) purely from
  `farea_congr` + the `farea_triangle` bridge.  (FIX-FINAL-1: `EuclidAreaPlane` used to carry a
  separate field, `triArea_congr`, stating the same triangle-only fact as an assumption; since
  `triArea_congr_of_farea` proves it independently without ever consuming that field, the field
  was provably dead weight and has been deleted — see §11 item 3b and `Axioms.lean`.)
* For figures with **more than three vertices** requiring all pairwise distances is *stronger*
  than "corresponding sides and angles equal" — it constrains the diagonals too.  A stronger
  hypothesis makes `farea_congr` a **weaker axiom**, which is the safe direction: we may end up
  unable to apply it somewhere, and will then have to say so, rather than silently assuming
  more than the book.

### 9.2 Figures are vertex lists — and A-15 comes out free

`Fig P = List P`, a vertex list in order.  It carries no convexity, no simplicity, no interior;
it is the smallest thing over which `Divides` and `farea` can be stated.

Category-(c) item **A-15** of the ledger — "closure of *figure* under set difference", needed
because `lem:square_area_monotone` requires the L-shaped remainder of a square inside a square
to be a figure with an area — **costs nothing** in this representation: the L-shape is a
six-element list.  One of the three category-(c) items is therefore already discharged.

### 9.3 `Divides` — the missing producer, and the work plan

`ax:area_addition` (A2) is a **consumer**: it needs "figure `F` is divided into non-overlapping
pieces filling it out" as input.  The chapter consumes five instances; `01-axioms.tex` produces
none.  `FigurePlane.Divides : Fig P → List (Fig P) → Prop` makes the relation explicit, so every
use must now exhibit one instead of waving at a diagram.

The **producers are deliberately not yet stated**, because each quantifies over `Parallelogram`
or `Square`, which live in files that do not exist.  Guessing their hypotheses would mean
assuming more than the book does.  The work plan, in order:

| # | Producer | Needed at | Lands in |
|---|---|---|---|
| (i) | diagonal of a parallelogram splits it into two triangles | `04:378`, `:621`, `:656`, `:676`, `:809` | `Euclid/Parallelograms.lean` |
| (ii) | a segment joining two opposite sides splits a parallelogram in two | `04:501–506` | `Euclid/Parallelograms.lean` |
| (iii) | a corner square inside a square, plus the L-shaped remainder | `04:869` | `Euclid/Squares.lean` |
| (iv) | a transversal segment splits a square into two rectangles | `04:1037` | `Euclid/Squares.lean` |

The audit's estimate — "more work than everything else in the chapter combined" — should be
taken seriously when scheduling: budget for (i)–(iv) as a task of its own, not as incidental
lemmas inside the Pythagoras proof.

**A-16** (the three Pythagorean squares are erected *outward*) is **not** an area matter at all:
it is a plane-separation side-condition on `thm:square_construction`, and it becomes an explicit
hypothesis of that theorem in `Euclid/Squares.lean`, discharged from `SameSide`.  It must not be
smuggled into `Divides`.

### 9.4 What the ledger confirms we do NOT need

* **Cut-and-paste equidecomposition** — `REPORT-T4.md` A-11: *derived* in the document from
  (A1)+(A2)+cancellation+halving.  Not an axiom.
* **Numeric area** — `REPORT-T4.md` §1 verified exhaustively that the chapter never treats area
  as a number; every `2·area` is (M6) repetition, and `def:area_numeric` is quarantined in the
  outlook and cited by no proof.  The magnitude-not-real design stands, and the text does not
  fight it.
* **Halving as an axiom** — `lem:doubling_cancellation` is proved from (M1)–(M6); on our side it
  is `Magnitude.add_right_cancel`.

---

## 10. Congruence: SAS and SSS, and a known possible reduction

Both are **axioms**, in `CongruencePlane`, and both for the same reason: the book proves them by
superposition, and superposition is not formalizable here (§7.6).

| | book's proof | our status |
|---|---|---|
| `thm:sas_congruence` | superposition (`werkzeuge.tex:54`, G9, `rem:superposition_gap`) | axiom `CongruencePlane.sas_congruence` |
| `thm:sss_congruence` | superposition **and reflection in a line** (`werkzeuge.tex:232`, G10, `rem:sss_superposition_gap`), plus `prop:two_circles_meet_at_most_twice` | axiom `CongruencePlane.sss_congruence` |

### Why SSS is an axiom and not a theorem

`REPORT-T3.md` §2.4/§3.3: the book's SSS proof adds **reflection** to superposition — "außerdem
läßt sich durch Spiegeln erreichen, daß `C` und `F` auf derselben Seite liegen".  That is a
**free-mobility** assumption, strictly stronger than the rigid motion SAS needs, and it is not a
consequence of SAS on this route.  SSS is load-bearing — `prop:angle_bisection` →
`prop:segment_bisection` → `prop:exterior_angle_greater`, and
`prop:perpendicular_through_point` → `prop:adjacent_angles_two_right` both route through it — so
it cannot be dropped.

The alternative of assuming **reflection / free mobility** was rejected: it is far stronger than
needed, and it would re-derive SAS, so it would *increase* the assumption count while making the
base harder to audit.  Taking SSS as an axiom beside SAS is the smallest deviation and matches
what the book actually assumes.

### Known possible reduction — open, non-blocking

SSS **is** derivable from SAS classically: Euclid I.8, via `thm:isosceles_base_angles`, which
stage L1 is formalizing now.  If that derivation turns out to be cheap:

* **do it**, as an additional `theorem` with the same statement;
* **keep the axiom field.**  An axiom that has been *shown* to be derivable is strictly better
  documentation than one merely suspected to be, and removing the field would break in-flight
  work for no gain.

Status: **not attempted yet.**  L1 has not landed, and their `thm:isosceles_base_angles`
currently depends on `Gap.AngleRayInvariant`, which has since become the real field
`OrderedPlane.angle_ray_invariant` — so the prerequisite exists but the proof does not.  This is
recorded as a task, not a blocker.  Note that if it succeeds, the book's *own* proof is no longer
the one formalized, which is itself worth a remark in the file.

---

## 11. Known fragilities

1. **`OnRay` was defective and the base was inconsistent — RESOLVED, see §0 and
   `FIXLOG-INCONSISTENCY.md`.**  What remains fragile is what the episode exposed: the classes
   involving `EuclidPlane`, and the `ContinuityPlane` fields, have **no machine-checked
   model** (§4.4), so their consistency rests on a paper argument of the very kind that
   already failed once.
2. **All three gap-ledger sections have now landed** (lines/triangles, angles,
   Thales/Pythagoras) and all three were absorbed by adding *fields*, without restructuring.
   Block C is therefore no longer "provisional pending the ledger"; what remains provisional is
   the area layer's producers (§9.3).
3. **`ContinuityPlane` is the assumption most likely to be criticized**, because the book
   explicitly says a continuity axiom "would be out of place here".  It is isolated in its own
   class so the criticism can be localized: every theorem that uses it says so in its signature.

   **It has TWO fields (FIX-L23-F8 — it had five).**  AUDIT-L23 §4 traced proof-term
   reachability over all 436 declarations of all nine modules and found that **three of the five
   were consumed by nothing anywhere in the project**.  In the one class whose entire rationale
   is that its consumption be visible, three dead fields inflated the advertised assumption set
   of every `[ContinuityPlane P]` signature by 60% for zero theorems.  Removed:

   | removed field | why it was safe to remove |
   |---|---|
   | `circle_ray_intersection` | zero consumers; already documented as *superseded* by `circle_line_two_points` and "retained for compatibility" — with nothing, as the sweep showed.  Also *derivable* from `circle_line_two_points` + Axiom 1 (sketch recorded at the class). |
   | `circle_circle_intersection` | zero consumers; strictly subsumed by `circle_circle_two_points` (same hypotheses, stronger conclusion).  Worst case of the three: dead **and** false in the only inhabited model the project has (`Model.ruler_refutes_circle_circle`), i.e. guarded by nothing but the vacuous `Empty` instance — the exact shape of the §0 F-1 defect. |
   | `circle_secant` | zero consumers.  It was added to the class for one step — part 2 of `thm:thales` — which `Pythagoras.lean` now proves by laying off and comparing, consuming *less*.  Its statement is **kept**, as the documented-not-assumed `Euclid.CircleSecant` (`Axioms.lean`), in the same `def … : Prop` pattern as `ParallelPostulate` and the `Divides` producers: circle geometry proper is still ahead of the formalization, and a future theorem that needs this takes it as an explicit hypothesis, which is *better* auditing than a class field, not worse. |

   **Consequences worth recording.** (a) The number of fields in this development that **no
   inhabited model satisfies** dropped from two to one — only `circle_circle_two_points` is now
   in that position.  (b) The `Model.lean` guards `ruler_circle_ray_intersection` and
   `ruler_circle_secant` were **kept** even though their fields are gone: they are free-standing
   theorems about `Circle Int`, they still compile, and they are still worth having — the first
   is the sharpest `OnRay` regression guard in the project (the only place the `X = B` disjunct
   is exercised against a circle) and the second witnesses that `CircleSecant` is not vacuous.
   A guard is worth keeping on its own merits even when the field it guarded is gone; a *field*
   is not worth keeping for the sake of its guard.  (c) `Model.emptyContinuity` now discharges
   two fields instead of five.

   **What this removal is NOT.**  It shrinks the *stated* assumption set and nothing else.  It
   does not make the base more likely to be consistent, and no result above bears on that: a
   dead field is not an inconsistency risk in itself, and removing one proves nothing about the
   two that remain.  `EuclidPlane` still has **no instance** (item 1, §4.4), so every theorem in
   the development remains conditional on a paper consistency argument of exactly the kind that
   already failed once (§0).  The audit results this fix pass acted on are all of the form
   *"no positive instance is derivable"* — they say a thing cannot be proved, never that a model
   exists.  That distinction is the difference between what is machine-checked here and what is
   not, and it must not be blurred in any summary.

   **Deferred item (AUDIT-CONSISTENCY.md F-1), now a one-field change:** split
   `circle_circle_two_points` into its own class, so that `circle_line_two_points` — satisfiable
   on the ruler — can be given a *real* `instance` checked at the class boundary rather than
   remaining a free-standing theorem.  Before FIX-L23-F8 this meant separating two fields from
   three; it now means separating one from one.
3b. **`EuclidAreaPlane` had the same dead-field defect as item 3 above, one class over
   (FIX-FINAL-1, MAJOR finding of `FINAL-AUDIT-LEAN.md`).**  It had **EIGHT fields (it has
   FIVE)**.  L3's `Euclid/Area.lean` superseded the triangle-only (A1)/(A2) route with the
   general `FigurePlane` class + the `farea_triangle` bridge, and three fields died as a result
   — found by the same kind of proof-term-reachability sweep that established FIX-L23-F8,
   independently re-verified (not just trusted from the audit) with a module-scoped sweep of all
   423 non-internal declarations across the project's nine modules. Removed:

   | removed field | why it was safe to remove |
   |---|---|
   | `triArea_congr` | zero consumers; **re-derived, not merely superseded** — `Area.lean`'s `triArea_congr_of_farea` proves the identical statement from `FigurePlane.farea_congr` + `farea_triangle`, without ever invoking the field, which is what makes the field provably redundant rather than just unused. Disclosed nowhere before this fix, unlike the next item — the doc-comment on the field itself read as though it were load-bearing ("the only instance of 'figures that can be made to coincide' the book uses"). |
   | `triArea_split` | zero consumers; L3 routes every (A2) decomposition through `FigurePlane.farea_divides` (see `farea_split_two`, used ~10 times in `Pythagoras.lean`) instead. Also disclosed nowhere before this fix. |
   | `sqArea` | zero consumers; **already disclosed as vestigial** (`Pythagoras.lean`, `REPORT-L3.md` §8) before this fix — it has no defining axiom, so no theorem about it was ever provable, and the notation `⟨AB⟩²` is the independently-defined `sqAreaOf`, which never went through this field. `REPORT-L3.md` §9's proposed fallback — a defining axiom `Square A B C D → farea [A,B,C,D] = sqArea (dist A B)`, retiring `sqAreaOf` — was **not needed**: plain deletion built clean, so no axiom was added. |

   `triArea`, `triArea_rotate` and `triArea_swap` are **live** (`triArea` is the LHS of
   `farea_triangle` and is consumed directly by `Pythagoras.lean`; the other two by
   area-relabelling arguments there) and are untouched.  As with FIX-L23-F8: this shrinks the
   *stated* assumption set and nothing else — it says nothing about whether `EuclidPlane` (which
   `EuclidAreaPlane` still requires) has a model, and it must not be summarized as progress on
   consistency.
4. **`CongruencePlane` now has two axioms where the book has two theorems** (§10).  This is the
   largest divergence from the book and must be stated in any summary, not buried.
5. **The area producers are not written** (§9.3) — the largest single remaining task, and the
   audit estimates it as more work than the rest of chapter 4 combined.
6. **The realisability discipline must be maintained** (§3): no later stage may add a general
   `Realised x → Realised y → Realised (x + y)`.  `REPORT-T3.md` §4.2 confirms nothing in the
   book needs it.
7. **The zero for angles and areas** — §3.  Conservative, but an addition; the remedy if
   objected to is written down there.
8. **`ax:three_noncollinear_points` is formalized with explicit pairwise distinctness.**  Without
   that reading the axiom is satisfied by a single point in a plane with no lines, and the whole
   development is vacuous.  Flagged in the doc-comment.
9. **`ax:parallel_postulate` is hypothetical in the right-angle magnitude `ρ`** — it has to be,
   by `rem:right_angles_exist`.  Once `prop:perpendicular_through_point` lands, derive a global
   `ρ` and restate the postulate without the hypothesis.
10. **`rem:parallel_postulate_side`.**  We formalize the book's *weaker* postulate.  If a later
    proof needs Euclid's stronger form, that is a finding to report, not a licence to strengthen
    the axiom.
11. **Audit findings not affecting Lean.**  `AUDIT-A1.md` F1 and F6–F18 are document issues.  F2
    is implemented (§3), F3 is encoded (segment additivity is Block B; betweenness existence and
    plane separation are Block C), F4 needs no Lean change, F5 is discharged by `OnRay`/`SameSide`
    being definitions.
