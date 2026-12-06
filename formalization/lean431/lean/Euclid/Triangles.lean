import Euclid.Basic

/-!
# Lines and triangles — `latex/02-lines-triangles.tex`

Stage **L1**.  This file formalizes the *statements* of `latex/02-lines-triangles.tex`, in the
order in which they occur there, and proves those of them that the axiom base of
`Euclid/Axioms.lean` actually supports.

Naming follows DESIGN.md §5: `\label{kind:foo_bar}` ⟼ `Euclid.foo_bar`, with the `kind:` prefix
dropped and the snake_case body kept verbatim; definitions naming a `Prop` are
`UpperCamelCase` (`def:triangle → Triangle`, `def:isosceles_triangle → Isosceles`,
`def:equilateral_triangle → Equilateral`, `def:congruent_triangles → CongruentTriangles`).
Every declaration below quotes the English statement it formalizes and cites its label.
(FIX-FINAL-3: this pointer was "§4" — off by one since DESIGN.md's §0 post-mortem section was
inserted, shifting later section numbers by one; verified against the current DESIGN.md, where
the naming convention is §5.)

## What is NOT here, and why  (read this before assuming the file is incomplete)

**One** labelled statement of the chapter has no declaration in this file:

* `prop:two_circles_meet_at_most_twice`

It is *not* `sorry`-ed, *not* stated in a weakened form, and no axiom was added for it.  The
reason is given in full in a block comment at the place where it would go (end of the file): the
book's proof needs `InteriorAngle D C A B` and `InteriorAngle B D C A` to be read off "C and D
lie on the same side of AB", which is false without the circle hypotheses and, with them,
requires the line `AB` to be recognised as the perpendicular bisector of `CD` — i.e. midpoints
and perpendiculars, which arrive only with `prop:perpendicular_through_point`, module 9 of
DESIGN.md §5, three files later than this one.

## The assumption this file forced into BLOCK C

Stage L1 found that `thm:equal_base_angles_isosceles`, `thm:equal_angles_equilateral` and the
book's own proof of `thm:isosceles_base_angles` are all blocked by one missing assumption:

> **`angle` was not known to depend only on the two rays at its vertex.**  Nothing licensed
> `angle A B C' = angle A B C` for `C'` on the ray `BC`, `C' ≠ B`.

L1 did **not** add it.  It isolated it as an explicit hypothesis in the `Euclid.Gap` namespace,
proved that it suffices, argued field by field that it is necessary, and reported it; the
coordinator then added it centrally as `OrderedPlane.angle_ray_invariant`.  The two theorems
above are now proved, from that field, via `Gap.angleRayInvariant`.  The whole analysis is kept
in the block comment before `equal_base_angles_isosceles`, because a field of the trusted base
now rests on it.  Nothing in `Gap` is a formalization of a label; an auditor matching labels to
statements should skip that namespace.

Everything else the book's proofs need in this chapter *is* available.  In particular the
plane-separation step flagged as `GAP-T2` in the proof of `thm:equal_base_angles_isosceles`
(FIX-FINAL-2: was a line-number citation into `02-lines-triangles.tex`, converted to a `\label`
citation per §5.8, since the number had already drifted) — "`D` between `A` and `B` forces the
ray `CD` between the rays `CA` and `CB`" — is **proved**, as `interiorAngle_of_btw`, from
BLOCK C's betweenness axioms and BLOCK A's Axiom 1, and needs no assumption at all.

## `rem:superposition_gap`

The remark has no Lean declaration of its own — it is a statement *about* the book's proof, not
a mathematical statement.  Its content is discharged structurally: `thm:sas_congruence` below is
**not proved**, it is a relabelling of the BLOCK C assumption
`CongruencePlane.sas_congruence`, and its doc-comment records that the book proves it by
superposition and that we assume it instead.  See `Euclid/Axioms.lean`, BLOCK C part (iii).

## `rem:satz5_source_error`

Likewise a remark about the source, not a mathematical statement; its content is recorded in the
block comment preceding `thm:equal_angles_equilateral` and in that theorem's doc-comment.  As
`DESIGN.md` §4 refinement 5 requires, the Lean statement of `thm:equal_angles_equilateral`
follows the **corrected** (converse) version, keeps the label name, and records the printed text
and the correction.
-/

namespace Euclid

universe u

/-! ############################################################################
    # AUXILIARY — permutations of `Collinear`, and non-degeneracy
    #
    # No label attaches to any of these; an auditor may skip them.  They exist
    # only because `Collinear` and `Triangle` are stated for an *ordered* triple
    # while the book re-lists the vertices of a triangle freely.
    ############################################################################ -/

section Aux

variable {P : Type u} [NeutralPlane P]

/-- AUXILIARY (no label).  `Collinear` does not care about the order of the first two points. -/
theorem Collinear.perm₁₂ {A B C : P} (h : Collinear A B C) : Collinear B A C := by
  obtain ⟨l, hA, hB, hC⟩ := h
  exact ⟨l, hB, hA, hC⟩

/-- AUXILIARY (no label).  `Collinear` does not care about the order of the last two points. -/
theorem Collinear.perm₂₃ {A B C : P} (h : Collinear A B C) : Collinear A C B := by
  obtain ⟨l, hA, hB, hC⟩ := h
  exact ⟨l, hA, hC, hB⟩

/-- AUXILIARY (no label).  `Collinear` is invariant under cyclic rotation. -/
theorem Collinear.rotate {A B C : P} (h : Collinear A B C) : Collinear B C A := by
  obtain ⟨l, hA, hB, hC⟩ := h
  exact ⟨l, hB, hC, hA⟩

/-- AUXILIARY (no label).  `Collinear` is invariant under reversal. -/
theorem Collinear.reverse {A B C : P} (h : Collinear A B C) : Collinear C B A := by
  obtain ⟨l, hA, hB, hC⟩ := h
  exact ⟨l, hC, hB, hA⟩

/-- AUXILIARY (no label).  Any two points lie on a common line.  Needs `ax:line_through_two_points`
for the distinct case and `ax:three_noncollinear_points` for the degenerate one. -/
theorem exists_line_through₂ [EuclidPlane P] (A C : P) : ∃ l : Line P, On A l ∧ On C l := by
  by_cases hAC : A = C
  · obtain ⟨X, Y, _Z, hXY, _, _, _⟩ := EuclidPlane.three_noncollinear_points (P := P)
    by_cases hAX : A = X
    · obtain ⟨l, ⟨hX, _⟩, _⟩ := EuclidPlane.line_through_two_points hXY
      exact ⟨l, by rw [hAX]; exact hX, by rw [← hAC, hAX]; exact hX⟩
    · obtain ⟨l, ⟨hA, _⟩, _⟩ := EuclidPlane.line_through_two_points hAX
      exact ⟨l, hA, by rw [← hAC]; exact hA⟩
  · obtain ⟨l, ⟨hA, hC⟩, _⟩ := EuclidPlane.line_through_two_points hAC
    exact ⟨l, hA, hC⟩

/-! ### The line of a betweenness relation

Three lemmas saying that a line through two of the three points of `Btw A D B` carries the
third.  They are the workhorse of every plane-separation argument below, and they are pure
consequences of `btw_collinear` (BLOCK C) and `ax:line_through_two_points` (BLOCK A). -/

/-- AUXILIARY (no label).  A line through `A` and `D` carries `B`, when `Btw A D B`. -/
theorem on₃_of_btw [EuclidPlane P] {A D B : P} (h : Btw A D B) {l : Line P}
    (hA : On A l) (hD : On D l) : On B l := by
  obtain ⟨m, hAm, hDm, hBm⟩ := NeutralPlane.btw_collinear h
  rw [line_unique (ne₁₂_of_btw h) hA hD hAm hDm]
  exact hBm

/-- AUXILIARY (no label).  A line through `A` and `B` carries `D`, when `Btw A D B`. -/
theorem on₂_of_btw [EuclidPlane P] {A D B : P} (h : Btw A D B) {l : Line P}
    (hA : On A l) (hB : On B l) : On D l := by
  obtain ⟨m, hAm, hDm, hBm⟩ := NeutralPlane.btw_collinear h
  rw [line_unique (ne₁₃_of_btw h) hA hB hAm hBm]
  exact hDm

/-- AUXILIARY (no label).  A line through `D` and `B` carries `A`, when `Btw A D B`. -/
theorem on₁_of_btw [EuclidPlane P] {A D B : P} (h : Btw A D B) {l : Line P}
    (hD : On D l) (hB : On B l) : On A l := by
  obtain ⟨m, hAm, hDm, hBm⟩ := NeutralPlane.btw_collinear h
  rw [line_unique (ne₂₃_of_btw h) hD hB hDm hBm]
  exact hAm

/-- AUXILIARY (no label).  Cutting off a vertex: if `ABC` is non-collinear and `D` lies strictly
between `A` and `B`, then `ADC` is non-collinear too. -/
theorem not_collinear_of_btw [EuclidPlane P] {A B C D : P}
    (htri : ¬ Collinear A B C) (h : Btw A D B) : ¬ Collinear A D C := by
  intro hc
  obtain ⟨l, hA, hD, hC⟩ := hc
  exact htri ⟨l, hA, on₃_of_btw h hA hD, hC⟩

/--
AUXILIARY (no label).  **A point of the base lies in the interior of the opposite angle.**

If `ACB` is a triangle and `D` lies strictly between `A` and `B`, then `D` is in the interior of
the angle `∠ACB` in the sense of `Euclid.InteriorAngle`.

This is the plane-separation fact the book uses without comment in the proof of
`thm:equal_base_angles_isosceles` ("since `D` lies on the segment `AB` strictly between `A` and
`B`, the ray `CD` lies between the rays `CA` and `CB`"), flagged there as `GAP-T2`
(FIX-FINAL-2: converted from a drifted line-number citation to a `\label` citation, §5.8).  It
is **proved here, not assumed** — from `btw_collinear`, `btw_asymm`, `btw_symm` (BLOCK C) and
`ax:line_through_two_points` (BLOCK A) alone.  In particular this half of the gap the LaTeX
flags is *not* a gap in the axiom base: `NeutralPlane` is strong enough.
-/
theorem interiorAngle_of_btw [EuclidPlane P] {A B C D : P}
    (htri : ¬ Collinear A C B) (h : Btw A D B) : InteriorAngle A C B D := by
  obtain ⟨lAB, hAab, hDab, hBab⟩ := NeutralPlane.btw_collinear h
  constructor
  · -- `D` and `B` lie on the same side of every line through `C` and `A`
    intro l hCl hAl
    have hBl : ¬ On B l := fun hB => htri ⟨l, hAl, hCl, hB⟩
    refine ⟨fun hD => hBl (on₃_of_btw h hAl hD), hBl, ?_⟩
    intro hex
    obtain ⟨X, hXl, hDXB⟩ := hex
    by_cases hXA : X = A
    · rw [hXA] at hDXB
      exact NeutralPlane.btw_asymm h hDXB
    · -- `X` lies on the line `AB`, and so does `A`; hence `l` *is* the line `AB`
      have hXab : On X lAB := by
        obtain ⟨n, hDn, hXn, hBn⟩ := NeutralPlane.btw_collinear hDXB
        have hn : n = lAB := line_unique (ne₂₃_of_btw h) hDn hBn hDab hBab
        rw [hn] at hXn
        exact hXn
      exact hBl (by rw [line_unique hXA hXl hAl hXab hAab]; exact hBab)
  · -- `D` and `A` lie on the same side of every line through `C` and `B`
    intro m hCm hBm
    have hAm : ¬ On A m := fun hA => htri ⟨m, hA, hCm, hBm⟩
    refine ⟨fun hD => hAm (on₁_of_btw h hD hBm), hAm, ?_⟩
    intro hex
    obtain ⟨X, hXm, hDXA⟩ := hex
    by_cases hXB : X = B
    · rw [hXB] at hDXA
      exact NeutralPlane.btw_asymm (NeutralPlane.btw_symm h) hDXA
    · have hXab : On X lAB := by
        obtain ⟨n, hDn, hXn, hAn⟩ := NeutralPlane.btw_collinear hDXA
        have hn : n = lAB := line_unique (Ne.symm' (ne₁₂_of_btw h)) hDn hAn hDab hAab
        rw [hn] at hXn
        exact hXn
      exact hAm (by rw [line_unique hXB hXm hBm hXab hBab]; exact hAab)

end Aux

/-! ############################################################################
    # SECTION 1 — LINES  (`sec:lines`)
    ############################################################################ -/

section Lines

variable {P : Type u} [NeutralPlane P]

/--
**`prop:two_lines_meet_in_one_point`.**

> "Let `g` and `h` be two distinct, non-parallel lines.  Then `g` and `h` meet in exactly one
> point."

The book's proof, formalized step for step: by `def:parallel` two lines that are not parallel
must meet, so there is *at least one* point of intersection; and if there were two distinct
ones, `ax:line_through_two_points` would force `g = h`, contradicting distinctness.

"Exactly one" is spelled out rather than using `∃!`, so that the statement can be read off
without unfolding a notation.
-/
theorem two_lines_meet_in_one_point [EuclidPlane P] {g h : Line P}
    (hgh : g ≠ h) (hnp : ¬ Parallel g h) :
    ∃ X : P, (On X g ∧ On X h) ∧ ∀ Y : P, On Y g → On Y h → Y = X := by
  -- at least one: otherwise `g` and `h` would be parallel by `def:parallel`
  have hmeet : ∃ X : P, On X g ∧ On X h := by
    by_contra hc
    exact hnp ⟨hgh, hc⟩
  obtain ⟨X, hXg, hXh⟩ := hmeet
  refine ⟨X, ⟨hXg, hXh⟩, ?_⟩
  -- at most one: two distinct common points would make `g` and `h` the same line
  intro Y hYg hYh
  by_contra hYX
  exact hgh (line_unique hYX hYg hXg hYh hXh)

end Lines

/-! ############################################################################
    # SECTION 2 — TRIANGLES  (`sec:triangles`)
    ############################################################################ -/

section Triangles

variable {P : Type u} [NeutralPlane P]

/-!
### `def:collinear`

> "Three points `A`, `B`, `C` lying on a common line are called *collinear*."

This definition is **already in `Euclid/Axioms.lean`** as `Euclid.Collinear`
(`Collinear A B C : Prop := ∃ l : Line P, On A l ∧ On B l ∧ On C l`), because
`ax:three_noncollinear_points` and `CongruencePlane.sas_congruence` cannot be stated without
it.  It is deliberately *not* restated here; there is exactly one declaration for the label.

The book's accompanying prose — "three collinear points need not be distinct … three points
that are *not* collinear must in particular be pairwise distinct" — is `ne_of_not_collinear`
just below.  The first half is visible in the definition itself: nothing in `Collinear` forces
distinctness.
-/

/-- AUXILIARY (no label).  The prose remark following `def:collinear`: "three points that are
*not* collinear must in particular be pairwise distinct".  Proved, not assumed. -/
theorem ne_of_not_collinear [EuclidPlane P] {A B C : P} (h : ¬ Collinear A B C) :
    A ≠ B ∧ B ≠ C ∧ A ≠ C := by
  refine ⟨?_, ?_, ?_⟩
  · intro hAB
    obtain ⟨l, hA, hC⟩ := exists_line_through₂ A C
    exact h ⟨l, hA, by rw [← hAB]; exact hA, hC⟩
  · intro hBC
    obtain ⟨l, hA, hB⟩ := exists_line_through₂ A B
    exact h ⟨l, hA, hB, by rw [← hBC]; exact hB⟩
  · intro hAC
    obtain ⟨l, hA, hB⟩ := exists_line_through₂ A B
    exact h ⟨l, hA, hB, by rw [← hAC]; exact hA⟩

/--
**`def:triangle`.**

> "Let `A`, `B`, `C` be *non-collinear* points.  We then call the three points together a
> *triangle* `ABC`.  The segments `AB`, `BC`, `CA` are called the *sides* of the triangle
> `ABC`.  By the *angle* `∠ABC` we mean the angle `β` between the two sides `AB` and `BC`."

A triangle is therefore *nothing but* three non-collinear points: the sides and the angle are
not extra data.  The sides need no representation at all — by `not:basic_notation` the length of
the side `AB` **is** `dist A B` (see DESIGN.md §1.3), and the angle at `B` **is** `angle A B C`,
the primitive of `def:primitive_notions` indexed by the book's own three-point notation.
-/
def Triangle {P : Type u} [NeutralPlane P] (A B C : P) : Prop := ¬ Collinear A B C

/-- AUXILIARY (no label).  A triangle may have its first two vertices exchanged. -/
theorem Triangle.perm₁₂ {A B C : P} (h : Triangle A B C) : Triangle B A C :=
  fun hc => h hc.perm₁₂

/-- AUXILIARY (no label).  A triangle may have its last two vertices exchanged. -/
theorem Triangle.perm₂₃ {A B C : P} (h : Triangle A B C) : Triangle A C B :=
  fun hc => h hc.perm₂₃

/-- AUXILIARY (no label).  A triangle may have its vertices cyclically rotated. -/
theorem Triangle.rotate {A B C : P} (h : Triangle A B C) : Triangle B C A :=
  fun hc => h hc.rotate.rotate

/-!
### `not:triangle_angle_shorthand` — the angle at a vertex

> "Let `ABC` be a triangle.  When it is clear which triangle is meant, we write `α` for the
> angle `∠BAC` at `A`, `β` for the angle `∠ABC` at `B`, and `γ` for the angle `∠BCA` at `C`,
> and we speak of 'the angle at `A`', 'the angle at `B`', 'the angle at `C`' respectively."

This is a *notation*, not a new object, so it becomes three abbreviating definitions.  They are
used nowhere below — every statement in this file names its angles in full, `angle B A C` rather
than `alphaOf A B C`, so that the correspondence with the English is immediate — but they are
declared because the label exists and must have a Lean counterpart.

The three defs are `alphaOf`, `betaOf`, `gammaOf` (not `α`, `β`, `γ`: single Greek letters are
used as *bound variables* for magnitudes throughout the development, and shadowing them at the
top level would be a trap).
-/

/-- `not:triangle_angle_shorthand`: `α`, "the angle at `A`" of the triangle `ABC`, i.e. `∠BAC`. -/
def alphaOf (A B C : P) : Ang P := angle B A C

/-- `not:triangle_angle_shorthand`: `β`, "the angle at `B`" of the triangle `ABC`, i.e. `∠ABC`. -/
def betaOf (A B C : P) : Ang P := angle A B C

/-- `not:triangle_angle_shorthand`: `γ`, "the angle at `C`" of the triangle `ABC`, i.e. `∠BCA`. -/
def gammaOf (A B C : P) : Ang P := angle B C A

/--
**`thm:sas_congruence` (Side-angle-side).  NOT PROVED HERE — THIS IS AN ASSUMPTION.**

> "Let `ABC`, `DEF` be two triangles such that `|AB| = |DE|`, `|BC| = |EF|`, and the angle at
> `B` equals the angle at `E`.  Then also `|AC| = |DF|`, and the angle at `A` equals the angle
> at `D`, and the angle at `C` equals the angle at `F`."

**The book proves this by superposition** — "we may superimpose the two triangles so that `E`
comes to lie on `B`, `DE` on `AB`, and `EF` on `BC`" (in the proof of `thm:sas_congruence`;
FIX-FINAL-2: was a drifted line-number citation, converted to a `\label` citation per §5.8).
That step
presupposes rigid motions of the plane, which are among neither the book's axioms nor Euclid's,
and which cannot be expressed in this language at all: there is no group of isometries here and
no way to say "pick the figure up".  `rem:superposition_gap` records the gap in the book's own
words, and `DEPENDENCIES.md` G9 lists it.

We therefore do what Hilbert does (his III.5) and **assume** SAS, as the BLOCK C field
`CongruencePlane.sas_congruence` (`Euclid/Axioms.lean`).  The declaration below is a pure
*relabelling* of that assumption from the axiom's vertex order (angle at the first-listed
vertex) to the book's (angle at the middle vertex `B`); it contains no mathematical content
beyond `dist_comm`, and it must not be read as a proof of SAS.  Every theorem downstream that
carries `[CongruencePlane P]` in its signature is resting on this assumption.
-/
theorem sas_congruence [OrderedPlane P] [CongruencePlane P] {A B C D E F : P}
    (hABC : Triangle A B C) (hDEF : Triangle D E F)
    (hAB : dist A B = dist D E) (hBC : dist B C = dist E F)
    (hβ : angle A B C = angle D E F) :
    dist A C = dist D F ∧ angle B A C = angle E D F ∧ angle B C A = angle E F D := by
  have hBA : dist B A = dist E D := by
    rw [NeutralPlane.dist_comm B A, NeutralPlane.dist_comm E D]; exact hAB
  exact CongruencePlane.sas_congruence hABC.perm₁₂ hDEF.perm₁₂ hBA hBC hβ

/--
**`def:congruent_triangles`.**

> "Two triangles `ABC` and `DEF` are called *congruent* (the author's phrase is *correspondingly
> equal*) if their sides agree in the given order, `|AB| = |DE|`, `|BC| = |EF|`, `|AC| = |DF|`,
> and their angles agree in the given order as well: the angle at `A` equals the angle at `D`,
> the angle at `B` equals the angle at `E`, and the angle at `C` equals the angle at `F`."

Congruence is **not a primitive** of this development and needs none: the book has magnitudes,
so "correspondingly equal" is literally a conjunction of six equations between `dist`s and
`angle`s.  See DESIGN.md §1.4.  (DESIGN.md sketched the third side as `dist C A = dist C' A'`;
the English says `|AC| = |DF|`, and the English is the source of truth.  The two are
interchangeable by `dist_comm`.)
-/
def CongruentTriangles (A B C D E F : P) : Prop :=
  dist A B = dist D E ∧ dist B C = dist E F ∧ dist A C = dist D F ∧
  angle B A C = angle E D F ∧ angle A B C = angle D E F ∧ angle B C A = angle E F D

/-- AUXILIARY (no label).  `thm:sas_congruence` packaged against `def:congruent_triangles`, which
is how the book reads it immediately afterwards: "if two triangles agree in two sides and in the
angle they enclose, then the two triangles are congruent" (the remark immediately following
`def:congruent_triangles`; FIX-FINAL-2: was a drifted line-number citation, converted to a
`\label` citation per §5.8).

Like `sas_congruence` itself this is a repackaging of the BLOCK C assumption, not a proof. -/
theorem congruentTriangles_of_sas [OrderedPlane P] [CongruencePlane P] {A B C D E F : P}
    (hABC : Triangle A B C) (hDEF : Triangle D E F)
    (hAB : dist A B = dist D E) (hBC : dist B C = dist E F)
    (hβ : angle A B C = angle D E F) :
    CongruentTriangles A B C D E F := by
  obtain ⟨hAC, hα, hγ⟩ := sas_congruence hABC hDEF hAB hBC hβ
  exact ⟨hAB, hBC, hAC, hα, hβ, hγ⟩

end Triangles

/-! ############################################################################
    # SECTION 2.1 — ISOSCELES TRIANGLES  (`subsec:isosceles_triangles`)
    ############################################################################ -/

section Isosceles

variable {P : Type u} [NeutralPlane P]

/--
**`def:isosceles_triangle`.**

> "A triangle `ABC` is called *isosceles at `B`* if `|AB| = |BC|`."

The vertex the triangle is isosceles *at* is the **middle** one of the three listed, so
`Isosceles A B C` reads "the triangle `ABC` is isosceles at `B`".  The `Triangle A B C`
conjunct is not an added hypothesis: the definiendum of `def:isosceles_triangle` is *a
triangle*, so being one is part of what the word abbreviates.
-/
def Isosceles (A B C : P) : Prop := Triangle A B C ∧ dist A B = dist B C

/--
**`thm:isosceles_base_angles` (Isosceles base angles — *pons asinorum*).**

> "Let `ABC` be a triangle isosceles at `B`, i.e. `|AB| = |BC|`.  Then the angle at `A` equals
> the angle at `C`."

PROVED, from `CongruencePlane.sas_congruence` and `NeutralPlane.angle_symm` alone.

**Which proof this is, and why it is not the book's.**  The book's proof (the proof of
`thm:isosceles_base_angles`; FIX-FINAL-2: was a drifted line-number citation, converted to a
`\label` citation per §5.8) extends `BA` beyond `A` to `D`, lays off `|BD|` on the ray
`BC` to get `E`, applies SAS twice and finishes by *subtracting* angles.  That argument does
**not** go through on the present axiom base, and the step that fails is identified precisely:
it needs `∠ABE = ∠ABC` "since `E` lies on the ray from `B` through `C`", i.e. it needs `angle`
to depend only on the two rays at its vertex — and no axiom of BLOCK C says so.  (The same gap
blocks `thm:equal_base_angles_isosceles`; see the long block comment below.)

What is proved here is therefore Pappus' proof, the one Hilbert also uses: apply SAS to the
triangle `BAC` and the triangle `BCA` — the *same* three points, listed in the other order.
The two sides at the common vertex `B` are interchanged, so `|BA| = |BC|` and `|BC| = |BA|`
supply the two side-equalities, and the included angles are equal by `angle_symm`
(`∠ABC = ∠CBA`), which is exactly the convention BLOCK C records as forced by the notation.
SAS then returns `∠BAC = ∠BCA`.

Nothing is weakened: this is the book's statement verbatim, on the book's hypotheses.  Only the
*proof* differs, and the difference is reported.
-/
theorem isosceles_base_angles [OrderedPlane P] [CongruencePlane P] {A B C : P}
    (h : Isosceles A B C) : angle B A C = angle B C A := by
  obtain ⟨htri, hlen⟩ := h
  have hBA : dist B A = dist B C := by
    rw [NeutralPlane.dist_comm B A]; exact hlen
  have hBC : dist B C = dist B A := hBA.symm
  have hang : angle A B C = angle C B A := NeutralPlane.angle_symm A B C
  exact (CongruencePlane.sas_congruence htri.perm₁₂ htri.rotate hBA hBC hang).2.1

/-!
############################################################################
`thm:equal_base_angles_isosceles` — the assumption it needed, and where that came from
############################################################################

> "Let `ABC` be a triangle in which the angle `∠BAC` at `A` equals the angle `∠ACB` at `C`.
> Then `|AB| = |BC|`, i.e. the triangle `ABC` is isosceles at `B`."

**Read this before reading the proof.**  When this file was first written, the theorem was
**not provable**: the axiom base had nothing making `angle` depend only on the *rays* at its
vertex, and the book's proof (like the book's proof of pons asinorum above) needs exactly that.
Stage L1 therefore did *not* state the theorem, did *not* add an axiom, and instead isolated the
missing statement as an explicit hypothesis in the `Euclid.Gap` namespace below, proving that it
is sufficient.  The coordinator has since added it centrally as the BLOCK C field
`OrderedPlane.angle_ray_invariant` (see `Axioms.lean`, whose doc-comment records the
provenance).  The theorem below is therefore proved **from that assumption**, and every use of
it is visible in the `[OrderedPlane P]` of the signature.

The analysis is kept in full, because it is the justification for a field of the trusted base
and an auditor must be able to check it.

**The book's proof.**  Assume `|AB| ≠ |BC|`; by (M1) say `|BC| < |AB|`.  Lay off `|BC|` from `A`
along `AB`, giving `D` with `|AD| = |BC|` and `A * D * B`.  Apply SAS to the triangles `CBA` and
`ADC` (matching `C↔A`, `B↔D`, `A↔C`): the included angles are `∠BCA` and `∠DAC`, the enclosing
sides are `|CB| = |AD|` and `|CA| = |AC|`.  Conclude `∠ACD = ∠BAC = ∠ACB`.  But `D` is strictly
between `A` and `B`, so the ray `CD` runs into the interior of `∠ACB` and `∠ACD < ∠ACB` —
contradiction.

**Which steps do go through.**
* `D` exists, with `Btw A D B`: `OrderedPlane.segment_construction` on the ray `AB` with
  `r = dist B C`, followed by elimination of the three other `OnRay` cases (`D = A` is excluded
  by `dist_eq_zero_iff`, `D = B` because it would give `|AB| = |BC|` against `|BC| < |AB|`,
  `Btw A B D` by `dist_lt_of_btw` against `|BC| < |AB|`).  ✔
* `InteriorAngle A C B D` follows from `Btw A D B`: that is `interiorAngle_of_btw` above, which
  is **proved** from BLOCK C's `btw_collinear`/`btw_asymm`/`btw_symm` and BLOCK A's
  `ax:line_through_two_points`.  So the plane-separation half of the `GAP-T2` note in the proof
  of `thm:equal_base_angles_isosceles` (FIX-FINAL-2: was a drifted line-number citation,
  converted to a `\label` citation per §5.8) is *not* a gap in the axiom base.  ✔
* The final contradiction, given `InteriorAngle A C B D`, is `angle_lt_of_interior`
  (`Basic.lean`) — already available.  ✔

**The step that fails.**  The SAS application needs the included angle at `A` of the triangle
`ADC` to be the hypothesis' `∠BAC`, i.e. it needs

    ∠DAC = ∠BAC     where `Btw A D B`, so `D` lies on the ray `AB`, `D ≠ A`.

`angle` is a *primitive function of three points* (`NeutralPlane.angle`).  **No field of the
axiom base relates `angle D A C` to `angle B A C`.**  Going through the base field by field:

* `angle_symm` only swaps the two arms of a single angle;
* `OrderedPlane.angle_add` adds two angles at a vertex in an `InteriorAngle` configuration —
  and `D` is *on* the arm `AB`, never in the interior of an angle at `A` with arm `AB`
  (`InteriorAngle` requires `¬ On D l` for lines `l` through `A` and `B`, which fails here);
* `OrderedPlane.angle_ne_zero`, `EuclidPlane.right_angles_equal`,
  `EuclidPlane.parallel_postulate` have no conclusion of this shape;
* `CongruencePlane.sas_congruence` can equate `angle D A C` with `angle B A C` only from
  `dist A D = dist A B`, and by the uniqueness half of `segment_construction` that forces
  `D = B`, which is exactly the case the argument excludes.

So the required equation is not derivable; the author of the book uses it silently, twice (here,
and at `:239` in the proof of `thm:isosceles_base_angles`), as "the same angle".

**What was missing.**  Hilbert does not have this problem because for him an angle *is* an
unordered pair of rays.  Here `angle` is indexed by three points, so the corresponding statement
has to be assumed:

    angle_ray_invariant :
      ∀ {A B C C' : P}, OnRay B C C' → C' ≠ B → angle A B C' = angle A B C

(one-sided; invariance in the first arm follows with `angle_symm`).  It is a **conservative
bookkeeping assumption**, not new geometry: it says only that the three-point notation `∠ABC`
denotes the angle between the *rays* `BA` and `BC`, which is what `def:primitive_notions` and
DESIGN.md §1.2 already claim it denotes ("indexing by three points … records which half-lines
are meant") — a claim that until now no axiom backed.  It is nevertheless an addition to the
trusted base, and it is the book's silent step, not the book's stated axiom.

**Sufficiency is proved, not asserted.**  The `Euclid.Gap` namespace immediately below takes the
statement as an *explicit hypothesis* and derives this theorem from it; the labelled theorem
that follows is that derivation applied to `OrderedPlane.angle_ray_invariant`.  Nothing else was
needed, which is why nothing else was added.
-/

/-! ############################################################################
    # HOW THE ASSUMPTION WAS ISOLATED  —  namespace `Gap`
    #
    # *** NOTHING IN THIS NAMESPACE IS A FORMALIZATION OF A LABEL. ***
    #
    # These declarations take `angle_ray_invariant` as an explicit HYPOTHESIS
    # rather than reading it off the class.  They are what stage L1 produced
    # BEFORE the assumption existed, to demonstrate that it is exactly what the
    # book's proof needs — no more (the derivation uses it once) and no less
    # (the field-by-field argument above).  They are kept because a field of the
    # trusted base now rests on that demonstration, and because `Axioms.lean`
    # cites `Gap.AngleRayInvariant` by name.
    #
    # An auditor matching labels to Lean statements should skip this namespace:
    # `Gap.equal_base_angles_isosceles_of_rayInvariant` is NOT the formalization
    # of `thm:equal_base_angles_isosceles`.  That label's declaration is
    # `Euclid.equal_base_angles_isosceles`, immediately after the namespace.
    ############################################################################ -/

namespace Gap

variable {P : Type u} [NeutralPlane P]

/--
**The assumption BLOCK C was missing**, written down as a `Prop` so that it can be *hypothesised*
rather than assumed.  Since stage L1 reported it, it has become the BLOCK C field
`OrderedPlane.angle_ray_invariant`, and `angleRayInvariant` below is the (trivial) bridge.

> `angle A B C'` and `angle A B C` are the same angle whenever `C'` lies on the ray `BC` and is
> distinct from the vertex `B`.

i.e. `angle` depends only on the two *rays* at its vertex, not on the two points chosen along
them.  Hilbert has no need of this because for him an angle *is* an unordered pair of rays; our
`angle` is the primitive `NeutralPlane.angle : P → P → P → Ang`, indexed by three points as the
book's own notation `∠ABC` is, and nothing so far ties the two readings together.  Invariance in
the *first* arm follows from this plus `angle_symm`, so one-sided is enough.

This is **not** stated for `C' = B`: `∠ABB` is not an angle of any configuration and nothing
should be claimed about it.
-/
def AngleRayInvariant (P : Type u) [NeutralPlane P] : Prop :=
  ∀ {A B C C' : P}, OnRay B C C' → C' ≠ B → angle A B C' = angle A B C

/-- NOT A LABEL.  The bridge: the BLOCK C field `OrderedPlane.angle_ray_invariant` is exactly
the hypothesis the conditional theorems below take.  This is the *only* place the two are tied
together, so an auditor can see at one glance that the `Gap` machinery is not smuggling in
anything else. -/
theorem angleRayInvariant [OrderedPlane P] : AngleRayInvariant P :=
  fun h hne => OrderedPlane.angle_ray_invariant h hne

/-- NOT A LABEL.  The one-sided half of the book's argument for
`thm:equal_base_angles_isosceles`: with equal base angles, the side `AB` cannot be the longer
one.  Everything the book does is here — segment transfer, the betweenness case analysis, SAS,
crossbar — and the *only* extra input is `AngleRayInvariant`. -/
theorem not_lt_of_equal_base_angles [OrderedPlane P] [CongruencePlane P] [EuclidPlane P]
    (hray : AngleRayInvariant P) {A B C : P}
    (htri : Triangle A B C) (hang : angle B A C = angle A C B) :
    ¬ (dist B C < dist A B) := by
  intro hlt
  obtain ⟨hAB, hBC, _hAC⟩ := ne_of_not_collinear htri
  have hr : dist B C ≠ 0 := dist_ne_zero hBC
  -- lay off `|BC|` from `A` along the ray `AB`  (`OrderedPlane.segment_construction`)
  obtain ⟨D, ⟨honray, hAD⟩, _⟩ := OrderedPlane.segment_construction (dist B C) hAB hr
  -- `D` falls strictly between `A` and `B`, because `|AD| = |BC| < |AB|`
  have hDbtw : Btw A D B := by
    rcases honray with hDA | hDB | hADB | hABD
    · exfalso
      rw [hDA, dist_self] at hAD
      exact hr hAD.symm
    · -- `D = B` would give `|AB| = |BC|`, contradicting `|BC| < |AB|`
      exfalso
      rw [hDB] at hAD
      rw [hAD] at hlt
      exact Magnitude.lt_irrefl _ hlt
    · exact hADB
    · exfalso
      have h1 : dist A B < dist A D := dist_lt_of_btw hABD
      rw [hAD] at h1
      exact Magnitude.lt_irrefl _ (Magnitude.lt_trans h1 hlt)
  have hDA : D ≠ A := Ne.symm' (ne₁₂_of_btw hDbtw)
  -- the ray `AD` is the ray `AB`, so the angle at `A` is unchanged  ← THE MISSING STEP
  have hangDAC : angle D A C = angle B A C := by
    rw [NeutralPlane.angle_symm D A C, NeutralPlane.angle_symm B A C]
    exact hray honray hDA
  -- SAS on the triangles `CBA` and `ADC`  (`C↔A`, `B↔D`, `A↔C`)
  have hCBA : ¬ Collinear C B A := fun hc => htri hc.reverse
  have hADC : ¬ Collinear A D C := not_collinear_of_btw htri hDbtw
  have hd1 : dist C B = dist A D := by rw [hAD, NeutralPlane.dist_comm C B]
  have hd2 : dist C A = dist A C := NeutralPlane.dist_comm C A
  have hangle : angle B C A = angle D A C :=
    (NeutralPlane.angle_symm B C A).trans (hang.symm.trans hangDAC.symm)
  have hsas := CongruencePlane.sas_congruence hCBA hADC hd1 hd2 hangle
  -- hence `∠ACD = ∠ACB`, contradicting crossbar: `D` is interior to `∠ACB`
  have heq : angle A C D = angle A C B :=
    hsas.2.2.symm.trans ((NeutralPlane.angle_symm C A B).trans hang)
  have hint : InteriorAngle A C B D := interiorAngle_of_btw (fun hc => htri hc.perm₂₃) hDbtw
  have hlt2 : angle A C D < angle A C B := angle_lt_of_interior (Ne.symm' hBC) hint
  exact Magnitude.lt_irrefl _ (heq ▸ hlt2)

/--
NOT A LABEL, and **not** a formalization of `thm:equal_base_angles_isosceles`.

> "Let `ABC` be a triangle in which the angle `∠BAC` at `A` equals the angle `∠ACB` at `C`.
> Then `|AB| = |BC|`."

— derived here **from the extra hypothesis `AngleRayInvariant P`**, which the axiom base does
not supply.  The point of the declaration is evidential: it shows that the missing statement
described above is *exactly* what blocks the book's proof, no more and no less.  The book's own
argument is followed step for step, including the "exchange the names `A` and `C`" case, which
is here just a second instantiation of `not_lt_of_equal_base_angles`.

The moment `angle_ray_invariant` is added to `OrderedPlane` (a decision for the coordinator,
**not** taken here), this becomes `Euclid.equal_base_angles_isosceles` unchanged, and
`thm:equal_angles_equilateral` follows from it by relabelling.
-/
theorem equal_base_angles_isosceles_of_rayInvariant
    [OrderedPlane P] [CongruencePlane P] [EuclidPlane P]
    (hray : AngleRayInvariant P) {A B C : P}
    (htri : Triangle A B C) (hang : angle B A C = angle A C B) :
    dist A B = dist B C := by
  rcases Magnitude.lt_trichotomy (dist A B) (dist B C) with hlt | heq | hgt
  · -- the case `|AB| < |BC|`: the same argument with `A` and `C` exchanged
    exfalso
    have htri' : Triangle C B A := fun hc => htri hc.reverse
    have hang' : angle B C A = angle C A B :=
      (NeutralPlane.angle_symm B C A).trans (hang.symm.trans (NeutralPlane.angle_symm B A C))
    refine not_lt_of_equal_base_angles hray htri' hang' ?_
    rw [NeutralPlane.dist_comm B A, NeutralPlane.dist_comm C B]
    exact hlt
  · exact heq
  · exact absurd hgt (not_lt_of_equal_base_angles hray htri hang)

end Gap

/--
**`thm:equal_base_angles_isosceles`.**

> "Let `ABC` be a triangle in which the angle `∠BAC` at `A` equals the angle `∠ACB` at `C`.
> Then `|AB| = |BC|`, i.e. the triangle `ABC` is isosceles at `B`."

PROVED, by the book's own argument (the proof of `thm:equal_base_angles_isosceles`;
FIX-FINAL-2: was a drifted line-number citation, converted to a `\label` citation per §5.8):
trichotomy on `|AB|` against `|BC|`, and the longer-side case is refuted by laying off the shorter side, applying
`thm:sas_congruence`, and contradicting the result with the crossbar comparison
`∠ACD < ∠ACB`.  The book's "in the other case we simply exchange the names `A` and `C`" is here
a second instantiation of the same lemma.

The proof is the one in `Gap.equal_base_angles_isosceles_of_rayInvariant`, applied to the BLOCK
C field `OrderedPlane.angle_ray_invariant`.  See the long block comment above for why that field
is needed, how it was isolated, and what exactly fails without it.  Note also what the
signature says: the theorem consumes `[EuclidPlane P]` (the book's Axiom 1, to name the lines of
the plane-separation argument) as well as SAS — unlike `thm:isosceles_base_angles`, which
consumes neither.
-/
theorem equal_base_angles_isosceles [OrderedPlane P] [CongruencePlane P] [EuclidPlane P]
    {A B C : P} (htri : Triangle A B C) (hang : angle B A C = angle A C B) :
    dist A B = dist B C :=
  Gap.equal_base_angles_isosceles_of_rayInvariant Gap.angleRayInvariant htri hang

end Isosceles

/-! ############################################################################
    # SECTION 2.2 — EQUILATERAL TRIANGLES  (`subsec:equilateral_triangles`)
    ############################################################################ -/

section Equilateral

variable {P : Type u} [NeutralPlane P]

/--
**`def:equilateral_triangle`.**

> "A triangle `ABC` is called *equilateral* if `|AB| = |BC| = |AC|`."

The chained equation of the English is kept as two conjuncts, in the order printed.  As with
`def:isosceles_triangle`, the `Triangle A B C` conjunct is part of what the word abbreviates,
not an extra hypothesis.
-/
def Equilateral (A B C : P) : Prop :=
  Triangle A B C ∧ dist A B = dist B C ∧ dist B C = dist A C

/--
**`thm:equilateral_angles_equal`.**

> "Let `ABC` be an equilateral triangle.  Then `∠BAC = ∠ABC = ∠ACB`, i.e. the three angles at
> `A`, `B` and `C` are equal."

PROVED, by the book's own argument (the proof of `thm:equilateral_angles_equal`;
FIX-FINAL-2: was a drifted line-number citation, converted to a `\label` citation per §5.8):
an equilateral triangle is isosceles at each of its vertices in turn, so
`thm:isosceles_base_angles` applies twice, once
to `ABC` (isosceles at `B`) and once to the relabelled triangle `BAC` (isosceles at `A`).  The
relabelling the book spells out in prose ("nothing … is special to the letter `B`") is here just
instantiation of a universally quantified theorem.

The chained equality is stated as the conjunction of the two links, in the printed order.
-/
theorem equilateral_angles_equal [OrderedPlane P] [CongruencePlane P] {A B C : P}
    (h : Equilateral A B C) :
    angle B A C = angle A B C ∧ angle A B C = angle A C B := by
  obtain ⟨htri, hABBC, hBCAC⟩ := h
  -- `ABC` is isosceles at `B`:  ∠BAC = ∠BCA
  have h₁ : angle B A C = angle B C A := isosceles_base_angles ⟨htri, hABBC⟩
  -- `BAC` is isosceles at `A` (|BA| = |AC|):  ∠ABC = ∠ACB
  have hBA : dist B A = dist A C := by
    rw [NeutralPlane.dist_comm B A]; exact hABBC.trans hBCAC
  have h₂ : angle A B C = angle A C B := isosceles_base_angles ⟨htri.perm₁₂, hBA⟩
  refine ⟨?_, h₂⟩
  -- ∠BCA = ∠ACB by `angle_symm`, so the two chains meet
  have h₃ : angle B C A = angle A C B := NeutralPlane.angle_symm B C A
  exact h₁.trans (h₃.trans h₂.symm)

/-!
############################################################################
`rem:satz5_source_error` and `thm:equal_angles_equilateral`
############################################################################

`rem:satz5_source_error` is a remark about the German source and has no mathematical content of
its own, hence no declaration.  Its content, for the record:

> the German original prints, as its next theorem, a verbatim repetition of the statement of
> `thm:equilateral_angles_equal`, although the surrounding prose promises *the converse* and the
> printed proof underneath actually establishes the converse.  This is a copy-paste error in the
> source; the English edition states the converse, which is what the printed proof proves.

`thm:equal_angles_equilateral` below is that converse — **the English statement, not the German
printed one**, as `rem:satz5_source_error` directs.  The label is kept, per DESIGN.md §4
refinement 5 (gap G11: where the book's statement is wrong as printed, the Lean statement
follows the corrected version and keeps the label name).
-/

/--
**`thm:equal_angles_equilateral`** — the converse of `thm:equilateral_angles_equal`, and the
correction of the German original's Satz 5.

> "Let `ABC` be a triangle in which the three angles `∠BAC`, `∠ABC`, `∠ACB` are equal.  Then
> `ABC` is equilateral."

**Source error (`rem:satz5_source_error`, `DEPENDENCIES.md` G11).**  The German original prints
here a verbatim repetition of the statement of `thm:equilateral_angles_equal`, although the
surrounding prose promises "es fehlt noch die Gegenrichtung" and the proof printed underneath
begins "by hypothesis `∠BAC = ∠ABC`" and derives `|AB| = |AC| = |BC|` — i.e. it proves the
converse.  The duplication is a copy-paste error.  **Formalized here is the English edition's
statement, the converse**, which is what the printed proof establishes.

PROVED, by the book's own argument (the proof of `thm:equal_angles_equilateral`; FIX-FINAL-2:
was a drifted line-number citation, converted to a `\label` citation per §5.8): two
applications of `thm:equal_base_angles_isosceles` with the vertices read in different orders, exactly as
`thm:equilateral_angles_equal` applies `thm:isosceles_base_angles` twice.
-/
theorem equal_angles_equilateral [OrderedPlane P] [CongruencePlane P] [EuclidPlane P]
    {A B C : P} (htri : Triangle A B C)
    (h₁ : angle B A C = angle A B C) (h₂ : angle A B C = angle A C B) :
    Equilateral A B C := by
  -- in the triangle `ACB`: the angle at the first vertex `A` equals that at the third, `B`
  have hACB : dist A C = dist C B :=
    equal_base_angles_isosceles htri.perm₂₃ ((NeutralPlane.angle_symm C A B).trans h₁)
  -- in the triangle `BAC`: the angle at the first vertex `B` equals that at the third, `C`
  have hBAC : dist B A = dist A C :=
    equal_base_angles_isosceles htri.perm₁₂ (h₂.trans (NeutralPlane.angle_symm A C B))
  have hAB : dist A B = dist A C := by
    rw [← NeutralPlane.dist_comm A B] at hBAC
    exact hBAC
  have hAC : dist A C = dist B C := by
    rw [NeutralPlane.dist_comm B C]
    exact hACB
  exact ⟨htri, hAB.trans hAC, hAC.symm⟩

end Equilateral

/-! ############################################################################
    # SECTION 3 — A FIRST RESULT ABOUT CIRCLES  (`sec:first_circle_result`)
    ############################################################################

`prop:two_circles_meet_at_most_twice` — **NOT FORMALIZED.**

> "Let `K` and `L` be circles with two distinct centers `A` and `B`.  Then `K` and `L` have at
> most two points of intersection that do not lie on the line `AB`.  If there are two such
> points of intersection, they lie on different sides of the line `AB`."

The whole proposition reduces, exactly as the book's proof does, to the lemma

    C, D on both circles, off the line `AB`, on the *same* side of `AB`  ⟹  C = D

(the "at most two" half then follows from `NeutralPlane.two_sides`, since three points off a
line cannot be pairwise on opposite sides).  That lemma is where the work is, and it is blocked
at two independent places:

1. **The two strict angle inequalities.**  The book's proof gets `∠ADC = ∠DCA` and
   `∠BDC = ∠DCB` from `thm:isosceles_base_angles` (available), and then asserts
   `∠DCB < ∠DCA` and `∠ADC < ∠BDC` "from the configuration", i.e. that the ray `CB` lies between
   the rays `CD` and `CA`, and the ray `DA` between the rays `DB` and `DC`.  In our language
   those are `InteriorAngle D C A B` and `InteriorAngle B D C A`, after which
   `angle_lt_of_interior` (`Basic.lean`) does deliver both inequalities and the contradiction.
   But **deriving those two `InteriorAngle` facts from "C and D lie on the same side of AB" is
   not possible with the plane-separation stock of BLOCK C**, and — as the LaTeX itself flags in
   the proof of `prop:two_circles_meet_at_most_twice` (`GAP-T2`, "it is the only thing standing
   between the hypothesis and the contradiction; without it the proof does not go through";
   FIX-FINAL-2: was a drifted line-number citation, converted to a `\label` citation per §5.8)
   — it is the load-bearing step of the entire proposition.  `NeutralPlane.pasch` and
   `NeutralPlane.two_sides` are the
   only separation assumptions available; neither has a conclusion asserting that a point lies
   in the interior of an angle, and `OrderedPlane.crossbar` runs the other way (it *consumes*
   an `InteriorAngle` hypothesis, it does not produce one).  Note also that the implication is
   simply false without the circle hypotheses — "C, D on the same side of AB" alone does not put
   B inside `∠DCA` — so any derivation has to route through `|AC| = |AD|` and `|BC| = |BD|`,
   i.e. through the (still unformalized) fact that `AB` is the perpendicular bisector of `CD`.
   That needs midpoints and perpendiculars, which arrive only with
   `prop:perpendicular_through_point` in `Euclid/Congruence.lean` (module 9 of DESIGN.md §5) —
   three files later than this one.

2. *(Resolved.)*  A second obstacle — transferring an angle from one point of a ray to another —
   was removed when `OrderedPlane.angle_ray_invariant` was added centrally following the L1
   report.  Obstacle (1) is untouched by it and remains.

No declaration, no `sorry`, no weakened variant, and no new axiom.  Reported instead.  Note
that DESIGN.md §6 assigns this label to `Euclid/Circles.lean` (module 8), *after*
`Euclid/Congruence.lean`; the dependency found here is evidence that that ordering is wrong —
it needs perpendicular bisectors, so it should come after module 9, not before.  (FIX-FINAL-3:
was "§5" — off by one since DESIGN.md's §0 post-mortem section was inserted; the module chain
is §6 in the current DESIGN.md.)
-/

/-! ############################################################################
    # AUDIT
    #
    # Machine-checked assertions that nothing in this file rests on a
    # project-local `axiom`.  `#print axioms` lists at most Lean's own three
    # (`propext`, `Classical.choice`, `Quot.sound`); the assumptions of the book
    # and of BLOCK C live in the *hypotheses* of each theorem, where an auditor
    # can see them, and never in this list.  If anybody adds an `axiom` command
    # to `Euclid/` and it reaches one of these theorems, the build goes red.
    ############################################################################ -/

/-- info: 'Euclid.two_lines_meet_in_one_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_lines_meet_in_one_point

/-- info: 'Euclid.ne_of_not_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ne_of_not_collinear

/-- info: 'Euclid.sas_congruence' does not depend on any axioms -/
#guard_msgs in
#print axioms sas_congruence

/-- info: 'Euclid.congruentTriangles_of_sas' does not depend on any axioms -/
#guard_msgs in
#print axioms congruentTriangles_of_sas

/-- info: 'Euclid.isosceles_base_angles' does not depend on any axioms -/
#guard_msgs in
#print axioms isosceles_base_angles

/-- info: 'Euclid.equilateral_angles_equal' does not depend on any axioms -/
#guard_msgs in
#print axioms equilateral_angles_equal

/-- info: 'Euclid.equal_base_angles_isosceles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms equal_base_angles_isosceles

/-- info: 'Euclid.equal_angles_equilateral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms equal_angles_equilateral

/-- info: 'Euclid.interiorAngle_of_btw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interiorAngle_of_btw

/-- info: 'Euclid.Gap.equal_base_angles_isosceles_of_rayInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gap.equal_base_angles_isosceles_of_rayInvariant

end Euclid
