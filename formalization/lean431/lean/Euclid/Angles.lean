import Euclid.Order
import Euclid.Triangles

/-!
# Angles — `latex/03-angles.tex`

Stage **L2**.  This file formalizes the *statements* of `latex/03-angles.tex` in the order in
which they occur there, and proves those the axiom base of `Euclid/Axioms.lean` supports.

Naming follows DESIGN.md §5: `\label{kind:foo_bar}` ⟼ `Euclid.foo_bar`, prefix dropped, body
kept verbatim; definitions naming a `Prop` are `UpperCamelCase`.  Every labelled declaration
quotes the English statement and cites its label.

**Scope — this file is seven of DESIGN.md §6's planned modules.**  FIX-L23-F11: the work plan
put `Lines`, `Circles`, `Congruence`, `Angles`, `TriangleAngles`, `Transversals` and `AngleSum`
in seven separate files (§6, modules 5 and 8–13).  They are the seven *sections* of this one
file instead, because the chapter-3 results are too tightly interdependent to split without
either circular imports or an artificial ordering — see the routing note below on the
bisection / perpendicular / adjacent-angle cycle.  `Euclid/Lines.lean` and its six siblings do
not exist and will not; DESIGN.md §6.1 records the actual chain.

**Citations into the LaTeX are by `\label`, never by line number.**  FIX-L23-F7: the chapter
has been edited since this file was written (commit `673eda3`), which invalidated every line
number in it wholesale; the prose was right in each case and only the pointer was wrong, which
is the worst kind of stale reference because it lands an auditor on unrelated text.  Labels are
stable under editing and the chapter already labels everything.  (The only line numbers left
here point into `original/werkzeuge.tex`, the untouched German source, where they are stable.)

## THE CIRCULARITY CONSTRAINT — what this file is organized around

`latex/REPORT-T3.md` §1 (and the independent audit A3 in the same file) established that the
chapter is **not circular**, and identified exactly why.  The two facts to preserve:

1. **`prop:exterior_angle_greater` is a STRICT INEQUALITY, proved in neutral geometry.**  The
   sharper form "the exterior angle *equals* the sum of the two opposite interior angles"
   presupposes the angle sum; the inequality feeds
   `prop:same_side_interior_two_right_implies_parallel` → Playfair-existence → the angle sum, so
   using the equality form anywhere in that chain would prove the angle sum from itself.  **The
   equality form appears nowhere in this file.**
2. **The two directions of the parallel/transversal biconditional are kept apart**, and only one
   of them consumes the parallel postulate.

### How the postulate is made visible in the signatures

`EuclidPlane` bundles all of the book's axioms, Axiom 5 included, so `[EuclidPlane P]` in a
signature cannot by itself say whether the parallel postulate was used.  Instead:

* `Euclid.ParallelPostulate P` is a **`Prop` of this file** stating exactly the content of the
  field `EuclidPlane.parallel_postulate`;
* every theorem that needs Axiom 5 takes it as an **explicit hypothesis** `(hPP : …)`;
* every theorem that does *not* need it does *not* take it, and **never mentions
  `EuclidPlane.parallel_postulate`**.  That is mechanically checkable:

      grep -n 'EuclidPlane.parallel_postulate' lean/Euclid/Angles.lean

  returns exactly **one** line, inside `parallelPostulate_of_euclidPlane`, which is the bridge
  making the hypothesis dischargeable from the book's axiom.

The resulting split, matching `REPORT-T3.md` §1.1 line for line:

| result | Axiom 5? |
|---|---|
| `exterior_angle_greater` | **no** — absolute |
| `same_side_interior_two_right_implies_parallel` | **no** — absolute |
| `playfair_parallel_postulate_existence` | **no** — absolute |
| `parallel_transversal_angles` | **yes** — the only invocation in the chapter |
| `playfair_parallel_postulate` (uniqueness half) | **yes**, via the above |
| `parallel_transitive` | **yes**, via the above |
| `triangle_angle_sum` | **yes**, via the above |

## Continuity

The constructions of §1 of the chapter (segment bisection, angle bisection, the perpendicular)
go through circle intersections, so they carry `[ContinuityPlane P]` — the assumption
`rem:intersection_gap` says the book explicitly declines to make.  Everything downstream of
`prop:adjacent_angles_two_right` inherits it, and that is deliberately visible rather than
hidden: `[ContinuityPlane P]` appears in the signature of every result that consumes it.
-/

namespace Euclid

universe u

/-! ############################################################################
    # AUXILIARY — the plane-separation toolkit
    #
    # No label attaches to anything in this section; an auditor may skip it.
    # It exists because `NeutralPlane` states plane separation in the negative
    # form `two_sides`, and every argument of this chapter is phrased in terms of
    # "the two sides of a line".
    ############################################################################ -/

section Separation

variable {P : Type u} [NeutralPlane P]

/-- AUXILIARY (no label).  "`A` and `B` lie on opposite sides of `l`" — the negation whose
absence is `Euclid.SameSide`.  A definition, not an assumption. -/
def Sep (l : Line P) (A B : P) : Prop := ∃ X : P, On X l ∧ Btw A X B

/-- AUXILIARY (no label).  Being separated is symmetric. -/
theorem Sep.symm {l : Line P} {A B : P} (h : Sep l A B) : Sep l B A := by
  obtain ⟨X, hX, hb⟩ := h
  exact ⟨X, hX, NeutralPlane.btw_symm hb⟩

/-- AUXILIARY (no label).  Lying on the same side is symmetric. -/
theorem SameSide.symm {l : Line P} {A B : P} (h : SameSide l A B) : SameSide l B A :=
  ⟨h.2.1, h.1, fun hs => h.2.2 (Sep.symm (l := l) hs)⟩

/-- AUXILIARY (no label).  A point off `l` is on the same side of `l` as itself. -/
theorem sameSide_refl {l : Line P} {A : P} (h : ¬ On A l) : SameSide l A A :=
  ⟨h, h, fun ⟨_, _, hb⟩ => (NeutralPlane.btw_ne hb).2.2 rfl⟩

/-- AUXILIARY (no label).  Two points off `l` either lie on the same side or are separated. -/
theorem sameSide_or_sep {l : Line P} {A B : P} (hA : ¬ On A l) (hB : ¬ On B l) :
    SameSide l A B ∨ Sep l A B := by
  by_cases h : Sep l A B
  · exact Or.inr h
  · exact Or.inl ⟨hA, hB, h⟩

/-- AUXILIARY (no label).  A point of `l` lying between `A` and `B` separates them. -/
theorem sep_of_btw {l : Line P} {A S B : P} (hS : On S l) (h : Btw A S B) : Sep l A B :=
  ⟨S, hS, h⟩

/-- AUXILIARY (no label).  **`two_sides` in the positive form.**  If `l` separates `A` from `B`
and `A` from `C`, then `B` and `C` are on the same side of `l`.  This is the workhorse: it is
the only way this development ever *produces* a `SameSide`. -/
theorem sameSide_of_sep_sep {l : Line P} {A B C : P}
    (hA : ¬ On A l) (hB : ¬ On B l) (hC : ¬ On C l)
    (h₁ : Sep l A B) (h₂ : Sep l A C) : SameSide l B C :=
  ⟨hB, hC, NeutralPlane.two_sides hA hB hC h₁ h₂⟩

/-- AUXILIARY (no label).  A line has only two sides: a point off `l` lies on the same side as
one of two points that `l` separates. -/
theorem sameSide_of_sep {l : Line P} {Q B C : P}
    (hQ : ¬ On Q l) (hB : ¬ On B l) (hC : ¬ On C l) (h : Sep l B C) :
    SameSide l Q B ∨ SameSide l Q C := by
  by_cases h₁ : Sep l Q B
  · by_cases h₂ : Sep l Q C
    · exact absurd h (NeutralPlane.two_sides hQ hB hC h₁ h₂)
    · exact Or.inr ⟨hQ, hC, h₂⟩
  · exact Or.inl ⟨hQ, hB, h₁⟩

/-- AUXILIARY (no label).  **Transitivity of "same side", from Pasch.**  Stated with the
non-degeneracy hypothesis Pasch needs; every application below supplies it.

`two_sides` alone does *not* give this — it runs the other way — and the derivation is exactly
Pasch's axiom applied to the triangle `ACB`. -/
theorem sameSide_trans {l : Line P} {A B C : P} (hncol : ¬ Collinear A B C)
    (h₁ : SameSide l A B) (h₂ : SameSide l B C) : SameSide l A C := by
  refine ⟨h₁.1, h₂.2.1, ?_⟩
  intro hsep
  rcases NeutralPlane.pasch (fun hc => hncol (Collinear.perm₂₃ hc)) h₁.1 h₂.2.1 h₁.2.1 hsep with h | h
  · exact h₁.2.2 h
  · obtain ⟨Z, hZ, hb⟩ := h
    exact h₂.2.2 ⟨Z, hZ, NeutralPlane.btw_symm hb⟩

end Separation

section LineAux

variable {P : Type u} [NeutralPlane P] [EuclidPlane P]

/-- AUXILIARY (no label).  Some point is off any given line.  From
`ax:three_noncollinear_points`. -/
theorem exists_off_line (l : Line P) : ∃ Q : P, ¬ On Q l := by
  obtain ⟨A, B, C, -, -, -, hncol⟩ := EuclidPlane.three_noncollinear_points (P := P)
  by_cases hA : On A l
  · by_cases hB : On B l
    · by_cases hC : On C l
      · exact absurd ⟨l, hA, hB, hC⟩ hncol
      · exact ⟨C, hC⟩
    · exact ⟨B, hB⟩
  · exact ⟨A, hA⟩

/-- AUXILIARY (no label).  A line that carries one point carries a second, distinct one.  This
is `ax:line_infinite` used with the degenerate segment `AA`. -/
theorem exists_ne_on_line {l : Line P} {A : P} (hA : On A l) : ∃ B : P, On B l ∧ B ≠ A := by
  obtain ⟨C, hC, hlt⟩ := EuclidPlane.line_infinite l A A hA hA
  refine ⟨C, hC, ?_⟩
  intro h
  rw [h, dist_self] at hlt
  exact Magnitude.lt_irrefl _ hlt

/-- AUXILIARY (no label).  A point of `l` other than `A` and `B` cannot be on a line through
`A` and `B` unless that line is `l`.  Packaging of `line_unique`. -/
theorem on_of_on_line_of_ne {l m : Line P} {A B X : P} (hAB : A ≠ B)
    (hAl : On A l) (hBl : On B l) (hAm : On A m) (hBm : On B m) (hX : On X m) : On X l := by
  rw [line_unique hAB hAl hBl hAm hBm]; exact hX

/-- AUXILIARY (no label).  A second line through a point `S` of `l` misses every other point
of `l`.  (Two distinct lines meet at most once, in the form the side arguments need.) -/
theorem not_on_of_other_line {l m : Line P} {S X Q : P}
    (hSl : On S l) (hSm : On S m) (hQm : On Q m) (hQl : ¬ On Q l)
    (hXl : On X l) (hXS : X ≠ S) : ¬ On X m := by
  intro hXm
  exact hQl (by rw [line_unique hXS hXl hSl hXm hSm]; exact hQm)

/-- AUXILIARY (no label).  If `S` lies on `l` and `E` does not, then a point beyond `E` on the
ray `SE` is on the same side of `l` as `E`.  ("Prolonging away from the line does not cross
it.") -/
theorem sameSide_of_btw_vertex {l : Line P} {S E F : P} (hS : On S l) (hE : ¬ On E l)
    (h : Btw S E F) : SameSide l E F := by
  obtain ⟨n, hSn, hEn, hFn⟩ := NeutralPlane.btw_collinear h
  have hF : ¬ On F l := by
    intro hFl
    exact hE (on_of_on_line_of_ne (ne₁₃_of_btw h) hS hFl hSn hFn hEn)
  refine ⟨hE, hF, ?_⟩
  intro ⟨X, hXl, hXb⟩
  obtain ⟨n', hEn', hXn', hFn'⟩ := NeutralPlane.btw_collinear hXb
  have hnn : n' = n := line_unique (ne₂₃_of_btw h) hEn' hFn' hEn hFn
  have hXn : On X n := by rw [← hnn]; exact hXn'
  by_cases hXS : X = S
  · rw [hXS] at hXb
    exact NeutralPlane.btw_asymm h hXb
  · exact hE (on_of_on_line_of_ne hXS hXl hS hXn hSn hEn)

end LineAux

/-! ############################################################################
    # AUXILIARY — rays at a point, and the ordering of rays in a half-plane
    #
    # `REPORT-T3.md` §2.2 lists this as appeal kind (i): "of two distinct rays
    # from `X` into the same side of a line through `X`, one runs inside the
    # angle formed by the other and a fixed boundary ray".  The audit expected it
    # to need an axiom.  IT DOES NOT: `ray_trichotomy` below derives it from
    # `NeutralPlane.two_sides` and `ax:line_through_two_points` alone.  This is
    # reported as a *reduction* of the gap ledger, not as a new assumption.
    ############################################################################ -/

section Rays

variable {P : Type u} [NeutralPlane P] [EuclidPlane P]

omit [EuclidPlane P] in
/-- AUXILIARY (no label).  Two points of a line `g`, on the same side of a line `l` that meets
`g` at `A`, lie on the same ray of `g` from `A`.

(An earlier draft of this lemma carried an extra disjunct `V = U`, forced by the defect of
`Euclid.OnRay` recorded in DESIGN.md §0.  L0 repaired `OnRay` mid-session; the disjunct is
gone.) -/
theorem onRay_of_sameSide {l g : Line P} {A U V : P} (hAl : On A l) (hAg : On A g)
    (hUg : On U g) (hVg : On V g) (hU : ¬ On U l) (hV : ¬ On V l) (h : SameSide l U V) :
    OnRay A U V := by
  by_cases hUV : V = U
  · rw [hUV]; exact onRay_self A U
  have hUA : U ≠ A := fun he => hU (he ▸ hAl)
  have hAV : A ≠ V := fun he => hV (he ▸ hAl)
  rcases NeutralPlane.btw_total hUg hAg hVg hUA hAV (fun he => hUV he.symm) with hb | hb | hb
  · exact absurd (sep_of_btw hAl hb) h.2.2
  · exact Or.inr (Or.inr (Or.inr hb))
  · exact Or.inr (Or.inr (Or.inl (NeutralPlane.btw_symm hb)))

/-- AUXILIARY (no label).  Two points beyond `S` on the prolongations of the *same* segment
`AS` lie on one ray from `S`.  ("The opposite ray of a given ray is unique.")

The proof is the one plane-separation trick this file uses over and over: pick an auxiliary
line through `S` missing the configuration, and read the conclusion off `two_sides`. -/
theorem sameRay_of_btw_btw {A S D E : P} (h₁ : Btw A S D) (h₂ : Btw A S E) :
    OnRay S D E := by
  by_cases hED : E = D
  · rw [hED]; exact onRay_self S D
  obtain ⟨l₀, ⟨hAl, hSl⟩, -⟩ := EuclidPlane.line_through_two_points (ne₁₂_of_btw h₁)
  have hDl : On D l₀ := on₃_of_btw h₁ hAl hSl
  have hEl : On E l₀ := on₃_of_btw h₂ hAl hSl
  have hSD : S ≠ D := ne₂₃_of_btw h₁
  have hSE : S ≠ E := ne₂₃_of_btw h₂
  have hAS : A ≠ S := ne₁₂_of_btw h₁
  rcases NeutralPlane.btw_total hDl hSl hEl (Ne.symm' hSD) hSE (fun he => hED he.symm) with
    hb | hb | hb
  · -- `Btw D S E` is impossible: `D` and `E` are on the *same* side of any auxiliary line
    -- through `S`, being both separated from `A` by it.
    exfalso
    obtain ⟨Q, hQ⟩ := exists_off_line l₀
    have hSQ : S ≠ Q := fun he => hQ (he ▸ hSl)
    obtain ⟨m, ⟨hSm, hQm⟩, -⟩ := EuclidPlane.line_through_two_points hSQ
    have hAm : ¬ On A m := not_on_of_other_line hSl hSm hQm hQ hAl hAS
    have hDm : ¬ On D m := not_on_of_other_line hSl hSm hQm hQ hDl (Ne.symm' hSD)
    have hEm : ¬ On E m := not_on_of_other_line hSl hSm hQm hQ hEl (Ne.symm' hSE)
    exact (sameSide_of_sep_sep hAm hDm hEm (sep_of_btw hSm h₁) (sep_of_btw hSm h₂)).2.2
      (sep_of_btw hSm hb)
  · exact Or.inr (Or.inr (Or.inr hb))
  · exact Or.inr (Or.inr (Or.inl (NeutralPlane.btw_symm hb)))

variable [OrderedPlane P]

omit [EuclidPlane P] in
/-- AUXILIARY (no label).  `OrderedPlane.angle_ray_invariant`, under a shorter name. -/
theorem angle_of_ray {A B C C' : P} (h : OnRay B C C') (hne : C' ≠ B) :
    angle A B C' = angle A B C :=
  OrderedPlane.angle_ray_invariant h hne

omit [EuclidPlane P] in
/-- AUXILIARY (no label).  The same, in the first arm (via `angle_symm`). -/
theorem angle_of_ray_left {A A' B C : P} (h : OnRay B A A') (hne : A' ≠ B) :
    angle A' B C = angle A B C := by
  rw [NeutralPlane.angle_symm A' B C, NeutralPlane.angle_symm A B C]
  exact angle_of_ray h hne

omit [OrderedPlane P] in
/--
AUXILIARY (no label).  **The ordering of the rays of a half-plane — derived, not assumed.**

Let `l` be a line, `S` a point of it, `A` and `D` the two directions of `l` at `S`
(`Btw A S D`), and let `U` and `C` be two points on one and the same side of `l`.  Then either
`C` lies on the ray `SU`, or `C` is interior to the angle `∠ASU`, or `C` is interior to the
angle `∠USD`.

This is `REPORT-T3.md` §2.2 appeal (i), used in `lem:angle_transfer_unique` and in
`prop:adjacent_angles_two_right`, and the audit lists it among the things a Lean base must
supply.  **No assumption is needed**: the case split is on which side of the line `SU` the
point `C` lies, and `NeutralPlane.two_sides` decides it.
-/
theorem ray_trichotomy {l : Line P} {A S D U C : P}
    (hAl : On A l) (hSl : On S l) (hbtw : Btw A S D)
    (hU : ¬ On U l) (hC : ¬ On C l) (hside : SameSide l C U) :
    OnRay S U C ∨ InteriorAngle A S U C ∨ InteriorAngle U S D C := by
  have hDl : On D l := on₃_of_btw hbtw hAl hSl
  have hAS : A ≠ S := ne₁₂_of_btw hbtw
  have hSD : S ≠ D := ne₂₃_of_btw hbtw
  have hSU : S ≠ U := fun he => hU (he ▸ hSl)
  obtain ⟨m, ⟨hSm, hUm⟩, -⟩ := EuclidPlane.line_through_two_points hSU
  have hAm : ¬ On A m := not_on_of_other_line hSl hSm hUm hU hAl hAS
  have hDm : ¬ On D m := not_on_of_other_line hSl hSm hUm hU hDl (Ne.symm' hSD)
  by_cases hCm : On C m
  · exact Or.inl (onRay_of_sameSide hSl hSm hUm hCm hU hC hside.symm)
  refine Or.inr ?_
  rcases sameSide_or_sep hCm hAm with hsame | hsep
  · -- `C` and `A` on the same side of `SU`: then `C` is interior to `∠ASU`
    refine Or.inl ⟨?_, ?_⟩
    · intro n hSn hAn
      rw [← line_unique hAS hAl hSl hAn hSn]; exact hside
    · intro n hSn hUn
      rw [← line_unique hSU hSm hUm hSn hUn]; exact hsame
  · -- `C` and `A` on opposite sides of `SU`, and so are `A` and `D`; hence `C` and `D` agree
    refine Or.inr ⟨?_, ?_⟩
    · intro n hSn hUn
      rw [← line_unique hSU hSm hUm hSn hUn]
      exact sameSide_of_sep_sep hAm hCm hDm (Sep.symm hsep) (sep_of_btw hSm hbtw)
    · intro n hSn hDn
      rw [← line_unique (Ne.symm' hSD) hDl hSl hDn hSn]; exact hside

omit [EuclidPlane P] [OrderedPlane P] in
/-- AUXILIARY (no label).  The interior of an angle does not care which arm is named first. -/
theorem InteriorAngle.symm {A C B D : P} (h : InteriorAngle A C B D) : InteriorAngle B C A D :=
  ⟨h.2, h.1⟩

end Rays

/-! ############################################################################
    # CHAPTER SECTION 1 — `sec:sss_and_constructions`
    #
    # THE ORDER OF THIS SECTION IS NOT THE CHAPTER'S, AND THE REASON IS
    # MATHEMATICAL, NOT COSMETIC.  The chapter runs
    #
    #   sss -> angle_bisection -> segment_bisection -> perpendicular_through_point
    #
    # and proves `prop:segment_bisection` *from* `prop:angle_bisection`.  We run
    #
    #   sss -> perpendicular_through_point -> (section 2: adjacent, straight)
    #       -> segment_bisection -> angle_bisection
    #
    # because on this axiom base the book's route does not close: its
    # `prop:angle_bisection` needs to know that the second circle intersection
    # `F` lies *inside* the angle, and the only proof of that we could find goes
    # through the midpoint of `DE`, i.e. through segment bisection.  Turning the
    # implication round costs nothing — `prop:segment_bisection` is proved
    # directly from the two circle intersections, and `prop:angle_bisection` then
    # follows from it in four lines — and it is honest: both propositions are
    # stated exactly as the chapter states them.  The one extra input the direct
    # proof of segment bisection needs is
    # `prop:straight_angle_forces_equal_lines`, which lives in chapter section 2
    # and does not depend on either bisection.  There is no circularity; the
    # dependency graph is recorded in `lean/REPORT-L2.md`.
    ############################################################################ -/

section Constructions

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]

/-! ### `def:half_line`

> "Let `g` be a line and let `S` be a point on `g`.  The point `S` divides `g` into two
> *halves*, also called the two *rays* of `g` emanating from `S`; `S` itself belongs to both.
> For a point `A ≠ S` on `g` we write `SA` for the half of `g` emanating from `S` that contains
> `A`, and we call the other half the *opposite ray*."

The notion is **already in `Euclid/Axioms.lean`** as `Euclid.OnRay`

    OnRay A B X := X = A ∨ X = B ∨ Btw A X B ∨ Btw A B X   -- FIX-L23-F1: quote the ACTUAL
                                                           -- definition (Axioms.lean).

introduced there to discharge audit finding F5; it is deliberately not redefined here, exactly
as stage L1 did not redefine `def:collinear`.  What the definition *asserts* — that `S` divides
`g` into exactly two halves — is the theorem `half_line` below, which is **proved**, not
assumed.

**All four disjuncts are load-bearing, and `X = B` especially so.**  An earlier revision of
`Euclid.OnRay` omitted the `X = B` disjunct — the ray did not contain its own defining point —
and that omission is exactly what made the axiom base *inconsistent*:
`[NeutralPlane P] [OrderedPlane P] [EuclidPlane P] → False` had an eight-line proof via
`OrderedPlane.segment_construction` at `r = dist A B`.  See AUDIT-L1 finding F-1 (CRITICAL),
the repair in `FIXLOG-INCONSISTENCY.md`, the history note at `Euclid/Axioms.lean`'s `OnRay`,
and the regression guard `instance : OrderedPlane Model.Ruler` in `Euclid/Model.lean`, which
cannot be built if the disjunct is ever dropped again.  Do not "simplify" this definition. -/

omit [OrderedPlane P] in
/--
**`def:half_line`, the assertion it contains.**

> "The point `S` divides `g` into two halves."

Given the two directions `A` and `D` of `g` at `S` (`Btw A S D`), every point `X` of `g` other
than `S` lies on the ray `SA` or on the ray `SD`.

-/
theorem half_line {g : Line P} {S A D X : P} (hSg : On S g) (hAg : On A g) (hXg : On X g)
    (hbtw : Btw A S D) (hXS : X ≠ S) :
    OnRay S A X ∨ OnRay S D X := by
  by_cases hXA : X = A
  · exact Or.inl (by rw [hXA]; exact onRay_self S A)
  rcases NeutralPlane.btw_total hAg hSg hXg (ne₁₂_of_btw hbtw) (Ne.symm' hXS)
      (fun he => hXA he.symm) with hb | hb | hb
  · exact Or.inr (sameRay_of_btw_btw hbtw hb)
  · exact Or.inl (Or.inr (Or.inr (Or.inr hb)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (NeutralPlane.btw_symm hb))))

omit [EuclidPlane P] in
/--
**`thm:sss_congruence` (Side-side-side).  NOT PROVED HERE — THIS IS AN ASSUMPTION.**

> "Let `ABC` and `DEF` be two triangles whose sides are correspondingly equal in length, that is
> `|AB| = |DE|`, `|AC| = |DF|` and `|BC| = |EF|`.  Then all three angles of the two triangles
> are correspondingly equal as well."

**The book proves this by superposition *and reflection*** — "by reflecting if necessary we may
arrange that `C` and `F` lie on the same side of the line `AB`" (in the proof of `thm:sss_congruence`), plus
`prop:two_circles_meet_at_most_twice`.  `rem:sss_superposition_gap` records the gap in the
book's own words; `REPORT-T3.md` §3.3 calls it a **free-mobility** assumption, strictly stronger
than the rigid motion SAS needs, and not a consequence of SAS on this route.

It is therefore the BLOCK C field `CongruencePlane.sss_congruence`, and the declaration below is
a pure *relabelling* of that assumption into the book's vertex letters.  It is not a proof of
SSS.  (DESIGN.md §10 records the open question whether SSS is derivable from SAS by Euclid I.8;
this stage did not attempt it, and the field stays either way.)
-/
theorem sss_congruence [CongruencePlane P] {A B C D E F : P}
    (hABC : Triangle A B C) (hDEF : Triangle D E F)
    (hAB : dist A B = dist D E) (hAC : dist A C = dist D F) (hBC : dist B C = dist E F) :
    angle B A C = angle E D F ∧ angle A B C = angle D E F ∧ angle B C A = angle E F D := by
  have h₁ : dist C A = dist F D := by
    rw [NeutralPlane.dist_comm C A, NeutralPlane.dist_comm F D]; exact hAC
  obtain ⟨hβ, hγ, hα⟩ := CongruencePlane.sss_congruence hABC hDEF hAB hBC h₁
  refine ⟨?_, hβ, hγ⟩
  rw [NeutralPlane.angle_symm B A C, NeutralPlane.angle_symm E D F]
  exact hα

/-! ### AUXILIARY — the two circle constructions

Everything below this point in the section consumes `[ContinuityPlane P]`.  The two lemmas
`exists_far_point` and `exists_apex` are the *only* places where a circle is intersected; every
later construction of the chapter is routed through `exists_apex`, so the continuity assumption
enters the development at exactly one point. -/

omit [EuclidPlane P] in
/-- AUXILIARY (no label).  On the ray `AB`, beyond `B`, there is a point `X` at distance `|AB|`
from `B`.  (Segment transfer plus the metric elimination of the other two ray cases; no
continuity.) -/
theorem exists_far_point {A B : P} (hAB : A ≠ B) :
    ∃ X : P, Btw A B X ∧ dist B X = dist A B := by
  have hd : dist A B ≠ 0 := dist_ne_zero hAB
  have hsum : dist A B + dist A B ≠ 0 := add_self_ne_zero hd
  obtain ⟨X, ⟨hray, hdX⟩, -⟩ := OrderedPlane.segment_construction (dist A B + dist A B) hAB hsum
  have hbtw : Btw A B X := by
    rcases hray with rfl | hXB | hb | hb
    · exfalso; rw [dist_self] at hdX; exact hsum hdX.symm
    · exfalso
      rw [hXB] at hdX
      have h := Magnitude.lt_add_of_ne_zero (dist A B) hd
      rw [← hdX] at h
      exact Magnitude.lt_irrefl _ h
    · exfalso
      have h1 : dist A X < dist A B := dist_lt_of_btw hb
      rw [hdX] at h1
      exact Magnitude.lt_irrefl _ (Magnitude.lt_trans h1 (Magnitude.lt_add_of_ne_zero _ hd))
    · exact hb
  refine ⟨X, hbtw, ?_⟩
  have h := NeutralPlane.dist_add hbtw
  rw [hdX] at h
  exact Magnitude.add_left_cancel h

omit [EuclidPlane P] in
/--
AUXILIARY (no label).  **The one circle–circle construction of the chapter.**

Given two distinct points `A`, `B` of a line `l`, the circles about `A` and about `B` with the
common radius `|AB|` meet in two points `Z`, `W`, one on each side of `l`, and the segment `ZW`
meets `l` in a point `Q`.

This is Euclid I.1's configuration, and it is what `prop:segment_bisection`,
`prop:perpendicular_through_point` and `prop:angle_bisection` all reduce to.  The two
hypotheses of `ContinuityPlane.circle_circle_two_points` — a point of one circle strictly inside
the other, and one strictly outside — are discharged here once and for all: `A` itself is on the
second circle and strictly inside the first, and `exists_far_point` supplies the outside one.
-/
theorem exists_apex [ContinuityPlane P] {l : Line P} {A B : P} (hAB : A ≠ B)
    (hA : On A l) (hB : On B l) :
    ∃ Z W Q : P, dist A Z = dist A B ∧ dist B Z = dist A B ∧
      dist A W = dist A B ∧ dist B W = dist A B ∧
      ¬ On Z l ∧ ¬ On W l ∧ On Q l ∧ Btw Z Q W := by
  have hd : dist A B ≠ 0 := dist_ne_zero hAB
  let K : Circle P := ⟨A, dist A B, hd⟩
  let K' : Circle P := ⟨B, dist A B, hd⟩
  have hin : ∃ X : P, K'.Mem X ∧ K.Inside X := by
    refine ⟨A, ?_, ?_⟩
    · show dist B A = dist A B
      exact NeutralPlane.dist_comm B A
    · show dist A A < dist A B
      rw [dist_self]; exact dist_pos hAB
  have hout : ∃ Y : P, K'.Mem Y ∧ K.Outside Y := by
    obtain ⟨Y, hbtw, hBY⟩ := exists_far_point hAB
    refine ⟨Y, hBY, ?_⟩
    show dist A B < dist A Y
    rw [← NeutralPlane.dist_add hbtw, hBY]
    exact Magnitude.lt_add_of_ne_zero _ hd
  obtain ⟨Z, W, Q, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    ContinuityPlane.circle_circle_two_points K K' l hA hB hin hout
  exact ⟨Z, W, Q, h1, h2, h3, h4, h5, h6, h7, h8⟩

omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  Two points of a line at the same distance from a point `S` of that
line, on the same side of `S`, coincide.  (Uniqueness of segment transfer, in the form the
constructions need; purely metric.) -/
theorem eq_of_dist_eq_on_line {l : Line P} {S A Y : P} (hSl : On S l) (hAl : On A l)
    (hYl : On Y l) (hAS : A ≠ S) (hYS : Y ≠ S) (hd : dist S A = dist S Y)
    (hnb : ¬ Btw Y S A) : A = Y := by
  by_cases hAY : A = Y
  · exact hAY
  rcases NeutralPlane.btw_total hYl hSl hAl hYS (Ne.symm' hAS) (fun he => hAY he.symm) with
    hb | hb | hb
  · exact absurd hb hnb
  · exfalso
    have := dist_lt_of_btw hb
    rw [hd] at this
    exact Magnitude.lt_irrefl _ this
  · exfalso
    have := dist_lt_of_btw (NeutralPlane.btw_symm hb)
    rw [hd] at this
    exact Magnitude.lt_irrefl _ this

/--
AUXILIARY (no label).  **A right angle at any point of a line, on a prescribed side.**

For `A ≠ S` on `l` and any `C` off `l`, there is a `U` on the same side of `l` as `C` with
`∠ASU` a right angle.

This is the working form of `prop:perpendicular_through_point`: the labelled proposition below
is read off it.  The "prescribed side" clause is what `prop:adjacent_angles_two_right` needs and
is *free*, because `exists_apex` delivers **two** intersection points, one on each side of `l`.
-/
theorem exists_right_angle_point [ContinuityPlane P] [CongruencePlane P] {l : Line P}
    {A S C : P} (hAl : On A l) (hSl : On S l) (hAS : A ≠ S) (hC : ¬ On C l) :
    ∃ U : P, SameSide l C U ∧ IsRight A S U := by
  -- the circle about `S` through `A` meets `l` in `Y` and `Z`, with `S` between them
  have hr : dist S A ≠ 0 := dist_ne_zero (Ne.symm' hAS)
  let K : Circle P := ⟨S, dist S A, hr⟩
  obtain ⟨Y, Z, hYl, hZl, hKY, hKZ, hYSZ⟩ := circle_meets_line_through_center K l hSl
  have hSY : dist S Y = dist S A := hKY
  have hSZ : dist S Z = dist S A := hKZ
  have hYS : Y ≠ S := ne₁₂_of_btw hYSZ
  have hZS : Z ≠ S := Ne.symm' (ne₂₃_of_btw hYSZ)
  -- `A` is one of the two points, by uniqueness of segment transfer
  have hAYZ : (A = Y ∧ Btw A S Z) ∨ (A = Z ∧ Btw A S Y) := by
    by_cases hb : Btw Y S A
    · -- then `A` lies on the ray `SZ`, and being at the radius from `S` it *is* `Z`
      have hAZ : A = Z := by
        rcases sameRay_of_btw_btw hb hYSZ with he | he | hb' | hb'
        · exact absurd he hZS
        · exact he.symm
        · exfalso
          have hlt := dist_lt_of_btw hb'
          rw [hSZ] at hlt
          exact Magnitude.lt_irrefl _ hlt
        · exfalso
          have hlt := dist_lt_of_btw hb'
          rw [hSZ] at hlt
          exact Magnitude.lt_irrefl _ hlt
      exact Or.inr ⟨hAZ, by rw [hAZ]; exact NeutralPlane.btw_symm hYSZ⟩
    · have hAY : A = Y := eq_of_dist_eq_on_line hSl hAl hYl hAS hYS hSY.symm hb
      exact Or.inl ⟨hAY, by rw [hAY]; exact hYSZ⟩
  -- the two apexes over `YZ`
  have hYZ : Y ≠ Z := ne₁₃_of_btw hYSZ
  obtain ⟨U₁, U₂, Q, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_apex hYZ hYl hZl
  -- each apex makes equal angles with `Y` and `Z` at `S`  (`thm:sss_congruence`)
  have key : ∀ U : P, ¬ On U l → dist Y U = dist Y Z → dist Z U = dist Y Z →
      angle Y S U = angle Z S U := by
    intro U hUl hYU hZU
    have hnc₁ : ¬ Collinear Y S U := by
      intro hc; obtain ⟨n, hY, hS, hU⟩ := hc
      exact hUl (on_of_on_line_of_ne hYS hYl hSl hY hS hU)
    have hnc₂ : ¬ Collinear Z S U := by
      intro hc; obtain ⟨n, hZ, hS, hU⟩ := hc
      exact hUl (on_of_on_line_of_ne hZS hZl hSl hZ hS hU)
    have hd₁ : dist Y S = dist Z S := by
      rw [NeutralPlane.dist_comm Y S, NeutralPlane.dist_comm Z S, hSY, hSZ]
    have hd₃ : dist U Y = dist U Z := by
      rw [NeutralPlane.dist_comm U Y, NeutralPlane.dist_comm U Z, hYU, hZU]
    exact (CongruencePlane.sss_congruence hnc₁ hnc₂ hd₁ rfl hd₃).1
  -- pick the apex on the same side of `l` as `C`
  have hside : SameSide l C U₁ ∨ SameSide l C U₂ := sameSide_of_sep hC h5 h6 ⟨Q, h7, h8⟩
  have mk : ∀ U : P, ¬ On U l → angle Y S U = angle Z S U → IsRight A S U := by
    intro U _ hang
    rcases hAYZ with ⟨rfl, hbz⟩ | ⟨rfl, hby⟩
    · exact ⟨Z, hbz, hang⟩
    · exact ⟨Y, hby, hang.symm⟩
  rcases hside with hs | hs
  · exact ⟨U₁, hs, mk U₁ h5 (key U₁ h5 h1 h2)⟩
  · exact ⟨U₂, hs, mk U₂ h6 (key U₂ h6 h3 h4)⟩

/--
**`def:perpendicular`.**

> "Two lines are called *perpendicular* to one another if they meet and the angles at their
> point of intersection are right angles."

`def:perpendicular` is an `% ADDED-T3` definition: the original uses *senkrecht* without ever
defining it.  Naming *one* of the four angles at the point of intersection is enough — that all
four are then right angles is the second half of `prop:adjacent_angles_two_right`, which is a
theorem, so building it into the definition would assume it.

FIX-L23-F6: the final conjunct `¬ Collinear A S C` used to be absent, which made this
definition *weaker* than the English — undisclosed.  The English says "**two** lines … if they
**meet**", i.e. two lines that cross at `S`, whereas the earlier version was also satisfied by
`g = h` with `A`, `S`, `C` strung out along the one line.  Two reasons to restore it rather than
disclose it: it is **free** (`perpendicular_through_point`, the only producer in the project,
has `¬ On U g` in hand and discharges it in three lines), and without it the second half of
`prop:adjacent_angles_two_right` — `all_right_of_one_right`, which is the theorem this
definition's own note appeals to — could **not** be applied to a `Perpendicular` witness, since
it needs exactly `¬ Collinear A S C`.  `g ≠ h` is *not* added: it is now a consequence
(`Perpendicular.ne` below), and a derived fact is better than a duplicated conjunct.
-/
def Perpendicular (g h : Line P) : Prop :=
  ∃ S A C : P, On S g ∧ On S h ∧ On A g ∧ On C h ∧ A ≠ S ∧ C ≠ S ∧ IsRight A S C ∧
    ¬ Collinear A S C

omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  FIX-L23-F6.  Perpendicular lines are distinct — the "**two** lines"
of `def:perpendicular`.  This is *derived* from the non-degeneracy conjunct, not assumed. -/
theorem Perpendicular.ne {g h : Line P} (hp : Perpendicular g h) : g ≠ h := by
  obtain ⟨S, A, C, hSg, -, hAg, hCh, -, -, -, hncol⟩ := hp
  intro he
  exact hncol ⟨g, hAg, hSg, by rw [he]; exact hCh⟩

/--
**`prop:perpendicular_through_point`.**

> "Let `g` be a line and let `D` be an arbitrary point on `g`.  Then a line through `D`
> perpendicular to `g` can be constructed."

PROVED, by the chapter's own construction (the proof of `prop:perpendicular_through_point`), which is itself an
`% ADDED-T3` proof: `werkzeuge.tex:288` states the proposition with no proof at all.  The steps:
the circle about `D` through a point `A ≠ D` of `g` meets `g` in two points `Y`, `Z` with `D`
between them (`ContinuityPlane.circle_line_two_points`, via
`Order.circle_meets_line_through_center`); the circles about `Y` and about `Z` of radius `|YZ|`
meet in a point `U` off `g` (`ContinuityPlane.circle_circle_two_points`, via `exists_apex`); the
triangles `YDU` and `ZDU` have three correspondingly equal sides, so `thm:sss_congruence` gives
`∠YDU = ∠ZDU`, and since `Btw Y D Z` these two are adjacent, hence right by
`def:right_angle`.

Note the signature: `[ContinuityPlane P]`.  This proposition is where the assumption the book
declines to make (`rem:intersection_gap`) enters the chapter, and everything after
`prop:adjacent_angles_two_right` inherits it.
-/
theorem perpendicular_through_point [ContinuityPlane P] [CongruencePlane P] {g : Line P} {D : P}
    (hD : On D g) : ∃ h : Line P, On D h ∧ Perpendicular g h := by
  obtain ⟨A, hAg, hAD⟩ := exists_ne_on_line hD
  obtain ⟨C, hC⟩ := exists_off_line g
  obtain ⟨U, hside, hright⟩ := exists_right_angle_point hAg hD hAD hC
  have hUg : ¬ On U g := hside.2.1
  have hUD : U ≠ D := fun he => hUg (he ▸ hD)
  obtain ⟨h, ⟨hDh, hUh⟩, -⟩ := EuclidPlane.line_through_two_points (Ne.symm' hUD)
  -- FIX-L23-F6: the non-degeneracy conjunct of `def:perpendicular`, discharged from `¬ On U g`.
  have hncol : ¬ Collinear A D U := by
    rintro ⟨n, hAn, hDn, hUn⟩
    exact hUg (on_of_on_line_of_ne hAD hAg hD hAn hDn hUn)
  exact ⟨h, hDh, D, A, U, hD, hDh, hAg, hUh, hAD, hUD, hright, hncol⟩

/--
**`rem:right_angles_now_exist`.**

> "`prop:perpendicular_through_point` is the first place where a right angle is proved to exist;
> until now `ax:right_angles_equal` was an assertion about possibly nothing at all, as
> `rem:right_angles_exist` pointed out."

Formalized as the existence of a `RightValue`.  `Basic.right_value_unique` already showed such a
magnitude is unique if it exists; this is the missing existence half, and with it "two right
angles" finally denotes.  DESIGN.md §11 item 9 asks for exactly this.
-/
theorem right_angles_now_exist [ContinuityPlane P] [CongruencePlane P] :
    ∃ ρ : Ang P, RightValue ρ := by
  obtain ⟨l, A, B, hAB, hAl, hBl⟩ := exists_line (P := P)
  obtain ⟨C, hC⟩ := exists_off_line l
  obtain ⟨U, -, hright⟩ := exists_right_angle_point hAl hBl hAB hC
  exact ⟨angle A B U, A, B, U, hright, rfl⟩

omit [OrderedPlane P] in
/-- AUXILIARY (no label).  Replacing a point of an arm by another point of the *line* of that
arm does not make a non-collinear triple collinear. -/
theorem not_collinear_of_on_line {l : Line P} {A S C X : P} (hAl : On A l) (hSl : On S l)
    (hXl : On X l) (hXS : X ≠ S) (h : ¬ Collinear A S C) : ¬ Collinear X S C := by
  intro hc
  obtain ⟨n, hX, hS, hCn⟩ := hc
  exact h ⟨l, hAl, hSl, on_of_on_line_of_ne hXS hXl hSl hX hS hCn⟩

end Constructions

/-! ############################################################################
    # CHAPTER SECTION 2 — `sec:vertical_and_adjacent_angles`
    ############################################################################ -/

section Adjacent

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P]

/--
**`def:vertical_angle`.**

> "Let `g` and `h` be two intersecting lines.  Two of the four angles at their point of
> intersection that are *not* adjacent in the sense of `def:adjacent_angle` are called
> *vertical angles*."

`VerticalAngles A S C D E` says that `∠ASC` and `∠DSE` are the two vertical angles of the
configuration: `SD` is the ray opposite to `SA` and `SE` the ray opposite to `SC`.  Being
"not adjacent" is `def:adjacent_angle` (`Adjacent A B C D := Btw A B D`) applied to *both*
arms at once, which is exactly the two `Btw`s below; the chapter's own description — "the four
angles at the point of intersection are the pairings of a ray of `g` with a ray of `h`" — is
what makes this the right reading.
-/
def VerticalAngles (A S C D E : P) : Prop := Btw A S D ∧ Btw C S E

/--
**`prop:adjacent_angles_two_right`.**

> "Let `g` and `h` be two distinct, non-parallel lines.  Then any two adjacent angles at their
> point of intersection are together equal to two right angles."

Here `S` is the point of intersection, `A` and `D` are the two rays of `g` at `S`
(`Btw A S D`, which is `def:adjacent_angle`), and `C` is a point of `h` off `g`, so that `∠ASC`
and `∠CSD` are the two adjacent angles.  `ρ` is the magnitude of a right angle, which
`right_angles_now_exist` shows is not vacuous and `ax:right_angles_equal` shows is unique.

PROVED, by the chapter's `% ADDED-T3` argument (the proof of `prop:adjacent_angles_two_right`) — the original's own
proof is a single sentence that restates the claim, as `rem:adjacent_angles_proof` records.  The
case distinction the chapter supplies ("if `a = p` we are done, otherwise one of them runs
inside the angle enclosed by the other and one of `b`, `b'`") is `ray_trichotomy` above, which
is **derived**, so the chapter's principal gap — "the appeal to the addition and the ordering of
angles at a point, which the axiom system does not provide" — is discharged by
`OrderedPlane.angle_add` (ordering) plus `NeutralPlane.two_sides` (which of the two the ray runs
inside).  Nothing was assumed for it.
-/
theorem adjacent_angles_two_right {A S D C : P} {ρ : Ang P} (hρ : RightValue ρ)
    (hbtw : Btw A S D) (hncol : ¬ Collinear A S C) :
    angle A S C + angle C S D = ρ + ρ := by
  have hAS : A ≠ S := ne₁₂_of_btw hbtw
  obtain ⟨l, ⟨hAl, hSl⟩, -⟩ := EuclidPlane.line_through_two_points hAS
  have hCl : ¬ On C l := fun h => hncol ⟨l, hAl, hSl, h⟩
  have hCS : C ≠ S := fun he => hCl (he ▸ hSl)
  obtain ⟨U, hside, hright⟩ := exists_right_angle_point hAl hSl hAS hCl
  have hUl : ¬ On U l := hside.2.1
  have hUS : U ≠ S := fun he => hUl (he ▸ hSl)
  -- `ρ` is `∠ASU`, and the perpendicular makes the same angle with the opposite ray `SD`
  have hρU : ρ = angle A S U := right_value_unique hρ ⟨A, S, U, hright, rfl⟩
  have hDSU : angle D S U = angle A S U := by
    obtain ⟨E, hbE, hAE⟩ := hright
    have h : angle E S U = angle D S U :=
      angle_of_ray_left (sameRay_of_btw_btw hbtw hbE) (Ne.symm' (ne₂₃_of_btw hbE))
    exact h.symm.trans hAE.symm
  -- the trichotomy, in both directions
  have hswap : OnRay S C U ∨ InteriorAngle A S C U ∨ InteriorAngle C S D U :=
    ray_trichotomy hAl hSl hbtw hCl hUl hside.symm
  rcases ray_trichotomy hAl hSl hbtw hUl hCl hside with hray | hint | hint
  · -- the ray `SC` *is* the perpendicular
    rw [angle_of_ray hray hCS, NeutralPlane.angle_symm C S D, angle_of_ray hray hCS, hDSU, hρU]
  · -- `C` runs inside `∠ASU`; then `U` runs inside `∠CSD`
    have hint2 : InteriorAngle C S D U := by
      rcases hswap with hr | hi | hi
      · exact absurd (angle_of_ray hr hUS) (Magnitude.ne_of_lt
          (angle_lt_of_interior (Ne.symm' hUS) hint)).symm
      · exact absurd (angle_lt_of_interior (Ne.symm' hCS) hi)
          (Magnitude.lt_asymm (angle_lt_of_interior (Ne.symm' hUS) hint))
      · exact hi
    have h1 : angle A S C + angle C S U = angle A S U := OrderedPlane.angle_add hint
    have h2 : angle C S U + angle U S D = angle C S D := OrderedPlane.angle_add hint2
    rw [← h2, ← Magnitude.add_assoc, h1, NeutralPlane.angle_symm U S D, hDSU, hρU]
  · -- `C` runs inside `∠USD`; then `U` runs inside `∠ASC`
    have hint2 : InteriorAngle A S C U := by
      rcases hswap with hr | hi | hi
      · exact absurd (angle_of_ray hr hUS) (Magnitude.ne_of_lt
          (angle_lt_of_interior (Ne.symm' hUS) hint.symm)).symm
      · exact hi
      · exact absurd (angle_lt_of_interior (Ne.symm' hUS) hint.symm)
          (Magnitude.lt_asymm (angle_lt_of_interior (Ne.symm' hCS) hi.symm))
    have h1 : angle U S C + angle C S D = angle U S D := OrderedPlane.angle_add hint
    have h2 : angle A S U + angle U S C = angle A S C := OrderedPlane.angle_add hint2
    rw [← h2, Magnitude.add_assoc, h1, NeutralPlane.angle_symm U S D, hDSU, hρU]

/--
**`prop:adjacent_angles_two_right`, second half.**

> "In particular, if one of the four angles is a right angle, then all four of them are."

`Btw A S D` and `Btw C S E` name the four angles at `S` as `∠ASC`, `∠CSD`, `∠DSE`, `∠ESA`.
-/
theorem all_right_of_one_right {A S C D E : P} {ρ : Ang P} (hρ : RightValue ρ)
    (h₁ : Btw A S D) (h₂ : Btw C S E) (hncol : ¬ Collinear A S C) (hr : IsRight A S C) :
    angle A S C = ρ ∧ angle C S D = ρ ∧ angle D S E = ρ ∧ angle E S A = ρ := by
  have hAS : A ≠ S := ne₁₂_of_btw h₁
  have hCS : C ≠ S := ne₁₂_of_btw h₂
  obtain ⟨l, ⟨hAl, hSl⟩, -⟩ := EuclidPlane.line_through_two_points hAS
  obtain ⟨m, ⟨hCm, hSm⟩, -⟩ := EuclidPlane.line_through_two_points hCS
  have hDl : On D l := on₃_of_btw h₁ hAl hSl
  have hEm : On E m := on₃_of_btw h₂ hCm hSm
  have hDS : D ≠ S := Ne.symm' (ne₂₃_of_btw h₁)
  have hES : E ≠ S := Ne.symm' (ne₂₃_of_btw h₂)
  have hCSD : ¬ Collinear C S D :=
    fun hc => (not_collinear_of_on_line hAl hSl hDl hDS hncol) hc.reverse
  have hDSE : ¬ Collinear D S E :=
    fun hc => (not_collinear_of_on_line hCm hSm hEm hES hCSD) hc.reverse
  have e₁ : angle A S C = ρ := right_value_unique ⟨A, S, C, hr, rfl⟩ hρ
  have e₂ : angle C S D = ρ := by
    have h := adjacent_angles_two_right hρ h₁ hncol
    rw [e₁] at h
    exact Magnitude.add_left_cancel h
  have e₃ : angle D S E = ρ := by
    have h := adjacent_angles_two_right hρ h₂ hCSD
    rw [e₂] at h
    exact Magnitude.add_left_cancel h
  have e₄ : angle E S A = ρ := by
    have h := adjacent_angles_two_right hρ (NeutralPlane.btw_symm h₁) hDSE
    rw [e₃] at h
    exact Magnitude.add_left_cancel h
  exact ⟨e₁, e₂, e₃, e₄⟩

/--
**`prop:straight_angle_forces_equal_lines`.**

> "Let `g` and `h` be two non-parallel lines.  If one of the angles at their point of
> intersection is as large as two right angles, then `g` and `h` are identical."

`g` and `h` being identical is, in the three-point notation, `A`, `S`, `C` being collinear.

PROVED, by the chapter's argument (the proof of `prop:straight_angle_forces_equal_lines`), which is the original's with the
misprint of `rem:straight_angle_misprint` repaired ("one right angle" for "two").  Note what
`REPORT-T3.md` §2.6 observes about it: the argument runs entirely inside the magnitude algebra
and uses only *positivity* of the adjacent angle (`OrderedPlane.angle_ne_zero`), never the
boundedness of angles.  It therefore imposes no upper bound on `Ang P`, and audit finding F2's
realisability split is untouched.
-/
theorem straight_angle_forces_equal_lines {A S C : P} {ρ : Ang P} (hρ : RightValue ρ)
    (hAS : A ≠ S) (h : angle A S C = ρ + ρ) : Collinear A S C := by
  by_contra hncol
  obtain ⟨l, ⟨hAl, hSl⟩, -⟩ := EuclidPlane.line_through_two_points hAS
  obtain ⟨D, hD⟩ := NeutralPlane.btw_extend hAS
  have hDl : On D l := on₃_of_btw hD hAl hSl
  have hCSD : ¬ Collinear C S D := fun hc =>
    (not_collinear_of_on_line hAl hSl hDl (Ne.symm' (ne₂₃_of_btw hD)) hncol) hc.reverse
  have hadj := adjacent_angles_two_right hρ hD hncol
  have hlt : angle A S C < angle A S C + angle C S D :=
    Magnitude.lt_add_of_ne_zero _ (OrderedPlane.angle_ne_zero hCSD)
  rw [hadj, ← h] at hlt
  exact Magnitude.lt_irrefl _ hlt

omit [OrderedPlane P] [ContinuityPlane P] [CongruencePlane P] in
/-- AUXILIARY (no label).  Replacing one arm of a non-collinear triple by its opposite ray keeps
it non-collinear. -/
theorem not_collinear_opp_left {A S C D : P} (hncol : ¬ Collinear A S C) (h : Btw A S D) :
    ¬ Collinear D S C := by
  obtain ⟨l, ⟨hAl, hSl⟩, -⟩ := EuclidPlane.line_through_two_points (ne₁₂_of_btw h)
  exact not_collinear_of_on_line hAl hSl (on₃_of_btw h hAl hSl) (Ne.symm' (ne₂₃_of_btw h)) hncol

omit [OrderedPlane P] [ContinuityPlane P] [CongruencePlane P] in
/-- AUXILIARY (no label).  The same for the other arm. -/
theorem not_collinear_opp_right {A S C E : P} (hncol : ¬ Collinear A S C) (h : Btw C S E) :
    ¬ Collinear A S E :=
  fun hc => (not_collinear_opp_left (fun hc' => hncol hc'.reverse) h) hc.reverse

/--
**`prop:vertical_angles_equal`.**

> "Let `g` and `h` be two intersecting lines.  Then any two vertical angles are equal."

PROVED, by the original's argument (the proof of `prop:vertical_angles_equal`): both vertical angles have the
same adjacent angle `∠CSD`, so `∠ASC + ∠CSD = ∠CSD + ∠DSE`, and (M4) cancels.

The degenerate case the chapter opens with ("if `g = h` there is nothing to prove") is the
hypothesis `¬ Collinear A S C`.
-/
theorem vertical_angles_equal {A S C D E : P} (hv : VerticalAngles A S C D E)
    (hncol : ¬ Collinear A S C) : angle A S C = angle D S E := by
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  obtain ⟨h₁, h₂⟩ := hv
  have hCSD : ¬ Collinear C S D := fun hc => (not_collinear_opp_left hncol h₁) hc.reverse
  have e₁ := adjacent_angles_two_right hρ h₁ hncol
  have e₂ := adjacent_angles_two_right hρ h₂ hCSD
  have e : angle A S C + angle C S D = angle D S E + angle C S D := by
    rw [e₁, Magnitude.add_comm (angle D S E), e₂]
  exact Magnitude.add_right_cancel e

/--
**`prop:four_angles_four_right`.**

> "Let `g` and `h` be two distinct, non-parallel lines.  Then the four angles at their point of
> intersection are together as large as four right angles."

The proof is left to the reader in the original (`werkzeuge.tex:356`, "Der Beweis sei dem Leser
überlassen. :-)"); the proof of `prop:four_angles_four_right` supplies it, and this is that proof: the four angles
fall into two adjacent pairs, each summing to two right angles.

`REPORT-T3.md` §4.3 calls this proposition "the concrete acceptance test for the foundations
repair: whatever the axioms end up saying must let `4R` be a term".  It does: `Ang P` is a
`Magnitude`, closed under addition, and `(ρ + ρ) + (ρ + ρ)` is a perfectly good element of it.
What is *not* claimed — and must never be — is that this magnitude is `Realised`, i.e. that it
is an angle.  See audit finding F2 and `Order.two_lt_four_angle`.
-/
theorem four_angles_four_right {A S C D E : P} {ρ : Ang P} (hρ : RightValue ρ)
    (hv : VerticalAngles A S C D E) (hncol : ¬ Collinear A S C) :
    angle A S C + angle C S D + (angle D S E + angle E S A) = (ρ + ρ) + (ρ + ρ) := by
  obtain ⟨h₁, h₂⟩ := hv
  have hDSE : ¬ Collinear D S E := not_collinear_opp_right (not_collinear_opp_left hncol h₁) h₂
  rw [adjacent_angles_two_right hρ h₁ hncol,
      adjacent_angles_two_right hρ (NeutralPlane.btw_symm h₁) hDSE]

end Adjacent

/-! ############################################################################
    # CHAPTER SECTION 1, CONTINUED — the two bisections
    #
    # These stand here, after chapter section 2, because the direct proof of
    # `prop:segment_bisection` uses `prop:straight_angle_forces_equal_lines`.
    # Neither of them is used by anything in chapter section 2, so there is no
    # circularity; see the block comment at the head of section 1.
    ############################################################################ -/

section Bisection

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P]

omit [EuclidPlane P] [ContinuityPlane P] [CongruencePlane P] [OrderedPlane P] [NeutralPlane P] in
/-- AUXILIARY (no label).  Doubling is injective: `x + x = y + y` implies `x = y`.  Pure
magnitude arithmetic, from (M1) and (M4); the book uses it silently whenever it halves "two
right angles". -/
theorem double_cancel {M : Type u} [Magnitude M] {x y : M} (h : x + x = y + y) : x = y := by
  rcases Magnitude.lt_trichotomy x y with hlt | heq | hgt
  · exfalso
    have h1 : x + x < y + x := Magnitude.add_lt_add_right hlt x
    have h2 : y + x < y + y := by
      rw [Magnitude.add_comm y x]; exact Magnitude.add_lt_add_right hlt y
    rw [h] at h1
    exact Magnitude.lt_irrefl _ (Magnitude.lt_trans h1 h2)
  · exact heq
  · exfalso
    have h1 : y + y < x + y := Magnitude.add_lt_add_right hgt y
    have h2 : x + y < x + x := by
      rw [Magnitude.add_comm x y]; exact Magnitude.add_lt_add_right hgt x
    rw [← h] at h1
    exact Magnitude.lt_irrefl _ (Magnitude.lt_trans h1 h2)

omit [OrderedPlane P] [ContinuityPlane P] [CongruencePlane P] in
/-- AUXILIARY (no label).  A point of the ray `AB` lies on any line through `A` and `B`. -/
theorem on_line_of_onRay {l : Line P} {A B X : P} (hA : On A l) (hB : On B l)
    (h : OnRay A B X) : On X l := by
  rcases h with rfl | rfl | hb | hb
  · exact hA
  · exact hB
  · exact on₂_of_btw hb hA hB
  · exact on₃_of_btw hb hA hB

omit [OrderedPlane P] [ContinuityPlane P] [CongruencePlane P] in
/-- AUXILIARY (no label).  Two points of one ray from `A` are on the same side of any line
through `A` that misses them. -/
theorem sameSide_of_onRay {n : Line P} {A C E : P} (hAn : On A n) (h : OnRay A C E)
    (hC : ¬ On C n) (hE : ¬ On E n) : SameSide n E C := by
  rcases h with rfl | rfl | hb | hb
  · exact absurd hAn hE
  · exact sameSide_refl hC
  · exact sameSide_of_btw_vertex hAn hE hb
  · exact (sameSide_of_btw_vertex hAn hC hb).symm

/--
AUXILIARY (no label).  **The apex construction never has its foot at a vertex.**

In the configuration of `exists_apex` — `Z` and `W` on both circles, `Q` on `l` with
`Btw Z Q W` — the point `Q` is different from `A`.

This is the one step of `prop:segment_bisection` that is not book-keeping, and it is the reason
the section is ordered as it is.  If `Q` were `A`, then `Btw Z A W` would make `∠ZAB` and
`∠BAW` adjacent, `thm:sss_congruence` would make them equal, hence each a right angle; but
`AZB` is equilateral, so `∠ZBA = ∠ZAB` is a right angle too, and `A` interior to `∠ZBW` would
make `∠ZBW` equal to two right angles — which `prop:straight_angle_forces_equal_lines` forbids
for the genuine angle `∠ZBW`.
-/
theorem apex_foot_ne {l : Line P} {A B Z W Q : P} (hAB : A ≠ B) (hAl : On A l) (hBl : On B l)
    (hAZ : dist A Z = dist A B) (hBZ : dist B Z = dist A B)
    (hAW : dist A W = dist A B) (hBW : dist B W = dist A B)
    (hZl : ¬ On Z l) (hWl : ¬ On W l) (hZQW : Btw Z Q W) : Q ≠ A := by
  intro hQA
  rw [hQA] at hZQW
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  have hZB : Z ≠ B := fun he => hZl (he ▸ hBl)
  -- non-degeneracy of the four triangles involved
  have hZAB : ¬ Collinear Z A B := by
    intro hc; obtain ⟨n, hZn, hAn, hBn⟩ := hc
    exact hZl (on_of_on_line_of_ne hAB hAl hBl hAn hBn hZn)
  have hWAB : ¬ Collinear W A B := by
    intro hc; obtain ⟨n, hWn, hAn, hBn⟩ := hc
    exact hWl (on_of_on_line_of_ne hAB hAl hBl hAn hBn hWn)
  have hZBW : ¬ Collinear Z B W := by
    intro hc
    obtain ⟨n, hZn, hBn, hWn⟩ := hc
    have hAn : On A n := on₂_of_btw hZQW hZn hWn
    exact hZl (on_of_on_line_of_ne hAB hAl hBl hAn hBn hZn)
  -- the two angles at `A` are equal, and adjacent, hence right
  have hd₁ : dist Z A = dist W A := by
    rw [NeutralPlane.dist_comm Z A, NeutralPlane.dist_comm W A, hAZ, hAW]
  have hd₂ : dist B Z = dist B W := by rw [hBZ, hBW]
  have hZAeq : angle Z A B = angle W A B :=
    (CongruencePlane.sss_congruence hZAB hWAB hd₁ rfl hd₂).1
  have hadj := adjacent_angles_two_right hρ hZQW hZAB
  have hZAright : angle Z A B = ρ := by
    have hBAW : angle B A W = angle Z A B := by
      rw [NeutralPlane.angle_symm B A W]; exact hZAeq.symm
    rw [hBAW] at hadj
    exact double_cancel hadj
  -- the triangle `AZB` is equilateral, so the angle at `B` is right too
  have hZBd : dist Z B = dist A B := by rw [NeutralPlane.dist_comm Z B]; exact hBZ
  have hequi : Equilateral A Z B :=
    ⟨fun hc => hZAB (Collinear.perm₁₂ hc), hAZ.trans hZBd.symm, hZBd⟩
  have hZBA : angle Z B A = ρ := by
    have h := (equilateral_angles_equal hequi).1.trans (equilateral_angles_equal hequi).2
    -- `∠ZAB = ∠AZB = ∠AZB`… we need the angle at `B`
    have h₂ : angle Z A B = angle A B Z := h
    rw [NeutralPlane.angle_symm Z B A, ← h₂]; exact hZAright
  have hWBA : angle W B A = ρ := by
    have h := (CongruencePlane.sss_congruence (fun hc => hZAB (Collinear.perm₁₂ hc))
      (fun hc => hWAB (Collinear.perm₁₂ hc)) (by rw [hAZ, hAW])
      (by rw [NeutralPlane.dist_comm Z B, NeutralPlane.dist_comm W B, hBZ, hBW]) rfl).2.1
    -- `∠ZBA = ∠WBA`
    rw [← hZBA]; exact h.symm
  -- `A` is interior to `∠ZBW`, so that angle is two right angles — impossible
  have hint : InteriorAngle Z B W A := interiorAngle_of_btw hZBW hZQW
  have hsum := OrderedPlane.angle_add hint
  rw [hZBA, NeutralPlane.angle_symm A B W, hWBA] at hsum
  exact hZBW (straight_angle_forces_equal_lines hρ hZB hsum.symm)

/--
**`prop:segment_bisection`.**

> "Every segment can be bisected."

**PROOF DEVIATION, DISCLOSED.**  (FIX-L23-F11: prose-only disclosure, now flagged with the
standard token of DESIGN.md §5.7.)
PROVED — but **not by the book's proof**, and the difference is disclosed here and in
`lean/REPORT-L2.md`.  The book bisects the angle at the apex of the equilateral triangle over
`AB` and takes the point where the bisector meets `AB`; that needs the crossbar step and, before
it, `prop:angle_bisection`.  The proof here takes the *two* intersection points `Z`, `W` of the
two circles — `ContinuityPlane.circle_circle_two_points` delivers both, one on each side of
`AB` — and shows that the point `Q` where the segment `ZW` crosses `AB` is the midpoint, by
`thm:sss_congruence` on `AZW`/`BZW` followed by `thm:sas_congruence` on `AZQ`/`BZQ`.

The statement is the chapter's, unweakened: a point strictly between `A` and `B` at equal
distances from both.
-/
theorem segment_bisection {A B : P} (hAB : A ≠ B) :
    ∃ M : P, Btw A M B ∧ dist A M = dist M B := by
  obtain ⟨l, ⟨hAl, hBl⟩, -⟩ := EuclidPlane.line_through_two_points hAB
  obtain ⟨Z, W, Q, hAZ, hBZ, hAW, hBW, hZl, hWl, hQl, hZQW⟩ := exists_apex hAB hAl hBl
  have hQA : Q ≠ A := apex_foot_ne hAB hAl hBl hAZ hBZ hAW hBW hZl hWl hZQW
  have hQB : Q ≠ B := by
    refine apex_foot_ne (Ne.symm' hAB) hBl hAl ?_ ?_ ?_ ?_ hZl hWl hZQW
    · rw [hBZ, NeutralPlane.dist_comm B A]
    · rw [hAZ, NeutralPlane.dist_comm B A]
    · rw [hBW, NeutralPlane.dist_comm B A]
    · rw [hAW, NeutralPlane.dist_comm B A]
  have hZQ : Z ≠ Q := ne₁₂_of_btw hZQW
  have hZW : Z ≠ W := ne₁₃_of_btw hZQW
  -- `A` and `B` are off the line `ZW`
  obtain ⟨n, ⟨hZn, hWn⟩, -⟩ := EuclidPlane.line_through_two_points hZW
  have hQn : On Q n := on₂_of_btw hZQW hZn hWn
  have hAn : ¬ On A n := fun h => hZl (on_of_on_line_of_ne hQA hQl hAl hQn h hZn)
  have hBn : ¬ On B n := fun h => hZl (on_of_on_line_of_ne hQB hQl hBl hQn h hZn)
  have hAZW : ¬ Collinear A Z W := by
    intro hc; obtain ⟨m, hAm, hZm, hWm⟩ := hc
    exact hAn (on_of_on_line_of_ne hZW hZn hWn hZm hWm hAm)
  have hBZW : ¬ Collinear B Z W := by
    intro hc; obtain ⟨m, hBm, hZm, hWm⟩ := hc
    exact hBn (on_of_on_line_of_ne hZW hZn hWn hZm hWm hBm)
  -- `∠AZW = ∠BZW` by three equal sides, hence `∠AZQ = ∠BZQ`
  have hZAeq : angle A Z W = angle B Z W :=
    (CongruencePlane.sss_congruence hAZW hBZW (by rw [hAZ, hBZ]) rfl
      (by rw [NeutralPlane.dist_comm W A, NeutralPlane.dist_comm W B, hAW, hBW])).1
  have hray : OnRay Z W Q := onRay_of_btw_mid hZQW
  have hQZ : Q ≠ Z := Ne.symm' hZQ
  have hZAQ : angle A Z Q = angle B Z Q := by
    rw [angle_of_ray hray hQZ, angle_of_ray hray hQZ]; exact hZAeq
  -- `|AQ| = |BQ|` by two sides and the included angle
  have hnc₁ : ¬ Collinear Z A Q := by
    intro hc; obtain ⟨m, hZm, hAm, hQm⟩ := hc
    exact hZl (on_of_on_line_of_ne hQA hQl hAl hQm hAm hZm)
  have hnc₂ : ¬ Collinear Z B Q := by
    intro hc; obtain ⟨m, hZm, hBm, hQm⟩ := hc
    exact hZl (on_of_on_line_of_ne hQB hQl hBl hQm hBm hZm)
  have hdQ : dist A Q = dist B Q :=
    (CongruencePlane.sas_congruence hnc₁ hnc₂
      (by rw [NeutralPlane.dist_comm Z A, NeutralPlane.dist_comm Z B, hAZ, hBZ]) rfl hZAQ).1
  -- `Q` lies strictly between `A` and `B`
  have hQAd : dist Q A = dist Q B := by
    rw [NeutralPlane.dist_comm Q A, NeutralPlane.dist_comm Q B]; exact hdQ
  refine ⟨Q, ?_, ?_⟩
  · rcases NeutralPlane.btw_total hAl hQl hBl (Ne.symm' hQA) hQB hAB with hb | hb | hb
    · exact hb
    · exfalso
      have h := NeutralPlane.dist_add hb
      rw [hQAd] at h
      have h0 : dist Q B + dist A B = dist Q B + 0 := by rw [Magnitude.add_zero]; exact h
      exact dist_ne_zero hAB (Magnitude.add_left_cancel h0)
    · exfalso
      have h := NeutralPlane.dist_add (NeutralPlane.btw_symm hb)
      rw [← hQAd] at h
      have h0 : dist Q A + dist B A = dist Q A + 0 := by rw [Magnitude.add_zero]; exact h
      exact dist_ne_zero (Ne.symm' hAB) (Magnitude.add_left_cancel h0)
  · rw [NeutralPlane.dist_comm A Q, NeutralPlane.dist_comm Q B] at *
    exact hQAd

/--
**`prop:angle_bisection`.**

> "Every angle can be bisected by a line."

PROVED, but again not by the book's route — the direction of the implication between the two
bisections is reversed, for the reason given at the head of chapter section 1.  Given the angle
`∠BAC`, lay off `E` on the ray `AC` with `|AE| = |AB|` (`OrderedPlane.segment_construction`),
bisect the segment `BE` (`prop:segment_bisection`) at `M`; then `thm:sss_congruence` on `BAM`
and `EAM` gives `∠BAM = ∠EAM`, and `M` is interior to the angle because it lies strictly
between `B` and `E` (`interiorAngle_of_btw`, stage L1).

The conclusion is the chapter's, in full: the bisecting ray runs **inside** the angle (which is
the `% ADDED-T3` clause in the statement of `prop:angle_bisection` — without it "`AF` would merely make equal
angles with the two arms"), the two halves are equal, and together they make up the whole angle.
-/
theorem angle_bisection {A B C : P} (hncol : ¬ Collinear B A C) :
    ∃ F : P, InteriorAngle B A C F ∧ angle B A F = angle F A C ∧
      angle B A F + angle F A C = angle B A C := by
  obtain ⟨hBA, hAC, -⟩ := ne_of_not_collinear hncol
  obtain ⟨l, ⟨hAl, hCl⟩, -⟩ := EuclidPlane.line_through_two_points hAC
  have hBl : ¬ On B l := fun h => hncol ⟨l, h, hAl, hCl⟩
  -- lay off `|AB|` on the ray `AC`
  obtain ⟨E, ⟨hEray, hAE⟩, -⟩ :=
    OrderedPlane.segment_construction (dist A B) hAC (dist_ne_zero (Ne.symm' hBA))
  have hEl : On E l := on_line_of_onRay hAl hCl hEray
  have hEA : E ≠ A := by
    intro he; rw [he, dist_self] at hAE; exact dist_ne_zero (Ne.symm' hBA) hAE.symm
  have hBE : B ≠ E := fun he => hBl (he ▸ hEl)
  have hBAE : ¬ Collinear B A E := by
    intro hc; obtain ⟨m, hBm, hAm, hEm⟩ := hc
    exact hBl (on_of_on_line_of_ne hEA hEl hAl hEm hAm hBm)
  -- bisect the segment `BE`
  obtain ⟨M, hBME, hMd⟩ := segment_bisection hBE
  have hint : InteriorAngle B A E M := interiorAngle_of_btw hBAE hBME
  have hBMA : ¬ Collinear B M A :=
    not_collinear_of_btw (fun hc => hBAE (Collinear.perm₂₃ hc)) hBME
  have hEMA : ¬ Collinear E M A :=
    not_collinear_of_btw (fun hc => hBAE (Collinear.perm₁₂ (Collinear.reverse hc)))
      (NeutralPlane.btw_symm hBME)
  -- the two half-triangles have three correspondingly equal sides
  have hhalf : angle B A M = angle E A M :=
    (CongruencePlane.sss_congruence (fun hc => hBMA (Collinear.perm₂₃ hc))
      (fun hc => hEMA (Collinear.perm₂₃ hc))
      (by rw [NeutralPlane.dist_comm B A, NeutralPlane.dist_comm E A, hAE]) rfl
      (by rw [NeutralPlane.dist_comm M B]; exact hMd)).1
  have hMl : ¬ On M l := by
    intro hMl
    exact hBl (on₁_of_btw hBME hMl hEl)
  refine ⟨M, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- `M` and `C` on the same side of every line through `A` and `B`
    intro n hAn hBn
    have hCn : ¬ On C n := fun h => hBl (on_of_on_line_of_ne hAC hAl hCl hAn h hBn)
    have hEn : ¬ On E n := fun h => hBl (on_of_on_line_of_ne hEA hEl hAl h hAn hBn)
    have h1 : SameSide n M E := hint.1 n hAn hBn
    by_cases hEC : E = C
    · rw [← hEC]; exact h1
    · refine sameSide_trans ?_ h1 (sameSide_of_onRay hAn hEray hCn hEn)
      intro hc
      obtain ⟨m, hMm, hEm, hCm⟩ := hc
      exact hMl (on_of_on_line_of_ne hEC hEl hCl hEm hCm hMm)
  · -- `M` and `B` on the same side of every line through `A` and `C`
    intro n hAn hCn
    exact hint.2 n hAn (by rw [← line_unique hAC hAl hCl hAn hCn]; exact hEl)
  · -- the two halves are equal
    rw [hhalf, NeutralPlane.angle_symm E A M, angle_of_ray hEray hEA]
  · -- and together they make up the whole angle
    have h := OrderedPlane.angle_add hint
    have e₁ : angle M A E = angle M A C := angle_of_ray hEray hEA
    have e₂ : angle B A E = angle B A C := angle_of_ray hEray hEA
    rw [e₁, e₂] at h
    exact h

end Bisection

/-! ############################################################################
    # CHAPTER SECTION 3 — `sec:triangles_revisited`
    #
    # *** THE CIRCULARITY-CRITICAL RESULT OF THE CHAPTER LIVES HERE. ***
    # `prop:exterior_angle_greater` is a STRICT INEQUALITY and is proved in
    # NEUTRAL geometry: no parallel postulate, and — decisively — no angle sum.
    # The sharper "exterior angle = sum of the two opposite interior angles"
    # appears NOWHERE in this file; see the module docstring.
    ############################################################################ -/

section TrianglesRevisited

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P]

omit [EuclidPlane P] [ContinuityPlane P] [CongruencePlane P] in
-- FIX-FINAL-6: added `[EuclidPlane P]` to the `omit` clause — the shortened one-line proof
-- (now routed through `exists_far_point`, itself `omit [EuclidPlane P] in`) no longer needs it,
-- where the old 25-line proof did.
/-- AUXILIARY (no label).  A segment can be prolonged beyond its endpoint by its own length:
given `B ≠ E` there is an `F` with `Btw B E F` and `|EF| = |EB|`.  This is the chapter's
"we extend `BE` beyond `E` to the point `F` at the same distance" (in the proof of `prop:exterior_angle_greater`), flagged
there as a betweenness *and* a continuity appeal; it needs neither — `btw_extend` gives the
direction and `segment_construction` the length, and the position of `F` follows metrically.

**FIX-FINAL-6.**  This is `exists_far_point` (above) up to variable renaming and `dist_comm`:
`exists_far_point (hAB : A ≠ B) : ∃ X, Btw A B X ∧ dist B X = dist A B` instantiated at
`A := B, B := E` gives exactly this statement modulo `dist E B = dist B E`.  The two used to
carry independent ~25-line proofs; this is now a one-line corollary. -/
theorem exists_opposite_point {B E : P} (h : B ≠ E) :
    ∃ F : P, Btw B E F ∧ dist E F = dist E B := by
  obtain ⟨F, hBtw, hdF⟩ := exists_far_point h
  exact ⟨F, hBtw, hdF.trans (NeutralPlane.dist_comm B E)⟩

/--
AUXILIARY (no label).  **`prop:exterior_angle_greater`, the half the book proves in detail**:
the exterior angle at `C` is greater than the interior angle at the *opposite* vertex `A`.

Separated out because the second half of the proposition is obtained from this one by
relabelling and `prop:vertical_angles_equal` — which is how the chapter itself finishes
(in the proof of `prop:exterior_angle_greater`), and it saves running the whole construction twice.
-/
theorem exterior_angle_greater_opposite {A B C D : P}
    (htri : Triangle A B C) (hD : Btw B C D) : angle C A B < angle A C D := by
  obtain ⟨hAB, hBC, hAC⟩ := ne_of_not_collinear htri
  obtain ⟨l, ⟨hAl, hCl⟩, -⟩ := EuclidPlane.line_through_two_points hAC
  have hBl : ¬ On B l := fun h => htri ⟨l, hAl, h, hCl⟩
  have hCD : C ≠ D := ne₂₃_of_btw hD
  -- bisect `AC`, and prolong `BE` beyond `E` by its own length
  obtain ⟨E, hE, hEd⟩ := segment_bisection hAC
  have hEl : On E l := on₂_of_btw hE hAl hCl
  have hEA : E ≠ A := Ne.symm' (ne₁₂_of_btw hE)
  have hEC : E ≠ C := ne₂₃_of_btw hE
  have hBE : B ≠ E := fun he => hBl (he ▸ hEl)
  obtain ⟨F, hF, hFd⟩ := exists_opposite_point hBE
  have hFl : ¬ On F l := fun h => hBl (on₁_of_btw hF hEl h)
  have hDl : ¬ On D l := fun h => hBl (on₁_of_btw hD hCl h)
  -- the two auxiliary triangles are non-degenerate
  have hAEB : ¬ Collinear A E B := by
    intro hc; obtain ⟨n, hAn, hEn, hBn⟩ := hc
    exact hBl (on_of_on_line_of_ne (Ne.symm' hEA) hAl hEl hAn hEn hBn)
  have hCEF : ¬ Collinear C E F := by
    intro hc; obtain ⟨n, hCn, hEn, hFn⟩ := hc
    exact hFl (on_of_on_line_of_ne (Ne.symm' hEC) hCl hEl hCn hEn hFn)
  -- vertical angles at `E`, then two sides and the included angle
  have hvert : angle A E B = angle C E F := vertical_angles_equal ⟨hE, hF⟩ hAEB
  have hsas : angle E A B = angle E C F :=
    (sas_congruence hAEB hCEF (by rw [NeutralPlane.dist_comm C E]; exact hEd)
      (by rw [hFd]) hvert).2.1
  have h₁ : angle E A B = angle C A B :=
    angle_of_ray_left (onRay_of_btw_mid hE) hEA
  have h₂ : angle E C F = angle A C F :=
    angle_of_ray_left (onRay_of_btw_mid (NeutralPlane.btw_symm hE)) hEC
  have hCAB : angle C A B = angle A C F := by rw [← h₁, ← h₂]; exact hsas
  -- `F` runs inside the exterior angle `∠ACD`
  have hint : InteriorAngle A C D F := by
    constructor
    · intro n hCn hAn
      rw [← line_unique hAC hAl hCl hAn hCn]
      exact sameSide_of_sep_sep hBl hFl hDl (sep_of_btw hEl hF) (sep_of_btw hCl hD)
    · intro m hCm hDm
      have hBm : On B m := on₁_of_btw hD hCm hDm
      have hEm : ¬ On E m := fun h => hBl (on_of_on_line_of_ne hEC hEl hCl h hCm hBm)
      have hFEA : ¬ Collinear F E A := by
        intro hc; obtain ⟨n, hFn, hEn, hAn⟩ := hc
        have hBn : On B n := on₁_of_btw hF hEn hFn
        exact hBl (on_of_on_line_of_ne (Ne.symm' hEA) hAl hEl hAn hEn hBn)
      exact sameSide_trans hFEA (sameSide_of_btw_vertex hBm hEm hF).symm
        (sameSide_of_btw_vertex hCm hEm (NeutralPlane.btw_symm hE))
  rw [hCAB]
  exact angle_lt_of_interior hCD hint

/--
**`prop:exterior_angle_greater` (Euclid I.16).**

> "Let `ABC` be an arbitrary triangle.  If we extend the side `BC` along the line `BC` to a
> segment `BD` containing `BC`, then the *exterior angle* `∠ACD` that arises is **greater than**
> each of the two opposite angles `∠ABC` and `∠CAB`."

PROVED, and **PROVED AS A STRICT INEQUALITY IN NEUTRAL GEOMETRY**.  This is the single most
important structural fact of the chapter (`REPORT-T3.md` §1.4 and audit §1.2, "the single most
important invariant for the Lean port to preserve"):

* the signature carries **no** parallel-postulate hypothesis, and the proof uses
  `EuclidPlane.parallel_postulate` **nowhere**;
* the sharper form "the exterior angle *equals* the sum of the two opposite interior angles"
  is **not stated, not proved and not used anywhere in this file**.  It presupposes the angle
  sum, and this proposition is used — via
  `prop:same_side_interior_two_right_implies_parallel` and Playfair-existence — in the proof of
  `thm:triangle_angle_sum`.  Using the equality form here would prove the angle sum from itself.

The proof is the chapter's: bisect `AC` at `E` (`prop:segment_bisection`), prolong `BE` beyond
`E` to `F` with `|EF| = |EB|`, use `prop:vertical_angles_equal` at `E` and `thm:sas_congruence`
to get `∠CAB = ∠ACF`, and then the `% ADDED-T3` interiority step (the `% ADDED-T3` step in the proof of `prop:exterior_angle_greater`, "the
classical gap of Elements I.16") — which is *proved* here, from `two_sides` and Pasch, in
`hint`.  The second half is the first half applied to the triangle `BAC` with the exterior angle
`∠BCG`, identified with `∠ACD` by `prop:vertical_angles_equal`, exactly as the last paragraph of that proof
does.
-/
theorem exterior_angle_greater {A B C D : P} (htri : Triangle A B C) (hD : Btw B C D) :
    angle C A B < angle A C D ∧ angle A B C < angle A C D := by
  refine ⟨exterior_angle_greater_opposite htri hD, ?_⟩
  obtain ⟨-, -, hAC⟩ := ne_of_not_collinear htri
  obtain ⟨G, hG⟩ := NeutralPlane.btw_extend hAC
  -- the exterior angle at `C` of the triangle `BAC`, obtained by extending `AC` beyond `C`
  have h₁ : angle C B A < angle B C G := exterior_angle_greater_opposite htri.perm₁₂ hG
  -- it is vertical to `∠ACD`
  have hACD : ¬ Collinear A C D := by
    intro hc
    obtain ⟨n, hAn, hCn, hDn⟩ := hc
    exact htri ⟨n, hAn, on₁_of_btw hD hCn hDn, hCn⟩
  have h₂ : angle A C D = angle G C B :=
    vertical_angles_equal ⟨hG, NeutralPlane.btw_symm hD⟩ hACD
  rw [h₂, NeutralPlane.angle_symm G C B]
  rw [NeutralPlane.angle_symm A B C]
  exact h₁

end TrianglesRevisited

/-! ############################################################################
    # `lem:angle_transfer_unique` and `cor:perpendicular_unique`
    #
    # Both are `% ADDED-T3` items.  `REPORT-T3.md` §2.2 notes that the lemma is
    # DERIVABLE from the ordering of the rays of a half-plane, so that — unlike
    # Hilbert III.4 — no angle-transfer-uniqueness primitive is needed.  That is
    # confirmed here: the proof below assumes nothing new.
    ############################################################################ -/

section AngleTransfer

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P]

/--
**`lem:angle_transfer_unique` (Uniqueness of the angle at a ray).**

> "Let `j` be a line, `X` a point on `j`, let `s` be one of the two rays of `j` emanating from
> `X` and `σ` one of the two sides of `j`.  Let `g` and `h` be lines through `X`, both different
> from `j`, let `α` be the angle at `X` between `s` and the ray of `g` lying on the side `σ`,
> and `β` the angle at `X` between `s` and the ray of `h` lying on the side `σ`.  If `α = β`,
> then `g = h`."

The ray `s` is named by a point `S` of `j`, and the two rays on the side `σ` by points `U ∈ g`
and `V ∈ h` with `SameSide j U V`.

PROVED.  The chapter's proof appeals to the ordering of the rays of a half-plane (`ray_trichotomy`,
derived above) and to additivity along an interior ray; the third case it does not treat — `V`
beyond `U`, away from `s` — is closed here with `prop:adjacent_angles_two_right`.
-/
theorem angle_transfer_unique {j g h : Line P} {X S U V : P}
    (hXj : On X j) (hSj : On S j) (hSX : S ≠ X)
    (hXg : On X g) (hXh : On X h) (hUg : On U g) (hVh : On V h)
    (hU : ¬ On U j) (hV : ¬ On V j) (hside : SameSide j U V)
    (heq : angle S X U = angle S X V) : g = h := by
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  obtain ⟨T, hT⟩ := NeutralPlane.btw_extend hSX
  have hUX : U ≠ X := fun he => hU (he ▸ hXj)
  have hVX : V ≠ X := fun he => hV (he ▸ hXj)
  have hSXU : ¬ Collinear S X U := by
    intro hc; obtain ⟨n, hSn, hXn, hUn⟩ := hc
    exact hU (on_of_on_line_of_ne hSX hSj hXj hSn hXn hUn)
  have hSXV : ¬ Collinear S X V := by
    intro hc; obtain ⟨n, hSn, hXn, hVn⟩ := hc
    exact hV (on_of_on_line_of_ne hSX hSj hXj hSn hXn hVn)
  rcases ray_trichotomy hSj hXj hT hU hV hside.symm with hray | hint | hint
  · -- `V` is on the ray `XU`, so `h` and `g` are the same line
    exact line_unique (Ne.symm' hVX) hXg (on_line_of_onRay hXg hUg hray) hXh hVh
  · exact absurd heq (Magnitude.ne_of_lt (angle_lt_of_interior (Ne.symm' hUX) hint)).symm
  · -- `V` beyond `U`: the two angles to the *opposite* ray `XT` would then differ
    exfalso
    have hadjU := adjacent_angles_two_right hρ hT hSXU
    have hadjV := adjacent_angles_two_right hρ hT hSXV
    rw [heq] at hadjU
    have hUV : angle U X T = angle V X T := by
      have := hadjU.trans hadjV.symm
      exact Magnitude.add_left_cancel this
    have hlt : angle T X V < angle T X U := angle_lt_of_interior (Ne.symm' hUX) hint.symm
    rw [NeutralPlane.angle_symm T X V, NeutralPlane.angle_symm T X U, ← hUV] at hlt
    exact Magnitude.lt_irrefl _ hlt

/--
**`cor:perpendicular_unique`, the supplement.**

> "In particular, if `A`, `B`, `C`, `G` are points with `B ≠ A` such that the angles `∠BAG` and
> `∠BAC` are right angles and `G` and `C` lie on the same side of the line `AB`, then the lines
> `AG` and `AC` coincide."

PROVED, from `ax:right_angles_equal` and `lem:angle_transfer_unique`, exactly as the chapter
does it.  This supplement is the half `REPORT-T3.md` records as needed by stage T4
(`werkzeuge.tex:772`, census item G14(b)).

**DISCLOSED DEVIATION.**  The corollary's *first* sentence — "there is exactly one line through
`D` perpendicular to `g`" — is delivered here in two pieces: existence is
`perpendicular_through_point`, and uniqueness is this supplement, which names the two
perpendiculars by points on a chosen side of `g` instead of quantifying over lines.  The
line-quantified form additionally needs (i) that a perpendicular to `g` through `D` meets `g`
*at* `D` (immediate: two common points would make it `g`) and (ii) the normalisation of the two
right angles to a common ray and a common side of `g`, which is routine but was not carried out
in this stage.  Nothing downstream in the book uses the line-quantified form; everything uses
the supplement.
-/
theorem perpendicular_unique {m : Line P} {A B G C : P} (hAm : On A m) (hBm : On B m)
    (hBA : B ≠ A) (hside : SameSide m G C)
    (hrG : IsRight B A G) (hrC : IsRight B A C)
    {g h : Line P} (hAg : On A g) (hGg : On G g) (hAh : On A h) (hCh : On C h) : g = h :=
  angle_transfer_unique hAm hBm hBA hAg hAh hGg hCh hside.1 hside.2.1 hside
    (EuclidPlane.right_angles_equal hrG hrC)

end AngleTransfer

/-! ############################################################################
    # CHAPTER SECTION 4 — `sec:transversal_angles`
    #
    # *** THE ONLY PLACE IN THE CHAPTER WHERE AXIOM 5 IS USED. ***
    ############################################################################ -/

section Transversal

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P]

/--
**`ax:parallel_postulate`, as a `Prop` of this file.**

> "Let `g` and `h` be lines and let `i` be a line that meets `g` and `h`.  If the two interior
> angles on one side of `i` are together less than two right angles, then `g` and `h` meet."

(FIX-L23-F11: this was the one labelled declaration in the file that did not quote its English
statement, against DESIGN.md §5.3's "No exceptions".  The unfolding of
`def:interior_angles_same_side` into the explicit points `p`, `q`, `a`, `b` below, and the two
deliberate choices — comparison against a *given* right-angle magnitude `ρ`, and a conclusion
that says only "meet" and not "on that side" — are documented at the field
`EuclidPlane.parallel_postulate` in `Euclid/Axioms.lean`.)

Verbatim the content of the field `EuclidPlane.parallel_postulate`.  It exists so that the
results of this chapter that *do* consume Axiom 5 can take it as an **explicit hypothesis**,
while the neutral-geometry results visibly do not.  `EuclidPlane` bundles all six of the book's
axioms, so the class list alone cannot express that distinction; see the module docstring, and
`lean/REPORT-L2.md` for the recommendation that `EuclidPlane` be split.
-/
def ParallelPostulate (P : Type u) [NeutralPlane P] : Prop :=
  ∀ {g h i : Line P} {p q a b : P} {ρ : Ang P},
    RightValue ρ →
    On p g → On p i → On q h → On q i → p ≠ q →
    On a g → On b h → SameSide i a b →
    angle a p q + angle b q p < ρ + ρ →
    Meet g h

omit [OrderedPlane P] [ContinuityPlane P] [CongruencePlane P] in
/-- The bridge: the book's Axiom 5 discharges the hypothesis.  **This is the only declaration in
the file that mentions `EuclidPlane.parallel_postulate`** — `grep` for it. -/
theorem parallelPostulate_of_euclidPlane : ParallelPostulate P :=
  fun hρ hpg hpi hqh hqi hpq hag hbh hside hlt =>
    EuclidPlane.parallel_postulate hρ hpg hpi hqh hqi hpq hag hbh hside hlt

/--
**`def:transversal_angles`.**

> "Let `g` and `h` be two lines and let `i` be a line meeting `g` at a point `P` and `h` at a
> point `Q` with `P ≠ Q`; such a line `i` is called a *transversal* of `g` and `h`."

**DISCLOSED NARROWING.**  (FIX-L23-F11: prose-only disclosure, now flagged with the standard
token of DESIGN.md §5.7.)  Only the definition's *first sentence* — the transversal itself — is
formalized as a `Prop`.
The angle *pairs* the definition goes on to name — interior angles on the same side, alternate
angles, corresponding angles — are not separate objects: each is a pair of `angle`s at `p` and
`q`, singled out by which side of `i` the defining points lie on.  They are therefore spelled
out in the statement of `prop:parallel_transversal_angles` rather than given names of their own,
which keeps the correspondence with `def:interior_angles_same_side` (and with the shape of
`ax:parallel_postulate` itself) literal.
-/
def Transversal (g h i : Line P) (p q : P) : Prop :=
  On p g ∧ On p i ∧ On q h ∧ On q i ∧ p ≠ q

/--
**`prop:parallel_transversal_angles` (Euclid I.29).  *** THIS IS THE ONE RESULT OF THE CHAPTER
THAT USES THE PARALLEL POSTULATE. ***

> "Let `g` and `h` be parallel lines and let `i` be a line meeting both.  Then corresponding
> angles of `g` and `h` at `i` are equal, and so are alternate angles.  Furthermore any two
> interior angles on the same side of `i` are together as large as two right angles."

The configuration, spelled out as `def:transversal_angles` requires: `i` meets `g` at `p` and
`h` at `q`; `a ∈ g` and `b ∈ h` lie on one and the same side of `i`, so `∠apq` and `∠bqp` are
the two **interior angles on that side**; `b'` is the point of `h` on the *other* side
(`Btw b q b'`), so `∠apq` and `∠b'qp` are **alternate**; and `p''` is the point of `i` beyond
`q` (`Btw p q p''`), so `∠apq` and `∠bqp''` are **corresponding**.

The hypothesis `hPP : ParallelPostulate P` is **`ax:parallel_postulate`, taken explicitly**.
`REPORT-T3.md` §1.1: "this is the **only** invocation of Axiom 5 in the whole chapter, and the
statement is false without it".  Every other result of this file is proved without it; the ones
below that quote it inherit it through this proposition, and say so in their signatures.

PROVED, by the chapter's argument (the proof of `prop:parallel_transversal_angles`), including the footnote's
second case (the interior angles on the *other* side of `i`), which is where the
`% ADDED-T3` misprint correction of G16 lives.
-/
theorem parallel_transversal_angles (hPP : ParallelPostulate P) {g h i : Line P}
    {p q a b a' b' p'' : P} {ρ : Ang P} (hρ : RightValue ρ)
    (hpar : Parallel g h) (ht : Transversal g h i p q)
    (ha : On a g) (hb : On b h) (hside : SameSide i a b)
    (ha' : Btw a p a') (hb' : Btw b q b') (hp'' : Btw p q p'') :
    angle a p q + angle b q p = ρ + ρ ∧
      angle a p q = angle b' q p ∧
      angle a p q = angle b q p'' := by
  obtain ⟨hpg, hpi, hqh, hqi, hpq⟩ := ht
  have hai : ¬ On a i := hside.1
  have hbi : ¬ On b i := hside.2.1
  have hah : ¬ On a h := fun hx => hpar.2 ⟨a, ha, hx⟩
  -- the opposite points on `g` and on `h`
  have ha'g : On a' g := on₃_of_btw ha' ha hpg
  have hb'h : On b' h := on₃_of_btw hb' hb hqh
  have ha'i : ¬ On a' i := fun hx =>
    hai (on_of_on_line_of_ne (ne₂₃_of_btw ha') hpi hx hpg ha'g ha)
  have hb'i : ¬ On b' i := fun hx =>
    hbi (on_of_on_line_of_ne (ne₂₃_of_btw hb') hqi hx hqh hb'h hb)
  have hp''i : On p'' i := on₃_of_btw hp'' hpi hqi
  -- the two angle vertices are genuine
  have hapq : ¬ Collinear a p q := by
    intro hc; obtain ⟨n, han, hpn, hqn⟩ := hc
    exact hai (on_of_on_line_of_ne hpq hpi hqi hpn hqn han)
  have hbqp : ¬ Collinear b q p := by
    intro hc; obtain ⟨n, hbn, hqn, hpn⟩ := hc
    exact hbi (on_of_on_line_of_ne (Ne.symm' hpq) hqi hpi hqn hpn hbn)
  have hbqp'' : ¬ Collinear b q p'' := by
    intro hc; obtain ⟨n, hbn, hqn, hp''n⟩ := hc
    exact hbi (on_of_on_line_of_ne (ne₂₃_of_btw hp'') hqi hp''i hqn hp''n hbn)
  -- the two adjacent-angle relations
  have hadjq : angle b q p + angle p q b' = ρ + ρ := adjacent_angles_two_right hρ hb' hbqp
  have hadjp : angle a p q + angle q p a' = ρ + ρ := adjacent_angles_two_right hρ ha' hapq
  have hb'qp : angle b' q p + angle b q p = ρ + ρ := by
    rw [Magnitude.add_comm, NeutralPlane.angle_symm b' q p]; exact hadjq
  have ha'pq : angle a' p q + angle a p q = ρ + ρ := by
    rw [Magnitude.add_comm, NeutralPlane.angle_symm a' p q]; exact hadjp
  -- Axiom 5, on each of the two sides of `i`
  have hnlt : ¬ (angle a p q + angle b q p < ρ + ρ) := fun hlt =>
    hpar.2 (hPP hρ hpg hpi hqh hqi hpq ha hb hside hlt)
  have hnlt' : ¬ (angle a' p q + angle b' q p < ρ + ρ) := by
    have hbab' : ¬ Collinear b a b' := by
      intro hc; obtain ⟨n, hbn, han, hb'n⟩ := hc
      exact hah (on_of_on_line_of_ne (ne₁₃_of_btw hb') hb hb'h hbn hb'n han)
    have hsepab' : Sep i a b' := by
      rcases sameSide_or_sep hai hb'i with hs | hs
      · exact absurd (sep_of_btw hqi hb') (sameSide_trans hbab' hside.symm hs).2.2
      · exact hs
    have hside' : SameSide i a' b' :=
      sameSide_of_sep_sep hai ha'i hb'i (sep_of_btw hpi ha') hsepab'
    exact fun hlt => hpar.2 (hPP hρ hpg hpi hqh hqi hpq ha'g hb'h hside' hlt)
  -- alternate angles are equal
  have halt : angle a p q = angle b' q p := by
    rcases Magnitude.lt_trichotomy (angle a p q) (angle b' q p) with hlt | heq | hgt
    · exfalso
      have h1 : angle a p q + angle b q p < angle b' q p + angle b q p :=
        Magnitude.add_lt_add_right hlt _
      rw [hb'qp] at h1
      exact hnlt h1
    · exact heq
    · exfalso
      have h1 : angle a' p q + angle b' q p < angle a' p q + angle a p q := by
        rw [Magnitude.add_comm (angle a' p q) (angle b' q p),
            Magnitude.add_comm (angle a' p q) (angle a p q)]
        exact Magnitude.add_lt_add_right hgt _
      rw [ha'pq] at h1
      exact hnlt' h1
  refine ⟨?_, halt, ?_⟩
  · rw [halt]; exact hb'qp
  · rw [halt]
    exact (vertical_angles_equal ⟨hb', NeutralPlane.btw_symm hp''⟩ hbqp'').symm

/--
**`prop:same_side_interior_two_right_implies_parallel` (Euclid I.27/28).  ABSOLUTE.**

> "Let `g`, `h` and `i` be three pairwise distinct lines and let `i` meet `g` and `h` in two
> *distinct* points.  If the interior angles of `g` and `h` at `i` on one side are together as
> large as two right angles, then `g` and `h` are parallel."

PROVED, **in neutral geometry**: the signature takes no `ParallelPostulate` hypothesis, and the
proof uses only `prop:exterior_angle_greater` and `prop:adjacent_angles_two_right` — exactly the
two ingredients `REPORT-T3.md` §1.1 lists.  This is the converse direction of
`prop:parallel_transversal_angles`, and keeping the two apart is what keeps the chapter
non-circular.

The chapter's `% ADDED-T3` side reduction ("the interior angles on the other side of `i` are the
angles adjacent to the given ones, so their sum is again two right angles") is carried out here
in the form `REPORT-T3.md` §2.6 recommends: by cancelling twice against the hypothesis, never
forming `4R` and subtracting `2R`.
-/
theorem same_side_interior_two_right_implies_parallel {g h i : Line P} {A B a b : P}
    {ρ : Ang P} (hρ : RightValue ρ) (hgh : g ≠ h) (hgi : g ≠ i) (hhi : h ≠ i)
    (hAg : On A g) (hAi : On A i) (hBh : On B h) (hBi : On B i) (hAB : A ≠ B)
    (ha : On a g) (hb : On b h) (hside : SameSide i a b)
    (hsum : angle a A B + angle b B A = ρ + ρ) : Parallel g h := by
  refine ⟨hgh, ?_⟩
  rintro ⟨C, hCg, hCh⟩
  have hai : ¬ On a i := hside.1
  have hbi : ¬ On b i := hside.2.1
  have haA : a ≠ A := fun he => hai (he ▸ hAi)
  have hbB : b ≠ B := fun he => hbi (he ▸ hBi)
  -- `C` is off the transversal, so `ABC` is a triangle
  have hCi : ¬ On C i := by
    intro hx
    by_cases hCA : C = A
    · exact hhi (line_unique hAB (hCA ▸ hCh) hBh (hCA ▸ hx) hBi)
    · exact hgi (line_unique hCA hCg hAg hx hAi)
  have hCA : C ≠ A := fun he => hCi (he ▸ hAi)
  have hCB : C ≠ B := fun he => hCi (he ▸ hBi)
  have hABC : ¬ Collinear A B C := by
    intro hc; obtain ⟨n, hAn, hBn, hCn⟩ := hc
    exact hCi (on_of_on_line_of_ne hAB hAi hBi hAn hBn hCn)
  have haAB : ¬ Collinear a A B := by
    intro hc; obtain ⟨n, han, hAn, hBn⟩ := hc
    exact hai (on_of_on_line_of_ne hAB hAi hBi hAn hBn han)
  have hbBA : ¬ Collinear b B A := by
    intro hc; obtain ⟨n, hbn, hBn, hAn⟩ := hc
    exact hbi (on_of_on_line_of_ne (Ne.symm' hAB) hBi hAi hBn hAn hbn)
  -- `a` and `b` lie on the same side of `i` as `C`, or both on the other side
  have hcouple : (SameSide i a C ∧ SameSide i b C) ∨ (Sep i a C ∧ Sep i b C) := by
    by_cases haC : a = C
    · exact Or.inl ⟨haC ▸ sameSide_refl hai, haC ▸ hside.symm⟩
    by_cases hbC : b = C
    · exact Or.inl ⟨hbC ▸ hside, hbC ▸ sameSide_refl hbi⟩
    have habC : ¬ Collinear a b C := by
      intro hc; obtain ⟨n, han, hbn, hCn⟩ := hc
      have hah : On a h := on_of_on_line_of_ne (fun he => hbC he) hb hCh hbn hCn han
      exact hgh (line_unique haC ha hCg hah hCh)
    rcases sameSide_or_sep hai hCi with hs | hs
    · exact Or.inl ⟨hs, sameSide_trans (fun hc => habC (Collinear.perm₁₂ hc)) hside.symm hs⟩
    · refine Or.inr ⟨hs, ?_⟩
      rcases sameSide_or_sep hbi hCi with hs' | hs'
      · exact absurd (sameSide_trans habC hside hs') (fun hx => hx.2.2 hs)
      · exact hs'
  -- in both cases the two interior angles of the triangle sum to two right angles
  have hkey : angle C A B + angle C B A = ρ + ρ := by
    rcases hcouple with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
    · have e₁ : angle C A B = angle a A B :=
        angle_of_ray_left (onRay_of_sameSide hAi hAg ha hCg hai hCi hsa) hCA
      have e₂ : angle C B A = angle b B A :=
        angle_of_ray_left (onRay_of_sameSide hBi hBh hb hCh hbi hCi hsb) hCB
      rw [e₁, e₂]; exact hsum
    · obtain ⟨a'', ha''⟩ := NeutralPlane.btw_extend haA
      obtain ⟨b'', hb''⟩ := NeutralPlane.btw_extend hbB
      have ha''g : On a'' g := on₃_of_btw ha'' ha hAg
      have hb''h : On b'' h := on₃_of_btw hb'' hb hBh
      have ha''i : ¬ On a'' i := fun hx =>
        hai (on_of_on_line_of_ne (ne₂₃_of_btw ha'') hAi hx hAg ha''g ha)
      have hb''i : ¬ On b'' i := fun hx =>
        hbi (on_of_on_line_of_ne (ne₂₃_of_btw hb'') hBi hx hBh hb''h hb)
      have hsa'' : SameSide i a'' C :=
        (sameSide_of_sep_sep hai hCi ha''i hsa (sep_of_btw hAi ha'')).symm
      have hsb'' : SameSide i b'' C :=
        (sameSide_of_sep_sep hbi hCi hb''i hsb (sep_of_btw hBi hb'')).symm
      have e₁ : angle C A B = angle a'' A B :=
        angle_of_ray_left (onRay_of_sameSide hAi hAg ha''g hCg ha''i hCi hsa'') hCA
      have e₂ : angle C B A = angle b'' B A :=
        angle_of_ray_left (onRay_of_sameSide hBi hBh hb''h hCh hb''i hCi hsb'') hCB
      have hadjA : angle a A B + angle B A a'' = ρ + ρ :=
        adjacent_angles_two_right hρ ha'' haAB
      have hadjB : angle b B A + angle A B b'' = ρ + ρ :=
        adjacent_angles_two_right hρ hb'' hbBA
      have f₁ : angle B A a'' = angle b B A :=
        Magnitude.add_left_cancel (hadjA.trans hsum.symm)
      have f₂ : angle A B b'' = angle a A B :=
        Magnitude.add_left_cancel (hadjB.trans
          ((Magnitude.add_comm (angle a A B) (angle b B A)) ▸ hsum).symm)
      rw [e₁, e₂, NeutralPlane.angle_symm a'' A B, NeutralPlane.angle_symm b'' B A, f₁, f₂,
        Magnitude.add_comm]
      exact hsum
  -- the exterior angle at `A` equals the opposite interior angle at `B` — impossible
  obtain ⟨D, hD⟩ := NeutralPlane.btw_extend (Ne.symm' hAB)
  have hBAC : ¬ Collinear B A C := fun hc => hABC (Collinear.perm₁₂ hc)
  have hadj : angle B A C + angle C A D = ρ + ρ := adjacent_angles_two_right hρ hD hBAC
  have hCBA : angle C B A = angle C A D := by
    refine Magnitude.add_left_cancel (x := angle B A C) ?_
    rw [hadj, ← hkey, NeutralPlane.angle_symm C A B]
  have hlt : angle C B A < angle C A D :=
    (exterior_angle_greater (fun hc => hABC (Collinear.reverse hc)) hD).2
  rw [hCBA] at hlt
  exact Magnitude.lt_irrefl _ hlt

omit [OrderedPlane P] [ContinuityPlane P] [CongruencePlane P] in
/-- AUXILIARY (no label).  On a line `l` through a point `X` of `i`, with `l ≠ i`, there is a
point on any prescribed side of `i`.  (One of the two rays of `l` at `X` lies in each side.) -/
theorem exists_point_sameSide {i l : Line P} {X W : P} (hXi : On X i) (hXl : On X l)
    (hli : l ≠ i) (hW : ¬ On W i) : ∃ u : P, On u l ∧ SameSide i W u := by
  obtain ⟨u₀, hu₀l, hu₀X⟩ := exists_ne_on_line hXl
  have hu₀i : ¬ On u₀ i := fun hx => hli (line_unique hu₀X hu₀l hXl hx hXi)
  obtain ⟨u₁, hu₁⟩ := NeutralPlane.btw_extend hu₀X
  have hu₁l : On u₁ l := on₃_of_btw hu₁ hu₀l hXl
  have hu₁i : ¬ On u₁ i :=
    fun hx => hu₀i (on_of_on_line_of_ne (ne₂₃_of_btw hu₁) hXi hx hXl hu₁l hu₀l)
  rcases sameSide_of_sep hW hu₀i hu₁i (sep_of_btw hXi hu₁) with hs | hs
  · exact ⟨u₀, hu₀l, hs⟩
  · exact ⟨u₁, hu₁l, hs⟩

omit [OrderedPlane P] [ContinuityPlane P] [CongruencePlane P] in
/--
AUXILIARY (no label).  **Transitivity of "same side", without the non-degeneracy hypothesis.**

`sameSide_trans` above needs the three points to be non-collinear, because Pasch does.  When
they *are* collinear the standard repair applies: pick a point `Z` of `i` off their common line,
prolong `RZ` to a point `T` on the far side, use the non-collinear case twice to see that `T` is
separated from `u` and from `v`, and conclude with `two_sides`.

The two distinct points of `i` are a genuine hypothesis, not an artefact: the axiom base does
not prove that a line carries any point at all (see the disclosure on
`playfair_parallel_postulate`), and for a line with at most one point the collinear
case is not decidable from the axioms.  Every use site has the two points to hand.
-/
theorem sameSide_trans' {i : Line P} {Z₁ Z₂ u R v : P} (hZ₁ : On Z₁ i) (hZ₂ : On Z₂ i)
    (hZ : Z₁ ≠ Z₂) (h₁ : SameSide i u R) (h₂ : SameSide i R v) : SameSide i u v := by
  by_cases hcol : Collinear u R v
  case neg => exact sameSide_trans hcol h₁ h₂
  by_cases huv : u = v
  · rw [huv]; exact sameSide_refl h₂.2.1
  by_cases huR : u = R
  · rw [huR]; exact h₂
  by_cases hRv : R = v
  · rw [← hRv]; exact h₁
  obtain ⟨n, hun, hRn, hvn⟩ := hcol
  -- one of the two points of `i` is off the common line `n`
  have hex : ∃ Z : P, On Z i ∧ ¬ On Z n := by
    by_cases h1 : On Z₁ n
    · by_cases h2 : On Z₂ n
      · exact absurd (by rw [line_unique hZ hZ₁ hZ₂ h1 h2]; exact hun) h₁.1
      · exact ⟨Z₂, hZ₂, h2⟩
    · exact ⟨Z₁, hZ₁, h1⟩
  obtain ⟨Z, hZi, hZn⟩ := hex
  have hRZ : R ≠ Z := fun he => h₁.2.1 (he ▸ hZi)
  obtain ⟨T, hT⟩ := NeutralPlane.btw_extend hRZ
  have hTn : ¬ On T n := fun hx => hZn (on₂_of_btw hT hRn hx)
  have hTi : ¬ On T i := fun hx => h₁.2.1 (on₁_of_btw hT hZi hx)
  have hsepRT : Sep i R T := sep_of_btw hZi hT
  have hsep : ∀ w : P, On w n → w ≠ R → SameSide i w R → Sep i w T := by
    intro w hwn hwR hwSS
    have hncol : ¬ Collinear T w R := by
      intro hc; obtain ⟨m, hTm, hwm, hRm⟩ := hc
      exact hTn (on_of_on_line_of_ne hwR hwn hRn hwm hRm hTm)
    rcases sameSide_or_sep hwSS.1 hTi with hs | hs
    · exact absurd (Sep.symm hsepRT) (sameSide_trans hncol hs.symm hwSS).2.2
    · exact hs
  have h₃ : Sep i u T := hsep u hun huR h₁
  have h₄ : Sep i v T := hsep v hvn (fun he => hRv he.symm) h₂.symm
  exact sameSide_of_sep_sep hTi h₁.1 h₂.2.1 (Sep.symm h₃) (Sep.symm h₄)

/-- AUXILIARY (no label).  `prop:parallel_transversal_angles`, the same-side-interior half only,
packaged so that the auxiliary points it quantifies over do not have to be produced at each use
site.  Consumes the parallel postulate, through the proposition. -/
theorem interior_angles_sum_of_parallel (hPP : ParallelPostulate P) {l g i : Line P}
    {X Q u b : P} {ρ : Ang P} (hρ : RightValue ρ) (hpar : Parallel l g)
    (hXl : On X l) (hXi : On X i) (hQg : On Q g) (hQi : On Q i) (hXQ : X ≠ Q)
    (hu : On u l) (hb : On b g) (hside : SameSide i u b) :
    angle u X Q + angle b Q X = ρ + ρ := by
  have huX : u ≠ X := fun he => hside.1 (he ▸ hXi)
  have hbQ : b ≠ Q := fun he => hside.2.1 (he ▸ hQi)
  obtain ⟨u', hu'⟩ := NeutralPlane.btw_extend huX
  obtain ⟨b', hb'⟩ := NeutralPlane.btw_extend hbQ
  obtain ⟨X'', hX''⟩ := NeutralPlane.btw_extend hXQ
  exact (parallel_transversal_angles hPP hρ hpar ⟨hXl, hXi, hQg, hQi, hXQ⟩ hu hb hside
    hu' hb' hX'').1

/--
**`thm:playfair_parallel_postulate`, existence half.  ABSOLUTE.**

> "Let `g` be a line and let `P` be a point not lying on `g`.  Then there exists … a line `h`
> through `P` that is parallel to `g`."

PROVED **without the parallel postulate**: the signature takes no `ParallelPostulate`
hypothesis.  `REPORT-T3.md` audit finding **F2** was precisely that `rem:angle_sum_needs_postulate`
got this wrong — the existence half is absolute (it is Euclid I.31), and only *uniqueness* needs
Axiom 5.  This declaration is the machine-checked form of the auditor's correction, which the
chapter has since adopted (`% FIX-L2-F2`, commit `673eda3`).  -- FIX-L23-F3: the chapter is no
longer in error here; the tense is now correct.

The construction is the `rem:playfair_repair` variant, not the
printed one: bisect `XQ` at `M`, and let `S` be the point beyond `M` on the line `RM` with
`|MS| = |MR|`.  `prop:vertical_angles_equal` at `M` and `thm:sas_congruence` then give
`∠SXQ = ∠RQX` directly, and `prop:same_side_interior_two_right_implies_parallel` finishes.

**NO ADDED HYPOTHESIS.**  This half is stated *exactly* as the chapter states it: a line `g`, a
point `X` off it, and nothing else.  (FIX-L23-F2: earlier revisions of this file carried two
distinct points `Q`, `R` of `g` and a `RightValue ρ` here.  Neither is needed, and the
justification offered for them belonged to the *uniqueness* half — see below.  The chapter's own
first sentence "we choose on `g` two distinct points `Q` and `R`" is a step of the *proof*, not
a hypothesis of the *statement*, and the proof manufactures both points itself: one by case
analysis, the second from `ax:line_infinite` via `exists_ne_on_line`.  `ρ` does not occur in the
conclusion and is produced internally by `rem:right_angles_now_exist`.)

The base does not prove that a line carries any point at all (`ax:line_infinite` presupposes
one), so the proof splits on whether `g` carries a point.  For **existence** the pointless case
is not an obstruction but a triviality: if nothing lies on `g`, then any line through `X` — and
Axiom 6 plus `ax:line_through_two_points` supply one — misses `g` outright, hence is parallel to
it.  It is *uniqueness* that genuinely fails for a pointless `g`, and that is where the
hypothesis is now carried, in its minimal one-point form.
-/
theorem playfair_parallel_postulate_existence {g : Line P} {X : P}
    (hX : ¬ On X g) :
    ∃ h : Line P, On X h ∧ Parallel h g := by
  -- FIX-L23-F2: `Q`, `R` and `ρ` are no longer hypotheses; they are produced here.  The
  -- pointless-`g` case is trivial for existence (nothing to meet), so no hypothesis on `g`
  -- survives at all.
  by_cases hpt : ∃ Q : P, On Q g
  case neg =>
    obtain ⟨A, B, _C, hAB, -, -, -⟩ := EuclidPlane.three_noncollinear_points (P := P)
    have hne : ∃ Y : P, Y ≠ X := by
      by_cases hA : A = X
      · exact ⟨B, fun he => hAB (hA.trans he.symm)⟩
      · exact ⟨A, hA⟩
    obtain ⟨Y, hYX⟩ := hne
    obtain ⟨h, ⟨hXh, -⟩, -⟩ := EuclidPlane.line_through_two_points (Ne.symm' hYX)
    refine ⟨h, hXh, fun he => hX (he ▸ hXh), ?_⟩
    rintro ⟨Z, _, hZg⟩
    exact hpt ⟨Z, hZg⟩
  obtain ⟨Q, hQ⟩ := hpt
  obtain ⟨R, hR, hRQ⟩ := exists_ne_on_line hQ
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  have hXQ : X ≠ Q := fun he => hX (he ▸ hQ)
  obtain ⟨i, ⟨hXi, hQi⟩, -⟩ := EuclidPlane.line_through_two_points hXQ
  have hig : i ≠ g := fun he => hX (he ▸ hXi)
  have hRi : ¬ On R i := fun hx => hig (line_unique hRQ hx hQi hR hQ)
  -- bisect `XQ`, and reflect `R` in the midpoint
  obtain ⟨M, hM, hMd⟩ := segment_bisection hXQ
  have hMi : On M i := on₂_of_btw hM hXi hQi
  have hMR : R ≠ M := fun he => hRi (he ▸ hMi)
  obtain ⟨S, hS, hSd⟩ := exists_opposite_point hMR
  have hSi : ¬ On S i := fun hx => hRi (on₁_of_btw hS hMi hx)
  have hMX : M ≠ X := Ne.symm' (ne₁₂_of_btw hM)
  have hMQ : M ≠ Q := ne₂₃_of_btw hM
  have hXMS : ¬ Collinear X M S := by
    intro hc; obtain ⟨n, hXn, hMn, hSn⟩ := hc
    exact hSi (on_of_on_line_of_ne (Ne.symm' hMX) hXi hMi hXn hMn hSn)
  have hQMR : ¬ Collinear Q M R := by
    intro hc; obtain ⟨n, hQn, hMn, hRn⟩ := hc
    exact hRi (on_of_on_line_of_ne (Ne.symm' hMQ) hQi hMi hQn hMn hRn)
  -- vertical angles at `M`, then two sides and the included angle
  have hvert : angle X M S = angle Q M R :=
    vertical_angles_equal ⟨hM, NeutralPlane.btw_symm hS⟩ hXMS
  have hsas : angle M X S = angle M Q R :=
    (sas_congruence hXMS hQMR
      (by rw [NeutralPlane.dist_comm Q M]; exact hMd) hSd hvert).2.1
  have e₁ : angle S X M = angle S X Q :=
    angle_of_ray (onRay_of_btw_mid hM) hMX
  have e₂ : angle R Q M = angle R Q X :=
    angle_of_ray (onRay_of_btw_mid (NeutralPlane.btw_symm hM)) hMQ
  have heq : angle S X Q = angle R Q X := by
    rw [← e₁, ← e₂, NeutralPlane.angle_symm S X M, NeutralPlane.angle_symm R Q M]
    exact hsas
  -- the line `XS`, and the point of it on the same side of `i` as `R`
  have hXS : X ≠ S := fun he => hSi (he ▸ hXi)
  obtain ⟨h, ⟨hXh, hSh⟩, -⟩ := EuclidPlane.line_through_two_points hXS
  obtain ⟨S', hS'⟩ := NeutralPlane.btw_extend (Ne.symm' hXS)
  have hS'h : On S' h := on₃_of_btw hS' hSh hXh
  have hS'i : ¬ On S' i := fun hx => hSi (on_of_on_line_of_ne (ne₂₃_of_btw hS') hXi hx hXh hS'h hSh)
  have hsideS' : SameSide i S' R :=
    (sameSide_of_sep_sep hSi hRi hS'i (sep_of_btw hMi (NeutralPlane.btw_symm hS))
      (sep_of_btw hXi hS')).symm
  have hSXQ : ¬ Collinear S X Q := by
    intro hc; obtain ⟨n, hSn, hXn, hQn⟩ := hc
    exact hSi (on_of_on_line_of_ne hXQ hXi hQi hXn hQn hSn)
  have hsum : angle S' X Q + angle R Q X = ρ + ρ := by
    rw [← heq, NeutralPlane.angle_symm S' X Q, Magnitude.add_comm]
    exact adjacent_angles_two_right hρ hS' hSXQ
  refine ⟨h, hXh, ?_⟩
  refine same_side_interior_two_right_implies_parallel hρ ?_ ?_ ?_ hXh hXi hQ hQi hXQ
    hS'h hR hsideS' hsum
  · exact fun he => hX (he ▸ hXh)
  · exact fun he => hSi (he ▸ hSh)
  · exact fun he => hig he.symm

omit [OrderedPlane P] [ContinuityPlane P] [CongruencePlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  `def:parallel` is symmetric. -/
theorem Parallel.symm {g h : Line P} (hp : Parallel g h) : Parallel h g :=
  ⟨fun he => hp.1 he.symm, fun ⟨X, hXh, hXg⟩ => hp.2 ⟨X, hXg, hXh⟩⟩

/--
**`thm:playfair_parallel_postulate`.**

> "Let `g` be a line and let `P` be a point not lying on `g`.  Then there exists exactly one line
> `h` through `P` that is parallel to `g`."

PROVED.  The two halves are **separated**, exactly as `REPORT-T3.md` §1.1 requires: existence is
`playfair_parallel_postulate_existence`, which takes **no** `ParallelPostulate` hypothesis, and
uniqueness — proved here — takes it, because it routes through
`prop:parallel_transversal_angles`.  The uniqueness argument is the chapter's
(the proof of `thm:playfair_parallel_postulate`): both parallels make, with the transversal `PQ`, an interior angle
whose sum with the interior angle of `g` at `Q` is two right angles; cancelling, the two interior
angles at `P` are equal, and `lem:angle_transfer_unique` identifies the lines.

**DISCLOSED ADDED HYPOTHESIS — and this is the half that needs it.**  The statement takes
**one** point `Q` of `g`.  Nothing in the base proves that a line carries a point at all
(`ax:line_infinite` presupposes one), and for a pointless `g` the *uniqueness* claim is
genuinely false: every line other than `g` is then "parallel" to `g`, so there are many
parallels through `X`.  Existence is unaffected and carries no such hypothesis — see
`playfair_parallel_postulate_existence`.  This is a genuine gap in the axiom base and is
reported in `lean/REPORT-L2.md`; the minimal repair is the field `∀ l : Line P, ∃ A, On A l`,
and `On Q g` is exactly its instance at `g`.

(FIX-L23-F2: `hR`/`hQR` — a *second*, distinct point of `g` — and `hρ` used to be hypotheses
here too.  Neither is needed: `exists_ne_on_line` manufactures `R` from `ax:line_infinite`, and
`ρ` occurs in no conclusion, so `rem:right_angles_now_exist` supplies it.  The disclosure above
also used to sit on the existence half, whose truth it did not bear on.)
-/
theorem playfair_parallel_postulate (hPP : ParallelPostulate P) {g : Line P} {X Q : P}
    (hX : ¬ On X g) (hQ : On Q g) :
    ∃ h : Line P, (On X h ∧ Parallel h g) ∧ ∀ h' : Line P, On X h' → Parallel h' g → h' = h := by
  -- FIX-L23-F2: the second point of `g` and the right-angle value are produced, not assumed.
  obtain ⟨R, hR, hRQ⟩ := exists_ne_on_line hQ
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  obtain ⟨h, hXh, hpar⟩ := playfair_parallel_postulate_existence hX
  refine ⟨h, ⟨hXh, hpar⟩, ?_⟩
  intro h' hXh' hpar'
  have hXQ : X ≠ Q := fun he => hX (he ▸ hQ)
  obtain ⟨i, ⟨hXi, hQi⟩, -⟩ := EuclidPlane.line_through_two_points hXQ
  have hig : i ≠ g := fun he => hX (he ▸ hXi)
  have hRi : ¬ On R i := fun hx => hig (line_unique hRQ hx hQi hR hQ)
  have hhi : h ≠ i := fun he => hpar.2 ⟨Q, he ▸ hQi, hQ⟩
  have hh'i : h' ≠ i := fun he => hpar'.2 ⟨Q, he ▸ hQi, hQ⟩
  obtain ⟨u, hu, hsu⟩ := exists_point_sameSide hXi hXh hhi hRi
  obtain ⟨v, hv, hsv⟩ := exists_point_sameSide hXi hXh' hh'i hRi
  have e₁ : angle u X Q + angle R Q X = ρ + ρ :=
    interior_angles_sum_of_parallel hPP hρ hpar hXh hXi hQ hQi hXQ hu hR hsu.symm
  have e₂ : angle v X Q + angle R Q X = ρ + ρ :=
    interior_angles_sum_of_parallel hPP hρ hpar' hXh' hXi hQ hQi hXQ hv hR hsv.symm
  have heq : angle Q X v = angle Q X u := by
    have h0 : angle v X Q = angle u X Q := Magnitude.add_right_cancel (e₂.trans e₁.symm)
    rw [NeutralPlane.angle_symm Q X u, NeutralPlane.angle_symm Q X v]; exact h0
  exact angle_transfer_unique hXi hQi (Ne.symm' hXQ) hXh' hXh hv hu hsv.2.1 hsu.2.1
    (sameSide_trans' hXi hQi hXQ hsv.symm hsu) heq

/--
**`prop:parallel_transitive`.**

> "Let `g`, `h`, `i` be pairwise distinct lines.  If `g` is parallel to `h` and `h` is parallel
> to `i`, then `g` is parallel to `i`."

PROVED, **by the repaired proof** of `rem:parallel_transitive_repair`, not by the original's.
The original chooses "a line `j` meeting all three lines", and — as `REPORT-T3.md` §1.3 records —
nothing proved so far produces one; that is a genuine hole (not a cycle) in the book.  The
repair, which is what the English edition states and what is formalized here: argue by
contradiction, so that the transversal is handed over free by the assumption.  If `g` and `i`
meet at `X` then `X ∉ h`, and `j := XQ` for any `Q ∈ h` is a common transversal; the two relevant
intersection points then *coincide* at `X`, so no order along `j` is needed and the second defect
of the original (that `h` must separate `g` from `i`) does not arise either.

Consumes the parallel postulate, through `prop:parallel_transversal_angles`, as
`REPORT-T3.md` §1.1 says it must.

**DISCLOSED ADDED HYPOTHESIS.**  `On Q h` — the line `h` must be known to carry a point.  Same
gap in the axiom base as for Playfair; see `lean/REPORT-L2.md`.
-/
theorem parallel_transitive (hPP : ParallelPostulate P) {g h i : Line P} {Q : P} {ρ : Ang P}
    (hρ : RightValue ρ) (hQh : On Q h) (hgh : Parallel g h) (hhi : Parallel h i) (hgi : g ≠ i) :
    Parallel g i := by
  refine ⟨hgi, ?_⟩
  rintro ⟨X, hXg, hXi⟩
  have hXh : ¬ On X h := fun hx => hgh.2 ⟨X, hXg, hx⟩
  have hXQ : X ≠ Q := fun he => hXh (he ▸ hQh)
  obtain ⟨j, ⟨hXj, hQj⟩, -⟩ := EuclidPlane.line_through_two_points hXQ
  have hQg : ¬ On Q g := fun hx => hgh.2 ⟨Q, hx, hQh⟩
  have hQi : ¬ On Q i := fun hx => hhi.2 ⟨Q, hQh, hx⟩
  have hgj : g ≠ j := fun he => hQg (he ▸ hQj)
  have hij : i ≠ j := fun he => hQi (he ▸ hQj)
  have hhj : h ≠ j := fun he => hXh (he ▸ hXj)
  -- a point of `g` off `j`, and then points of `h` and of `i` on that side
  obtain ⟨a, hag, haX⟩ := exists_ne_on_line hXg
  have haj : ¬ On a j := fun hx => hgj (line_unique haX hag hXg hx hXj)
  obtain ⟨b, hb, hsb⟩ := exists_point_sameSide hQj hQh hhj haj
  obtain ⟨d, hd, hsd⟩ := exists_point_sameSide hXj hXi hij haj
  have e₁ : angle a X Q + angle b Q X = ρ + ρ :=
    interior_angles_sum_of_parallel hPP hρ hgh hXg hXj hQh hQj hXQ hag hb hsb
  have e₂ : angle d X Q + angle b Q X = ρ + ρ :=
    interior_angles_sum_of_parallel hPP hρ hhi.symm hXi hXj hQh hQj hXQ hd hb
      (sameSide_trans' hXj hQj hXQ hsd.symm hsb)
  have heq : angle Q X a = angle Q X d := by
    have h0 : angle a X Q = angle d X Q := Magnitude.add_right_cancel (e₁.trans e₂.symm)
    rw [NeutralPlane.angle_symm Q X a, NeutralPlane.angle_symm Q X d]; exact h0
  exact hgi (angle_transfer_unique hXj hQj (Ne.symm' hXQ) hXg hXi hag hd haj hsd.2.1
    (sameSide_trans' hXj hQj hXQ (sameSide_refl haj) hsd) heq)

end Transversal

/-! ############################################################################
    # CHAPTER SECTION 5 — `sec:angles_in_triangles`
    ############################################################################ -/

section AngleSum

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P]

/--
**`thm:triangle_angle_sum`.**

> "The three angles of an arbitrary triangle are together as large as two right angles."

PROVED, by the chapter's argument (the proof of `thm:triangle_angle_sum` in `03-angles.tex`),
and **it consumes the parallel postulate**, which the explicit hypothesis `hPP` makes visible.

FIX-L23-F3: this paragraph used to quote a *superseded* revision of the chapter and to call the
printed text wrong.  It no longer is.  The current `rem:angle_sum_needs_postulate` reads:

> "`thm:triangle_angle_sum` depends on `ax:parallel_postulate` through a single route:
> `prop:parallel_transversal_angles` (equality of alternate and of corresponding angles).  The
> parallel through `C` is supplied by the *existence* half of
> `thm:playfair_parallel_postulate`, which does *not* use the postulate."

— which is exactly what is formalized here, and what the machine check shows: the parallel
through `C` comes from `playfair_parallel_postulate_existence`, which is **absolute** (it
carries no `hPP`), so the dependence runs through exactly one route.

The remark *was* wrong before commit `673eda3`: it then named **two** routes, counting the
existence of the parallel through `C` as one of them.  `REPORT-T3.md` audit finding **F2**
raised this, and **this formalization is what settled it** — a port that transcribed the printed
sentence built the wrong instance and the proof did not close.  The chapter now carries the
correction as `% FIX-L2-F2`, and the same commit repaired the inverted interior-angle
classification of `β` and `ε` (`% FIX-L2-F1`), which this proof had likewise refuted.

Two configuration facts the chapter flags as `GAP-T3` are *proved* here rather than assumed:
that `B` and `E` lie on opposite sides of `AC` (from `OrderedPlane.crossbar` — if they were on
the same side, `E` would be interior to `∠ACB` and the parallel through `C` would meet `AB`),
and that the ray `CE` runs inside `∠ACD`.
-/
theorem triangle_angle_sum (hPP : ParallelPostulate P) {A B C : P} {ρ : Ang P}
    (hρ : RightValue ρ) (htri : Triangle A B C) :
    angle B A C + angle A B C + angle A C B = ρ + ρ := by
  obtain ⟨hAB, hBC, hAC⟩ := ne_of_not_collinear htri
  obtain ⟨l, ⟨hAl, hBl⟩, -⟩ := EuclidPlane.line_through_two_points hAB
  obtain ⟨n, ⟨hAn, hCn⟩, -⟩ := EuclidPlane.line_through_two_points hAC
  obtain ⟨m, ⟨hBm, hCm⟩, -⟩ := EuclidPlane.line_through_two_points hBC
  have hCl : ¬ On C l := fun hx => htri ⟨l, hAl, hBl, hx⟩
  have hBn : ¬ On B n := fun hx => htri ⟨n, hAn, hx, hCn⟩
  have hAm : ¬ On A m := fun hx => htri ⟨m, hx, hBm, hCm⟩
  -- the parallel to `AB` through `C` — ABSOLUTE, no `hPP`
  obtain ⟨h, hCh, hpar⟩ := playfair_parallel_postulate_existence hCl  -- FIX-L23-F2: narrowed signature
  have hhm : h ≠ m := fun he => hpar.2 ⟨B, he ▸ hBm, hBl⟩
  -- a point `E` of the parallel on the same side of `BC` as `A`
  obtain ⟨E, hEh, hsE⟩ := exists_point_sameSide hCm hCh hhm hAm
  have hEm : ¬ On E m := hsE.2.1
  have hEC : E ≠ C := fun he => hEm (he ▸ hCm)
  have hEn : ¬ On E n := fun hx =>
    hpar.2 ⟨A, on_of_on_line_of_ne hEC hEh hCh hx hCn hAn, hAl⟩
  -- `B` and `E` lie on opposite sides of `AC`: otherwise `E` is interior to `∠ACB` and the
  -- parallel meets `AB` (crossbar)
  have hsep : Sep n B E := by
    rcases sameSide_or_sep hBn hEn with hs | hs
    · exfalso
      have hint : InteriorAngle A C B E := by
        constructor
        · intro n' hCn' hAn'
          rw [← line_unique hAC hAn hCn hAn' hCn']; exact hs.symm
        · intro m' hCm' hBm'
          rw [← line_unique hBC hBm hCm hBm' hCm']; exact hsE.symm
      obtain ⟨Y, hY, hYray⟩ := OrderedPlane.crossbar hint
      exact hpar.2 ⟨Y, on_line_of_onRay hCh hEh hYray, on₂_of_btw hY hAl hBl⟩
    · exact hs
  -- alternate angles at the transversal `AC`
  obtain ⟨E', hE'⟩ := NeutralPlane.btw_extend hEC
  have hE'h : On E' h := on₃_of_btw hE' hEh hCh
  have hE'n : ¬ On E' n := fun hx => hEn (on_of_on_line_of_ne (ne₂₃_of_btw hE') hCn hx hCh hE'h hEh)
  have hsBE' : SameSide n B E' :=
    sameSide_of_sep_sep hEn hBn hE'n (Sep.symm hsep) (sep_of_btw hCn hE')
  obtain ⟨B'', hB''⟩ := NeutralPlane.btw_extend (Ne.symm' hAB)
  obtain ⟨A'', hA''⟩ := NeutralPlane.btw_extend hAC
  have halt : angle B A C = angle E C A :=
    (parallel_transversal_angles hPP hρ hpar.symm ⟨hAl, hAn, hCh, hCn, hAC⟩ hBl hE'h hsBE'
      hB'' (NeutralPlane.btw_symm hE') hA'').2.1
  -- corresponding angles at the transversal `BC`
  obtain ⟨D, hD⟩ := NeutralPlane.btw_extend hBC
  obtain ⟨A₀, hA₀⟩ := NeutralPlane.btw_extend hAB
  obtain ⟨E₀, hE₀⟩ := NeutralPlane.btw_extend hEC
  have hcorr : angle A B C = angle E C D :=
    (parallel_transversal_angles hPP hρ hpar.symm ⟨hBl, hBm, hCh, hCm, hBC⟩ hAl hEh hsE
      hA₀ hE₀ hD).2.2
  -- the ray `CE` runs inside `∠ACD`
  have hDn : ¬ On D n := fun hx => hBn (on₁_of_btw hD hCn hx)
  have hint : InteriorAngle A C D E := by
    constructor
    · intro n' hCn' hAn'
      rw [← line_unique hAC hAn hCn hAn' hCn']
      exact sameSide_of_sep_sep hBn hEn hDn hsep (sep_of_btw hCn hD)
    · intro m' hCm' hDm'
      rw [← line_unique (ne₂₃_of_btw hD) hCm (on₃_of_btw hD hBm hCm) hCm' hDm']
      exact hsE.symm
  have hadd : angle A C E + angle E C D = angle A C D := OrderedPlane.angle_add hint
  -- and `∠ACD` together with `∠BCA` is two right angles
  have hBCA : ¬ Collinear B C A := fun hc => htri (Collinear.perm₁₂ (Collinear.perm₂₃ hc))
  have hadj : angle B C A + angle A C D = ρ + ρ := adjacent_angles_two_right hρ hD hBCA
  rw [halt, hcorr, NeutralPlane.angle_symm E C A, hadd, NeutralPlane.angle_symm A C B,
    Magnitude.add_comm]
  exact hadj

end AngleSum

/-! ############################################################################
    # `thm:asa_congruence`  (chapter section 3, after `prop:exterior_angle_greater`)
    ############################################################################ -/

section ASA

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P]

omit [ContinuityPlane P] in
/-- AUXILIARY (no label).  The first half of the chapter's proof of `thm:asa_congruence`, in the
case where the equal side is the one carrying the two equal angles: the side `AB` cannot be the
longer one.  Laying off `|DE|` from `B` inside `AB` and applying `thm:sas_congruence` would make
the angle at `C` equal to a *part* of itself. -/
theorem asa_not_lt_of_base {A B C D E F : P}
    (h₁ : Triangle A B C) (h₂ : Triangle D E F)
    (hβ : angle A B C = angle D E F) (hγ : angle A C B = angle D F E)
    (hBC : dist B C = dist E F) : ¬ (dist D E < dist A B) := by
  intro hlt
  obtain ⟨hAB, hBCne, hACne⟩ := ne_of_not_collinear h₁
  obtain ⟨hDE, -, -⟩ := ne_of_not_collinear h₂
  obtain ⟨l, ⟨hAl, hBl⟩, -⟩ := EuclidPlane.line_through_two_points hAB
  obtain ⟨G, hG, hGd⟩ := exists_btw_of_dist_lt (Ne.symm' hAB) (dist_ne_zero hDE)
    (by rw [NeutralPlane.dist_comm B A]; exact hlt)
  have hGl : On G l := on₂_of_btw hG hBl hAl
  have hGB : G ≠ B := Ne.symm' (ne₁₂_of_btw hG)
  have hGBC : ¬ Collinear G B C :=
    not_collinear_of_on_line hAl hBl hGl hGB h₁
  have hang : angle G B C = angle D E F := by
    rw [angle_of_ray_left (onRay_of_btw_mid hG) hGB]; exact hβ
  have hsas := sas_congruence hGBC h₂
    (by rw [NeutralPlane.dist_comm G B]; exact hGd) hBC hang
  -- `∠BCG = ∠ACB`, but the ray `CG` runs strictly inside `∠ACB`
  have heq : angle B C G = angle B C A := by
    rw [hsas.2.2, ← NeutralPlane.angle_symm D F E, ← hγ, NeutralPlane.angle_symm A C B]
  have hint : InteriorAngle B C A G :=
    (interiorAngle_of_btw (fun hc => h₁ (Collinear.perm₂₃ hc)) (NeutralPlane.btw_symm hG)).symm
  have hlt2 : angle B C G < angle B C A := angle_lt_of_interior (Ne.symm' hACne) hint
  rw [heq] at hlt2
  exact Magnitude.lt_irrefl _ hlt2

/-- AUXILIARY (no label).  The second half of the chapter's proof: in the case where the equal
side is `AB`, the side `BC` cannot be the longer one.  Laying off `|EF|` inside `BC` produces a
triangle whose exterior angle at the new point equals an opposite interior angle, contradicting
`prop:exterior_angle_greater`. -/
theorem asa_not_lt_of_side {A B C D E F : P}
    (h₁ : Triangle A B C) (h₂ : Triangle D E F)
    (hβ : angle A B C = angle D E F) (hγ : angle A C B = angle D F E)
    (hAB : dist A B = dist D E) : ¬ (dist E F < dist B C) := by
  intro hlt
  obtain ⟨-, hBCne, hACne⟩ := ne_of_not_collinear h₁
  obtain ⟨-, hEF, -⟩ := ne_of_not_collinear h₂
  obtain ⟨l, ⟨hBl, hCl⟩, -⟩ := EuclidPlane.line_through_two_points hBCne
  obtain ⟨H, hH, hHd⟩ := exists_btw_of_dist_lt hBCne (dist_ne_zero hEF) hlt
  have hHl : On H l := on₂_of_btw hH hBl hCl
  have hHB : H ≠ B := Ne.symm' (ne₁₂_of_btw hH)
  have hHC : H ≠ C := ne₂₃_of_btw hH
  have hABH : ¬ Collinear A B H := by
    refine fun hc => (not_collinear_of_on_line hCl hBl hHl hHB ?_) (Collinear.reverse hc)
    exact fun hc' => h₁ (Collinear.reverse hc')
  have hACH : ¬ Collinear A C H := by
    refine fun hc => (not_collinear_of_on_line hBl hCl hHl hHC ?_) (Collinear.reverse hc)
    exact fun hc' => h₁ (Collinear.rotate (Collinear.rotate hc'))
  have hang : angle A B H = angle D E F := by
    rw [angle_of_ray (onRay_of_btw_mid hH) hHB]; exact hβ
  have hsas := sas_congruence hABH h₂ hAB hHd hang
  -- `∠BHA` is the exterior angle of the triangle `ACH` at `H`
  have hext : angle A C H < angle A H B :=
    (exterior_angle_greater hACH (NeutralPlane.btw_symm hH)).2
  have e₁ : angle A C H = angle A C B := angle_of_ray (onRay_of_btw_mid (NeutralPlane.btw_symm hH)) hHC
  have e₂ : angle A H B = angle A C B := by
    rw [NeutralPlane.angle_symm A H B, hsas.2.2, ← NeutralPlane.angle_symm D F E, ← hγ]
  rw [e₁, e₂] at hext
  exact Magnitude.lt_irrefl _ hext

/-- AUXILIARY (no label).  `thm:asa_congruence` in the case `|AB| = |DE|`. -/
theorem asa_of_side {A B C D E F : P}
    (h₁ : Triangle A B C) (h₂ : Triangle D E F)
    (hβ : angle A B C = angle D E F) (hγ : angle A C B = angle D F E)
    (hAB : dist A B = dist D E) :
    dist B C = dist E F ∧ dist A C = dist D F ∧ angle B A C = angle E D F := by
  have hBC : dist B C = dist E F := by
    rcases Magnitude.lt_trichotomy (dist B C) (dist E F) with h | h | h
    · exact absurd h (asa_not_lt_of_side h₂ h₁ hβ.symm hγ.symm hAB.symm)
    · exact h
    · exact absurd h (asa_not_lt_of_side h₁ h₂ hβ hγ hAB)
  obtain ⟨hAC, hα, -⟩ := sas_congruence h₁ h₂ hAB hBC hβ
  exact ⟨hBC, hAC, hα⟩

/--
**`thm:asa_congruence` (Angle-side-angle).**

> "Let `ABC` and `DEF` be two triangles in which the angles `∠ABC` and `∠DEF` are equal, and
> likewise the angles `∠ACB` and `∠DFE`.  If in addition `|AB| = |DE|` or `|BC| = |EF|` or
> `|AC| = |DF|`, that is, if one further side is correspondingly equal, then all three sides of
> the triangles are correspondingly equal in length, and `∠BAC = ∠EDF`."

PROVED, by the chapter's argument, all three cases.  The case `|BC| = |EF|` is the one where the
equal side carries the two equal angles; the case `|AC| = |DF|` is obtained, as the chapter says,
"by interchanging the roles of `B` and `C` and of `E` and `F` — the hypotheses are symmetric
under that interchange", which here is one instantiation of `asa_of_side`.

Note the `% ADDED-T3` correction inside the proof of `thm:asa_congruence`: the original prints `|AG| = |DE|` where
its own next paragraph needs `|BG| = |ED|`; the formalization lays the segment off from `B`, as
the argument requires.
-/
theorem asa_congruence {A B C D E F : P}
    (h₁ : Triangle A B C) (h₂ : Triangle D E F)
    (hβ : angle A B C = angle D E F) (hγ : angle A C B = angle D F E)
    (hone : dist A B = dist D E ∨ dist B C = dist E F ∨ dist A C = dist D F) :
    dist A B = dist D E ∧ dist B C = dist E F ∧ dist A C = dist D F ∧
      angle B A C = angle E D F := by
  rcases hone with hAB | hBC | hAC
  · obtain ⟨h, h', h''⟩ := asa_of_side h₁ h₂ hβ hγ hAB
    exact ⟨hAB, h, h', h''⟩
  · -- the equal side carries the two equal angles
    have hAB : dist A B = dist D E := by
      rcases Magnitude.lt_trichotomy (dist A B) (dist D E) with h | h | h
      · exact absurd h (asa_not_lt_of_base h₂ h₁ hβ.symm hγ.symm hBC.symm)
      · exact h
      · exact absurd h (asa_not_lt_of_base h₁ h₂ hβ hγ hBC)
    obtain ⟨h, h', h''⟩ := asa_of_side h₁ h₂ hβ hγ hAB
    exact ⟨hAB, h, h', h''⟩
  · -- interchange `B` with `C` and `E` with `F`
    obtain ⟨h, h', h''⟩ := asa_of_side h₁.perm₂₃ h₂.perm₂₃ hγ hβ hAC
    refine ⟨?_, ?_, hAC, ?_⟩
    · rw [← h']
    · rw [NeutralPlane.dist_comm B C, NeutralPlane.dist_comm E F]; exact h
    · rw [NeutralPlane.angle_symm B A C, NeutralPlane.angle_symm E D F]; exact h''

end ASA

/-! ############################################################################
    # AUDIT
    #
    # Machine-checked assertions that nothing in this file rests on a
    # project-local `axiom`.  `#print axioms` lists at most Lean's own three
    # (`propext`, `Classical.choice`, `Quot.sound`); the assumptions of the book
    # and of BLOCK C live in the *hypotheses* of each theorem, where an auditor
    # can see them, and never in this list.  If anybody adds an `axiom` command
    # to `Euclid/` and it reaches one of these theorems, the build goes red.
    #
    # Read the SIGNATURES alongside this list.  What they say:
    #   * `exterior_angle_greater`, `same_side_interior_two_right_implies_parallel`
    #     and `playfair_parallel_postulate_existence` carry NO
    #     `ParallelPostulate` hypothesis  --  they are neutral-geometry results;
    #   * `parallel_transversal_angles`, `playfair_parallel_postulate`,
    #     `parallel_transitive` and `triangle_angle_sum` DO  --  and that is the
    #     only route by which Axiom 5 enters the chapter.
    ############################################################################ -/

/-- info: 'Euclid.sss_congruence' does not depend on any axioms -/
#guard_msgs in
#print axioms sss_congruence

/-- info: 'Euclid.exists_apex' does not depend on any axioms -/
#guard_msgs in
#print axioms exists_apex

/-- info: 'Euclid.ray_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ray_trichotomy

/-- info: 'Euclid.perpendicular_through_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms perpendicular_through_point

/-- info: 'Euclid.right_angles_now_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms right_angles_now_exist

/-- info: 'Euclid.adjacent_angles_two_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adjacent_angles_two_right

-- FIX-L23-F4/F6: `Perpendicular.ne` is the machine-checked backing for `def:perpendicular`'s
-- claim that perpendicular lines are distinct, and nothing else consumes it, so it needs its own
-- guard rather than inheriting one from a consumer.
/-- info: 'Euclid.Perpendicular.ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Perpendicular.ne

-- FIX-L23-F4: `all_right_of_one_right` is `prop:adjacent_angles_two_right`'s *second half* — a
-- labelled result — and it sat outside this net, so the file's promise below (that an added
-- `axiom` turns the build red) was not kept for it.  It is now inside.
/-- info: 'Euclid.all_right_of_one_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_right_of_one_right

/-- info: 'Euclid.straight_angle_forces_equal_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms straight_angle_forces_equal_lines

/-- info: 'Euclid.vertical_angles_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vertical_angles_equal

/-- info: 'Euclid.four_angles_four_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_angles_four_right

/-- info: 'Euclid.segment_bisection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segment_bisection

/-- info: 'Euclid.angle_bisection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angle_bisection

/-- info: 'Euclid.exterior_angle_greater' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exterior_angle_greater

/-- info: 'Euclid.asa_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms asa_congruence

/-- info: 'Euclid.angle_transfer_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angle_transfer_unique

/-- info: 'Euclid.perpendicular_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms perpendicular_unique

/-- info: 'Euclid.parallel_transversal_angles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parallel_transversal_angles

/-- info: 'Euclid.same_side_interior_two_right_implies_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_side_interior_two_right_implies_parallel

/-- info: 'Euclid.playfair_parallel_postulate_existence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms playfair_parallel_postulate_existence

/-- info: 'Euclid.playfair_parallel_postulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms playfair_parallel_postulate

/-- info: 'Euclid.parallel_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parallel_transitive

/-- info: 'Euclid.triangle_angle_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triangle_angle_sum

/-- info: 'Euclid.parallelPostulate_of_euclidPlane' does not depend on any axioms -/
#guard_msgs in
#print axioms parallelPostulate_of_euclidPlane

end Euclid
