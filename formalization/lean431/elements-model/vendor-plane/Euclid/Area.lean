/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : lean/Euclid/Area.lean   (in this repository)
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

import Euclid.Order

/-!
# Figures, decomposition and area

The area layer that `latex/04-thales-pythagoras.tex` needs.  It answers two things the gap
ledger for that chapter (`latex/REPORT-T4.md` §1, items A-14/A-15, and §4 item 2) identified as
missing from the axiom base:

1. **A producer for the decomposition hypothesis.**  `ax:area_addition` clause (A2) is a
   *consumer*: it needs "the figure `F` is divided into non-overlapping pieces `P₁ … Pₙ`" as
   an input, and the book produces five such inputs while the axioms produce none.  `Divides`
   below is that relation, made explicit.
2. **A decision about clause (A1).**  See `FigurePlane.farea_congr` — it is stated over
   *metric* congruence, not over rigid motions.  The justification is in the doc-comment there
   and in DESIGN.md §9.

## Representation of figures

A figure is its **vertex list**, in order: `Fig P = List P`.  This is not a rich notion of
"rectilinear figure" — it carries no convexity, no simplicity, no interior — and it is not meant
to be.  It is the smallest thing that lets `Divides` and `farea` be stated, and it has one
genuine advantage recorded by the ledger:

> **A-15, "closure of *figure* under set difference", is free.**  `lem:square_area_monotone`
> needs the L-shaped remainder of a square inside a square to be a figure with an area.  In the
> vertex-list representation the L-shape is simply a six-element list, so nothing has to be
> assumed.  A-15 was the second of the three category-(c) items; it costs nothing here.

## What is deliberately still missing

The three **producer** lemmas — diagonal of a parallelogram, segment joining two opposite
sides, corner square inside a square — are **not** stated.  They cannot be: they quantify over
`Parallelogram` and `Square`, which are defined in `Euclid/Parallelograms.lean` and
`Euclid/Squares.lean`, files that do not exist yet, and guessing their shape would mean
assuming more than the book does.  There is a marked `RESERVED` section for them below and a
work plan in DESIGN.md §9.
-/

namespace Euclid

universe u

section Figures

variable {P : Type u} [NeutralPlane P]

/-- A *figure*, represented by its vertex list in order.  See the file header for why this
representation, and for what it does and does not carry. -/
abbrev Fig (P : Type u) [NeutralPlane P] : Type u := List P

/--
**Metric congruence of figures.**  Corresponding vertices are at correspondingly equal
distances — for every pair of positions, not only for adjacent ones.

This is the relation `ax:area_addition` (A1) is stated over; see `FigurePlane.farea_congr` for
why, and DESIGN.md §9 for the decision record.  For triangles it is exactly SSS-congruence, and
every one of the five applications of (A1) in `04-thales-pythagoras.tex` is a pair of triangles,
so the definition matches the use.  For figures with more than three vertices it is *stronger*
than "corresponding sides and angles equal" (it constrains the diagonals too), which makes
`farea_congr` a **weaker** axiom — the safe direction.
-/
def FigCongruent (F G : Fig P) : Prop :=
  F.length = G.length ∧
  ∀ p ∈ F.zip G, ∀ q ∈ F.zip G, dist p.1 q.1 = dist p.2 q.2

/-- Metric congruence is reflexive. -/
theorem figCongruent_refl (F : Fig P) : FigCongruent F F := by
  refine ⟨rfl, ?_⟩
  intro p hp q hq
  have hp' : p.1 = p.2 := by
    clear hq
    induction F with
    | nil => simp at hp
    | cons a t ih =>
      rcases List.mem_cons.mp hp with h | h
      · rw [h]
      · exact ih h
  have hq' : q.1 = q.2 := by
    clear hp
    induction F with
    | nil => simp at hq
    | cons a t ih =>
      rcases List.mem_cons.mp hq with h | h
      · rw [h]
      · exact ih h
  rw [hp', hq']

/--
Introduction rule for triangles: three equal corresponding distances give metric congruence of
the three-element vertex lists.  This is the form in which every application of (A1) in
`04-thales-pythagoras.tex` arrives, and it is what makes `FigurePlane` usable at all.
-/
theorem figCongruent_triangle {A B C A' B' C' : P}
    (hAB : dist A B = dist A' B') (hAC : dist A C = dist A' C')
    (hBC : dist B C = dist B' C') :
    FigCongruent [A, B, C] [A', B', C'] := by
  refine ⟨rfl, ?_⟩
  have hBA : dist B A = dist B' A' := by
    rw [NeutralPlane.dist_comm B A, NeutralPlane.dist_comm B' A']; exact hAB
  have hCA : dist C A = dist C' A' := by
    rw [NeutralPlane.dist_comm C A, NeutralPlane.dist_comm C' A']; exact hAC
  have hCB : dist C B = dist C' B' := by
    rw [NeutralPlane.dist_comm C B, NeutralPlane.dist_comm C' B']; exact hBC
  have hAA : dist A A = dist A' A' := by rw [dist_self, dist_self]
  have hBB : dist B B = dist B' B' := by rw [dist_self, dist_self]
  have hCC : dist C C = dist C' C' := by rw [dist_self, dist_self]
  intro p hp q hq
  simp only [List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    simp only [] <;>
    first
      | exact hAA | exact hAB | exact hAC
      | exact hBA | exact hBB | exact hBC
      | exact hCA | exact hCB | exact hCC

end Figures

/-! ############################################################################
    # BLOCK B (part iii) — AREA OVER GENERAL FIGURES
    #
    #   `ax:area_addition`, in the general form the Pythagoras chapter needs.
    #   NOT IN THE GERMAN ORIGINAL.
    #
    #   `EuclidAreaPlane` in `Axioms.lean` states (A1)/(A2) for triangles only.
    #   This class states them for figures, and the field `farea_triangle` ties
    #   the two together, so nothing that was proved against the triangle-only
    #   class has to be redone.  `EuclidAreaPlane` is left untouched.
    ############################################################################ -/

/--
**[BLOCK B]** `ax:area_addition` over general figures.

The two clauses of the book's axiom, plus the decomposition relation they presuppose and a
bridge to the triangle-only `EuclidAreaPlane`.
-/
class FigurePlane (P : Type u) [NeutralPlane P] [EuclidPlane P] [EuclidAreaPlane P] where
  /-- **[BLOCK B]** Primitive: "the figure `F` is divided into the finitely many, pairwise
  non-overlapping pieces `ps`, which together fill it out".

  `ax:area_addition` (A2) *consumes* this relation; nothing in `01-axioms.tex` *produces* it.
  Making it a primitive is what lets the gap be seen rather than glossed over: every use in the
  Pythagoras chapter must now exhibit a `Divides`, and the producers are listed in the
  `RESERVED` block below. -/
  Divides : Fig P → List (Fig P) → Prop
  /-- **[BLOCK B]** Every figure has an area, and it is a magnitude (`ax:area_addition`,
  preamble). -/
  farea : Fig P → Area P
  /--
  **[BLOCK B]** `ax:area_addition` **(A1)**, and the one place where the Lean statement
  deliberately departs from the printed wording.

  > (A1) "Figures that can be made to **coincide** have the same area."

  As printed this is *superposition* — the very gap `rem:superposition_gap` records.  But all
  five applications in `04-thales-pythagoras.tex` have in hand only "correspondingly equal" in
  the metric sense of `def:congruent_triangles`, obtained from SAS/ASA/SSS.  Nothing anywhere in
  the development ever produces a rigid motion, and nothing ever will, since there is no
  transformation group in this language.

  **Decision:** (A1) is stated over `FigCongruent`, the *metric* relation.  Stated over motions
  it would be unusable — chapter 4 would not typecheck, because the hypothesis could never be
  discharged.  Stated metrically it is exactly as strong as the chapter needs and no stronger.
  See DESIGN.md §9 for the full decision record. -/
  farea_congr : ∀ {F G : Fig P}, FigCongruent F G → farea F = farea G
  /-- **[BLOCK B]** `ax:area_addition` **(A2)**: the area of a figure is the sum of the areas
  of the pieces of any division of it.  "Equals removed from equals" is then not a separate
  assumption — it is `Magnitude.add_right_cancel`, already derived.  ("Equals added to equals"
  needs no lemma at all: `x = x' → y = y' → x + y = x' + y'` follows by substitution alone.
  FIX-FINAL-4: this comment used to cite `Magnitude.add_congr` here; that lemma has been
  deleted as dead — see `Axioms.lean` — and the citation corrected rather than left dangling.) -/
  farea_divides : ∀ {F : Fig P} {ps : List (Fig P)}, Divides F ps →
    (ps.map farea).foldr (· + ·) 0 = farea F
  /-- **[BLOCK B, definitional bridge]** A three-vertex figure is a triangle, and its `farea`
  is its `triArea`.  This ties the general layer to the triangle-only `EuclidAreaPlane` of
  `Axioms.lean`, so that neither supersedes the other and nothing proved against the older
  class has to be restated. -/
  farea_triangle : ∀ A B C : P, farea [A, B, C] = triArea A B C

  -- ------------------------------------------------------------------------------------
  -- *** RESERVED — THE DECOMPOSITION PRODUCERS. ***
  --
  -- `REPORT-T4.md` §1 category (c) item A-14: five distinct instances of `Divides` are
  -- consumed by the chapter and none is produced by any axiom.  The producers needed are:
  --
  --   (i)   diagonal of a parallelogram        `04:378`, `04:621`, `04:656`, `04:676`, `04:809`
  --   (ii)  segment joining two opposite sides `04:501-506`
  --   (iii) corner square inside a square      `04:869`
  --   (iv)  a transversal segment splitting a square into two rectangles  `04:1037`
  --
  -- They are NOT stated here, and that is not an oversight: each quantifies over
  -- `Parallelogram` or `Square`, which live in `Euclid/Parallelograms.lean` and
  -- `Euclid/Squares.lean` — files that do not exist yet.  Writing them now would mean guessing
  -- their hypotheses, i.e. assuming more than the book does.  They go HERE when those files
  -- land.  Work plan: DESIGN.md §9.
  --
  -- NOT needed, and deliberately absent:
  --   * closure of "figure" under set difference (A-15) — free in the vertex-list
  --     representation, see the file header;
  --   * cut-and-paste equidecomposition — `REPORT-T4.md` A-11 confirms it is *derived* in the
  --     document from (A1)+(A2)+cancellation+halving, not assumed;
  --   * any numeric or measure-theoretic area — `REPORT-T4.md` §1 confirms exhaustively that
  --     the chapter never treats area as a number.
  -- ------------------------------------------------------------------------------------

section AreaLemmas

variable {P : Type u} [NeutralPlane P] [EuclidPlane P] [EuclidAreaPlane P] [FigurePlane P]

open FigurePlane

/-- (A2) for a division into two pieces — the shape almost every area argument of the book
uses. -/
theorem farea_split_two {F F₁ F₂ : Fig P} (h : Divides F [F₁, F₂]) :
    farea F₁ + farea F₂ = farea F := by
  have h' := farea_divides h
  simp only [List.map, List.foldr] at h'
  rw [Magnitude.add_zero] at h'
  exact h'

-- FIX-FINAL-8: deleted `farea_split_three` (A2 for a three-piece division) — zero consumers
-- anywhere in the project; every actual decomposition in `Pythagoras.lean` reduces to the
-- two-piece `farea_split_two` above. Same three-line proof shape as `farea_split_two` if a
-- later stage needs it back.

/--
**The general (A1) subsumes the triangle-only one.**

"Triangles with correspondingly equal sides have equal area" is recovered from
`FigurePlane.farea_congr` and the bridge `farea_triangle`.  This is the smoke test that the two
area layers agree and that the metric reading of (A1) really does cover the applications.

(FIX-FINAL-1: this doc-comment used to name the theorem's target as recovering the class field
`EuclidAreaPlane.triArea_congr`.  That field has since been **deleted** — it had zero consumers
project-wide, and this theorem's very existence was the evidence: it already proved the same
statement independently, without ever invoking the field, which is what made the field provably
redundant rather than merely unused.  This theorem is kept, unchanged, as the (still relevant)
smoke test that the general and triangle-only readings of (A1) agree.)
-/
theorem triArea_congr_of_farea {A B C A' B' C' : P}
    (hAB : dist A B = dist A' B') (hBC : dist B C = dist B' C')
    (hCA : dist C A = dist C' A') :
    triArea A B C = triArea A' B' C' := by
  have hAC : dist A C = dist A' C' := by
    rw [NeutralPlane.dist_comm A C, NeutralPlane.dist_comm A' C']; exact hCA
  have := farea_congr (P := P) (figCongruent_triangle hAB hAC hBC)
  rw [farea_triangle, farea_triangle] at this
  exact this

end AreaLemmas

/-! ## Audit -/

/-- info: 'Euclid.figCongruent_triangle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms figCongruent_triangle

/-- info: 'Euclid.triArea_congr_of_farea' depends on axioms: [propext] -/
#guard_msgs in
#print axioms triArea_congr_of_farea

end Euclid
