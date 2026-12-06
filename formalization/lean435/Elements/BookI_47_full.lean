module

public import Elements.BookI_43_46
public import Elements.BookI_30
public import Elements.Meet

@[expose] public section


/-!
# Towards an unconditional Prop. 1.47

Stage E25.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

## The question this file exists to answer

`prop_I_47` (`Elements/BookI_46_48.lean`) proves Pythagoras **of a given diagram**: the three
squares, the eight parallelisms carrying their sides, the perpendicular `AL` with its two
feet, the four completion points of Prop. 1.41 and every betweenness Euclid reads off his
figure are *hypotheses*.  Now that Prop. 1.46 is proved, how much of that diagram can be
*derived* from "`ABC` is a triangle with a right angle at `A`" alone?

**Answer, precisely.**  Two of the four groups fall:

* **the three squares, correctly placed** — `right_triangle_squares` below, PROVED;
* **the two straight-lines `GAC` and `HAB`** (Euclid's appeal to Prop. 1.14) — proved in the
  same theorem, as `Btw G A C` and `Btw H A B`.

and one more obligation, which four earlier stages recorded as an undischarged *Post.-5 meet*,
turns out not to be one:

* **the meets** — `lines_meet_of_not_parallel` and `exists_parallel_completion` (proved at
  this stage; since V4/WS-H they live in `Elements/Meet.lean`, which this file imports).  A meet
  of two lines needs no new axiom at all: `Parallel` is Def. 1.23 (distinct and not meeting),
  so "not parallel and distinct" *is* "they meet", and Prop. 1.30 supplies the non-parallelism.
  This discharges the existence half of the four completion points `P₁ … P₄` of `prop_I_47`
  and of the point `F` of `prop_I_41`/`prop_I_37`/`prop_I_42`.

## WHAT WAS STILL MISSING AT THIS STAGE — and so `prop_I_47_full` is NOT in this file

> **SUPERSEDED.**  `prop_I_47_full` **is** stated and proved, in
> `Elements/BookI_47_assembly.lean` §5 (stage E30), from `¬ Collinear A B C` and
> `IsRight B A C` alone, and it is now the **selected primary for Prop. 1.47** — the
> development's public I.47 and its public construction result for it, printed as the
> edition's headline I.47.  `prop_I_47` (`Elements/BookI_46_48.lean`) is the family member
> that isolates the area content against a supplied diagram; see that assembly file's header,
> "DESIGNATION".  All three groups below were closed: the completion order facts by
> `parallelogram_completion_order`, the perpendicular foot by `perp_foot_between`, and the
> eight parallelisms by `right_triangle_eight_parallels` — all in
> `Elements/BookI_diagram.lean` (stage E27) — and the assembly by E30, which also dissolved
> the `L` blocker by reversing the order of construction rather than proving uniqueness of
> the perpendicular (still not stated anywhere, and still not needed).  What follows is kept
> as the record of what the gap was at stage E25.

`prop_I_47_full` was **PROVED at stage E30**, in `Elements/BookI_47_assembly.lean` (§5 of
that file), from `¬ Collinear A B C` and `IsRight B A C` alone, and it is the development's
selected primary for Prop. 1.47.  It is not stated in *this* file — a sentence whose scope is
this file and nothing else, spelled out because the file is *named* for the theorem and the
unscoped reading is exactly the ambiguity that produced the published I.47 disclosure error
(`docs/PLAN-AUDIT-V2.md` §1.2).  Nothing below claims the theorem is absent from the
development; what follows is stage E25's record of why the name could not be used *here*.

Naming it here would have required every
hypothesis of `prop_I_47` to be derived, and at this stage three groups were not:

1. **The order facts on the meets.**  `lines_meet_of_not_parallel` gives the point `P₁` where
   `al` meets the parallel to `AD` through `B`, but `prop_I_41` also demands `Btw M A P₁` —
   that the completion falls *beyond* the parallelogram, not between.  Existence is now free;
   the ordering is not, and it is not derivable from the parallelism alone: it is the
   statement that the four points `E, A, D, F` of `prop_I_37`'s upper parallel occur in that
   order, which on this base is a fact about a translation and there is no translation.  This
   is a **genuine gap**, and it is the same one for all four of `P₁ … P₄`.  (It is also, note,
   a gap `prop_I_41` and `prop_I_37` already carry; it is inherited, not introduced.)

2. **The foot `L` of the perpendicular, with `Btw C L B`.**  `prop_I_12` drops the
   perpendicular from `A` to `BC` and gives a foot on the line `BC`; it does **not** give that
   the foot falls *between* `B` and `C`.  For a triangle right-angled at `A` it does, because
   both base angles are acute [Prop. 1.17], but converting that into a betweenness needs a
   comparison of the three positions of the foot (before `B`, between, after `C`) refuted by
   the exterior-angle theorem, and that argument is not written here.

3. **`M`, and the eight parallelisms of the squares' sides.**  `M` is the meet of `al` with
   `de`, so its *existence* now follows by (the method of) `lines_meet_of_not_parallel` —
   but only once `Parallel bc de` is available, and that is one of the eight parallelisms.
   Each of those eight says "opposite sides of a square are parallel"; each is one application
   of Prop. 1.28 through an explicitly built `TransConfig` (fifteen incidence-and-order
   fields).  Nothing about them is blocked; they were not written.  `Btw D M E` and
   `Btw A L M` are then order facts of the same kind as (1).

So the honest scoreboard for Task "make Pythagoras unconditional" is: **the squares and the
straight-lines are constructed; the meets are shown to need no new axiom; the betweenness
facts about those meets, the interiority of the perpendicular foot, and the eight
square-side parallelisms are not derived, and `prop_I_47` therefore remains conditional.**
Nothing here is assumed, and no hypothesis standing in for any of the missing pieces occurs
anywhere in this file.

## Named hypotheses

`SSSHyp`, threaded, permanent per `docs/REPORT-E18.md` and already carried by Props. 1.11,
1.31, 1.33, 1.34, 1.46.  `EquidistOffLineHyp` was threaded beside it until stage V4, when
WS-E2 discharged it in place (`Elements/BookI_Equidist.lean` §0).  **No new hypothesis, no
axiom.**
`[ElemParallel P]` is carried, inherited from Prop. 1.46 (through Prop. 1.29) and used for
its own sake in `exists_parallel_completion`, through Prop. 1.30 — which is correct: Prop.
1.30 *is* a form of the parallel postulate.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## Def. 1.22 is invariant under renaming the boundary

`Square A B C D` names the boundary `A → B → C → D`.  Euclid never distinguishes a square
from the same square read starting elsewhere or the other way round; here that is a theorem,
not a convention, and Prop. 1.47 needs it: `prop_I_46` describes the square on `BC` as
`Square B C E D`, and Prop. 1.47's figure calls the very same square `Square B D E C`. -/

/-- The square read starting one vertex later. -/
theorem Square.rot [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] {A B C D : P}
    (h : Square A B C D) : Square D A B C := by
  obtain ⟨h₁, h₂, h₃, r₁, r₂, r₃, r₄⟩ := h
  exact ⟨segCong_symm (segCong_trans' h₁ (segCong_trans' h₂ h₃)), h₁, h₂, r₄, r₁, r₂, r₃⟩

/-- The square read the other way round. -/
theorem Square.rev [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] {A B C D : P}
    (h : Square A B C D) : Square D C B A := by
  obtain ⟨h₁, h₂, h₃, r₁, r₂, r₃, r₄⟩ := h
  refine ⟨segCong_flip_right (segCong_flip_left (segCong_symm h₂)),
    segCong_flip_right (segCong_flip_left (segCong_symm h₁)),
    segCong_flip_right (segCong_flip_left (segCong_trans' h₁ (segCong_trans' h₂ h₃))),
    isRight_flip r₄, isRight_flip r₃, isRight_flip r₂, isRight_flip r₁⟩

/-! ## The meet of two straight-lines is not a new assumption

Four stages of this repository (Props. 1.37, 1.41, 1.42, 1.47) record the completion point of
a parallelogram as "a Post.-5 obligation this repository has not discharged", and assume it.
That reading is too pessimistic, and two theorems say why.  Def. 1.23 defines parallel
straight-lines as *distinct straight-lines that do not meet*; so a pair of distinct
straight-lines that is **not** parallel meets, by the definition alone, with no postulate
invoked.  What produces the non-parallelism is Prop. 1.30.

**RELOCATED, V4/WS-H (`docs/PLAN-V4.md` D4, WS-E1 §7 item 3).**  The two theorems —
`lines_meet_of_not_parallel` and `exists_parallel_completion` — were proved here at stage E25
and now live in `Elements/Meet.lean`, at their true dependency depth: they need Props. 1.30
and 1.31 and nothing else, and keeping them here forced every consumer of a *meet* to import
the whole Pythagoras assembly to get one.  They are **unchanged** and this file imports and
re-exports them, so every existing consumer — and every citation of them as being "in
`Elements/BookI_47_full.lean`" — still resolves: both carry the same fully-qualified names
they always had, `Elements.lines_meet_of_not_parallel` and
`Elements.exists_parallel_completion`, and importing this file still brings them into scope.
See `Elements/Meet.lean`'s header. -/

/-! ## The three squares of Prop. 1.47, and the two straight-lines of Prop. 1.14 -/

/--
**The squares of Pythagoras' diagram exist, in their correct positions.**

Given a triangle `ABC` right-angled at `A`, there are points `D`, `E`, `F`, `G`, `H`, `K` with

* `Square B D E C` — the square on the hypotenuse, on the far side of `BC` from `A`;
* `Square A B F G` — the square on `AB`, on the far side of `AB` from `C`;
* `Square A C K H` — the square on `AC`, on the far side of `AC` from `B`;
* `Btw G A C` and `Btw H A B` — `GA` is straight-on to `AC` and `HA` to `AB`.

These are, letter for letter, **five** of the hypotheses of `prop_I_47` — its three `Square`s
and its `hGAC`, `hHAB`, which is exactly what the parenthesis has always enumerated and what
this theorem's own conclusion delivers.  ("Nine" stood here and never matched the list beside
it.)  Nothing is assumed: the squares come from `prop_I_46_side`, three times,
and the two straight-lines from Prop. 1.14 — Euclid's own citation at this point of I.47 —
applied at `A` with the right angle `∠BAC` and the right angle of each square.

The side clauses matter and are not decoration: Euclid reads "the square stands outside the
triangle" off his diagram, and it is exactly what makes Prop. 1.14 applicable here (the two
candidate rays must be separated by the base line).

**Not** supplied, and the reason Pythagoras is still conditional: the perpendicular `AL` with
its foot between `B` and `C`, the point `M`, the eight parallelisms of the squares' sides,
and the four completion points with their betweennesses.  File header, items 1–3.
-/
theorem right_triangle_squares [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {A B C : P} (hnc : ¬ Collinear A B C) (hright : IsRight B A C) :
    ∃ D E F G H K : P,
      Square B D E C ∧ Square A B F G ∧ Square A C K H ∧ Btw G A C ∧ Btw H A B := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hBC : B ≠ C := by
    intro he
    exact hnc ⟨(ElemPlane.post_1 hAB).choose, (ElemPlane.post_1 hAB).choose_spec.1,
      (ElemPlane.post_1 hAB).choose_spec.2, he ▸ (ElemPlane.post_1 hAB).choose_spec.2⟩
  obtain ⟨ab, hAab, hBab⟩ := ElemPlane.post_1 hAB
  obtain ⟨ac, hAac, hCac⟩ := ElemPlane.post_1 hAC
  obtain ⟨bc, hBbc, hCbc⟩ := ElemPlane.post_1 hBC
  have hCab : ¬ On C ab := fun hx => hnc ⟨ab, hAab, hBab, hx⟩
  have hBac : ¬ On B ac := fun hx => hnc ⟨ac, hAac, hx, hCac⟩
  have hAbc : ¬ On A bc := fun hx => hnc ⟨bc, hx, hBbc, hCbc⟩
  -- the three squares  [Prop. 1.46, on a prescribed side]
  obtain ⟨F, G, hsqAB, hsepG, -⟩ := prop_I_46_side hAB hAab hBab hCab
  obtain ⟨K, H, hsqAC, hsepH, -⟩ := prop_I_46_side hAC hAac hCac hBac
  obtain ⟨E₀, D₀, hsqBC, -, -⟩ := prop_I_46_side hBC hBbc hCbc hAbc
  -- Euclid's naming of the square on the hypotenuse
  have hsqBDEC : Square B D₀ E₀ C := hsqBC.rev.rot
  -- ------------------------------------------------------- `GA` is straight-on to `AC`
  have hGAC : Btw G A C := by
    obtain ⟨C', hCAC'⟩ := ElemPlane.btw_extend (Ne.symm' hAC)
    have hr₁ : IsRight G A B := hsqAB.2.2.2.1
    have hr₂ : IsRight C' A B := isRight_supp (isRight_flip hright) hCAC'
    have hsum : AngCong B A G B A C' :=
      angCong_trans' (ElemPlane.angCong_rev B A G)
        (angCong_trans' (ElemAngles.post_4 hr₁ hr₂) (ElemPlane.angCong_rev C' A B))
    exact ElemPlane.btw_symm
      (prop_I_14 (Ne.symm' hAB) hBab hAab hsepG hCAC' hsum)
  -- ------------------------------------------------------- `HA` is straight-on to `AB`
  have hHAB : Btw H A B := by
    obtain ⟨B', hBAB'⟩ := ElemPlane.btw_extend (Ne.symm' hAB)
    have hr₁ : IsRight H A C := hsqAC.2.2.2.1
    have hr₂ : IsRight B' A C := isRight_supp hright hBAB'
    have hsum : AngCong C A H C A B' :=
      angCong_trans' (ElemPlane.angCong_rev C A H)
        (angCong_trans' (ElemAngles.post_4 hr₁ hr₂) (ElemPlane.angCong_rev B' A C))
    exact ElemPlane.btw_symm
      (prop_I_14 (Ne.symm' hAC) hCac hAac hsepH hBAB' hsum)
  exact ⟨D₀, E₀, F, G, H, K, hsqBDEC, hsqAB, hsqAC, hGAC, hHAB⟩

/-! ## Audit -/

/-- info: 'Elements.lines_meet_of_not_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lines_meet_of_not_parallel

/-- info: 'Elements.exists_parallel_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_parallel_completion

/-- info: 'Elements.right_triangle_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms right_triangle_squares

end Elements
