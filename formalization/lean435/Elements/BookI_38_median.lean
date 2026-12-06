module

public import Elements.BookI_43_44
public import Elements.BookI_36_40
public import Elements.Meet

@[expose] public section


/-!
# Book I, Proposition 1.38 in its **median** form — constructed, not supplied

Work stream WS-E of `docs/PLAN-V4.md` (audit item V4-P1-05, finding V3-CUR-005), first link
landed.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement below
is phrased in my own words.

## What is here

* `prop_I_38_median` — **a straight-line drawn from the vertex of a triangle to the
  mid-point of the base divides the triangle into two equal triangles.**  Prop. 1.38 read at
  a common apex and on two *adjacent* equal bases.  **Nothing about the figure is supplied**:
  the parallel through the apex is Prop. 1.31's, the completing parallelogram is Def. 1.23's
  (`exists_parallel_completion`), and every side, angle and non-collinearity fact is derived.

* `prop_I_42_median` — Prop. 1.42 with its threaded `hI38` **discharged**, the base bisected
  by Prop. 1.10.  The parallelogram is still supplied; see "What is NOT here".

* `parallelogram_diagonals_bisect` — **the diagonals of a parallelogram cut one another in
  half**, from the two parallelisms alone.  Not a proposition of Book I, but Euclid's own
  materials: Props. 1.26, 1.29, 1.34 and the non-crossing lemma `diagonal_sep`.

* `prop_I_43` — **the canonical `Elements.prop_I_43`, from WS-B4** (`docs/PLAN-V6.md`).
  Props. 1.43 with the meet `M` of the diagonals **constructed** and both threaded
  Prop.-1.38 instances (`hmed₁`, `hmed₂`) **discharged**, exactly as `prop_I_44_median`
  below; the second diagonal's straight-line `j`, and its two incidence facts `On B j`,
  `On D j`, are constructed too, by a Postulate-1 join of `B` and `D` — so this theorem
  takes source inputs only.  `Elements/BookI_43_44.lean`'s `prop_I_43_of_medians` (the
  pre-WS-B4 canonical `prop_I_43`, renamed) is its inner step, kept as the family variant
  for callers that already hold `M`, `hmed₁`, `hmed₂`.
* `prop_I_44_median` — Prop. 1.44 with the same three hypotheses discharged, by calling the
  (now source-inputs-only) `prop_I_43` above; it inherits the Postulate-1 join and needs no
  second-diagonal incidence facts of its own either.

## Why this theorem had to be new

`prop_I_38` (`Elements/BookI_36_40.lean`) cannot reach this configuration, and for two
independent reasons, both visible in its signature:

1. its two apexes `A`, `D` must satisfy `Btw G A D`, so they are **distinct** — the median
   case has one apex;
2. its two bases `BC`, `EF` must satisfy `Btw B C E`, so they are **disjoint** — the median
   case has two bases meeting at the mid-point.

`Elements/BookI_43_44.lean`'s "What is NOT here" records (1) and asks for exactly this
theorem; `docs/WS-D-REPORT.md` §3.5 item 2 names it as the missing producer for Prop. 1.42.
Neither reason is repairable by instantiating Prop. 1.36 or Prop. 1.35 either: both inherit
the same four-distinct-points order on the parallel.

## The proof, and where it departs from Euclid's I.38

Euclid completes *each* triangle to a parallelogram and compares the two parallelograms by
Prop. 1.36.  At a common apex the two parallelograms share the vertex `A`, which is precisely
what Prop. 1.36's order hypothesis forbids.  So only **one** parallelogram is built here, and
its two diagonals do the work Prop. 1.36 did:

Let `m` be the base `BC`, `E` the mid-point, `g` the parallel to `m` through `A`
[Prop. 1.31], `AE` the median, and `G` the point where the parallel to `AE` through `B` meets
`g` [Def. 1.23, `exists_parallel_completion`].  Then `GBEA` is a parallelogram on the base
`BE` between the same parallels, and

* its diagonal `BA` halves it into `GBA` and `BEA`, and its diagonal `GE` halves it into
  `GBE` and `GEA` [Prop. 1.34, the diagonal clause, twice]; so the triangle `ABE` and the
  triangle `GBE` are **halves of the same parallelogram**, hence equal
  [`ElemAreaHalves.fig_halves`, the bracketed common notion of Prop. 1.37/1.38];
* and the triangle `GBE` is **congruent** to the triangle `AEC`: `GB ≅ AE` are the opposite
  sides of the parallelogram [Prop. 1.34], `BE ≅ EC` is the bisection, and the included
  angles `∠GBE`, `∠AEC` are equal — the alternate angles that the base makes with the two
  parallels `GB`, `AE` [Prop. 1.29], read at `∠AEC` through the vertical angle at `E`
  [Prop. 1.15].  Equal sides give equal figures [C.N. 4, `figEq_triangle`].

Hence `ABE = GBE = AEC`.  Euclid's ingredients throughout — I.29, I.31, I.34, I.15, I.4's
superposition surrogate, and "halves of equal things are equal"; the arrangement is not his,
because his arrangement is unavailable at a common apex.

## Post. 5

`[ElemParallel P]` is carried, through Prop. 1.29 (via Prop. 1.34 and `alt_of_parallel`) and
through Prop. 1.30 (inside `exists_parallel_completion`).  `prop_I_38` itself already carries
it for the same reason, so the Postulate-5 boundary of the development is unchanged: nothing
here moves a proposition across it.

## Proposition order

The proposition closure of `prop_I_38_median` is Props. 1.4, 1.10, 1.15, 1.29, 1.30, 1.31,
1.34 — **all of them earlier than Prop. 1.38**.  No forward proposition edge is created, and
since V4/WS-H there is no misleading import edge either: the two theorems this file borrows
(`lines_meet_of_not_parallel`, `exists_parallel_completion`) are built from Props. 1.30 and
1.31 alone, and they now live at that depth, in `Elements/Meet.lean`.  Until then they sat
where stage E25 wrote them, inside `Elements/BookI_47_full.lean`, so this file imported the
whole Pythagoras assembly for two theorems that never needed it.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1 — Prop. 1.38 at a common apex, on two adjacent equal bases -/

/--
**Proposition 1.38, median form — the CONSTRUCTED member of the Prop. 1.38 family.**

> Triangles on equal bases and between the same parallels are equal — read at a common apex,
> the two bases being the halves of one bisected base.

`ABC` is a triangle and `E` the mid-point of `BC` (`Btw B E C` with `BE ≅ EC`).  Then the
median `AE` divides the triangle into two equal triangles `ABE` and `AEC`.

**Nothing about the figure is supplied.**  The hypotheses are the triangle and the bisection,
and that is all; the parallel is produced [Prop. 1.31] and everything else is Prop. 1.38.

**V6, work stream WS-A1 — this is now an INSTANCE of `prop_I_38`.**  The general Prop. 1.38
(`Elements/BookI_36_40.lean`) takes two parallels, two apexes and two equal bases and nothing
else, so the median form is read off it at `D := A`, `C := E`, `E := E`, `F := C`: one
triangle on the base `BE`, the other on the equal base `EC`, both apexes at `A`.  The
stage-WS-D construction this theorem used to carry — the completion `G` of the parallelogram
on `BE`, Prop. 1.29 across the base, Prop. 1.15 at `E`, Prop. 1.4 and two applications of the
diagonal clause — is superseded and has been removed; the statement is unchanged, and so are
its consumers `prop_I_42_median` and `prop_I_43`.

The file header gives the historical route in full and says why Euclid's own arrangement was
not available to it.
-/
theorem prop_I_38_median [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    {A B C E : P}
    (hnc : ¬ Collinear A B C) (hBEC : Btw B E C) (hmid : SegCong B E E C) :
    FigEq ([A, B, E] : Fig P) [A, E, C] := by
  -- ## the base, the apex, and the parallel through it  [Prop. 1.31]
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  obtain ⟨ab, hAab, hBab⟩ := ElemPlane.post_1 hAB
  have hBC : B ≠ C := fun he => hnc ⟨ab, hAab, hBab, he ▸ hBab⟩
  obtain ⟨m, hBm, hCm⟩ := ElemPlane.post_1 hBC
  have hEm : On E m := onMid_of_btw hBEC hBm hCm
  have hAm : ¬ On A m := fun hx => hnc ⟨m, hx, hBm, hCm⟩
  obtain ⟨g, hAg, hgm⟩ := prop_I_31 hAm
  -- ## two triangles on the equal bases `BE`, `EC`, with the one apex `A`  [Prop. 1.38]
  exact prop_I_38 hgm hAg hAg hBm hEm hEm hCm
    (ne₁₂_of_btw hBEC) (ne₂₃_of_btw hBEC) hmid

/-! ## §2 — Prop. 1.42 with its Prop. 1.38 hypothesis discharged -/

/--
**Proposition 1.42, with the bisection performed and Prop. 1.38 discharged.**

> To construct, in a given rectilinear angle, a parallelogram equal to a given triangle.

This is `prop_I_42` (`Elements/BookI_42_45.lean`) with two changes and no others:

* the point `E` is required to **bisect** `BC` (`SegCong B E E C`), which is what Euclid's
  Prop. 1.10 delivers at this step and what the old statement left as a bare `Btw B E C`;
* the threaded hypothesis `hI38 : FigEq [A,B,E] [A,E,C]` is **gone**, discharged by
  `prop_I_38_median` above.

The statement is therefore strictly stronger than `prop_I_42`'s in the sense that matters:
one hypothesis about *areas* has been replaced by one hypothesis about *lengths*, which the
construction of Prop. 1.10 supplies.  `prop_I_42` is retained as the family variant for
callers who have their own Prop. 1.38 instance.

**Still supplied here**: the parallelogram `FECG` itself and its two parallels.  The order
`Btw F G A`, `Btw F A W` and the second completion `W` were struck at V6 with the
generalisation of `prop_I_41` (work stream WS-A1), and the parallelogram itself is
constructed — from the triangle and the angle alone — by `prop_I_42_exists`
(`Elements/BookI_42_exists.lean`, WS-A2), which is the selected primary for Prop. 1.42.
This theorem is a family variant.  See "What is NOT here".
-/
theorem prop_I_42_median [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    {g m fe gc : Line P} {A B C E F G d₁ d₂ d₃ : P}
    (hnc : ¬ Collinear A B C) (hE : Btw B E C) (hmid : SegCong B E E C)
    (hpar : Parallel g m) (hpar₁ : Parallel fe gc)
    (hFg : On F g) (hGg : On G g) (hAg : On A g)
    (hEm : On E m) (hCm : On C m)
    (hFfe : On F fe) (hEfe : On E fe) (hGgc : On G gc) (hCgc : On C gc)
    (hang : AngCong F E C d₁ d₂ d₃) :
    FigEq ([A, B, C] : Fig P) [F, E, C, G] ∧ AngCong F E C d₁ d₂ d₃ :=
  prop_I_42 hnc hE (prop_I_38_median hnc hE hmid)
    hpar hpar₁ hFg hGg hAg hEm hCm hFfe hEfe hGgc hCgc hang

/-! ## §3 — the diagonals of a parallelogram bisect one another -/

/--
AUXILIARY.  **The diagonals of a parallelogram cut one another in half.**

The parallelogram is `ABCD` as `prop_I_43` names it: `A`, `B` on `g`; `C`, `D` on the parallel
`h`; `A`, `D` on `k`; `B`, `C` on the parallel `l`.  Its diagonals are `AC` (the line `i`) and
`BD` (the line `j`).  Then they meet at a point `M` which bisects both.

**Not a proposition of Book I** — Euclid never states it — but Euclid's own materials
throughout: the crossing is `diagonal_sep` twice (the parallelogram is non-self-crossing, a
theorem of `Elements/BookI_30_34.lean`), the two pairs of alternate angles are Prop. 1.29
(`alt_of_parallel`, once across each diagonal), the equal side is Prop. 1.34, and the
conclusion is Prop. 1.26's ASA.  Arm-invariance moves each angle from the diagonal's far
endpoint to `M`.

Its purpose here is to discharge the two threaded Prop.-1.38 instances of
`prop_I_43_of_medians` (`hmed₁`, `hmed₂`), which is what `Elements/BookI_43_44.lean`'s "What
is NOT here" asks for.
-/
theorem parallelogram_diagonals_bisect [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {g h k l i j : Line P} {A B C D : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hDk : On D k) (hBl : On B l) (hCl : On C l)
    (hAi : On A i) (hCi : On C i) (hBj : On B j) (hDj : On D j) :
    ∃ M : P, Btw A M C ∧ Btw B M D ∧ SegCong A M M C ∧ SegCong B M M D := by
  -- ## the two crossings: each diagonal separates the other two vertices
  have hsepAC : Sep j A C :=
    diagonal_sep hpar₁ hpar₂ hAg hBg hDh hCh hAk hDk hBl hCl hBj hDj
  have hsepBD : Sep i B D :=
    diagonal_sep hpar₁ (parallel_symm hpar₂) hBg hAg hCh hDh hBl hCl hAk hDk hAi hCi
  obtain ⟨hAj, hCj, M, hMj, hAMC⟩ := hsepAC
  obtain ⟨hBi, hDi, M', hM'i, hBM'D⟩ := hsepBD
  -- ## the two crossing points are the same point: `i` and `j` are distinct lines
  have hMi : On M i := onMid_of_btw hAMC hAi hCi
  have hM'j : On M' j := onMid_of_btw hBM'D hBj hDj
  have hij : i ≠ j := fun he => hAj (he ▸ hAi)
  have hMM' : M = M' := by
    by_contra hne
    exact hij (ElemPlane.line_unique hne hMi hM'i hMj hM'j)
  have hBMD : Btw B M D := hMM' ▸ hBM'D
  -- ## the distinctness the two triangles need
  have hMA : M ≠ A := Ne.symm' (ne₁₂_of_btw hAMC)
  have hMC : M ≠ C := ne₂₃_of_btw hAMC
  have hAM : A ≠ M := ne₁₂_of_btw hAMC
  have hncMAB : ¬ Collinear M A B := not_collinear_of_off_line hMA hMi hAi hBi
  have hncMCD : ¬ Collinear M C D := not_collinear_of_off_line hMC hMi hCi hDi
  -- ## Prop. 1.34 for the equal side `AB ≅ CD`
  obtain ⟨hABDC, -, -⟩ :=
    prop_I_34 hpar₁ hpar₂ hAg hBg hDh hCh hAk hDk hBl hCl hBj hDj
  have hABCD : SegCong A B C D := segCong_flip_right hABDC
  -- ## the alternate angles across each diagonal  [Prop. 1.29]
  have haltAC : AngCong B A C A C D :=
    alt_of_parallel hpar₁ hBg hAg hCh hDh hAi hCi ⟨hBi, hDi, M, hMi, hBMD⟩
  have haltBD : AngCong A B D B D C :=
    alt_of_parallel hpar₁ hAg hBg hDh hCh hBj hDj ⟨hAj, hCj, M, hMj, hAMC⟩
  -- ## the same angles, read at `M`  [arm-invariance]
  have hangA : AngCong M A B M C D :=
    angCong_trans'
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid hAMC) hMA))
      (angCong_trans' (ElemPlane.angCong_rev C A B)
        (angCong_trans' haltAC (ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hAMC))
          hMC)))
  have hangB : AngCong A B M C D M :=
    angCong_trans'
      (angCong_symm (angCong_flip_right (angCong_flip_left
        (ElemAngleArm.arm (onRay_of_btw_mid hBMD) (Ne.symm' (ne₁₂_of_btw hBMD))))))
      (angCong_trans' haltBD
        (angCong_trans'
          (ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hBMD)) (ne₂₃_of_btw hBMD))
          (ElemPlane.angCong_rev M D C)))
  -- ## Prop. 1.26, ASA, on the triangles `MAB` and `MCD`
  obtain ⟨hMAMC, hMBMD, -⟩ :=
    prop_I_26_asa hncMAB hncMCD hangA hangB hABCD
  exact ⟨M, hAMC, hBMD, segCong_flip_left hMAMC, segCong_flip_left hMBMD⟩

/-! ## §4 — Props. 1.43 and 1.44 with their two Prop.-1.38 hypotheses discharged -/

section FortyThreeFour

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/--
AUXILIARY.  **The two median instances `prop_I_43_of_medians` threads, derived.**

Given the parallelogram `ABCD` with its diagonals `AC` (on `i`) and `BD` (on `j`), and any
point `K` of the diagonal `AC`, the meet `M` of the diagonals exists, bisects `BD`, and the
two figure-equalities `prop_I_43_of_medians` receives as `hmed₁`, `hmed₂` hold.

The second one is stated for *every* `K` of the diagonal, including `K = M`, where the
"triangle" `KBD` degenerates to the straight-line `BD` and `prop_I_38_median` does not apply.
That case is not skipped: with `K = M` the two figures are `[M,M,B]` and `[M,M,D]`, and
`MB ≅ MD` is exactly what makes them congruent [C.N. 4].  `prop_I_43_of_medians`'s own proof
never uses `hmed₂` in that case, but its *signature* demands it, so it is supplied.
-/
theorem exists_diagonal_medians
    {g h k l i j : Line P} {A B C D K : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hDk : On D k) (hBl : On B l) (hCl : On C l)
    (hAi : On A i) (hCi : On C i) (hBj : On B j) (hDj : On D j)
    (hAKC : Btw A K C) :
    ∃ M : P, Btw A M C ∧ FigEq ([B, A, M] : Fig P) [D, A, M] ∧
      FigEq ([K, M, B] : Fig P) [K, M, D] := by
  obtain ⟨M, hAMC, hBMD, -, hBMMD⟩ :=
    parallelogram_diagonals_bisect hpar₁ hpar₂ hAg hBg hCh hDh hAk hDk hBl hCl
      hAi hCi hBj hDj
  have hsepBD : Sep i B D :=
    diagonal_sep hpar₁ (parallel_symm hpar₂) hBg hAg hCh hDh hBl hCl hAk hDk hAi hCi
  have hBi : ¬ On B i := hsepBD.1
  have hDi : ¬ On D i := hsepBD.2.1
  have hij : i ≠ j := fun he => hBi (he ▸ hBj)
  have hDg : ¬ On D g := off_of_parallel (parallel_symm hpar₁) hDh
  have hAB : A ≠ B := ne_of_parallel hpar₂ hAk hBl
  have hBD : B ≠ D := ne_of_parallel hpar₁ hBg hDh
  have hKi : On K i := onMid_of_btw hAKC hAi hCi
  have hMi : On M i := onMid_of_btw hAMC hAi hCi
  have hMj : On M j := onMid_of_btw hBMD hBj hDj
  have hMBMD : SegCong M B M D := segCong_flip_left hBMMD
  -- the median of the triangle `ABD`
  have hmed₁ : FigEq ([B, A, M] : Fig P) [D, A, M] :=
    figEq_relabel
      (prop_I_38_median (not_collinear_of_off_line hAB hAg hBg hDg) hBMD hBMMD)
      tri_swap12 tri_rot2
  -- the median of the triangle `KBD`, degenerate case included
  refine ⟨M, hAMC, hmed₁, ?_⟩
  by_cases hKM : K = M
  · rw [hKM]
    exact figEq_triangle (segCong_refl M M) hMBMD hMBMD
  · have hncKBD : ¬ Collinear K B D := by
      rintro ⟨n, hKn, hBn, hDn⟩
      have hnj : n = j := ElemPlane.line_unique hBD hBn hDn hBj hDj
      have hKj : On K j := hnj ▸ hKn
      refine hKM ?_
      by_contra hne
      exact hij (ElemPlane.line_unique hne hKi hMi hKj hMj)
    exact figEq_relabel (prop_I_38_median hncKBD hBMD hBMMD) tri_swap23 (figEq_refl _)

/--
**Proposition 1.43 — the canonical `Elements.prop_I_43`.**  Source inputs only: the meet of
the diagonals, both Prop.-1.38 median instances, and the second diagonal's straight-line
are all constructed, none of the three threaded.

> In a parallelogram, the two complements about the diagonal are equal to one another.

**WS-B4** (`docs/PLAN-V6.md`) moved the canonical name here.  Pre-WS-B4, `Elements.prop_I_43`
was the theorem now named `prop_I_43_of_medians` (`Elements/BookI_43_44.lean`), which threads
three hypotheses this statement does not have: the point `M` with `Btw A M C`, and the two
figure-equalities `hmed₁`, `hmed₂`.  All three are produced here from the parallelogram
alone, by `exists_diagonal_medians` above.  Post-WS-B4, that theorem's own replacement for
the three — the second diagonal's straight-line `j`, given as two `On` facts, no order fact,
no area fact — is *itself* constructed here rather than received: `B ≠ D` reads off the
parallelogram exactly as `hAB`, `hAD` do inside `prop_I_43_of_medians`, and Post. 1
(`ElemPlane.post_1`) joins `B` and `D` to the line `j`.  This is the one new step WS-B4 adds;
everything else below is `exists_diagonal_medians` and `prop_I_43_of_medians`, unchanged.

**Still supplied**: the rest of Euclid's diagram — the two straight-lines through `K` and the
four betweennesses `Btw A E B`, `Btw A H D`, `Btw B G C`, `Btw D F C`.
`prop_I_43_of_medians` is retained as the family variant for callers who have their own
median instances.
-/
theorem prop_I_43
    {g h k l p q i : Line P} {A B C D E F G H K : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hDk : On D k) (hBl : On B l) (hCl : On C l)
    (hAi : On A i) (hCi : On C i) (hAKC : Btw A K C)
    (hgp : Parallel g p) (hph : Parallel p h) (hkq : Parallel k q) (hql : Parallel q l)
    (hHp : On H p) (hKp : On K p) (hGp : On G p)
    (hEq : On E q) (hKq : On K q) (hFq : On F q)
    (hAEB : Btw A E B) (hAHD : Btw A H D) (hBGC : Btw B G C) (hDFC : Btw D F C) :
    FigEq ([E, B, G, K] : Fig P) [H, K, F, D] := by
  -- ## Post. 1 — join `B` and `D` to the second diagonal's straight-line `j`
  have hBD : B ≠ D := fun he => hpar₁.2 ⟨B, hBg, he ▸ hDh⟩
  obtain ⟨j, hBj, hDj⟩ := ElemPlane.post_1 hBD
  -- ## the meet of the diagonals and its two median instances, constructed
  obtain ⟨M, hAMC, hmed₁, hmed₂⟩ :=
    exists_diagonal_medians hpar₁ hpar₂ hAg hBg hCh hDh hAk hDk hBl hCl
      hAi hCi hBj hDj hAKC
  exact prop_I_43_of_medians hpar₁ hpar₂ hAg hBg hCh hDh hAk hDk hBl hCl hAi hCi hAKC
    hgp hph hkq hql hHp hKp hGp hEq hKq hFq hAEB hAHD hBGC hDFC hAMC hmed₁ hmed₂

/--
**Proposition 1.44, with the meet of the diagonals constructed and both Prop.-1.38
instances discharged.**

> To apply to a given straight-line a parallelogram equal to a given triangle, in a given
> rectilinear angle.

`prop_I_44` (`Elements/BookI_43_44.lean`) with `hAMC`, `hmed₁`, `hmed₂` gone, discharged by
`prop_I_43` above — which, since WS-B4, needs no second-diagonal incidence facts either: the
Postulate-1 join is internal to `prop_I_43` now, so it is internal here too, and this theorem's
signature loses `j`, `hBj`, `hDj` along with it.  Everything else is unchanged, and in
particular **the completed parallelogram is still supplied here** — the meet Euclid
manufactures with Post. 5 remains a hypothesis of *this* theorem, and Prop. 1.42's
parallelogram with it.  Both are constructed by `prop_I_44_exists`
(`Elements/BookI_44_exists.lean`, work stream WS-A3), which is the selected primary for
Prop. 1.44; this theorem is a family variant.  See "What is NOT here".
-/
theorem prop_I_44_median
    {T : Fig P} {g h k l p q i : Line P} {A B C D E F G H K : P} {d₁ d₂ d₃ : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hDk : On D k) (hBl : On B l) (hCl : On C l)
    (hAi : On A i) (hCi : On C i) (hAKC : Btw A K C)
    (hgp : Parallel g p) (hph : Parallel p h) (hkq : Parallel k q) (hql : Parallel q l)
    (hHp : On H p) (hKp : On K p) (hGp : On G p)
    (hEq : On E q) (hKq : On K q) (hFq : On F q)
    (hAEB : Btw A E B) (hAHD : Btw A H D) (hBGC : Btw B G C) (hDFC : Btw D F C)
    (hI42 : FigEq T ([H, K, F, D] : Fig P)) (hang : AngCong G K E d₁ d₂ d₃)
    {X Y : P} (hXKE : Btw X K E) (hYKG : Btw Y K G) (hnc : ¬ Collinear X K Y) :
    FigEq T ([E, B, G, K] : Fig P) ∧ AngCong X K Y d₁ d₂ d₃ :=
  prop_I_44_of_I43 hI42 hang
    (prop_I_43 hpar₁ hpar₂ hAg hBg hCh hDh hAk hDk hBl hCl
      hAi hCi hAKC hgp hph hkq hql hHp hKp hGp hEq hKq hFq hAEB hAHD hBGC hDFC)
    hXKE hYKG hnc

end FortyThreeFour

/-! ## What is NOT here

**Scope of this list: this file.**  Its first two items record a *break point* in the
I.31 → I.38 → I.42 → I.43/I.44 → I.45 chain that no longer exists: V6 work streams **WS-A2**
and **WS-A3** (`docs/PLAN-V6.md`) built the two missing constructions in
`Elements/BookI_42_exists.lean` and `Elements/BookI_44_exists.lean`.  Nothing about *this*
file's theorems changes, and the description of what each of them receives stands.

* **Prop. 1.42 as a full existential construction — no longer missing.**  What
  `prop_I_42_median` still receives is the parallelogram `FECG` with its two parallels (the
  orders `Btw F G A`, `Btw F A W` went at WS-A1).  Producing it needs the angle copied at `E`
  [Prop. 1.23] to be *joined* to the parallel through `A` at a point, i.e. the meet of a ray
  with a straight-line.  Neither is written *here*, and neither is assumed anywhere in this
  file.  `prop_I_42_exists` (`Elements/BookI_42_exists.lean`) writes both: the meet is
  Def. 1.23 through Prop. 1.30 (`lines_meet_of_not_parallel`), and which *ray* of the copied
  straight-line carries it is settled by plane separation.  The break-point diagnosis of
  `docs/WS-E1-REPORT.md` §4 is superseded to that extent.

* **Props. 1.43, 1.44 as full existential constructions.**  §4 removes their two threaded
  Prop.-1.38 instances and their point `M`; it does **not** remove the rest of the diagram.
  Both still receive the two straight-lines through `K` with their four betweennesses, and
  `prop_I_44_median` still receives Prop. 1.42's parallelogram through `hI42`.  `prop_I_43`
  above is nevertheless the *source-input* form of I.43, and `prop_I_44_exists`
  (`Elements/BookI_44_exists.lean`) is the existential form of I.44: it calls `prop_I_43`
  above with every one of its four betweennesses proved, constructs Euclid's Post.-5 meet
  from Def. 1.23, and supplies Prop. 1.42's parallelogram from `prop_I_42_exists`'s core.

* **Prop. 1.45.**  Untouched here.  It consumes Props. 1.42 and 1.44; its existential and
  arbitrary-figure form is work stream WS-A4 of `docs/PLAN-V6.md`, and
  `docs/WS-D-REPORT.md` §3.5 item 4 remains the description of its own last step.

## Audit -/

/-- info: 'Elements.prop_I_38_median' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_38_median

/-- info: 'Elements.prop_I_42_median' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_42_median

/-- info: 'Elements.parallelogram_diagonals_bisect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parallelogram_diagonals_bisect

/-- info: 'Elements.exists_diagonal_medians' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_diagonal_medians

/-- info: 'Elements.prop_I_43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_43

/-- info: 'Elements.prop_I_44_median' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_44_median

end Elements
