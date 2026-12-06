import ElementsModel
import Elements.BookII

/-!
# Book II at ℂ — the fourteen source-family applications (F005 / PR05, clause C13)

Finding `B2-V2-PRIMARY-F005` (BLOCKING, signed clause C13) requires, beside the joint
final-base declaration of `ElementsModel/BookII/JointRealization.lean`, *"nondegenerate
source-family applications for all 14 with constructed representatives and intact
conclusions"*.  This module is that packet.

**Fourteen theorems, `ii1_application` … `ii14_application`, one per canonical
`Elements.prop_II_1` … `Elements.prop_II_14`, each a closed statement over ℂ** — no
hypothesis, no assumed figure, no assumed carrier — of the form

> there exist the designated figures (and every ∀-quantified carrier the conclusion speaks
> about), they are what the enunciation designates them to be, **and the canonical's
> conclusion holds of them verbatim**;

and `all_fourteen_applications`, their conjunction.

## How the representatives are constructed, and why nothing is degenerate

* **Points** are concrete complex numbers, all on the real axis except where the source
  needs a triangle (II.12, II.13, II.14) or a second straight-line (II.1).  Every
  betweenness is Mathlib's *strict* `Sbtw ℝ` (the shipped `Btw`), proved parametrically
  (`btwC`), so no two points of a cut coincide; every `≠` is decided by `norm_num`.
* **Rectangles and squares** are *produced*, never assumed: `Elements.BookII.exists_rectOn`
  and `exists_sqOn` (`Elements/BookII/RectExists.lean`, Props. 1.11, 1.3, 1.46) applied to
  the distinct endpoints.  A figure `R` with `RectOn R X Y Z W` is a genuine rectangle
  (`Rect` has four `IsRight` corners, hence non-collinear vertices) whose sides are
  congruent to `XY` and `ZW`; both are straight-lines of distinct endpoints here, so no
  produced figure has a zero side.
* **Carriers** (`SumOf U [S₁, S₂]`, `NTimes 2 T R`, `NTimes 4 K R`) are constructed by
  `exists_sumOf_carrier`: every summand measures a straight-line on a fixed base
  (`meas_exists_rectOn`, Prop. 1.44), the measures are laid off end to end on a ruler
  (`rsum_exists`), and the rectangle contained by the base and the total is cut by
  Prop. II.1 into parts equal to the summands (`sumOf_of_rsum`, both
  `Elements/BookII/RectTransport.lean`).  The carrier is therefore itself a rectangle on
  distinct endpoints — a figure of positive magnitude, not a name.
* **Perpendicular feet** (II.12, II.13) are concrete points whose defining right angle is
  proved from the coordinates (`isRightC`); the obtuse and acute angles the enunciations
  demand are then *derived* from the feet by `isObtuse_of_perpFootOutside` and
  `isAcute_of_perpFootInside` (`Elements/BookII/PerpFoot.lean`), so the angle hypotheses
  are met by construction and the triangles are non-collinear by `notCol`.
* **II.14's figure** is a genuine triangle, non-collinear by `notCol`, hence a
  `SimpleRectilinearFig` through `convexFig_triangle` and
  `simpleRectilinearFig_of_convexFig`.

Where a conclusion is a `∀` over a carrier (II.4's doubled rectangle, II.7's three
carriers, II.8's quadruple, II.12's cell squares), the application states the canonical's
conclusion **verbatim** *and* exhibits a constructed carrier together with the instantiated
clause — so the `∀` is shown to have an instance and is not carried as a vacuous universal.

## What this file is not

It proves no proposition of Book II: every conclusion is obtained by *applying* the
canonical.  The mathematics is the tree's; this file supplies the concrete configuration
and the produced representatives (PR05: "existing mathematics sufficient").  Nothing in
`elements/` or in the protected `ElementsModel` modules imports it.

Build:  `cd elements-model && lake build ElementsModel.BookII.JointRealization`
(the joint-realization module imports this one).  The environment walk reaches it through
`tools/config.py`'s Book II `elements-model` profile.
-/

open Complex Elements Elements.BookII ElementsModel EuclidModel
open scoped InnerProductSpace

noncomputable section

namespace ElementsModel.BookII

/-! ## §0  Book I's primitives at ℂ for concrete points

Four reductions of an `Elements.*` primitive to the arithmetic the protected instances
interpret it by, in the form a concrete coordinate discharges.  They are the same four
`tools/book-ii/Book_DefNonVacuity_II.lean` §0 uses (that file is a tool, not a module, so
it cannot be imported); nothing here is new geometry. -/

/-- Non-collinearity at ℂ, by the cross product. -/
theorem notCol {A B C : ℂ} (hAB : A ≠ B) (h : cross (B - A) (C - A) ≠ 0) :
    ¬ Collinear A B C := by
  rintro ⟨l, hA, hB, hC⟩
  obtain ⟨s, p, q, hpq, rfl⟩ := l
  replace hA : A ∈ line[ℝ, p, q] := hA
  replace hB : B ∈ line[ℝ, p, q] := hB
  replace hC : C ∈ line[ℝ, p, q] := hC
  rw [line_eq_of_mem hpq hAB hA hB] at hC
  exact h ((mem_line_iff hAB).mp hC)

/-- Betweenness at ℂ (`Sbtw ℝ`), parametrically: strict, so the three points are distinct. -/
theorem btwC {A B C : ℂ} (hAC : A ≠ C) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hb : B = A + t • (C - A)) : Btw A B C :=
  show Sbtw ℝ A B C from sbtw_iff_param.mpr ⟨hAC, t, ht0, ht1, hb⟩

/-- Def. 1.10 at ℂ, in the constructing direction: a right angle from perpendicular arms. -/
theorem isRightC {A B C : ℂ} (hnc : ¬ Collinear A B C)
    (hperp : (A - B).re * (C - B).re + (A - B).im * (C - B).im = 0) :
    IsRight A B C := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  refine ⟨hnc, B + (B - A), ?_, ?_⟩
  · refine btwC ?_ (1 / 2) (by norm_num) (by norm_num) ?_
    · intro h
      exact hAB (mul_left_cancel₀ (two_ne_zero (α := ℂ)) (by linear_combination h))
    · rw [Complex.real_smul]; push_cast; ring
  · show EuclideanGeometry.angle A B C = EuclideanGeometry.angle (B + (B - A)) B C
    have h1 : EuclideanGeometry.angle A B C = Real.pi / 2 :=
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (A - B) (C - B)).mp
        (by rw [real_inner_eq]; exact hperp)
    have h2 : EuclideanGeometry.angle (B + (B - A)) B C = Real.pi / 2 := by
      refine (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two
        (B + (B - A) - B) (C - B)).mp ?_
      rw [real_inner_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at hperp ⊢
      linear_combination -hperp
    rw [h1, h2]

/-- Segment congruence at ℂ (`dist` equality), from equality of the squared norms. -/
theorem segCongC {A B C D : ℂ} (h : Complex.normSq (A - B) = Complex.normSq (C - D)) :
    SegCong A B C D := by
  show dist A B = dist C D
  rw [Complex.dist_eq, Complex.dist_eq]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (A - B), norm_nonneg (C - D)]

/-! ### Concrete-coordinate tactics — each is one §0 lemma plus `norm_num`. -/

macro "ne_pt" : tactic => `(tactic| norm_num [Complex.ext_iff])

macro "btw_param" t:term : tactic =>
  `(tactic| (refine btwC (by ne_pt) $t (by norm_num) (by norm_num) ?_
             rw [Complex.real_smul]; push_cast; ring))

macro "seg_cong" : tactic =>
  `(tactic| refine segCongC ?_ <;>
      norm_num [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im])

macro "not_col" : tactic =>
  `(tactic| refine notCol (by ne_pt) ?_ <;>
      norm_num [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im])

macro "right_angle" : tactic =>
  `(tactic| refine isRightC (by not_col) ?_ <;>
      norm_num [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im])

/-! ## §1  Carriers: a rectangle that *is* a given sum

`SumOf`, `NTimes` and the `ExceedsBy`/`FallsShortBy` comparisons of II.4–II.13 quantify
over carriers.  An application that merely *assumed* a carrier would leave the `∀` possibly
vacuous; these lemmas construct one.  They are stated for any `P` at the base
`RectTransport.lean` §"Transport" already binds, and instantiated at ℂ below. -/

section Replicate

variable {P : Type} [ElemPlane P] [ElemArea P]

/-- A list entrywise equal to `n` copies of `R` has length `n` and every member equal to
`R` — `ComposedSums.forall2_figEq_replicate` read backwards. -/
theorem length_all_of_forall2_replicate {R : Fig P} :
    ∀ (n : Nat) (qs : List (Fig P)), Forall2 FigEq qs (List.replicate n R) →
      qs.length = n ∧ ∀ Q ∈ qs, FigEq Q R
  | 0, [], _ => ⟨rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | 0, _ :: _, h => h.elim
  | _ + 1, [], h => h.elim
  | n + 1, q :: qs, h => by
      obtain ⟨hq, hrest⟩ := h
      obtain ⟨hl, hall⟩ := length_all_of_forall2_replicate n qs hrest
      refine ⟨by simp [hl], fun Q hQ => ?_⟩
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hq
      · exact hall Q hQ

/-- A sum of `n` copies of `R` is `n` times `R` — the converse of
`ComposedSums.sumOf_replicate_of_nTimes`. -/
theorem nTimes_of_sumOf_replicate {K R : Fig P} {n : Nat}
    (h : SumOf K (List.replicate n R)) : NTimes n K R := by
  obtain ⟨qs, hd, hf⟩ := h
  obtain ⟨hl, hall⟩ := length_all_of_forall2_replicate n qs hf
  exact ⟨qs, hd, hl, hall⟩

end Replicate

section Carrier

variable {P : Type} [ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P]

/--
**The carrier of a sum exists.**  Every summand that measures some straight-line on the
base `UV` [Prop. 1.44] is laid off on the ruler through `U`, `V`; the rectangle contained
by `UV` and the total straight-line is cut at the partial sums [Prop. II.1] into parts
equal to the summands (`sumOf_of_rsum`).  The carrier is a rectangle — it measures a
straight-line on the base itself — so it can in turn be a summand of a further sum.
-/
theorem exists_sumOf_carrier {U V : P} (hUV : U ≠ V) (ps : List (Fig P)) (hne : ps ≠ [])
    (hm : ∀ p ∈ ps, ∃ X Y : P, Meas U V p X Y) :
    ∃ W : Fig P, (∃ X Y : P, Meas U V W X Y) ∧ SumOf W ps := by
  obtain ⟨Of, hOf⟩ := ElemPlane.btw_extend hUV
  obtain ⟨xs, hxs, hml⟩ := measList_exists hOf ps hm
  obtain ⟨Z, hZ⟩ := rsum_exists (measList_ne_nil hml hne) hxs
  have hVZ : V ≠ Z := (rpt_ne (rsum_rpt hZ)).symm
  obtain ⟨Ω, hΩ⟩ := exists_rectOn hUV hVZ
  exact ⟨Ω, ⟨V, Z, meas_of_rectOn hΩ hVZ⟩, sumOf_of_rsum hUV hZ hΩ hml⟩

end Carrier

/-! ### The carriers at ℂ, on the base `0 → 1` -/

/-- `F` measures some straight-line on the base `0 → 1`. -/
abbrev MeasC (F : Fig ℂ) : Prop := ∃ X Y : ℂ, Meas (0 : ℂ) 1 F X Y

theorem measC_rectOn {F : Fig ℂ} {Z W Z' W' : ℂ} (h : RectOn F Z W Z' W') : MeasC F :=
  meas_exists_rectOn (by ne_pt) h

theorem measC_sqOn {F : Fig ℂ} {Z W : ℂ} (h : SqOn F Z W) : MeasC F :=
  meas_exists_sqOn (by ne_pt) h

/-- The carrier of a two-term sum. -/
theorem carrier₂ {p q : Fig ℂ} (hp : MeasC p) (hq : MeasC q) :
    ∃ W : Fig ℂ, MeasC W ∧ SumOf W [p, q] :=
  exists_sumOf_carrier (by ne_pt) [p, q] (by simp) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> assumption)

/-- The double of a measurable figure, as a carrier. -/
theorem carrier_double {p : Fig ℂ} (hp : MeasC p) :
    ∃ T : Fig ℂ, MeasC T ∧ NTimes 2 T p := by
  obtain ⟨T, hT, hs⟩ := exists_sumOf_carrier (U := (0 : ℂ)) (V := 1) (by ne_pt)
    (List.replicate 2 p) (by simp) (by
      intro r hr
      rw [List.mem_replicate] at hr
      exact hr.2 ▸ hp)
  exact ⟨T, hT, nTimes_of_sumOf_replicate hs⟩

/-- The quadruple of a measurable figure, as a carrier (II.8). -/
theorem carrier_quadruple {p : Fig ℂ} (hp : MeasC p) :
    ∃ K : Fig ℂ, MeasC K ∧ NTimes 4 K p := by
  obtain ⟨K, hK, hs⟩ := exists_sumOf_carrier (U := (0 : ℂ)) (V := 1) (by ne_pt)
    (List.replicate 4 p) (by simp) (by
      intro r hr
      rw [List.mem_replicate] at hr
      exact hr.2 ▸ hp)
  exact ⟨K, hK, nTimes_of_sumOf_replicate hs⟩

/-! ## §2  The fourteen applications

Coordinates are chosen so that no two designated straight-lines are equal unless the
enunciation makes them so (a bisection), so that every unequal cut is genuinely unequal,
and so that the triangles of II.12–II.14 are scalene. -/

/-- **II.1** at `A = i`, `A' = 2i` (the uncut straight-line) and `B = 0`, `C = 3` cut at
`1` and `2` — Euclid's "any number of pieces", here three.  The rectangle contained by
`AA'` and `BC` is the sum of those contained by `AA'` and each piece. -/
theorem ii1_application :
    ∃ R R₁ R₂ R₃ : Fig ℂ,
      RectOn R I (2 * I) 0 3 ∧
      RectOn R₁ I (2 * I) 0 1 ∧ RectOn R₂ I (2 * I) 1 2 ∧ RectOn R₃ I (2 * I) 2 3 ∧
      SumOf R [R₁, R₂, R₃] := by
  have hAA' : (I : ℂ) ≠ 2 * I := by ne_pt
  have hcut : CutInto (0 : ℂ) 3 [1, 2] :=
    ⟨by btw_param (1 / 3 : ℝ), by btw_param (1 / 2 : ℝ), show (2 : ℂ) ≠ 3 by ne_pt⟩
  obtain ⟨R, hR⟩ := exists_rectOn hAA' (show (0 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨R₁, hR₁⟩ := exists_rectOn hAA' (show (0 : ℂ) ≠ 1 by ne_pt)
  obtain ⟨R₂, hR₂⟩ := exists_rectOn hAA' (show (1 : ℂ) ≠ 2 by ne_pt)
  obtain ⟨R₃, hR₃⟩ := exists_rectOn hAA' (show (2 : ℂ) ≠ 3 by ne_pt)
  refine ⟨R, R₁, R₂, R₃, hR, hR₁, hR₂, hR₃, ?_⟩
  refine prop_II_1 I (2 * I) 0 3 [1, 2] hAA' hcut R hR [R₁, R₂, R₃] rfl ?_
  intro q hq
  simp only [cutPieces, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hR₁
  · exact hR₂
  · exact hR₃

/-- **II.2** at `A = 0`, `C = 1`, `B = 3`: the two rectangles contained by the whole and
each piece sum to the square on the whole. -/
theorem ii2_application :
    ∃ R₁ R₂ S : Fig ℂ,
      RectOn R₁ 0 3 3 1 ∧ RectOn R₂ 3 0 0 1 ∧ SqOn S 0 3 ∧ SumOf S [R₁, R₂] := by
  have hC : Btw (0 : ℂ) 1 3 := by btw_param (1 / 3 : ℝ)
  obtain ⟨R₁, hR₁⟩ := exists_rectOn (show (0 : ℂ) ≠ 3 by ne_pt) (show (3 : ℂ) ≠ 1 by ne_pt)
  obtain ⟨R₂, hR₂⟩ := exists_rectOn (show (3 : ℂ) ≠ 0 by ne_pt) (show (0 : ℂ) ≠ 1 by ne_pt)
  obtain ⟨S, hS⟩ := exists_sqOn (show (0 : ℂ) ≠ 3 by ne_pt)
  exact ⟨R₁, R₂, S, hR₁, hR₂, hS, prop_II_2 0 3 1 hC R₁ hR₁ R₂ hR₂ S hS⟩

/-- **II.3** at `A = 0`, `C = 1`, `B = 3`: the rectangle contained by the whole and `CB`
is the rectangle contained by the pieces together with the square on `CB`. -/
theorem ii3_application :
    ∃ R R' S : Fig ℂ,
      RectOn R 0 3 3 1 ∧ RectOn R' 0 1 1 3 ∧ SqOn S 3 1 ∧ SumOf R [R', S] := by
  have hC : Btw (0 : ℂ) 1 3 := by btw_param (1 / 3 : ℝ)
  obtain ⟨R, hR⟩ := exists_rectOn (show (0 : ℂ) ≠ 3 by ne_pt) (show (3 : ℂ) ≠ 1 by ne_pt)
  obtain ⟨R', hR'⟩ := exists_rectOn (show (0 : ℂ) ≠ 1 by ne_pt) (show (1 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨S, hS⟩ := exists_sqOn (show (3 : ℂ) ≠ 1 by ne_pt)
  exact ⟨R, R', S, hR, hR', hS, prop_II_3 0 3 1 hC R hR R' hR' S hS⟩

/-- **II.4** at `A = 0`, `C = 1`, `B = 3`, with the doubled rectangle `T` constructed. -/
theorem ii4_application :
    ∃ S S₁ S₂ R T : Fig ℂ,
      SqOn S 0 3 ∧ SqOn S₁ 0 1 ∧ SqOn S₂ 1 3 ∧ RectOn R 0 1 1 3 ∧ NTimes 2 T R ∧
      (SumOf S [S₁, R, R, S₂] ∧ ∀ T : Fig ℂ, NTimes 2 T R → SumOf S [S₁, S₂, T]) ∧
      SumOf S [S₁, S₂, T] := by
  have hcut : CutInto (0 : ℂ) 3 [1] := ⟨by btw_param (1 / 3 : ℝ), show (1 : ℂ) ≠ 3 by ne_pt⟩
  obtain ⟨S, hS⟩ := exists_sqOn (show (0 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨S₁, hS₁⟩ := exists_sqOn (show (0 : ℂ) ≠ 1 by ne_pt)
  obtain ⟨S₂, hS₂⟩ := exists_sqOn (show (1 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨R, hR⟩ := exists_rectOn (show (0 : ℂ) ≠ 1 by ne_pt) (show (1 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨T, -, hT⟩ := carrier_double (measC_rectOn hR)
  have h := prop_II_4 0 3 1 hcut S hS S₁ hS₁ S₂ hS₂ R hR
  exact ⟨S, S₁, S₂, R, T, hS, hS₁, hS₂, hR, hT, h, h.2 T hT⟩

/-- **II.5** at `A = 0`, `C = 2`, `B = 4` (bisected at `C`) and `D = 3` (Euclid's side,
`Btw C D B`): the rectangle contained by the unequal pieces with the square on `CD` is the
square on `CB`, with the canonical's two cell rows. -/
theorem ii5_application :
    ∃ R S Q X Y : Fig ℂ,
      RectOn R 0 3 3 4 ∧ SqOn S 2 3 ∧ SqOn Q 2 4 ∧ RectOn X 2 3 3 4 ∧ SqOn Y 3 4 ∧
      (SumOf Q [Y, X, X, S] ∧ SumOf R [Y, X, X] ∧ SumOf Q [R, S]) := by
  have hC : Bisects (2 : ℂ) 0 4 := ⟨by btw_param (1 / 2 : ℝ), by seg_cong⟩
  have hD : Btw (2 : ℂ) 3 4 := by btw_param (1 / 2 : ℝ)
  obtain ⟨R, hR⟩ := exists_rectOn (show (0 : ℂ) ≠ 3 by ne_pt) (show (3 : ℂ) ≠ 4 by ne_pt)
  obtain ⟨S, hS⟩ := exists_sqOn (show (2 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨Q, hQ⟩ := exists_sqOn (show (2 : ℂ) ≠ 4 by ne_pt)
  obtain ⟨X, hX⟩ := exists_rectOn (show (2 : ℂ) ≠ 3 by ne_pt) (show (3 : ℂ) ≠ 4 by ne_pt)
  obtain ⟨Y, hY⟩ := exists_sqOn (show (3 : ℂ) ≠ 4 by ne_pt)
  exact ⟨R, S, Q, X, Y, hR, hS, hQ, hX, hY,
    prop_II_5 0 4 2 3 hC hD R hR S hS Q hQ X hX Y hY⟩

/-- **II.6** at `A = 0`, `C = 1`, `B = 2` (bisected at `C`) and `D = 3` added straight-on:
the rectangle contained by the whole with the added piece and the added piece, with the
square on `CB`, is the square on `CD`. -/
theorem ii6_application :
    ∃ R S T X Y : Fig ℂ,
      RectOn R 0 3 3 2 ∧ SqOn S 1 2 ∧ SqOn T 1 3 ∧ RectOn X 1 2 2 3 ∧ SqOn Y 2 3 ∧
      (SumOf T [Y, X, X, S] ∧ SumOf R [Y, X, X] ∧ SumOf T [R, S]) := by
  have hC : Bisects (1 : ℂ) 0 2 := ⟨by btw_param (1 / 2 : ℝ), by seg_cong⟩
  have hD : ComposedOf (0 : ℂ) 3 2 := show Btw (0 : ℂ) 2 3 by btw_param (2 / 3 : ℝ)
  obtain ⟨R, hR⟩ := exists_rectOn (show (0 : ℂ) ≠ 3 by ne_pt) (show (3 : ℂ) ≠ 2 by ne_pt)
  obtain ⟨S, hS⟩ := exists_sqOn (show (1 : ℂ) ≠ 2 by ne_pt)
  obtain ⟨T, hT⟩ := exists_sqOn (show (1 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨X, hX⟩ := exists_rectOn (show (1 : ℂ) ≠ 2 by ne_pt) (show (2 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨Y, hY⟩ := exists_sqOn (show (2 : ℂ) ≠ 3 by ne_pt)
  exact ⟨R, S, T, X, Y, hR, hS, hT, hX, hY,
    prop_II_6 0 2 1 3 hC hD R hR S hS T hT X hX Y hY⟩

/-- **II.7** at `A = 0`, `C = 1`, `B = 3`, with the three carriers of the third conjunct
constructed: `T` twice the rectangle, `L` the sum of the two squares, `M` the sum of `T`
and the square on `AC`. -/
theorem ii7_application :
    ∃ S₁ S₂ S₃ R X T L M : Fig ℂ,
      SqOn S₁ 0 3 ∧ SqOn S₂ 1 3 ∧ SqOn S₃ 0 1 ∧ RectOn R 0 3 1 3 ∧ RectOn X 0 1 1 3 ∧
      NTimes 2 T R ∧ SumOf L [S₁, S₂] ∧ SumOf M [T, S₃] ∧
      (SumOf S₁ [S₃, X, X, S₂] ∧ SumOf R [X, S₂] ∧
        ∀ T : Fig ℂ, NTimes 2 T R → ∀ L : Fig ℂ, SumOf L [S₁, S₂] →
          ∀ M : Fig ℂ, SumOf M [T, S₃] → FigEq L M) ∧
      FigEq L M := by
  have hC : Btw (0 : ℂ) 1 3 := by btw_param (1 / 3 : ℝ)
  obtain ⟨S₁, hS₁⟩ := exists_sqOn (show (0 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨S₂, hS₂⟩ := exists_sqOn (show (1 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨S₃, hS₃⟩ := exists_sqOn (show (0 : ℂ) ≠ 1 by ne_pt)
  obtain ⟨R, hR⟩ := exists_rectOn (show (0 : ℂ) ≠ 3 by ne_pt) (show (1 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨X, hX⟩ := exists_rectOn (show (0 : ℂ) ≠ 1 by ne_pt) (show (1 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨T, hTm, hT⟩ := carrier_double (measC_rectOn hR)
  obtain ⟨L, -, hL⟩ := carrier₂ (measC_sqOn hS₁) (measC_sqOn hS₂)
  obtain ⟨M, -, hM⟩ := carrier₂ hTm (measC_sqOn hS₃)
  have h := prop_II_7 0 3 1 hC S₁ S₂ S₃ hS₁ hS₂ hS₃ R hR X hX
  exact ⟨S₁, S₂, S₃, R, X, T, L, M, hS₁, hS₂, hS₃, hR, hX, hT, hL, hM, h,
    h.2.2 T hT L hL M hM⟩

/-- **II.8** at `A = 0`, `C = 2`, `B = 3` and the produced point `D = 4` (`BD ≅ BC`), with
the quadruple `K` of the rectangle constructed; the canonical's existence conjunct for the
produced point is carried too. -/
theorem ii8_application :
    (∃ D : ℂ, Btw 0 3 D ∧ SegCong 3 D 3 2) ∧
    ∃ R Q S X Y K : Fig ℂ,
      RectOn R 0 3 3 2 ∧ SqOn Q 0 2 ∧ SqOn S 0 4 ∧ RectOn X 0 2 2 3 ∧ SqOn Y 2 3 ∧
      NTimes 4 K R ∧
      (SumOf S [X, Y, Y, X, Y, Y, Q, X, X] ∧ SumOf R [X, Y] ∧
        ∀ K : Fig ℂ, NTimes 4 K R → SumOf S [K, Q]) ∧
      SumOf S [K, Q] := by
  have hcut : CutInto (0 : ℂ) 3 [2] := ⟨by btw_param (2 / 3 : ℝ), show (2 : ℂ) ≠ 3 by ne_pt⟩
  have hD : Btw (0 : ℂ) 3 4 := by btw_param (3 / 4 : ℝ)
  have hDc : SegCong (3 : ℂ) 4 3 2 := by seg_cong
  obtain ⟨R, hR⟩ := exists_rectOn (show (0 : ℂ) ≠ 3 by ne_pt) (show (3 : ℂ) ≠ 2 by ne_pt)
  obtain ⟨Q, hQ⟩ := exists_sqOn (show (0 : ℂ) ≠ 2 by ne_pt)
  obtain ⟨S, hS⟩ := exists_sqOn (show (0 : ℂ) ≠ 4 by ne_pt)
  obtain ⟨X, hX⟩ := exists_rectOn (show (0 : ℂ) ≠ 2 by ne_pt) (show (2 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨Y, hY⟩ := exists_sqOn (show (2 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨K, -, hK⟩ := carrier_quadruple (measC_rectOn hR)
  have h := prop_II_8 0 3 2 hcut
  have h4 := h.2 4 hD hDc R hR Q hQ S hS X hX Y hY
  exact ⟨h.1, R, Q, S, X, Y, K, hR, hQ, hS, hX, hY, hK, h4, h4.2.2 K hK⟩

/-- **II.9** at `A = 0`, `C = 2`, `B = 4` (bisected at `C`) and `D = 3`, with the three
carriers constructed: `U` the sum of the squares on the unequal pieces, `V` the sum of the
squares on the half and on `CD`, `W` the double of `V`. -/
theorem ii9_application :
    ∃ S₁ S₂ T₁ T₂ U V W : Fig ℂ,
      SqOn S₁ 0 3 ∧ SqOn S₂ 3 4 ∧ SqOn T₁ 0 2 ∧ SqOn T₂ 2 3 ∧
      SumOf U [S₁, S₂] ∧ SumOf V [T₁, T₂] ∧ SumOf W [V, V] ∧ FigEq U W := by
  have hC : Bisects (2 : ℂ) 0 4 := ⟨by btw_param (1 / 2 : ℝ), by seg_cong⟩
  have hD : Btw (0 : ℂ) 3 4 := by btw_param (3 / 4 : ℝ)
  have hDC : (3 : ℂ) ≠ 2 := by ne_pt
  obtain ⟨S₁, hS₁⟩ := exists_sqOn (show (0 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨S₂, hS₂⟩ := exists_sqOn (show (3 : ℂ) ≠ 4 by ne_pt)
  obtain ⟨T₁, hT₁⟩ := exists_sqOn (show (0 : ℂ) ≠ 2 by ne_pt)
  obtain ⟨T₂, hT₂⟩ := exists_sqOn (show (2 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨U, -, hU⟩ := carrier₂ (measC_sqOn hS₁) (measC_sqOn hS₂)
  obtain ⟨V, hVm, hV⟩ := carrier₂ (measC_sqOn hT₁) (measC_sqOn hT₂)
  obtain ⟨W, -, hW⟩ := carrier₂ hVm hVm
  exact ⟨S₁, S₂, T₁, T₂, U, V, W, hS₁, hS₂, hT₁, hT₂, hU, hV, hW,
    prop_II_9 0 4 2 3 hC hD hDC S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV W hW⟩

/-- **II.10** at `A = 0`, `C = 1`, `B = 2` (bisected at `C`) and `D = 3` added
straight-on, with the three carriers constructed. -/
theorem ii10_application :
    ∃ S₁ S₂ T₁ T₂ U V W : Fig ℂ,
      SqOn S₁ 0 3 ∧ SqOn S₂ 3 2 ∧ SqOn T₁ 0 1 ∧ SqOn T₂ 1 3 ∧
      SumOf U [S₁, S₂] ∧ SumOf V [T₁, T₂] ∧ SumOf W [V, V] ∧ FigEq U W := by
  have hC : Bisects (1 : ℂ) 0 2 := ⟨by btw_param (1 / 2 : ℝ), by seg_cong⟩
  have hD : Btw (0 : ℂ) 2 3 := by btw_param (2 / 3 : ℝ)
  obtain ⟨S₁, hS₁⟩ := exists_sqOn (show (0 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨S₂, hS₂⟩ := exists_sqOn (show (3 : ℂ) ≠ 2 by ne_pt)
  obtain ⟨T₁, hT₁⟩ := exists_sqOn (show (0 : ℂ) ≠ 1 by ne_pt)
  obtain ⟨T₂, hT₂⟩ := exists_sqOn (show (1 : ℂ) ≠ 3 by ne_pt)
  obtain ⟨U, -, hU⟩ := carrier₂ (measC_sqOn hS₁) (measC_sqOn hS₂)
  obtain ⟨V, hVm, hV⟩ := carrier₂ (measC_sqOn hT₁) (measC_sqOn hT₂)
  obtain ⟨W, -, hW⟩ := carrier₂ hVm hVm
  exact ⟨S₁, S₂, T₁, T₂, U, V, W, hS₁, hS₂, hT₁, hT₂, hU, hV, hW,
    prop_II_10 0 2 1 3 hC hD S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV W hW⟩

/-- **II.11** on the straight-line `0 → 1`: the section point `H` the canonical produces,
with the rectangle contained by the whole and the lesser piece and the square on the
greater piece constructed on it, and their equality; the canonical's universal clause is
carried too. -/
theorem ii11_application :
    ∃ (H : ℂ) (R S : Fig ℂ),
      Btw 0 H 1 ∧ RectOn R 0 1 1 H ∧ SqOn S 0 H ∧ FigEq R S ∧
      (∀ R S : Fig ℂ, RectOn R 0 1 1 H → SqOn S 0 H → FigEq R S) := by
  obtain ⟨H, hH, hRS⟩ := prop_II_11 (0 : ℂ) 1 (by ne_pt)
  obtain ⟨R, hR⟩ := exists_rectOn (show (0 : ℂ) ≠ 1 by ne_pt) (ne₂₃_of_btw hH).symm
  obtain ⟨S, hS⟩ := exists_sqOn (ne₁₂_of_btw hH)
  exact ⟨H, R, S, hH, hR, hS, hRS R S hR hS, hRS⟩

/-- **II.12** on the triangle `A = 1`, `B = i`, `C = 2`, obtuse at `A`, with the
perpendicular from `B` falling at `D = 0` outside on `CA` produced.  The obtuse angle is
*derived* from the exterior foot (`isObtuse_of_perpFootOutside`), the double `T` of the
rectangle and the sum `Q` of the two squares are constructed, and the three cell squares of
the first conclusion are constructed and the clause instantiated on them. -/
theorem ii12_application :
    ObtuseTriangle (1 : ℂ) I 2 ∧ (∃ D : ℂ, PerpFootOutside 1 2 D I) ∧
    ∃ S S₁ S₂ R T Q S_CD S_AD S_DB : Fig ℂ,
      PerpFootOutside (1 : ℂ) 2 0 I ∧
      SqOn S I 2 ∧ SqOn S₁ I 1 ∧ SqOn S₂ 1 2 ∧ RectOn R 2 1 1 0 ∧ NTimes 2 T R ∧
      SumOf Q [S₁, S₂] ∧ SqOn S_CD 2 0 ∧ SqOn S_AD 1 0 ∧ SqOn S_DB 0 I ∧
      ((∀ S_CD : Fig ℂ, SqOn S_CD 2 0 → ∀ S_AD : Fig ℂ, SqOn S_AD 1 0 →
          ∀ S_DB : Fig ℂ, SqOn S_DB 0 I →
            SumOf S [S_CD, S_DB] ∧ SumOf S_CD [S₂, R, R, S_AD] ∧ SumOf S₁ [S_AD, S_DB]) ∧
        SumOf S [S₁, S₂, T] ∧ ExceedsBy Q T S) ∧
      (SumOf S [S_CD, S_DB] ∧ SumOf S_CD [S₂, R, R, S_AD] ∧ SumOf S₁ [S_AD, S_DB]) := by
  -- the foot: `D = 0` lies on `CA` produced beyond `A`, and `∠BDC` is right
  have hfoot : PerpFootOutside (1 : ℂ) 2 0 I :=
    ⟨by btw_param (1 / 2 : ℝ), by right_angle⟩
  have hT : ObtuseTriangle (1 : ℂ) I 2 := ⟨by not_col, isObtuse_of_perpFootOutside hfoot⟩
  obtain ⟨S, hS⟩ := exists_sqOn (show (I : ℂ) ≠ 2 by ne_pt)
  obtain ⟨S₁, hS₁⟩ := exists_sqOn (show (I : ℂ) ≠ 1 by ne_pt)
  obtain ⟨S₂, hS₂⟩ := exists_sqOn (show (1 : ℂ) ≠ 2 by ne_pt)
  obtain ⟨R, hR⟩ := exists_rectOn (show (2 : ℂ) ≠ 1 by ne_pt) (show (1 : ℂ) ≠ 0 by ne_pt)
  obtain ⟨T, -, hTr⟩ := carrier_double (measC_rectOn hR)
  obtain ⟨Q, -, hQ⟩ := carrier₂ (measC_sqOn hS₁) (measC_sqOn hS₂)
  obtain ⟨S_CD, hS_CD⟩ := exists_sqOn (show (2 : ℂ) ≠ 0 by ne_pt)
  obtain ⟨S_AD, hS_AD⟩ := exists_sqOn (show (1 : ℂ) ≠ 0 by ne_pt)
  obtain ⟨S_DB, hS_DB⟩ := exists_sqOn (show (0 : ℂ) ≠ I by ne_pt)
  have h := prop_II_12 1 I 2 hT
  have hD := h.2 0 hfoot S hS S₁ hS₁ S₂ hS₂ R hR T hTr Q hQ
  exact ⟨hT, h.1, S, S₁, S₂, R, T, Q, S_CD, S_AD, S_DB, hfoot, hS, hS₁, hS₂, hR, hTr, hQ,
    hS_CD, hS_AD, hS_DB, hD, hD.1 S_CD hS_CD S_AD hS_AD S_DB hS_DB⟩

/-- **II.13** on the scalene triangle `A = 1 + 2i`, `B = 0`, `C = 3`, acute at `B` and at
`C`, with the perpendicular from `A` falling at `D = 1` inside `BC`.  Both acute angles are
*derived* from the interior foot (`isAcute_of_perpFootInside`); the double `R₂` of the
rectangle and the sum `L` of the two squares are constructed. -/
theorem ii13_application :
    ¬ Collinear (1 + 2 * I : ℂ) 0 3 ∧ IsAcute (1 + 2 * I : ℂ) 0 3 ∧ IsAcute (1 + 2 * I : ℂ) 3 0 ∧
    (∃ D : ℂ, PerpFootInside (1 + 2 * I) 0 3 D) ∧
    ∃ S₁ S₂ T R R₂ L : Fig ℂ,
      PerpFootInside (1 + 2 * I : ℂ) 0 3 1 ∧
      SqOn S₁ 3 0 ∧ SqOn S₂ 0 (1 + 2 * I) ∧ SqOn T (1 + 2 * I) 3 ∧ RectOn R 3 0 0 1 ∧
      NTimes 2 R₂ R ∧ SumOf L [S₁, S₂] ∧ FallsShortBy L R₂ T := by
  have hfoot : PerpFootInside (1 + 2 * I : ℂ) 0 3 1 :=
    ⟨by btw_param (1 / 3 : ℝ), by right_angle⟩
  have hnc : ¬ Collinear (1 + 2 * I : ℂ) 0 3 := by not_col
  obtain ⟨hB, hC⟩ := isAcute_of_perpFootInside hfoot
  obtain ⟨S₁, hS₁⟩ := exists_sqOn (show (3 : ℂ) ≠ 0 by ne_pt)
  obtain ⟨S₂, hS₂⟩ := exists_sqOn (show (0 : ℂ) ≠ 1 + 2 * I by ne_pt)
  obtain ⟨T, hT⟩ := exists_sqOn (show (1 + 2 * I : ℂ) ≠ 3 by ne_pt)
  obtain ⟨R, hR⟩ := exists_rectOn (show (3 : ℂ) ≠ 0 by ne_pt) (show (0 : ℂ) ≠ 1 by ne_pt)
  obtain ⟨R₂, -, hR₂⟩ := carrier_double (measC_rectOn hR)
  obtain ⟨L, -, hL⟩ := carrier₂ (measC_sqOn hS₁) (measC_sqOn hS₂)
  have h := prop_II_13 (1 + 2 * I) 0 3 hnc hB hC
  exact ⟨hnc, hB, hC, h.1, S₁, S₂, T, R, R₂, L, hfoot, hS₁, hS₂, hT, hR, hR₂, hL,
    h.2 1 hfoot S₁ hS₁ S₂ hS₂ T hT R hR R₂ hR₂ L hL⟩

/-- **II.14** on the scalene triangle `0, 3, 1 + 2i` — a simple rectilinear figure of
positive magnitude: a square equal to it. -/
theorem ii14_application :
    SimpleRectilinearFig ([0, 3, 1 + 2 * I] : Fig ℂ) ∧
    ∃ A B C D : ℂ, Square A B C D ∧ FigEq [A, B, C, D] ([0, 3, 1 + 2 * I] : Fig ℂ) := by
  have hF : SimpleRectilinearFig ([0, 3, 1 + 2 * I] : Fig ℂ) :=
    simpleRectilinearFig_of_convexFig (convexFig_triangle (by not_col))
  exact ⟨hF, prop_II_14 _ hF⟩

/-! ## §3  The packet -/

/-- **All fourteen source-family applications**, in one kernel-checked conjunction. -/
theorem all_fourteen_applications :
    type_of% ii1_application ∧ type_of% ii2_application ∧ type_of% ii3_application ∧
    type_of% ii4_application ∧ type_of% ii5_application ∧ type_of% ii6_application ∧
    type_of% ii7_application ∧ type_of% ii8_application ∧ type_of% ii9_application ∧
    type_of% ii10_application ∧ type_of% ii11_application ∧ type_of% ii12_application ∧
    type_of% ii13_application ∧ type_of% ii14_application :=
  ⟨ii1_application, ii2_application, ii3_application, ii4_application, ii5_application,
   ii6_application, ii7_application, ii8_application, ii9_application, ii10_application,
   ii11_application, ii12_application, ii13_application, ii14_application⟩

/-! ## §4  Audit: only Lean's own three axioms -/

/-- info: 'ElementsModel.BookII.all_fourteen_applications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_fourteen_applications

end ElementsModel.BookII

end
