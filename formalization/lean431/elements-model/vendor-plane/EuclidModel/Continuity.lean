/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : model/EuclidModel/Continuity.lean   (in this repository)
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

import EuclidModel.EuclidInstance
import Mathlib.Topology.Order.IntermediateValue

/-!
# The `ContinuityPlane` instance

* `circle_line_two_points` — a line through an interior point of a circle meets it twice,
  by the intermediate value theorem applied to `t ↦ dist O (X + t•u)` on both sides of `X`.
* `circle_circle_two_points` — two circles in the "one point inside, one point outside"
  configuration meet in two points symmetric about the center line: the classical radical-axis
  construction, done in coordinates (`a = (d² + R² − R'²)/2d`, `h = √(R² − a²)`), with the
  hypotheses supplying exactly `|R − R'| < d < R + R'`.
-/

namespace EuclidModel

noncomputable section

open Complex Real
open scoped InnerProductSpace NNReal

/-- Walking along a line's direction stays on the line. -/
theorem mem_line_add_smul {p q z : ℂ} (hpq : p ≠ q) (hz : z ∈ line[ℝ, p, q]) (t : ℝ) :
    z + t • (q - p) ∈ line[ℝ, p, q] := by
  rw [mem_line_iff hpq] at hz ⊢
  have he : z + t • (q - p) - p = (z - p) + t • (q - p) := by ring
  rw [he, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero]
  exact hz

/-- A distance from a squared-norm identity. -/
theorem dist_of_sq {z w : ℂ} {R : ℝ} (hR : 0 ≤ R) (h : ‖z - w‖ ^ 2 = R ^ 2) :
    dist z w = R := by
  have h1 := Real.sqrt_sq (norm_nonneg (z - w))
  have h2 := Real.sqrt_sq hR
  rw [dist_eq_norm, ← h1, h, h2]

/-- Squared norm of an orthogonal combination `s•u + t•(i·u)`. -/
theorem norm_sq_ortho (s t : ℝ) (u : ℂ) :
    ‖s • u + t • (Complex.I * u)‖ ^ 2 = (s ^ 2 + t ^ 2) * ‖u‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq]
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### Bridging `Euclid.Circle` at the model to real distances -/

theorem mem_dist {K : Euclid.Circle ℂ} {X : ℂ} (h : Euclid.Circle.Mem K X) :
    dist K.center X = NNReal.toReal K.radius := by
  have h1 : nndist K.center X = (K.radius : Euclid.Len ℂ) := h
  rw [← coe_nndist, h1]

theorem mem_of_dist {K : Euclid.Circle ℂ} {X : ℂ}
    (h : dist K.center X = NNReal.toReal K.radius) : Euclid.Circle.Mem K X := by
  show nndist K.center X = _
  apply NNReal.coe_injective
  rw [coe_nndist]
  exact h

theorem inside_dist {K : Euclid.Circle ℂ} {X : ℂ} (h : Euclid.Circle.Inside K X) :
    dist K.center X < NNReal.toReal K.radius := by
  have h1 : nndist K.center X < (show ℝ≥0 from K.radius) := h
  rw [← coe_nndist]
  exact_mod_cast h1

theorem outside_dist {K : Euclid.Circle ℂ} {X : ℂ} (h : Euclid.Circle.Outside K X) :
    NNReal.toReal K.radius < dist K.center X := by
  have h1 : (show ℝ≥0 from K.radius) < nndist K.center X := h
  rw [← coe_nndist]
  exact_mod_cast h1

theorem radius_nonneg (K : Euclid.Circle ℂ) : (0 : ℝ) ≤ NNReal.toReal K.radius :=
  NNReal.coe_nonneg _

set_option maxHeartbeats 1000000 in
/-- **The `ContinuityPlane` instance over ℂ.** -/
instance instContinuity : Euclid.ContinuityPlane ℂ where
  circle_line_two_points K l {X} hX hInside := by
    obtain ⟨s, p, q, hpq, rfl⟩ := l
    set O : ℂ := K.center with hO
    set R : ℝ := NNReal.toReal K.radius with hR
    have hR0 : (0 : ℝ) ≤ R := radius_nonneg K
    have hdX : dist O X < R := inside_dist hInside
    have hu : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
    have hnorm : (0 : ℝ) < ‖q - p‖ := norm_pos_iff.mpr hu
    set f : ℝ → ℝ := fun t => dist O (X + t • (q - p)) with hf
    have hcont : Continuous f := by
      apply Continuous.dist continuous_const
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hf0 : f 0 < R := by
      simp only [hf, zero_smul, add_zero]
      exact hdX
    set T : ℝ := (R + dist O X + 1) / ‖q - p‖ with hT
    have hTpos : 0 < T := by positivity
    have hfar : ∀ t : ℝ, T ≤ |t| → R ≤ f t := by
      intro t ht
      have h1 : dist X (X + t • (q - p)) = |t| * ‖q - p‖ := by
        rw [dist_eq_norm]
        have he : X - (X + t • (q - p)) = -(t • (q - p)) := by ring
        rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
      have h2 : R + dist O X + 1 ≤ |t| * ‖q - p‖ := by
        calc R + dist O X + 1 = ((R + dist O X + 1) / ‖q - p‖) * ‖q - p‖ := by
              field_simp
          _ ≤ |t| * ‖q - p‖ := by
              apply mul_le_mul_of_nonneg_right _ hnorm.le
              rw [← hT]
              exact ht
      have h3 : dist X (X + t • (q - p)) ≤ dist X O + f t := dist_triangle _ _ _
      rw [h1, dist_comm X O] at h3
      linarith
    -- right crossing
    have hsub2 : Set.Icc (f 0) (f T) ⊆ f '' Set.Icc 0 T :=
      intermediate_value_Icc hTpos.le hcont.continuousOn
    obtain ⟨t₂, ht₂mem, ht₂⟩ := hsub2 ⟨hf0.le, hfar T (by rw [abs_of_pos hTpos])⟩
    -- left crossing
    have hsub1 : Set.Icc (f 0) (f (-T)) ⊆ f '' Set.Icc (-T) 0 :=
      intermediate_value_Icc' (by linarith) hcont.continuousOn
    obtain ⟨t₁, ht₁mem, ht₁⟩ := hsub1 ⟨hf0.le, hfar (-T) (by rw [abs_neg, abs_of_pos hTpos])⟩
    have ht₁ne : t₁ ≠ 0 := by
      intro h0
      rw [h0] at ht₁
      rw [ht₁] at hf0
      exact lt_irrefl R hf0
    have ht₂ne : t₂ ≠ 0 := by
      intro h0
      rw [h0] at ht₂
      rw [ht₂] at hf0
      exact lt_irrefl R hf0
    have ht₁neg : t₁ < 0 := lt_of_le_of_ne ht₁mem.2 ht₁ne
    have ht₂pos : 0 < t₂ := lt_of_le_of_ne ht₂mem.1 (Ne.symm ht₂ne)
    refine ⟨X + t₁ • (q - p), X + t₂ • (q - p),
      mem_line_add_smul hpq hX t₁, mem_line_add_smul hpq hX t₂,
      mem_of_dist ht₁, mem_of_dist ht₂, ?_⟩
    -- betweenness: X sits strictly between the two crossings
    show Sbtw ℝ (X + t₁ • (q - p)) X (X + t₂ • (q - p))
    rw [sbtw_iff_param]
    have hne : X + t₁ • (q - p) ≠ X + t₂ • (q - p) := by
      intro he
      have := (param_inj hu (p := X)).mp he
      linarith
    refine ⟨hne, (-t₁) / (t₂ - t₁), div_pos (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · have he : X + t₂ • (q - p) - (X + t₁ • (q - p)) = (t₂ - t₁) • (q - p) := by
        rw [sub_smul]; ring
      rw [he, smul_smul, div_mul_cancel₀ _ (by linarith : t₂ - t₁ ≠ 0)]
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      ring
  circle_circle_two_points K K' l hOl hO'l hin hout := by
    obtain ⟨sl, p, q, hpq, rfl⟩ := l
    set O : ℂ := K.center with hOdef
    set O' : ℂ := K'.center with hO'def
    set R : ℝ := NNReal.toReal K.radius with hRdef
    set R' : ℝ := NNReal.toReal K'.radius with hR'def
    have hR0 : (0 : ℝ) ≤ R := radius_nonneg K
    have hR'0 : (0 : ℝ) ≤ R' := radius_nonneg K'
    obtain ⟨X, hXmem, hXin⟩ := hin
    obtain ⟨Y, hYmem, hYout⟩ := hout
    have hXd : dist O' X = R' := mem_dist hXmem
    have hXO : dist O X < R := inside_dist hXin
    have hYd : dist O' Y = R' := mem_dist hYmem
    have hYO : R < dist O Y := outside_dist hYout
    set d : ℝ := dist O O' with hd
    -- the three strict inequalities
    have hlt1 : d < R + R' := by
      have h1 : dist O O' ≤ dist O X + dist O' X := by
        rw [dist_comm O' X]
        exact dist_triangle O X O'
      rw [hd, hXd] at *
      linarith [h1, hXO, hXd]
    have hlt2 : R' - R < d := by
      have h1 : dist O' X ≤ d + dist O X := by
        rw [hd, dist_comm O O']
        exact dist_triangle O' O X
      rw [hXd] at h1
      linarith [hXO]
    have hlt3 : R - R' < d := by
      have h1 : dist O Y ≤ d + R' := by
        rw [hd, ← hYd]
        exact dist_triangle O O' Y
      linarith [hYO]
    have hdpos : 0 < d := by
      rcases eq_or_lt_of_le (hd ▸ dist_nonneg : (0 : ℝ) ≤ d) with h | h
      · exfalso
        rw [← h] at hlt2 hlt3
        linarith
      · exact h
    have hOO' : O ≠ O' := by
      intro he
      rw [hd, he, dist_self] at hdpos
      exact lt_irrefl 0 hdpos
    set u : ℂ := O' - O with hu
    have hud : ‖u‖ = d := by rw [hu, hd, dist_eq_norm, norm_sub_rev]
    have hune : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hOO')
    set a : ℝ := (d ^ 2 + R ^ 2 - R' ^ 2) / (2 * d) with ha
    have h2ad : 2 * a * d = d ^ 2 + R ^ 2 - R' ^ 2 := by
      rw [ha]
      field_simp
    have hh2pos : 0 < R ^ 2 - a ^ 2 := by
      have h4d : (0 : ℝ) < 4 * d ^ 2 := by positivity
      have key : (R ^ 2 - a ^ 2) * (4 * d ^ 2)
          = ((R + R') ^ 2 - d ^ 2) * (d ^ 2 - (R - R') ^ 2) := by
        rw [ha]
        field_simp
        ring
      have hpos1 : 0 < (R + R') ^ 2 - d ^ 2 := by nlinarith
      have hpos2 : 0 < d ^ 2 - (R - R') ^ 2 := by nlinarith
      nlinarith [key, mul_pos hpos1 hpos2, h4d]
    set hgt : ℝ := Real.sqrt (R ^ 2 - a ^ 2) with hhgt
    have hgtpos : 0 < hgt := Real.sqrt_pos.mpr hh2pos
    have hgtsq : hgt ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt hh2pos.le
    -- the two intersection points and the axis point
    set Z : ℂ := O + (a / d) • u + (hgt / d) • (Complex.I * u) with hZ
    set W : ℂ := O + (a / d) • u - (hgt / d) • (Complex.I * u) with hW
    set Q : ℂ := O + (a / d) • u with hQ
    -- distances to O
    have hZO : ‖Z - O‖ ^ 2 = R ^ 2 := by
      have he : Z - O = (a / d) • u + (hgt / d) • (Complex.I * u) := by rw [hZ]; ring
      rw [he, norm_sq_ortho, hud]
      have hgoal : ((a / d) ^ 2 + (hgt / d) ^ 2) * d ^ 2 = a ^ 2 + hgt ^ 2 := by
        field_simp
      rw [hgoal]
      nlinarith [hgtsq]
    have hWO : ‖W - O‖ ^ 2 = R ^ 2 := by
      have he : W - O = (a / d) • u + (-(hgt / d)) • (Complex.I * u) := by
        rw [hW, neg_smul]; ring
      rw [he, norm_sq_ortho, hud]
      have hgoal : ((a / d) ^ 2 + (-(hgt / d)) ^ 2) * d ^ 2 = a ^ 2 + hgt ^ 2 := by
        field_simp
      rw [hgoal]
      nlinarith [hgtsq]
    -- distances to O'
    have hZO' : ‖Z - O'‖ ^ 2 = R' ^ 2 := by
      have he : Z - O' = ((a - d) / d) • u + (hgt / d) • (Complex.I * u) := by
        rw [hZ, sub_div, div_self hdpos.ne', sub_smul, one_smul, hu]
        ring
      rw [he, norm_sq_ortho, hud]
      have hgoal : (((a - d) / d) ^ 2 + (hgt / d) ^ 2) * d ^ 2
          = (a - d) ^ 2 + hgt ^ 2 := by
        field_simp
      rw [hgoal]
      nlinarith [hgtsq, h2ad]
    have hWO' : ‖W - O'‖ ^ 2 = R' ^ 2 := by
      have he : W - O' = ((a - d) / d) • u + (-(hgt / d)) • (Complex.I * u) := by
        rw [hW, sub_div, div_self hdpos.ne', sub_smul, one_smul, hu, neg_smul]
        ring
      rw [he, norm_sq_ortho, hud]
      have hgoal : (((a - d) / d) ^ 2 + (-(hgt / d)) ^ 2) * d ^ 2
          = (a - d) ^ 2 + hgt ^ 2 := by
        field_simp
      rw [hgoal]
      nlinarith [hgtsq, h2ad]
    -- membership in the line through the centers: l.1 = line[O, O']
    have hlOO' : line[ℝ, p, q] = line[ℝ, O, O'] :=
      line_eq_of_mem hpq hOO' hOl hO'l
    have hcrossI : cross u (Complex.I * u) = ‖u‖ ^ 2 := by
      rw [norm_sq_eq]
      simp only [cross, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    have hoffline : ∀ t : ℝ, t ≠ 0 →
        O + (a / d) • u + t • (Complex.I * u) ∉ line[ℝ, p, q] := by
      intro t ht hmem
      rw [hlOO', mem_line_iff hOO'] at hmem
      have he : O + (a / d) • u + t • (Complex.I * u) - O
          = (a / d) • u + t • (Complex.I * u) := by ring
      rw [he, ← hu, cross_add_right, cross_smul_right, cross_self, cross_smul_right,
        hcrossI] at hmem
      simp only [mul_zero, zero_add] at hmem
      rcases mul_eq_zero.mp hmem with h0 | h0
      · exact ht h0
      · rw [hud] at h0
        exact (by positivity : (0 : ℝ) < d ^ 2).ne' h0
    have hWform : W = O + (a / d) • u + (-(hgt / d)) • (Complex.I * u) := by
      rw [hW, neg_smul]; ring
    have hWoff : W ∉ line[ℝ, p, q] := by
      rw [hWform]
      have hne : -(hgt / d) ≠ 0 := by
        rw [neg_ne_zero]
        positivity
      exact hoffline _ hne
    refine ⟨Z, W, Q,
      mem_of_dist (dist_of_sq hR0 (by rw [norm_sub_rev]; exact hZO)),
      mem_of_dist (dist_of_sq hR'0 (by rw [norm_sub_rev]; exact hZO')),
      mem_of_dist (dist_of_sq hR0 (by rw [norm_sub_rev]; exact hWO)),
      mem_of_dist (dist_of_sq hR'0 (by rw [norm_sub_rev]; exact hWO')),
      hoffline (hgt / d) (by positivity), hWoff, ?_, ?_⟩
    · show Q ∈ line[ℝ, p, q]
      rw [hlOO', mem_line_iff hOO']
      have he : Q - O = (a / d) • u := by rw [hQ]; ring
      rw [he, ← hu, cross_smul_right, cross_self, mul_zero]
    · show Sbtw ℝ Z Q W
      rw [sbtw_iff_param]
      have hIu : Complex.I * u ≠ 0 := mul_ne_zero Complex.I_ne_zero hune
      have hZW : Z ≠ W := by
        intro he
        have h0 : (2 * (hgt / d)) • (Complex.I * u) = 0 := by
          have h1 := congrArg (· - W) he
          simp only [sub_self] at h1
          rw [← h1, hZ, hW]
          simp only [Complex.real_smul]
          push_cast
          ring
        rcases smul_eq_zero.mp h0 with h1 | h1
        · exact (by positivity : (0 : ℝ) < 2 * (hgt / d)).ne' h1
        · exact hIu h1
      refine ⟨hZW, 1 / 2, by norm_num, by norm_num, ?_⟩
      rw [hZ, hW, hQ]
      simp only [Complex.real_smul]
      push_cast
      ring

end

end EuclidModel
