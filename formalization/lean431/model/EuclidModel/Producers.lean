import EuclidModel.Area
import Euclid.Pythagoras

/-!
# The proposed area axioms hold in the model

`lean/Euclid/Pythagoras.lean` carries five named `Prop`s as **proposed axioms** — the four
`Divides` producers and `NondegenerateAreas` — each consumed as an explicit hypothesis and
never asserted.  This file proves **all five hold in the model** (with `Divides` read as
area additivity, see `EuclidModel/Area.lean`), which is the strongest available evidence
that adopting them as axioms is safe.

The workhorse is `parallelogram_vec`: in the model a parallelogram `ABCD` satisfies the
vector identity `C = B + D − A` (derived from the *incidence* definition of parallelism via
`meet_of_cross_ne`), after which every decomposition identity is shoelace algebra with
nonnegative coefficients on a common orientation `χ`.
-/

namespace EuclidModel

noncomputable section

open Complex Real
open scoped InnerProductSpace NNReal

/-- In the model, the fourth vertex of a parallelogram is determined:  `C = B + D − A`. -/
theorem parallelogram_vec {A B C D : ℂ} (h : Euclid.Parallelogram A B C D) :
    C = B + D - A := by
  obtain ⟨⟨h12, h13, h14, h23, h24, h34⟩, hp1, hp2⟩ := h
  have hpar1 : Euclid.Parallel (P := ℂ) (mkLine A B h12) (mkLine C D h34) :=
    hp1 (left_mem_affineSpan_pair ℝ A B) (right_mem_affineSpan_pair ℝ A B)
      (left_mem_affineSpan_pair ℝ C D) (right_mem_affineSpan_pair ℝ C D)
  have hpar2 : Euclid.Parallel (P := ℂ) (mkLine A D h14) (mkLine B C h23) :=
    hp2 (left_mem_affineSpan_pair ℝ A D) (right_mem_affineSpan_pair ℝ A D)
      (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C)
  have hc1 : cross (B - A) (D - C) = 0 := by
    by_contra hne
    obtain ⟨X, hX1, hX2⟩ := meet_of_cross_ne h12 h34 hne
    exact hpar1.2 ⟨X, hX1, hX2⟩
  have hc2 : cross (D - A) (C - B) = 0 := by
    by_contra hne
    obtain ⟨X, hX1, hX2⟩ := meet_of_cross_ne h14 h23 hne
    exact hpar2.2 ⟨X, hX1, hX2⟩
  have hu : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have hw : D - A ≠ 0 := sub_ne_zero.mpr (Ne.symm h14)
  obtain ⟨s, hs⟩ := exists_smul_of_cross_eq_zero hu hc1
  obtain ⟨t, ht⟩ := exists_smul_of_cross_eq_zero hw hc2
  by_cases hind : cross (B - A) (D - A) = 0
  · -- A, B, D collinear — then C would be a common point of the "parallel" lines AB and CD
    exfalso
    obtain ⟨k, hk⟩ := exists_smul_of_cross_eq_zero hu hind
    have hCA : C - A = (t * k + 1) • (B - A) := by
      have h1 : C - A = (C - B) + (B - A) := by ring
      rw [h1, ht, hk, smul_smul, add_smul, one_smul]
    have hCab : C ∈ line[ℝ, A, B] := by
      rw [mem_line_iff h12, hCA, cross_smul_right, cross_self, mul_zero]
    exact hpar1.2 ⟨C, hCab, left_mem_affineSpan_pair ℝ C D⟩
  · -- independent directions force the coefficients
    have h1 : t • (D - A) + s • (B - A) = (D - A) - (B - A) := by
      rw [← ht, ← hs]
      ring
    have hkey : (t - 1) • (D - A) = (-(1 + s)) • (B - A) := by
      simp only [Complex.real_smul] at h1 ⊢
      push_cast at h1 ⊢
      linear_combination h1
    have ht1 : t = 1 := by
      have h2 := congrArg (fun z => cross (B - A) z) hkey
      simp only [cross_smul_right] at h2
      rw [cross_self, mul_zero] at h2
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith [sub_eq_zero.mp h3]
      · exact absurd h3 hind
    rw [ht1, one_smul] at ht
    have h4 : C = B + (D - A) := by rw [← ht]; ring
    rw [h4]
    ring

/-! ## Combining shoelace pieces -/

/-- Two pieces carrying nonnegative multiples of a common orientation add up. -/
theorem divides_two_of_coeff {F p₁ p₂ : List ℂ} {χ k₁ k₂ : ℝ}
    (h1 : sarea p₁ = k₁ * χ) (h2 : sarea p₂ = k₂ * χ)
    (hF : sarea F = (k₁ + k₂) * χ) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    Euclid.FigurePlane.Divides (P := ℂ) F [p₁, p₂] := by
  show farea' p₁ + (farea' p₂ + 0) = farea' F
  rw [add_zero, farea', farea', farea', h1, h2, hF]
  rw [← Real.toNNReal_add (by positivity) (by positivity)]
  congr 1
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hk₁, abs_of_nonneg hk₂,
    abs_of_nonneg (show (0:ℝ) ≤ k₁ + k₂ by linarith)]
  ring

/-- Five pieces carrying nonnegative multiples of a common orientation add up. -/
theorem divides_five_of_coeff {F p₁ p₂ p₃ p₄ p₅ : List ℂ} {χ k₁ k₂ k₃ k₄ k₅ : ℝ}
    (h1 : sarea p₁ = k₁ * χ) (h2 : sarea p₂ = k₂ * χ) (h3 : sarea p₃ = k₃ * χ)
    (h4 : sarea p₄ = k₄ * χ) (h5 : sarea p₅ = k₅ * χ)
    (hF : sarea F = (k₁ + k₂ + k₃ + k₄ + k₅) * χ)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃) (hk₄ : 0 ≤ k₄) (hk₅ : 0 ≤ k₅) :
    Euclid.FigurePlane.Divides (P := ℂ) F [p₁, p₂, p₃, p₄, p₅] := by
  show farea' p₁ + (farea' p₂ + (farea' p₃ + (farea' p₄ + (farea' p₅ + 0)))) = farea' F
  rw [add_zero, farea', farea', farea', farea', farea', farea', h1, h2, h3, h4, h5, hF]
  rw [← Real.toNNReal_add (by positivity) (by positivity),
    ← Real.toNNReal_add (by positivity) (by positivity),
    ← Real.toNNReal_add (by positivity) (by positivity),
    ← Real.toNNReal_add (by positivity) (by positivity)]
  congr 1
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hk₁, abs_of_nonneg hk₂, abs_of_nonneg hk₃, abs_of_nonneg hk₄,
    abs_of_nonneg hk₅, abs_of_nonneg (show (0:ℝ) ≤ k₁ + k₂ + k₃ + k₄ + k₅ by linarith)]
  ring

/-! ## Producer (i): the diagonal of a parallelogram -/

theorem model_diagonalDivides : Euclid.DiagonalDivides ℂ := by
  intro A B C D h
  have hvec : C = B + D - A := parallelogram_vec h
  constructor
  · refine divides_two_of_coeff (χ := cross (B - A) (D - A)) (k₁ := 1) (k₂ := 1)
      ?_ ?_ ?_ (by norm_num) (by norm_num)
    · rw [sarea_three, one_mul]
    · rw [sarea_three, hvec]
      simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      ring
    · rw [sarea_four, hvec]
      simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      ring
  · refine divides_two_of_coeff (χ := cross (B - A) (D - A)) (k₁ := 1) (k₂ := 1)
      ?_ ?_ ?_ (by norm_num) (by norm_num)
    · rw [sarea_three, hvec]
      simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      ring
    · rw [sarea_three, hvec]
      simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      ring
    · rw [sarea_four, hvec]
      simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      ring

/-! ## Producer (ii): the flank decomposition -/

theorem model_flankDivides : Euclid.FlankDivides ℂ := by
  intro A B C D E F l lbc h1 h2 hAl hDl hEl hFl hBl hCl hray hEA
  have hv1 : C = B + D - A := parallelogram_vec h1
  have hv2 : C = B + F - E := parallelogram_vec h2
  have hDA : D - A ≠ 0 := sub_ne_zero.mpr (Ne.symm h1.1.2.2.1)
  obtain ⟨e, he0, hE⟩ := onRay_param hray
  have hepos : 0 < e := by
    rcases he0.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      apply hEA
      rw [hE, ← h']
      simp
  have hF : F = A + (e + 1) • (D - A) := by
    have h3 : F = E + (C - B) := by
      rw [hv2]; ring
    have h4 : C - B = D - A := by rw [hv1]; ring
    rw [h3, h4, hE]
    simp only [Complex.real_smul]
    push_cast
    ring
  set χ : ℝ := cross (B - A) (D - A) with hχ
  constructor
  · -- [A,B,C,F] = [A,B,C,D] + [D,C,F]
    refine divides_two_of_coeff (χ := χ) (k₁ := 2) (k₂ := e)
      ?_ ?_ ?_ (by norm_num) hepos.le
    · rw [sarea_four, hv1, hχ]
      simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      ring
    · rw [sarea_three, hv1, hF, hχ]
      simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [sarea_four, hv1, hF, hχ]
      simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  · -- [A,B,C,F] = [A,B,E] + [E,B,C,F]
    refine divides_two_of_coeff (χ := χ) (k₁ := e) (k₂ := 2)
      ?_ ?_ ?_ hepos.le (by norm_num)
    · rw [sarea_three, hE, hχ]
      simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [sarea_four, hv1, hE, hF, hχ]
      simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [sarea_four, hv1, hF, hχ]
      simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring

/-! ## Producer (iii): the corner square -/

theorem model_cornerSquareDivides : Euclid.CornerSquareDivides ℂ := by
  intro O U T V Q R S hsq1 hsq2 hbU hbV
  have hT : T = U + V - O := parallelogram_vec hsq1.1
  have hR : R = Q + S - O := parallelogram_vec hsq2.1
  obtain ⟨hOQ, a, ha0, ha1, hU⟩ := sbtw_iff_param.mp (hbU : Sbtw ℝ O U Q)
  obtain ⟨hOS, b, hb0, hb1, hV⟩ := sbtw_iff_param.mp (hbV : Sbtw ℝ O V S)
  set χ : ℝ := cross (Q - O) (S - O) with hχ
  refine divides_five_of_coeff (χ := χ)
    (k₁ := 2 * a * b) (k₂ := b * (1 - a)) (k₃ := 1 - a) (k₄ := 1 - b) (k₅ := a * (1 - b))
    ?_ ?_ ?_ ?_ ?_ ?_
    (by nlinarith) (by nlinarith) (by linarith) (by linarith) (by nlinarith)
  · rw [sarea_four, hT, hU, hV, hχ]
    simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [sarea_three, hT, hU, hV, hχ]
    simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [sarea_three, hT, hR, hU, hV, hχ]
    simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [sarea_three, hT, hR, hU, hV, hχ]
    simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [sarea_three, hT, hU, hV, hχ]
    simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [sarea_four, hR, hχ]
    simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    ring

/-! ## Producer (iv): the transversal of a square -/

theorem model_squareTransversalDivides : Euclid.SquareTransversalDivides ℂ := by
  intro B D E C M L hsq hbM hbL
  have hE : E = D + C - B := parallelogram_vec hsq.1
  obtain ⟨hBC, m, hm0, hm1, hM⟩ := sbtw_iff_param.mp (hbM : Sbtw ℝ B M C)
  obtain ⟨hDE, l, hl0, hl1, hL⟩ := sbtw_iff_param.mp (hbL : Sbtw ℝ D L E)
  set χ : ℝ := cross (D - B) (C - B) with hχ
  refine divides_two_of_coeff (χ := χ) (k₁ := m + l) (k₂ := 2 - (m + l))
    ?_ ?_ ?_ (by linarith) (by linarith)
  · rw [sarea_four, hM, hL, hE, hχ]
    simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [sarea_four, hM, hL, hE, hχ]
    simp only [cross, Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [sarea_four, hE, hχ]
    simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    ring

/-! ## Proposed axiom (v): nondegenerate areas -/

theorem model_nondegenerateAreas : Euclid.NondegenerateAreas ℂ := by
  intro A B C h
  have hχ : cross (B - A) (C - A) ≠ 0 := (not_collinear_unpack h).2.2.2
  show triA A B C ≠ 0
  rw [triA]
  intro h0
  rw [Real.toNNReal_eq_zero] at h0
  have hpos : 0 < |cross (B - A) (C - A)| / 2 := by positivity
  linarith

end

end EuclidModel
