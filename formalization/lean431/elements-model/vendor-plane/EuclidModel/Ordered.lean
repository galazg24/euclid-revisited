/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : model/EuclidModel/Ordered.lean   (in this repository)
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

import EuclidModel.Neutral
import EuclidModel.Angle

/-!
# Bridges to the Euclid definitions, and the `OrderedPlane` instance

`Euclid.Collinear`, `Euclid.SameSide`, `Euclid.InteriorAngle`, `Euclid.OnRay` are
*definitions* over any `NeutralPlane`; at the instance `instNeutral` they unfold to concrete
statements about `ℂ`, characterised here by cross-product signs and ray parameters.  The
`OrderedPlane` fields (crossbar, angle addition, angle nondegeneracy, segment transfer, ray
invariance of the angle) then follow.
-/

namespace EuclidModel

noncomputable section

open Complex Real InnerProductGeometry
open scoped InnerProductSpace NNReal

/-! ## Collinearity bridge -/

theorem collinear_shift (A B C : ℂ) : cross (B - A) (C - A) = -cross (A - B) (C - B) := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

/-- `Euclid.Collinear` at the model is vanishing of the point-triple determinant. -/
theorem collinear_iff {A B C : ℂ} :
    Euclid.Collinear A B C ↔ cross (B - A) (C - A) = 0 := by
  constructor
  · rintro ⟨⟨s, p, q, hpq, rfl⟩, hA, hB, hC⟩
    obtain ⟨a, ha⟩ := exists_param_of_mem hpq hA
    obtain ⟨b, hb⟩ := exists_param_of_mem hpq hB
    obtain ⟨c, hc⟩ := exists_param_of_mem hpq hC
    subst ha hb hc
    simp only [cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · intro h
    by_cases hAB : A = B
    · subst hAB
      by_cases hAC : A = C
      · subst hAC
        have h1 : A ≠ A + 1 := by
          intro h'
          have := congrArg Complex.re h'
          simp at this
        exact ⟨mkLine A (A + 1) h1, left_mem_affineSpan_pair ℝ A (A + 1),
          left_mem_affineSpan_pair ℝ A (A + 1), left_mem_affineSpan_pair ℝ A (A + 1)⟩
      · exact ⟨mkLine A C hAC, left_mem_affineSpan_pair ℝ A C,
          left_mem_affineSpan_pair ℝ A C, right_mem_affineSpan_pair ℝ A C⟩
    · exact ⟨mkLine A B hAB, left_mem_affineSpan_pair ℝ A B,
        right_mem_affineSpan_pair ℝ A B, (mem_line_iff hAB).mpr h⟩

/-! ## `SameSide` bridge -/

/-- `Euclid.SameSide` on the line through `p, q`, by cross-product signs. -/
theorem sameSide_iff {p q X Y : ℂ} (hpq : p ≠ q) :
    Euclid.SameSide (P := ℂ) (mkLine p q hpq) X Y ↔
      0 < cross (q - p) (X - p) * cross (q - p) (Y - p) := by
  constructor
  · rintro ⟨hX, hY, hsep⟩
    have hsX : cross (q - p) (X - p) ≠ 0 := fun h => hX ((mem_line_iff hpq).mpr h)
    have hsY : cross (q - p) (Y - p) ≠ 0 := fun h => hY ((mem_line_iff hpq).mpr h)
    rcases lt_trichotomy (cross (q - p) (X - p) * cross (q - p) (Y - p)) 0 with h | h | h
    · exfalso
      obtain ⟨Z, hZ1, hZ2⟩ := (sep_iff hpq hsX hsY).mpr h
      exact hsep ⟨Z, hZ1, hZ2⟩
    · exact absurd h (mul_ne_zero hsX hsY)
    · exact h
  · intro h
    have hsX : cross (q - p) (X - p) ≠ 0 := by
      intro h'; rw [h', zero_mul] at h; exact lt_irrefl 0 h
    have hsY : cross (q - p) (Y - p) ≠ 0 := by
      intro h'; rw [h', mul_zero] at h; exact lt_irrefl 0 h
    refine ⟨fun hX => hsX ((mem_line_iff hpq).mp hX),
      fun hY => hsY ((mem_line_iff hpq).mp hY), ?_⟩
    rintro ⟨Z, hZ1, hZ2⟩
    have := (sep_iff hpq hsX hsY).mp ⟨Z, hZ1, hZ2⟩
    linarith

/-! ## Rays -/

/-- A positive multiple of the ray direction lands on the ray. -/
theorem onRay_of_smul {C D X : ℂ} (hD : D ≠ C) {r : ℝ} (hr : 0 < r)
    (h : X - C = r • (D - C)) : Euclid.OnRay C D X := by
  have hDC : D - C ≠ 0 := sub_ne_zero.mpr hD
  have hX : X = C + r • (D - C) := by rw [← h]; ring
  rcases lt_trichotomy r 1 with h1 | h1 | h1
  · -- strictly between C and D
    refine Or.inr (Or.inr (Or.inl ?_))
    show Sbtw ℝ C X D
    rw [sbtw_iff_param]
    exact ⟨Ne.symm hD, r, hr, h1, hX⟩
  · -- X = D
    subst h1
    rw [one_smul] at hX
    refine Or.inr (Or.inl ?_)
    rw [hX]; ring
  · -- D strictly between C and X
    refine Or.inr (Or.inr (Or.inr ?_))
    show Sbtw ℝ C D X
    rw [sbtw_iff_param]
    have hXC : X - C ≠ 0 := by
      rw [h]
      exact smul_ne_zero hr.ne' hDC
    refine ⟨fun he => hXC (by rw [← he]; ring), 1 / r, by positivity,
      (div_lt_one hr).mpr h1, ?_⟩
    rw [h, smul_smul, one_div, inv_mul_cancel₀ hr.ne', one_smul]
    ring

/-- Every point of the ray `A B` has a nonnegative parameter. -/
theorem onRay_param {A B Y : ℂ} (h : Euclid.OnRay A B Y) :
    ∃ s : ℝ, 0 ≤ s ∧ Y = A + s • (B - A) := by
  rcases h with rfl | rfl | hb | hb
  · exact ⟨0, le_refl 0, by simp⟩
  · exact ⟨1, zero_le_one, by rw [one_smul]; ring⟩
  · obtain ⟨-, t, ht0, ht1, hY⟩ := sbtw_iff_param.mp hb
    exact ⟨t, ht0.le, hY⟩
  · obtain ⟨hAY, t, ht0, ht1, hB⟩ := sbtw_iff_param.mp hb
    refine ⟨1 / t, by positivity, ?_⟩
    have h1 : B - A = t • (Y - A) := by rw [hB]; ring
    rw [h1, smul_smul, one_div, inv_mul_cancel₀ ht0.ne', one_smul]
    ring

/-! ## The interior of an angle, resolved -/

/-- Unpacking `Euclid.InteriorAngle A C B D`: the four points are in general position and
`D - C` is a strictly positive combination of `A - C` and `B - C`. -/
theorem interior_decomp {A C B D : ℂ} (h : Euclid.InteriorAngle A C B D) :
    ∃ hAC : A ≠ C, ∃ hBC : B ≠ C,
      cross (A - C) (B - C) ≠ 0 ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ D - C = α • (A - C) + β • (B - C) := by
  obtain ⟨h1, h2⟩ := h
  have hone : ∀ z : ℂ, z ≠ z + 1 := by
    intro z h'
    have := congrArg Complex.re h'
    simp at this
  -- A ≠ C
  have hAC : A ≠ C := by
    intro he
    by_cases hDC : D = C
    · have h3 := (h1 (mkLine C (C + 1) (hone C)) (left_mem_affineSpan_pair ℝ C (C + 1))
        (by rw [he]; exact left_mem_affineSpan_pair ℝ C (C + 1))).1
      exact h3 (by rw [hDC]; exact left_mem_affineSpan_pair ℝ C (C + 1))
    · have h3 := (h1 (mkLine C D (Ne.symm hDC)) (left_mem_affineSpan_pair ℝ C D)
        (by rw [he]; exact left_mem_affineSpan_pair ℝ C D)).1
      exact h3 (right_mem_affineSpan_pair ℝ C D)
  have hBC : B ≠ C := by
    intro he
    by_cases hDC : D = C
    · have h3 := (h2 (mkLine C (C + 1) (hone C)) (left_mem_affineSpan_pair ℝ C (C + 1))
        (by rw [he]; exact left_mem_affineSpan_pair ℝ C (C + 1))).1
      exact h3 (by rw [hDC]; exact left_mem_affineSpan_pair ℝ C (C + 1))
    · have h3 := (h2 (mkLine C D (Ne.symm hDC)) (left_mem_affineSpan_pair ℝ C D)
        (by rw [he]; exact left_mem_affineSpan_pair ℝ C D)).1
      exact h3 (right_mem_affineSpan_pair ℝ C D)
  -- lines CA and CB
  have hCA : C ≠ A := Ne.symm hAC
  have hCB : C ≠ B := Ne.symm hBC
  have hside1 := (sameSide_iff hCA).mp
    (h1 (mkLine C A hCA) (left_mem_affineSpan_pair ℝ C A) (right_mem_affineSpan_pair ℝ C A))
  have hside2 := (sameSide_iff hCB).mp
    (h2 (mkLine C B hCB) (left_mem_affineSpan_pair ℝ C B) (right_mem_affineSpan_pair ℝ C B))
  -- hside1 : 0 < cross (A - C) (D - C) * cross (A - C) (B - C)
  -- hside2 : 0 < cross (B - C) (D - C) * cross (B - C) (A - C)
  set u := A - C
  set v := B - C
  set w := D - C
  have hχ : cross u v ≠ 0 := by
    intro h'
    rw [h', mul_zero] at hside1
    exact lt_irrefl 0 hside1
  refine ⟨hAC, hBC, hχ, cross w v / cross u v, cross u w / cross u v, ?_, ?_, ?_⟩
  · -- α > 0: from hside2, cross v w * cross v u > 0, and cross w v / cross u v = the same ratio
    have h4 : 0 < cross v w * cross v u := hside2
    have h5 : cross w v * cross u v = cross v w * cross v u := by
      rw [cross_swap w v, cross_swap u v]
      ring
    rcases lt_or_gt_of_ne hχ with h6 | h6
    · apply div_pos_of_neg_of_neg _ h6
      nlinarith
    · apply div_pos _ h6
      nlinarith
  · have h4 : 0 < cross u w * cross u v := hside1
    rcases lt_or_gt_of_ne hχ with h6 | h6
    · apply div_pos_of_neg_of_neg _ h6
      nlinarith
    · apply div_pos _ h6
      nlinarith
  · -- Cramer
    have h7 := cramer u v w
    have hgoal : (cross w v / cross u v) • u + (cross u w / cross u v) • v
        = (cross u v)⁻¹ • ((cross w v) • u + (cross u w) • v) := by
      rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    rw [hgoal, ← h7, smul_smul, inv_mul_cancel₀ hχ, one_smul]

/-! ## The `OrderedPlane` instance -/

instance instOrdered : Euclid.OrderedPlane ℂ where
  crossbar {A B C D} h := by
    obtain ⟨hAC, hBC, hχ, α, β, hα, hβ, hdecomp⟩ := interior_decomp h
    have hAB : A ≠ B := by
      intro he
      apply hχ
      rw [he, cross_self]
    have hs : (0 : ℝ) < α + β := by linarith
    -- D ≠ C
    have hDC : D ≠ C := by
      intro he
      have h1 : cross (A - C) (α • (A - C) + β • (B - C)) = β * cross (A - C) (B - C) := by
        rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self]
        ring
      rw [← hdecomp, he, sub_self] at h1
      simp only [cross, Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, sub_zero,
        sub_self] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact hβ.ne' h2
      · exact hχ h2
    refine ⟨A + (β / (α + β)) • (B - A), ?_, ?_⟩
    · -- strictly between A and B
      show Sbtw ℝ A (A + (β / (α + β)) • (B - A)) B
      rw [sbtw_iff_param]
      refine ⟨hAB, β / (α + β), div_pos hβ hs, ?_, rfl⟩
      rw [div_lt_one hs]
      linarith
    · -- on the ray C D
      refine onRay_of_smul hDC (r := 1 / (α + β)) (by positivity) ?_
      rw [hdecomp]
      apply Complex.ext <;>
        simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im] <;>
        field_simp <;> ring
  angle_add {A B C D} h := by
    obtain ⟨hAC, hBC, hχ, α, β, hα, hβ, hdecomp⟩ := interior_decomp h
    have hreal : EuclideanGeometry.angle A C D + EuclideanGeometry.angle D C B
        = EuclideanGeometry.angle A C B := by
      show InnerProductGeometry.angle (A - C) (D - C) + InnerProductGeometry.angle (D - C) (B - C)
          = InnerProductGeometry.angle (A - C) (B - C)
      rw [hdecomp]
      exact angle_add_of_interior hχ hα hβ
    show (EuclideanGeometry.angle A C D).toNNReal + (EuclideanGeometry.angle D C B).toNNReal
        = (EuclideanGeometry.angle A C B).toNNReal
    rw [← Real.toNNReal_add (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_nonneg _ _ _), hreal]
  angle_ne_zero {A B C} h := by
    intro h0
    apply h
    rw [collinear_iff, collinear_shift, neg_eq_zero]
    have h1 : (ang A B C : ℝ≥0) = 0 := h0
    have hreal : EuclideanGeometry.angle A B C = 0 := by
      rw [← ang_coe, h1]
      simp
    have h2 : InnerProductGeometry.angle (A - B) (C - B) = 0 := hreal
    obtain ⟨hne, r, hrpos, heq⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h2
    rw [heq, cross_smul_right, cross_self, mul_zero]
  segment_construction {A B} r hAB hr := by
    have hBA : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
    have hnorm : (0 : ℝ) < ‖B - A‖ := norm_pos_iff.mpr hBA
    have hrne : (show ℝ≥0 from r) ≠ 0 := hr
    have hrpos : (0 : ℝ) < ((show ℝ≥0 from r) : ℝ) := by
      exact_mod_cast pos_of_ne_zero hrne
    set t₀ : ℝ := ((show ℝ≥0 from r) : ℝ) / ‖B - A‖ with ht₀
    have ht₀pos : 0 < t₀ := div_pos hrpos hnorm
    have hdistX : ∀ s : ℝ, 0 ≤ s → (nndist A (A + s • (B - A)) : ℝ) = s * ‖B - A‖ := by
      intro s hs
      rw [coe_nndist, dist_eq_norm]
      have he : A - (A + s • (B - A)) = -(s • (B - A)) := by ring
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    refine ⟨A + t₀ • (B - A), ⟨?_, ?_⟩, ?_⟩
    · exact onRay_of_smul (Ne.symm hAB) ht₀pos (by ring)
    · show nndist A (A + t₀ • (B - A)) = r
      apply NNReal.coe_injective
      rw [hdistX t₀ ht₀pos.le, ht₀]
      field_simp
    · rintro Y honray hdist
      obtain ⟨s, hs0, hsY⟩ := onRay_param honray
      have h1 : (nndist A Y : ℝ) = ((show ℝ≥0 from r) : ℝ) :=
        congrArg NNReal.toReal hdist
      rw [hsY, hdistX s hs0] at h1
      have h3 : s = t₀ := by
        rw [ht₀]
        field_simp
        linarith [h1]
      rw [hsY, h3]
  angle_ray_invariant {A B C C'} h hC'B := by
    have hCB : C ≠ B := by
      intro he
      rw [he] at h
      rcases h with h1 | h1 | h1 | h1
      · exact hC'B h1
      · exact hC'B h1
      · exact (show Sbtw ℝ B C' B from h1).left_ne_right rfl
      · exact (show Sbtw ℝ B B C' from h1).ne_left rfl
    obtain ⟨s, hs0, hsC'⟩ := onRay_param h
    have hspos : 0 < s := by
      rcases hs0.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        apply hC'B
        rw [hsC', ← h']
        simp
    show (EuclideanGeometry.angle A B C').toNNReal = (EuclideanGeometry.angle A B C).toNNReal
    congr 1
    show InnerProductGeometry.angle (A - B) (C' - B) = InnerProductGeometry.angle (A - B) (C - B)
    have he : C' - B = s • (C - B) := by rw [hsC']; ring
    rw [he]
    exact InnerProductGeometry.angle_smul_right_of_pos _ _ hspos

end

end EuclidModel
