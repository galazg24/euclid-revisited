/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : model/EuclidModel/Angle.lean   (in this repository)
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

import EuclidModel.Basic

/-!
# Vector-level angle lemmas over ℂ

The two facts the `OrderedPlane` instance needs beyond Mathlib:

* `sin_angle` — in two dimensions, `sin (angle u v) = |cross u v| / (‖u‖‖v‖)`;
* `angle_add_of_interior` — **angle additivity at a vertex**: if `w = α•u + β•v` with
  `α, β > 0` and `u, v` independent, then `angle u w + angle w v = angle u v`.

The additivity proof is the cos/sin-addition argument: the candidate sum has the right
cosine (by Binet–Cauchy) and positive sine (by `⟨w, αu + βv⟩ = ‖w‖²`), hence lies in
`(0, π)` where `arccos ∘ cos = id`.
-/

namespace EuclidModel

noncomputable section

open Complex Real InnerProductGeometry
open scoped InnerProductSpace

/-- In two dimensions the sine of the unoriented angle is `|cross| / (‖u‖‖v‖)`. -/
theorem sin_angle {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (angle u v) = |cross u v| / (‖u‖ * ‖v‖) := by
  have hnu : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
  rw [angle, Real.sin_arccos]
  have h1 : 1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ 2 = (|cross u v| / (‖u‖ * ‖v‖)) ^ 2 := by
    rw [div_pow, div_pow, sq_abs]
    rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), one_mul]
    have := lagrange u v
    nlinarith [this]
  rw [h1, Real.sqrt_sq (by positivity)]

/-- **Angle additivity at a vertex** (vector form): a direction strictly inside the angle
spanned by `u` and `v` splits it additively. -/
theorem angle_add_of_interior {u v : ℂ} (hχ : cross u v ≠ 0) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    angle u (α • u + β • v) + angle (α • u + β • v) v = angle u v := by
  set w : ℂ := α • u + β • v with hw
  have hu : u ≠ 0 := by rintro rfl; simp [cross] at hχ
  have hv : v ≠ 0 := by rintro rfl; simp [cross] at hχ
  have hcuw : cross u w = β * cross u v := by
    simp only [hw, cross, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcwv : cross w v = α * cross u v := by
    simp only [hw, cross, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hwne : w ≠ 0 := by
    intro h
    have h2 : cross u w = 0 := by rw [h]; simp [cross]
    rw [hcuw] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hβ.ne' h3
    · exact hχ h3
  have hnu : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
  have hnw : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hwne
  have h10 : 0 ≤ angle u w := angle_nonneg u w
  have h1π : angle u w ≤ π := angle_le_pi u w
  have h20 : 0 ≤ angle w v := angle_nonneg w v
  have h2π : angle w v ≤ π := angle_le_pi w v
  have hsin1 : Real.sin (angle u w) = |cross u w| / (‖u‖ * ‖w‖) := sin_angle hu hwne
  have hsin2 : Real.sin (angle w v) = |cross w v| / (‖w‖ * ‖v‖) := sin_angle hwne hv
  have hcos1 : Real.cos (angle u w) = ⟪u, w⟫_ℝ / (‖u‖ * ‖w‖) := cos_angle u w
  have hcos2 : Real.cos (angle w v) = ⟪w, v⟫_ℝ / (‖w‖ * ‖v‖) := cos_angle w v
  have hww : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  -- Binet–Cauchy at (u, w, w, v)
  have hBC : cross u w * cross w v = ⟪u, w⟫_ℝ * ⟪w, v⟫_ℝ - ⟪u, v⟫_ℝ * ‖w‖ ^ 2 := by
    have h := cross_mul_cross u w w v
    rw [hww] at h
    linarith [h]
  -- the two cross products have the same sign, so |·|·|·| is the plain product
  have habs : |cross u w| * |cross w v| = cross u w * cross w v := by
    rw [← abs_mul, abs_of_pos]
    rw [hcuw, hcwv]
    have : β * cross u v * (α * cross u v) = α * β * (cross u v * cross u v) := by ring
    rw [this]
    have hχ2 : 0 < cross u v * cross u v := mul_self_pos.mpr hχ
    positivity
  -- ⟨w, w⟩ resolved along the decomposition
  have hkey : α * ⟪u, w⟫_ℝ + β * ⟪w, v⟫_ℝ = ‖w‖ ^ 2 := by
    rw [← hww]
    simp only [hw, real_inner_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have habs1 : |cross u w| = β * |cross u v| := by rw [hcuw, abs_mul, abs_of_pos hβ]
  have habs2 : |cross w v| = α * |cross u v| := by rw [hcwv, abs_mul, abs_of_pos hα]
  -- cosine of the candidate sum
  have hcos_sum : Real.cos (angle u w + angle w v) = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by
    rw [Real.cos_add, hcos1, hcos2, hsin1, hsin2]
    rw [div_mul_div_comm, div_mul_div_comm]
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [habs]
    rw [hBC]
    ring
  -- sine of the candidate sum is positive
  have hsin_sum : 0 < Real.sin (angle u w + angle w v) := by
    rw [Real.sin_add, hsin1, hsin2, hcos1, hcos2, habs1, habs2]
    have hnum : β * |cross u v| / (‖u‖ * ‖w‖) * (⟪w, v⟫_ℝ / (‖w‖ * ‖v‖)) +
        ⟪u, w⟫_ℝ / (‖u‖ * ‖w‖) * (α * |cross u v| / (‖w‖ * ‖v‖)) =
        |cross u v| * ‖w‖ ^ 2 / (‖u‖ * ‖w‖ * (‖w‖ * ‖v‖)) := by
      rw [div_mul_div_comm, div_mul_div_comm]
      rw [← add_div]
      congr 1
      rw [← hkey]
      ring
    rw [hnum]
    have hχabs : 0 < |cross u v| := abs_pos.mpr hχ
    positivity
  -- hence the candidate sum lies in (0, π)
  have hsum_lt : angle u w + angle w v < π := by
    by_contra hge
    push_neg at hge
    have h2π : angle u w + angle w v ≤ 2 * π := by linarith [Real.pi_pos]
    have hs : Real.sin (angle u w + angle w v) ≤ 0 := by
      have h' := Real.sin_nonneg_of_nonneg_of_le_pi
        (x := angle u w + angle w v - π) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h'
      linarith
    linarith
  have hsum_pos : 0 < angle u w + angle w v := by
    rcases (add_nonneg h10 h20).lt_or_eq with h | h
    · exact h
    · rw [← h] at hsin_sum
      simp at hsin_sum
  -- conclude by arccos ∘ cos = id on [0, π]
  have : angle u v = angle u w + angle w v := by
    rw [angle, ← hcos_sum, Real.arccos_cos hsum_pos.le hsum_lt.le]
  linarith

end

end EuclidModel
