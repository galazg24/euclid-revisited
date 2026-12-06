/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : model/EuclidModel/EuclidInstance.lean   (in this repository)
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

import EuclidModel.Congruence

/-!
# The `EuclidPlane` instance: the book's six axioms hold in ℂ

* Axiom 1 (unique line through two points): `line_eq_of_mem`.
* Axiom 2 (lines are metrically infinite): walk `dist A B + 1` along the direction.
* Axiom 4 (all right angles are equal): every `RightValue` is `π/2` (`rightValue_eq`).
* Axiom 5 (parallel postulate): contrapositive — if the lines do not meet their directions
  are proportional (`meet_of_cross_ne`), and then the two interior angles on one side of the
  transversal sum to exactly `π` = two right angles, contradicting the strict inequality.
* Axiom 6: `0, 1, i` are not collinear.
-/

namespace EuclidModel

noncomputable section

open Complex Real
open scoped InnerProductSpace NNReal EuclideanGeometry

/-- Two lines whose directions are independent meet. -/
theorem meet_of_cross_ne {p q p' q' : ℂ} (hpq : p ≠ q) (hpq' : p' ≠ q')
    (h : cross (q - p) (q' - p') ≠ 0) :
    ∃ X : ℂ, X ∈ line[ℝ, p, q] ∧ X ∈ line[ℝ, p', q'] := by
  have hvu : cross (q' - p') (q - p) ≠ 0 := by
    rw [cross_swap]
    exact neg_ne_zero.mpr h
  set s : ℝ := cross (q' - p') (p' - p) / cross (q' - p') (q - p) with hs
  refine ⟨p + s • (q - p), ?_, ?_⟩
  · rw [mem_line_iff hpq]
    have he : p + s • (q - p) - p = s • (q - p) := by ring
    rw [he, cross_smul_right, cross_self, mul_zero]
  · rw [mem_line_iff hpq']
    have he : p + s • (q - p) - p' = (p - p') + s • (q - p) := by ring
    rw [he, cross_add_right, cross_smul_right, hs, div_mul_cancel₀ _ hvu]
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring

/-- Every value of a right angle is `π/2` (as an element of `ℝ≥0`). -/
theorem rightValue_eq {ρ : ℝ≥0} (h : Euclid.RightValue (P := ℂ) ρ) :
    ρ = Real.toNNReal (π / 2) := by
  obtain ⟨A, B, C, ⟨D, hbtw, hangEq⟩, hval⟩ := h
  have hpi : ∠ A B D = π := EuclideanGeometry.angle_eq_pi_iff_sbtw.mpr hbtw
  have hsum := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi C hpi
  have hEq : ∠ A B C = ∠ D B C := ang_eq_iff.mp hangEq
  have h2 : ∠ A B C = π / 2 := by
    rw [EuclideanGeometry.angle_comm C B A, EuclideanGeometry.angle_comm C B D] at hsum
    linarith [hsum, hEq]
  rw [← hval]
  show (∠ A B C).toNNReal = Real.toNNReal (π / 2)
  rw [h2]

/-- The same-side relation for an arbitrary line of the model, by cross-product signs. -/
theorem sameSide_iff' {l : L} {p q X Y : ℂ} (hpq : p ≠ q) (hl : l.1 = line[ℝ, p, q]) :
    Euclid.SameSide (P := ℂ) l X Y ↔
      0 < cross (q - p) (X - p) * cross (q - p) (Y - p) := by
  have hll : l = mkLine p q hpq := Subtype.ext hl
  rw [hll]
  exact sameSide_iff hpq

/-- **The `EuclidPlane` instance over ℂ.** -/
instance instEuclid : Euclid.EuclidPlane ℂ where
  line_through_two_points {A B} hAB := by
    refine ⟨mkLine A B hAB,
      ⟨left_mem_affineSpan_pair ℝ A B, right_mem_affineSpan_pair ℝ A B⟩, ?_⟩
    rintro ⟨s, p, q, hpq, rfl⟩ hAm hBm
    apply Subtype.ext
    show line[ℝ, p, q] = line[ℝ, A, B]
    exact line_eq_of_mem hpq hAB hAm hBm
  line_infinite l A B hA hB := by
    obtain ⟨s, p, q, hpq, rfl⟩ := l
    have hu : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
    have hnorm : (0 : ℝ) < ‖q - p‖ := norm_pos_iff.mpr hu
    have hd0 : (0 : ℝ) ≤ dist A B := dist_nonneg
    set t : ℝ := (dist A B + 1) / ‖q - p‖ with ht
    have htpos : 0 < t := by positivity
    refine ⟨A + t • (q - p), ?_, ?_⟩
    · obtain ⟨a, ha⟩ := exists_param_of_mem hpq hA
      show A + t • (q - p) ∈ line[ℝ, p, q]
      rw [mem_line_iff hpq, ha]
      have he : p + a • (q - p) + t • (q - p) - p = (a + t) • (q - p) := by
        rw [add_smul]; ring
      rw [he, cross_smul_right, cross_self, mul_zero]
    · show nndist A B < nndist A (A + t • (q - p))
      rw [← NNReal.coe_lt_coe, coe_nndist, coe_nndist,
        dist_eq_norm A (A + t • (q - p))]
      have he : A - (A + t • (q - p)) = -(t • (q - p)) := by ring
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, ht]
      rw [div_mul_cancel₀ _ hnorm.ne']
      linarith
  right_angles_equal {A B C A' B' C'} h h' := by
    have h1 : ang A B C = Real.toNNReal (π / 2) :=
      rightValue_eq ⟨A, B, C, h, rfl⟩
    have h2 : ang A' B' C' = Real.toNNReal (π / 2) :=
      rightValue_eq ⟨A', B', C', h', rfl⟩
    show ang A B C = ang A' B' C'
    rw [h1, h2]
  parallel_postulate {g h i p q a b ρ} hρ hpg hpi hqh hqi hpq hag hbh hside hlt := by
    by_contra hnomeet
    -- the transversal is the line through p and q
    obtain ⟨si, pi_, qi_, hpqi, hi⟩ := i
    have hiline : (⟨si, pi_, qi_, hpqi, hi⟩ : L).1 = line[ℝ, p, q] := by
      show si = line[ℝ, p, q]
      rw [hi]
      exact line_eq_of_mem hpqi hpq (hi ▸ hpi) (hi ▸ hqi)
    -- a is off i, so a ≠ p; b ≠ q likewise
    have hside' := (sameSide_iff' hpq hiline).mp hside
    have hsa : cross (q - p) (a - p) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hside'
      exact lt_irrefl 0 hside'
    have hsb : cross (q - p) (b - p) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hside'
      exact lt_irrefl 0 hside'
    have hap : a ≠ p := by
      intro h0
      apply hsa
      rw [h0, sub_self]
      simp [cross]
    have hbq : b ≠ q := by
      intro h0
      apply hsb
      rw [h0]
      simp only [cross, Complex.sub_re, Complex.sub_im]
      ring
    -- g is the line through p and a; h is the line through q and b
    obtain ⟨sg, pg, qg, hpqg, hg⟩ := g
    obtain ⟨sh, ph, qh_, hpqh, hh⟩ := h
    have hgline : sg = line[ℝ, p, a] := by
      rw [hg]
      exact line_eq_of_mem hpqg (Ne.symm hap) (hg ▸ hpg) (hg ▸ hag)
    have hhline : sh = line[ℝ, q, b] := by
      rw [hh]
      exact line_eq_of_mem hpqh (Ne.symm hbq) (hh ▸ hqh) (hh ▸ hbh)
    -- if the directions were independent the lines would meet
    have hcross : cross (a - p) (b - q) = 0 := by
      by_contra hne
      obtain ⟨X, hX1, hX2⟩ := meet_of_cross_ne (Ne.symm hap) (Ne.symm hbq) hne
      exact hnomeet ⟨X, by rw [show Euclid.On X _ ↔ X ∈ sg from Iff.rfl, hgline]; exact hX1,
        by rw [show Euclid.On X _ ↔ X ∈ sh from Iff.rfl, hhline]; exact hX2⟩
    -- so b - q = μ • (a - p) with μ > 0 (same side)
    have hu : a - p ≠ 0 := sub_ne_zero.mpr hap
    obtain ⟨μ, hμ⟩ := exists_smul_of_cross_eq_zero hu hcross
    have hsb' : cross (q - p) (b - p) = μ * cross (q - p) (a - p) := by
      have he : b - p = μ • (a - p) + (q - p) := by
        rw [← hμ]; ring
      rw [he, cross_add_right, cross_smul_right, cross_self, add_zero]
    have hμpos : 0 < μ := by
      rw [hsb'] at hside'
      nlinarith [mul_self_nonneg (cross (q - p) (a - p))]
    -- the two interior angles sum to π
    have hang_b : ∠ b q p = π - ∠ a p q := by
      show InnerProductGeometry.angle (b - q) (p - q) = π - InnerProductGeometry.angle (a - p) (q - p)
      rw [hμ]
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hμpos]
      have he : p - q = -(q - p) := by ring
      rw [he, InnerProductGeometry.angle_neg_right]
    have hsum : ∠ a p q + ∠ b q p = π := by
      rw [hang_b]
      ring
    -- contradiction with the strict inequality
    have hρval : ρ = Real.toNNReal (π / 2) := rightValue_eq hρ
    have e1 : ang a p q + ang b q p = Real.toNNReal π := by
      show (∠ a p q).toNNReal + (∠ b q p).toNNReal = Real.toNNReal π
      rw [← Real.toNNReal_add (EuclideanGeometry.angle_nonneg _ _ _)
        (EuclideanGeometry.angle_nonneg _ _ _), hsum]
    have e2 : ρ + ρ = Real.toNNReal π := by
      rw [hρval, ← Real.toNNReal_add (by positivity) (by positivity)]
      norm_num
    have hlt2 : Real.toNNReal π < Real.toNNReal π := by
      calc Real.toNNReal π = ang a p q + ang b q p := e1.symm
        _ < ρ + ρ := hlt
        _ = Real.toNNReal π := e2
    exact lt_irrefl _ hlt2
  three_noncollinear_points := by
    refine ⟨0, 1, Complex.I, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      simp at this
    · intro h
      have := congrArg Complex.re h
      simp at this
    · intro h
      have := congrArg Complex.im h
      simp at this
    · intro h
      rw [collinear_iff] at h
      simp [cross, Complex.I_re, Complex.I_im] at h

end

end EuclidModel
