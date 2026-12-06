/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : model/EuclidModel/Basic.lean   (in this repository)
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

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Side
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Core toolkit for the concrete model over ℂ

The model plane is `ℂ` — a genuine two-dimensional real inner product space with the
Euclidean metric (`dist z w = ‖z - w‖`), chosen over `EuclideanSpace ℝ (Fin 2)` because its
coordinate API (`re`/`im`, `Complex.ext_iff`) turns every linear-algebra side condition into
a `ring`/`nlinarith` goal.

This file sets up:
* the 2-D cross product `cross` and its algebra (Cramer, Lagrange, Binet–Cauchy);
* lines as affine spans of point pairs (`IsLine`, the subtype `L`);
* the cross-product characterisations of membership (`mem_line_iff`), of line uniqueness
  (`line_eq_of_mem`) and of strict separation (`sep_iff`);
* the parametric characterisations of `Wbtw`/`Sbtw`.

Everything downstream (the actual `Euclid.*` instances) reduces to these.
-/

namespace EuclidModel

noncomputable section

open Complex
open scoped InnerProductSpace

/-- The 2-D cross product (twice the signed area of the triangle `0 u v`). -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem cross_swap (u v : ℂ) : cross u v = -cross v u := by
  simp [cross]; ring

@[simp] theorem cross_self (u : ℂ) : cross u u = 0 := by simp [cross]; ring

theorem cross_smul_right (t : ℝ) (u v : ℂ) : cross u (t • v) = t * cross u v := by
  simp [cross, Complex.real_smul, Complex.mul_re, Complex.mul_im]; ring

theorem cross_smul_left (t : ℝ) (u v : ℂ) : cross (t • u) v = t * cross u v := by
  simp [cross, Complex.real_smul, Complex.mul_re, Complex.mul_im]; ring

theorem cross_add_right (u v w : ℂ) : cross u (v + w) = cross u v + cross u w := by
  simp [cross]; ring

theorem cross_sub_right (u v w : ℂ) : cross u (v - w) = cross u v - cross u w := by
  simp [cross]; ring

/-- The real inner product of two complex numbers, in coordinates. -/
theorem real_inner_eq (u v : ℂ) : ⟪u, v⟫_ℝ = u.re * v.re + u.im * v.im := by
  rw [Complex.inner]
  simp [Complex.mul_re]
  ring

/-- Norm squared in coordinates. -/
theorem norm_sq_eq (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- **Lagrange's identity** in two dimensions. -/
theorem lagrange (u v : ℂ) : ⟪u, v⟫_ℝ ^ 2 + cross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [real_inner_eq, norm_sq_eq, norm_sq_eq, cross]; ring

/-- **Binet–Cauchy** in two dimensions: a product of two cross products is a polynomial in
inner products.  This is what makes `|signed area|` a function of the metric alone. -/
theorem cross_mul_cross (a b c d : ℂ) :
    cross a b * cross c d = ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ := by
  rw [cross, cross, real_inner_eq, real_inner_eq, real_inner_eq, real_inner_eq]; ring

/-- Cramer's rule, multiplication form: resolving `w` along two independent vectors. -/
theorem cramer (u v w : ℂ) :
    (cross u v) • w = (cross w v) • u + (cross u w) • v := by
  apply Complex.ext <;>
    simp [cross, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

/-- A vector with vanishing cross product against a nonzero vector is a real multiple of it. -/
theorem exists_smul_of_cross_eq_zero {u w : ℂ} (hu : u ≠ 0) (h : cross u w = 0) :
    ∃ t : ℝ, w = t • u := by
  simp only [cross] at h
  by_cases hre : u.re = 0
  · have him : u.im ≠ 0 := fun h' => hu (Complex.ext hre h')
    have hwre : w.re = 0 := by
      rw [hre] at h
      simp only [zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h him
      · exact h
    refine ⟨w.im / u.im, ?_⟩
    apply Complex.ext
    · simp [Complex.real_smul, Complex.mul_re, hre, hwre]
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp
      ring
  · refine ⟨w.re / u.re, ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      field_simp
      ring
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp
      nlinarith [h]

/-! ## Betweenness, parametrically -/

theorem wbtw_iff_param {a b c : ℂ} :
    Wbtw ℝ a b c ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ b = a + t • (c - a) := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t, ht0, ht1, ?_⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    ring
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    ring

theorem sbtw_iff_param {a b c : ℂ} :
    Sbtw ℝ a b c ↔ a ≠ c ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ b = a + t • (c - a) := by
  constructor
  · rintro ⟨hw, hba, hbc⟩
    obtain ⟨t, ht0, ht1, rfl⟩ := wbtw_iff_param.mp hw
    have hac : a ≠ c := by
      rintro rfl
      simp at hba
    refine ⟨hac, t, ?_, ?_, rfl⟩
    · rcases ht0.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [← h]; simp) hba
    · rcases ht1.lt_or_eq with h | h
      · exact h
      · refine absurd ?_ hbc
        rw [h, one_smul]
        ring
  · rintro ⟨hac, t, ht0, ht1, rfl⟩
    have hca : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
    refine ⟨wbtw_iff_param.mpr ⟨t, ht0.le, ht1.le, rfl⟩, ?_, ?_⟩
    · intro h
      have h0 : t • (c - a) = 0 := by
        have h1 := congrArg (· - a) h
        simpa using h1
      rcases smul_eq_zero.mp h0 with h' | h'
      · exact ht0.ne' h'
      · exact hca h'
    · intro h
      have h0 : (t - 1) • (c - a) = 0 := by
        have h1 := congrArg (· - c) h
        simp only [sub_self] at h1
        rw [← h1]
        simp only [Complex.real_smul]
        push_cast
        ring
      rcases smul_eq_zero.mp h0 with h' | h'
      · exact (sub_ne_zero.mpr ht1.ne) h'
      · exact hca h'

/-! ## Lines -/

/-- The property of being a genuine line: the affine span of two distinct points. -/
def IsLine (s : AffineSubspace ℝ ℂ) : Prop := ∃ p q : ℂ, p ≠ q ∧ s = line[ℝ, p, q]

/-- The type of lines of the model. -/
def L : Type := {s : AffineSubspace ℝ ℂ // IsLine s}

/-- The line through two distinct points, as an element of `L`. -/
def mkLine (p q : ℂ) (h : p ≠ q) : L := ⟨line[ℝ, p, q], p, q, h, rfl⟩

/-- Membership in a line, by the cross product. -/
theorem mem_line_iff {p q z : ℂ} (hpq : p ≠ q) :
    z ∈ line[ℝ, p, q] ↔ cross (q - p) (z - p) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, cross, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · intro h
    have hu : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
    obtain ⟨t, ht⟩ := exists_smul_of_cross_eq_zero hu h
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← ht]
    ring

/-- Two distinct points lie on a unique line: any line through both equals their span. -/
theorem line_eq_of_mem {p q A B : ℂ} (hpq : p ≠ q) (hAB : A ≠ B)
    (hA : A ∈ line[ℝ, p, q]) (hB : B ∈ line[ℝ, p, q]) :
    line[ℝ, p, q] = line[ℝ, A, B] := by
  have hu : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  obtain ⟨a, ha⟩ := exists_smul_of_cross_eq_zero hu ((mem_line_iff hpq).mp hA)
  obtain ⟨b, hb⟩ := exists_smul_of_cross_eq_zero hu ((mem_line_iff hpq).mp hB)
  have hba : b - a ≠ 0 := by
    intro h
    apply hAB
    have hab : b = a := sub_eq_zero.mp h
    have h2 : A - p = B - p := by rw [ha, hb, hab]
    exact (sub_left_inj.mp h2)
  ext z
  rw [mem_line_iff hpq, mem_line_iff hAB]
  have hBA : B - A = (b - a) • (q - p) := by
    have h1 : B - A = (B - p) - (A - p) := by ring
    rw [h1, ha, hb, sub_smul]
  have hzA : z - A = (z - p) - a • (q - p) := by rw [← ha]; ring
  have hkey : cross (B - A) (z - A) = (b - a) * cross (q - p) (z - p) := by
    rw [hBA, hzA, cross_smul_left, cross_sub_right, cross_smul_right, cross_self, mul_zero,
      sub_zero]
  rw [hkey]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hba
    · exact h'

/-- The cross product against a direction is affine along a parametrised segment. -/
theorem cross_affine (u p A B : ℂ) (t : ℝ) :
    cross u (A + t • (B - A) - p) =
      (1 - t) * cross u (A - p) + t * cross u (B - p) := by
  simp only [cross, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Separation by a line, by signs**: for two points strictly off the line `pq`, some point
of the line lies strictly between them iff their cross products against the direction have
opposite signs. -/
theorem sep_iff {p q A B : ℂ} (hpq : p ≠ q)
    (hA : cross (q - p) (A - p) ≠ 0) (hB : cross (q - p) (B - p) ≠ 0) :
    (∃ X, X ∈ line[ℝ, p, q] ∧ Sbtw ℝ A X B) ↔
      cross (q - p) (A - p) * cross (q - p) (B - p) < 0 := by
  set u := q - p with hu
  set sA := cross u (A - p) with hsA
  set sB := cross u (B - p) with hsB
  constructor
  · rintro ⟨X, hXl, hX⟩
    obtain ⟨hABne, t, ht0, ht1, rfl⟩ := sbtw_iff_param.mp hX
    have h0 : (1 - t) * sA + t * sB = 0 := by
      rw [hsA, hsB, hu, ← cross_affine]
      exact (mem_line_iff hpq).mp hXl
    rcases lt_or_gt_of_ne hA with h | h
    · have hBpos : 0 < sB := by nlinarith
      nlinarith
    · have hBneg : sB < 0 := by nlinarith
      nlinarith
  · intro hlt
    have hAB : A ≠ B := by
      rintro rfl
      nlinarith
    have hsub : sA - sB ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h] at hlt
      nlinarith
    set t : ℝ := sA / (sA - sB) with hts
    have hbounds : 0 < t ∧ t < 1 := by
      rcases lt_or_gt_of_ne hA with h | h
      · have hBpos : 0 < sB := by nlinarith
        have hts' : t = (-sA) / (sB - sA) := by
          rw [hts]
          rw [div_eq_div_iff (by intro hc; exact hsub (by linarith)) (by intro hc; exact hsub (by linarith))]
          ring
        constructor
        · rw [hts']
          exact div_pos (by linarith) (by linarith)
        · rw [hts', div_lt_one (by linarith)]
          linarith
      · have hBneg : sB < 0 := by nlinarith
        constructor
        · rw [hts]
          exact div_pos (by linarith) (by linarith)
        · rw [hts, div_lt_one (by linarith)]
          linarith
    refine ⟨A + t • (B - A), ?_, sbtw_iff_param.mpr ⟨hAB, t, hbounds.1, hbounds.2, rfl⟩⟩
    rw [mem_line_iff hpq, ← hu, cross_affine, ← hsA, ← hsB, hts]
    field_simp
    ring

end

end EuclidModel
