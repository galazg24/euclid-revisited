/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : model/EuclidModel/Neutral.lean   (in this repository)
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
import Mathlib.Analysis.InnerProductSpace.Convex
import Euclid.Axioms

/-!
# The `Magnitude` and `NeutralPlane` instances

* `Len ℂ = Ang ℂ = ℝ≥0`.  Lengths are `nndist`.  Angles are the (unoriented, Euclidean)
  `EuclideanGeometry.angle`, clamped into `ℝ≥0` via `Real.toNNReal` — it is always in
  `[0, π]`, so nothing is lost.  `ℝ≥0` gives the *total* addition the abstract magnitude
  algebra demands (audit finding F2: sums of angle magnitudes need not be realised angles).
* `Btw` is Mathlib's strict betweenness `Sbtw ℝ`.
* `On A l` is membership in the underlying affine subspace of the line.
-/

namespace EuclidModel

noncomputable section

open Complex
open scoped NNReal InnerProductSpace

/-- The nonnegative reals are a `Euclid.Magnitude` — with genuinely total addition, as the
abstract algebra of magnitudes demands. -/
instance : Euclid.Magnitude ℝ≥0 :=
  { (inferInstance : Add ℝ≥0), (inferInstance : LT ℝ≥0) with
    zero := 0
    add_assoc := add_assoc
    add_comm := add_comm
    zero_add := zero_add
    lt_trans := fun h h' => lt_trans h h'
    lt_irrefl := lt_irrefl
    lt_trichotomy := lt_trichotomy
    add_lt_add_iff_right := fun _ _ z => add_lt_add_iff_right z
    sub_exists := fun {x y} h => ⟨y - x, by rw [add_comm]; exact tsub_add_cancel_of_le h.le⟩
    zero_lt := fun x h => pos_of_ne_zero h }

/-- The model's angle measure: the Euclidean angle `∠ A B C ∈ [0, π]`, as an element of the
magnitude algebra `ℝ≥0`. -/
def ang (A B C : ℂ) : ℝ≥0 := (EuclideanGeometry.angle A B C).toNNReal

theorem ang_coe (A B C : ℂ) : (ang A B C : ℝ) = EuclideanGeometry.angle A B C :=
  Real.coe_toNNReal _ (EuclideanGeometry.angle_nonneg A B C)

/-- Points with the same parameter along a nonzero direction are equal, and conversely. -/
theorem param_inj {u : ℂ} (hu : u ≠ 0) {p : ℂ} {a b : ℝ} :
    p + a • u = p + b • u ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) • u = 0 := by
      have := congrArg (· - (p + b • u)) h
      simp only [sub_self] at this
      rw [← this, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    rcases smul_eq_zero.mp h1 with h' | h'
    · linarith [sub_eq_zero.mp (by exact_mod_cast h')]
    · exact absurd h' hu
  · rintro rfl; rfl

/-- Strict betweenness of three points laid out along one direction, from the parameters. -/
theorem sbtw_of_param {u : ℂ} (hu : u ≠ 0) (p : ℂ) {a b c : ℝ}
    (h : (a < b ∧ b < c) ∨ (c < b ∧ b < a)) :
    Sbtw ℝ (p + a • u) (p + b • u) (p + c • u) := by
  have hac : a ≠ c := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hca : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
  rw [sbtw_iff_param]
  refine ⟨fun he => hac (param_inj hu |>.mp he), (b - a) / (c - a), ?_, ?_, ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) (by linarith)
    · rw [div_pos_iff]
      right
      constructor <;> linarith
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · have hden : a - c ≠ 0 := by intro h'; exact hca (by linarith)
      have heq : (b - a) / (c - a) = (a - b) / (a - c) := by
        rw [div_eq_div_iff hca hden]
        ring
      rw [heq, div_lt_one (by linarith)]
      linarith
  · have hexp : p + c • u - (p + a • u) = (c - a) • u := by
      rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    rw [hexp, smul_smul, div_mul_cancel₀ _ hca]
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]
    push_cast
    ring

/-- Any point of a line has a parameter along the line's direction. -/
theorem exists_param_of_mem {p q z : ℂ} (hpq : p ≠ q) (hz : z ∈ line[ℝ, p, q]) :
    ∃ t : ℝ, z = p + t • (q - p) := by
  obtain ⟨t, ht⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.mpr (Ne.symm hpq))
    ((mem_line_iff hpq).mp hz)
  exact ⟨t, by rw [← ht]; ring⟩

/-- **The `NeutralPlane` instance over ℂ.** -/
instance instNeutral : Euclid.NeutralPlane ℂ where
  Line := L
  Len := ℝ≥0
  Ang := ℝ≥0
  On A l := A ∈ l.1
  dist A B := nndist A B
  angle := ang
  Btw A B C := Sbtw ℝ A B C
  btw_symm h := h.symm
  btw_ne h := ⟨h.left_ne, h.ne_right, h.left_ne_right⟩
  btw_collinear {A B C} h :=
    ⟨mkLine A C h.left_ne_right, left_mem_affineSpan_pair ℝ A C,
      h.wbtw.mem_affineSpan, right_mem_affineSpan_pair ℝ A C⟩
  btw_extend {A B} h := by
    refine ⟨B + (B - A), ?_⟩
    have hu : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have key := sbtw_of_param hu A (a := 0) (b := 1) (c := 2)
      (Or.inl ⟨zero_lt_one, one_lt_two⟩)
    have e0 : A + (0 : ℝ) • (B - A) = A := by simp
    have e1 : A + (1 : ℝ) • (B - A) = B := by
      rw [Complex.real_smul]; push_cast; ring
    have e2 : A + (2 : ℝ) • (B - A) = B + (B - A) := by
      rw [Complex.real_smul]; push_cast; ring
    rwa [e0, e1, e2] at key
  btw_total {A B C l} hA hB hC hAB hBC hAC := by
    obtain ⟨s, p, q, hpq, rfl⟩ := l
    obtain ⟨a, ha⟩ := exists_param_of_mem hpq hA
    obtain ⟨b, hb⟩ := exists_param_of_mem hpq hB
    obtain ⟨c, hc⟩ := exists_param_of_mem hpq hC
    have hu : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
    subst ha hb hc
    have hab : a ≠ b := fun h => hAB (by rw [h])
    have hbc : b ≠ c := fun h => hBC (by rw [h])
    have hac : a ≠ c := fun h => hAC (by rw [h])
    rcases lt_trichotomy a b with h1 | h1 | h1
    · rcases lt_trichotomy b c with h2 | h2 | h2
      · -- a < b < c : B between A and C
        exact Or.inl (sbtw_of_param hu p (Or.inl ⟨h1, h2⟩))
      · exact absurd h2 hbc
      · -- a < b, c < b
        rcases lt_trichotomy a c with h3 | h3 | h3
        · -- a < c < b : C between A and B
          exact Or.inr (Or.inr (sbtw_of_param hu p (Or.inl ⟨h3, h2⟩)))
        · exact absurd h3 hac
        · -- c < a < b : A between B and C
          exact Or.inr (Or.inl (sbtw_of_param hu p (Or.inr ⟨h3, h1⟩)))
    · exact absurd h1 hab
    · -- b < a
      rcases lt_trichotomy a c with h2 | h2 | h2
      · -- b < a < c : A between B and C
        exact Or.inr (Or.inl (sbtw_of_param hu p (Or.inl ⟨h1, h2⟩)))
      · exact absurd h2 hac
      · -- b < a, c < a
        rcases lt_trichotomy b c with h3 | h3 | h3
        · -- b < c < a : C between A and B
          exact Or.inr (Or.inr (sbtw_of_param hu p (Or.inr ⟨h3, h2⟩)))
        · exact absurd h3 hbc
        · -- c < b < a : B between A and C
          exact Or.inl (sbtw_of_param hu p (Or.inr ⟨h3, h1⟩))
  btw_asymm {A B C} h h' := by
    exact h.left_ne (wbtw_swap_left_iff ℝ (z := C) |>.mp ⟨h.wbtw, h'.wbtw⟩)
  pasch {A B C l} _hnc hA hB hC hX := by
    obtain ⟨s, p, q, hpq, rfl⟩ := l
    have hsA : cross (q - p) (A - p) ≠ 0 := fun h => hA ((mem_line_iff hpq).mpr h)
    have hsB : cross (q - p) (B - p) ≠ 0 := fun h => hB ((mem_line_iff hpq).mpr h)
    have hsC : cross (q - p) (C - p) ≠ 0 := fun h => hC ((mem_line_iff hpq).mpr h)
    have hAB : cross (q - p) (A - p) * cross (q - p) (B - p) < 0 :=
      (sep_iff hpq hsA hsB).mp hX
    by_cases hsame : cross (q - p) (A - p) * cross (q - p) (C - p) < 0
    · exact Or.inl ((sep_iff hpq hsA hsC).mpr hsame)
    · push_neg at hsame
      have hA2 : 0 < cross (q - p) (A - p) * cross (q - p) (A - p) := by
        rcases lt_or_gt_of_ne hsA with h | h <;> nlinarith
      have h4 : cross (q - p) (B - p) * cross (q - p) (C - p) ≤ 0 := by
        nlinarith
      exact Or.inr ((sep_iff hpq hsB hsC).mpr
        (lt_of_le_of_ne h4 (mul_ne_zero hsB hsC)))
  two_sides {l A B C} hA hB hC hAB hAC := by
    obtain ⟨s, p, q, hpq, rfl⟩ := l
    have hsA : cross (q - p) (A - p) ≠ 0 := fun h => hA ((mem_line_iff hpq).mpr h)
    have hsB : cross (q - p) (B - p) ≠ 0 := fun h => hB ((mem_line_iff hpq).mpr h)
    have hsC : cross (q - p) (C - p) ≠ 0 := fun h => hC ((mem_line_iff hpq).mpr h)
    have h1 : cross (q - p) (A - p) * cross (q - p) (B - p) < 0 :=
      (sep_iff hpq hsA hsB).mp hAB
    have h2 : cross (q - p) (A - p) * cross (q - p) (C - p) < 0 :=
      (sep_iff hpq hsA hsC).mp hAC
    intro hBC
    have h3 : cross (q - p) (B - p) * cross (q - p) (C - p) < 0 :=
      (sep_iff hpq hsB hsC).mp hBC
    have hA2 : 0 < cross (q - p) (A - p) * cross (q - p) (A - p) := by
      rcases lt_or_gt_of_ne hsA with h | h <;> nlinarith
    nlinarith [mul_pos_of_neg_of_neg h1 h2]
  angle_symm A B C := by
    unfold ang
    rw [EuclideanGeometry.angle_comm]
  dist_comm A B := nndist_comm A B
  dist_eq_zero_iff A B := nndist_eq_zero
  dist_add {A B C} h := by
    have hd : dist A B + dist B C = dist A C := dist_add_dist_eq_iff.mpr h.wbtw
    have : (nndist A B : ℝ) + (nndist B C : ℝ) = (nndist A C : ℝ) := by
      simpa [coe_nndist] using hd
    exact_mod_cast this

end

end EuclidModel
