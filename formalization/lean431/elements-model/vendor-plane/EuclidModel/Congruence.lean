/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : model/EuclidModel/Congruence.lean   (in this repository)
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

import EuclidModel.Ordered

/-!
# The `CongruencePlane` instance: SAS and SSS from the law of cosines

In the real inner-product plane both congruence axioms are *theorems*: the law of cosines
determines the third side from two sides and the included angle (SAS), and determines every
angle from the three sides (SSS), using that `cos` is injective on `[0, π]`, where the
unoriented angle lives.
-/

namespace EuclidModel

noncomputable section

open Complex Real
open scoped InnerProductSpace NNReal EuclideanGeometry

/-- Unpacking non-collinearity: distinctness and a nonvanishing determinant. -/
theorem not_collinear_unpack {A B C : ℂ} (h : ¬Euclid.Collinear A B C) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ cross (B - A) (C - A) ≠ 0 := by
  have hχ : cross (B - A) (C - A) ≠ 0 := fun h' => h (collinear_iff.mpr h')
  refine ⟨?_, ?_, ?_, hχ⟩
  · intro he
    apply hχ
    rw [← he]
    simp [cross]
  · intro he
    apply hχ
    rw [← he]
    simp [cross]
  · intro he
    apply hχ
    rw [he, cross_self]

/-- Length (`nndist`) equality to real distance equality. -/
theorem dist_eq_of_len {A B A' B' : ℂ} (h : nndist A B = nndist A' B') :
    dist A B = dist A' B' := by
  have h2 := congrArg NNReal.toReal h
  simpa [coe_nndist] using h2

/-- Real distance equality to length (`nndist`) equality. -/
theorem len_eq_of_dist {A B A' B' : ℂ} (h : dist A B = dist A' B') :
    nndist A B = nndist A' B' := by
  apply NNReal.coe_injective
  simpa [coe_nndist] using h

/-- Angle-magnitude equality is real angle equality. -/
theorem ang_eq_iff {A B C A' B' C' : ℂ} :
    ang A B C = ang A' B' C' ↔ ∠ A B C = ∠ A' B' C' :=
  Real.toNNReal_eq_toNNReal_iff (EuclideanGeometry.angle_nonneg _ _ _)
    (EuclideanGeometry.angle_nonneg _ _ _)

/-- **An angle of a triangle is determined by the three side lengths** (law of cosines +
injectivity of `cos` on `[0, π]`). -/
theorem angle_eq_of_dists {A B C A' B' C' : ℂ} (hAB : A ≠ B) (hCB : C ≠ B)
    (h1 : dist A B = dist A' B') (h2 : dist C B = dist C' B')
    (h3 : dist A C = dist A' C') :
    ∠ A B C = ∠ A' B' C' := by
  have hd1 : 0 < dist A B := dist_pos.mpr hAB
  have hd2 : 0 < dist C B := dist_pos.mpr hCB
  have lc :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      A B C
  have lc' :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      A' B' C'
  rw [h1, h2, h3] at lc
  have hd1' : 0 < dist A' B' := h1 ▸ hd1
  have hd2' : 0 < dist C' B' := h2 ▸ hd2
  have key : 2 * dist A' B' * dist C' B' * Real.cos (∠ A B C)
      = 2 * dist A' B' * dist C' B' * Real.cos (∠ A' B' C') := by
    linarith [lc, lc']
  have h2ab : (2 : ℝ) * dist A' B' * dist C' B' ≠ 0 := by positivity
  have hcos := mul_left_cancel₀ h2ab key
  exact Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ hcos

/-- **The `CongruencePlane` instance: SAS and SSS are theorems of the model.** -/
instance instCongruence : Euclid.CongruencePlane ℂ where
  sas_congruence {A B C A' B' C'} hnc hnc' hdAB hdAC hang := by
    obtain ⟨hAB, hAC, hBC, -⟩ := not_collinear_unpack hnc
    obtain ⟨hAB', hAC', hBC', -⟩ := not_collinear_unpack hnc'
    have hdAB' : dist A B = dist A' B' := dist_eq_of_len hdAB
    have hdAC' : dist A C = dist A' C' := dist_eq_of_len hdAC
    have hangR : ∠ B A C = ∠ B' A' C' := ang_eq_iff.mp hang
    -- law of cosines at the vertex A determines the third side
    have lc :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        B A C
    have lc' :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        B' A' C'
    have hBA : dist B A = dist B' A' := by
      rw [dist_comm B A, dist_comm B' A']; exact hdAB'
    have hCA : dist C A = dist C' A' := by
      rw [dist_comm C A, dist_comm C' A']; exact hdAC'
    have hsq : dist B C * dist B C = dist B' C' * dist B' C' := by
      rw [lc, lc', hBA, hCA, hangR]
    have hBCd : dist B C = dist B' C' := by
      have s1 : Real.sqrt (dist B C * dist B C) = dist B C := Real.sqrt_mul_self dist_nonneg
      have s2 : Real.sqrt (dist B' C' * dist B' C') = dist B' C' :=
        Real.sqrt_mul_self dist_nonneg
      rw [← s1, ← s2, hsq]
    refine ⟨len_eq_of_dist hBCd, ang_eq_iff.mpr ?_, ang_eq_iff.mpr ?_⟩
    · -- angle at B
      refine angle_eq_of_dists hAB (Ne.symm hBC) hdAB' ?_ hdAC'
      rw [dist_comm C B, dist_comm C' B']; exact hBCd
    · -- angle at C
      exact angle_eq_of_dists hAC hBC hdAC' hBCd hdAB'
  sss_congruence {A B C A' B' C'} hnc hnc' hdAB hdBC hdCA := by
    obtain ⟨hAB, hAC, hBC, -⟩ := not_collinear_unpack hnc
    obtain ⟨hAB', hAC', hBC', -⟩ := not_collinear_unpack hnc'
    have hdAB' : dist A B = dist A' B' := dist_eq_of_len hdAB
    have hdBC' : dist B C = dist B' C' := dist_eq_of_len hdBC
    have hdCA' : dist C A = dist C' A' := dist_eq_of_len hdCA
    have hdAC' : dist A C = dist A' C' := by
      rw [dist_comm A C, dist_comm A' C']; exact hdCA'
    have hdCB' : dist C B = dist C' B' := by
      rw [dist_comm C B, dist_comm C' B']; exact hdBC'
    have hdBA' : dist B A = dist B' A' := by
      rw [dist_comm B A, dist_comm B' A']; exact hdAB'
    refine ⟨ang_eq_iff.mpr ?_, ang_eq_iff.mpr ?_, ang_eq_iff.mpr ?_⟩
    · -- ∠ A B C at vertex B
      exact angle_eq_of_dists hAB (Ne.symm hBC) hdAB' hdCB' hdAC'
    · -- ∠ B C A at vertex C
      exact angle_eq_of_dists hBC hAC hdBC' hdAC' hdBA'
    · -- ∠ C A B at vertex A
      exact angle_eq_of_dists (Ne.symm hAC) (Ne.symm hAB) hdCA' hdBA' hdCB'

end

end EuclidModel
