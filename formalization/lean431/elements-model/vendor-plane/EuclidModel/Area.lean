/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : model/EuclidModel/Area.lean   (in this repository)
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

import EuclidModel.Continuity
import Euclid.Area

/-!
# The area layer: `EuclidAreaPlane` and `FigurePlane` over ℂ

* `Area := ℝ≥0`.
* `triArea A B C := |cross (B−A) (C−A)| / 2` — the classical triangle area.
* `farea F` — the **shoelace area** of the vertex list `F`: half the absolute value of the
  signed cyclic sum `∑ᵢ cross (vᵢ − v₀) (vᵢ₊₁ − v₀)`.
* `Divides F ps` is interpreted as **area additivity**: the areas of the pieces sum to the
  area of the figure.  (This is the weakest reading of `ax:area_addition` (A2)'s
  decomposition relation that validates the axiom; the geometric "the pieces tile the
  figure" reading is *stronger* as a hypothesis, so any producer proved sound under a tiling
  interpretation would still need exactly the area equations proved in `Producers.lean`.)

The delicate result is `sarea_abs_congr`: **metric congruence of vertex lists preserves the
shoelace area**.  The proof avoids constructing an isometry: by Binet–Cauchy every *product*
of two cross products is a polynomial in inner products, hence (by polarization) in pairwise
distances; so all products `cᵢ·cⱼ` of shoelace summands are preserved, which forces the
whole summand family to be preserved up to one global sign.
-/

namespace EuclidModel

noncomputable section

open Complex Real
open scoped InnerProductSpace NNReal

/-! ## The signed area of a vertex list -/

/-- The cyclic successor on `Fin n`. -/
def cyc {n : ℕ} (i : Fin n) : Fin n := ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ i.pos⟩

/-- Signed cyclic area of an indexed family, relative to a base point. -/
def sareaFn {n : ℕ} (f : Fin n → ℂ) (base : ℂ) : ℝ :=
  ∑ i, cross (f i - base) (f (cyc i) - base)

/-- The signed (shoelace) area sum of a vertex list, with the head as base point. -/
def sarea (F : List ℂ) : ℝ := sareaFn F.get F.headI

/-- The model's area of a figure. -/
def farea' (F : List ℂ) : ℝ≥0 := (|sarea F| / 2).toNNReal

/-- The model's triangle area. -/
def triA (A B C : ℂ) : ℝ≥0 := (|cross (B - A) (C - A)| / 2).toNNReal

theorem headI_eq_get {F : List ℂ} (h : 0 < F.length) : F.headI = F.get ⟨0, h⟩ := by
  cases F with
  | nil => simp at h
  | cons a l => rfl

/-! ### Closed forms for short lists -/

theorem sarea_three (A B C : ℂ) : sarea [A, B, C] = cross (B - A) (C - A) := by
  have h1 : sarea [A, B, C]
      = ∑ i : Fin 3, cross ([A, B, C].get i - A) ([A, B, C].get (cyc i) - A) := rfl
  rw [h1, Fin.sum_univ_three]
  norm_num [cyc, List.get, cross]

theorem sarea_four (A B C D : ℂ) :
    sarea [A, B, C, D] = cross (B - A) (C - A) + cross (C - A) (D - A) := by
  have h1 : sarea [A, B, C, D]
      = ∑ i : Fin 4, cross ([A, B, C, D].get i - A) ([A, B, C, D].get (cyc i) - A) := rfl
  rw [h1, Fin.sum_univ_four]
  norm_num [cyc, List.get, cross]

theorem sarea_five (A B C D E : ℂ) :
    sarea [A, B, C, D, E]
      = cross (B - A) (C - A) + cross (C - A) (D - A) + cross (D - A) (E - A) := by
  have h1 : sarea [A, B, C, D, E]
      = ∑ i : Fin 5, cross ([A, B, C, D, E].get i - A)
          ([A, B, C, D, E].get (cyc i) - A) := rfl
  rw [h1, Fin.sum_univ_five]
  norm_num [cyc, List.get, cross]

/-! ### Distance determination -/

theorem dist_sq_coords (A B : ℂ) :
    dist A B ^ 2 = (A.re - B.re) ^ 2 + (A.im - B.im) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp [Complex.sub_re, Complex.sub_im]

/-- Polarization: the inner product of two difference vectors is a distance polynomial. -/
theorem inner_sub_dists (w x y : ℂ) :
    ⟪x - w, y - w⟫_ℝ = (dist w x ^ 2 + dist w y ^ 2 - dist x y ^ 2) / 2 := by
  rw [dist_sq_coords, dist_sq_coords, dist_sq_coords, real_inner_eq]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- Heron-type identity: the squared cross product is a distance polynomial. -/
theorem cross_sq_dist (A B C : ℂ) : cross (B - A) (C - A) ^ 2 =
    dist A B ^ 2 * dist A C ^ 2
      - ((dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2) / 2) ^ 2 := by
  rw [dist_sq_coords, dist_sq_coords, dist_sq_coords]
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

/-! ### Cross-product relabelling identities -/

theorem cross_rotate (A B C : ℂ) : cross (C - B) (A - B) = cross (B - A) (C - A) := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

theorem cross_swap3 (A B C : ℂ) : cross (C - A) (B - A) = -cross (B - A) (C - A) := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

/-! ## Shoelace area is a metric invariant -/

theorem sareaFn_cast {n m : ℕ} (h : n = m) (g : Fin m → ℂ) (base : ℂ) :
    sareaFn (fun i : Fin n => g (Fin.cast h i)) base = sareaFn g base := by
  subst h
  rfl

/-- **Metric congruence preserves the shoelace area.** -/
theorem sarea_abs_congr {F G : List ℂ} (hcg : Euclid.FigCongruent F G) :
    |sarea F| = |sarea G| := by
  obtain ⟨hlen, hzip⟩ := hcg
  have hd : ∀ i j : Fin F.length,
      dist (F.get i) (F.get j)
        = dist (G.get (Fin.cast hlen i)) (G.get (Fin.cast hlen j)) := by
    intro i j
    have hmem : ∀ k : Fin F.length, (F.get k, G.get (Fin.cast hlen k)) ∈ F.zip G := by
      intro k
      have hk : (k : ℕ) < (F.zip G).length := by
        rw [List.length_zip, ← hlen, min_self]
        exact k.isLt
      have hget : (F.zip G).get ⟨k, hk⟩ = (F.get k, G.get (Fin.cast hlen k)) := by
        simp [List.getElem_zip]
      rw [← hget]
      exact List.get_mem _ _
    exact dist_eq_of_len (hzip _ (hmem i) _ (hmem j))
  by_cases h0 : F.length = 0
  · have h0' : G.length = 0 := hlen ▸ h0
    rw [List.length_eq_zero_iff.mp h0, List.length_eq_zero_iff.mp h0']
  · have hpos : 0 < F.length := Nat.pos_of_ne_zero h0
    have hposG : 0 < G.length := hlen ▸ hpos
    set c : Fin F.length → ℝ :=
      fun i => cross (F.get i - F.headI) (F.get (cyc i) - F.headI) with hcdef
    set c' : Fin F.length → ℝ :=
      fun i => cross (G.get (Fin.cast hlen i) - G.headI)
        (G.get (Fin.cast hlen (cyc i)) - G.headI) with hc'def
    have hsF : sarea F = ∑ i, c i := rfl
    have hsG : sarea G = ∑ i, c' i := by
      show sareaFn G.get G.headI = _
      rw [← sareaFn_cast hlen G.get G.headI]
      rfl
    -- pairwise products of summands are distance polynomials, hence preserved
    have hprod : ∀ i j : Fin F.length, c i * c j = c' i * c' j := by
      intro i j
      rw [hcdef, hc'def]
      simp only []
      rw [headI_eq_get hpos, headI_eq_get hposG]
      have hbase : (⟨0, hposG⟩ : Fin G.length) = Fin.cast hlen ⟨0, hpos⟩ := rfl
      rw [hbase, cross_mul_cross, cross_mul_cross]
      simp only [inner_sub_dists]
      simp only [hd]
    -- global-sign argument
    by_cases hex : ∀ i, c i = 0
    · have hex' : ∀ i, c' i = 0 := by
        intro i
        have h1 := hprod i i
        rw [hex i, mul_zero] at h1
        exact mul_self_eq_zero.mp h1.symm
      rw [hsF, hsG, Finset.sum_eq_zero (fun i _ => hex i),
        Finset.sum_eq_zero (fun i _ => hex' i)]
    · push_neg at hex
      obtain ⟨k, hk⟩ := hex
      have hkk := hprod k k
      have hck' : c' k ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at hkk
        exact hk (mul_self_eq_zero.mp hkk)
      rcases mul_self_eq_mul_self_iff.mp hkk with he | he
      · -- same orientation
        have hall : ∀ i, c' i = c i := by
          intro i
          have h1 := hprod i k
          rw [he] at h1
          exact (mul_right_cancel₀ hck' h1).symm
        rw [hsF, hsG]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => (hall i).symm)
      · -- opposite orientation
        have hall : ∀ i, c' i = -c i := by
          intro i
          have h1 := hprod i k
          rw [he] at h1
          -- h1 : c i * -(c' k) = c' i * c' k
          have h2 : (-(c i)) * c' k = c' i * c' k := by
            rw [← h1]; ring
          exact (mul_right_cancel₀ hck' h2).symm
        rw [hsF, hsG]
        have hsum : ∑ i, c' i = -∑ i, c i := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun i _ => hall i)
        rw [hsum, abs_neg]

/-! ## The `EuclidAreaPlane` instance -/

/-- Both signed pieces on the same side: absolute values add. -/
theorem abs_add_of_mul_nonneg {x y : ℝ} (h : 0 ≤ x * y) : |x + y| = |x| + |y| := by
  rcases le_total 0 x with hx | hx
  · rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (by linarith)]
    · have h0 : x * y = 0 := le_antisymm (by nlinarith) h
      rcases mul_eq_zero.mp h0 with h1 | h1
      · rw [h1]; simp
      · rw [h1]; simp
  · rcases le_total 0 y with hy | hy
    · have h0 : x * y = 0 := le_antisymm (by nlinarith) h
      rcases mul_eq_zero.mp h0 with h1 | h1
      · rw [h1]; simp
      · rw [h1]; simp
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (by linarith)]
      ring

/-- The triangle area is a metric invariant (SSS-congruent triangles have equal area) —
the former `triArea_congr` field of `EuclidAreaPlane`, kept as a theorem of the model. -/
theorem triA_congr {A B C A' B' C' : ℂ}
    (h1 : dist A B = dist A' B') (h2 : dist B C = dist B' C')
    (h3 : dist C A = dist C' A') : triA A B C = triA A' B' C' := by
  have hAC : dist A C = dist A' C' := by
    rw [dist_comm A C, dist_comm A' C']; exact h3
  rw [triA, triA]
  congr 2
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, cross_sq_dist, cross_sq_dist,
    h1, h2, hAC]

/-- A cevian splits a triangle's area additively — the former `triArea_split` field, kept as
a theorem of the model. -/
theorem triA_split {A D B C : ℂ} (h : Sbtw ℝ A D B) :
    triA A D C + triA D B C = triA A B C := by
  obtain ⟨hAB, t, ht0, ht1, hD⟩ := sbtw_iff_param.mp h
  have h1 : cross (D - A) (C - A) = t * cross (B - A) (C - A) := by
    rw [hD]
    simp only [cross, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : cross (B - D) (C - D) = (1 - t) * cross (B - A) (C - A) := by
    rw [hD]
    simp only [cross, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [triA, triA, triA, h1, h2, abs_mul, abs_mul, abs_of_pos ht0,
    abs_of_pos (by linarith : (0:ℝ) < 1 - t)]
  rw [← Real.toNNReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **The `EuclidAreaPlane` instance over ℂ.** -/
instance instAreaPlane : Euclid.EuclidAreaPlane ℂ where
  Area := ℝ≥0
  triArea := triA
  triArea_rotate A B C := by
    show triA A B C = triA B C A
    rw [triA, triA, cross_rotate A B C]
  triArea_swap A B C := by
    show triA A B C = triA A C B
    rw [triA, triA, cross_swap3 A B C, abs_neg]

/-! ## The `FigurePlane` instance -/

/-- **The `FigurePlane` instance over ℂ**, with `Divides` read as area additivity. -/
instance instFigure : Euclid.FigurePlane ℂ where
  Divides F ps := (ps.map farea').foldr (· + ·) 0 = farea' F
  farea := farea'
  farea_congr h := by
    show farea' _ = farea' _
    rw [farea', farea', sarea_abs_congr h]
  farea_divides h := h
  farea_triangle A B C := by
    show farea' [A, B, C] = triA A B C
    rw [farea', sarea_three, triA]

end

end EuclidModel
