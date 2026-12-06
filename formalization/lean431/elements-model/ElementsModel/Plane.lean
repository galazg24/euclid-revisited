import EuclidModel.Basic
import EuclidModel.Neutral
import EuclidModel.Ordered
import EuclidModel.Congruence
import EuclidModel.EuclidInstance
import EuclidModel.Continuity
import Elements.Axioms

/-!
# `Elements.ElemPlane ℂ` and `Elements.ElemDim ℂ`

The concrete model of the metric-free `elements/` axiom base over the Euclidean plane,
realised as the Gaussian plane `ℂ`.

**Interpretation (all genuine, none collapsed to `True`/`False`):**

* points        — `ℂ`;
* `Line`        — `EuclidModel.L`, affine spans of pairs of distinct points;
* `On A l`      — membership in the underlying affine subspace;
* `Btw`         — Mathlib's *strict* betweenness `Sbtw ℝ`;
* `SegCong A B C D` — `dist A B = dist C D`  (equality of Euclidean distances);
* `AngCong A B C D E F` — `∠ A B C = ∠ D E F`  (equality of unoriented Euclidean angles).

The incidence/order fields coincide, statement for statement, with those of the *other*
track's `Euclid.NeutralPlane`, whose ℂ-instance lives in `model/`; those proofs are reused
by definitional unfolding rather than repeated.
-/

namespace ElementsModel

noncomputable section

open Complex EuclidModel
open scoped NNReal InnerProductSpace

/-! ## The instance -/

/-- **The `ElemPlane` instance over ℂ.**  Lines are affine spans, betweenness is `Sbtw ℝ`,
segment congruence is equality of distances, angle congruence is equality of Euclidean
angles.  No relation is interpreted as `True` or as `False`. -/
instance instElemPlane : Elements.ElemPlane ℂ where
  Line := L
  On A l := A ∈ l.1
  Btw A B C := Sbtw ℝ A B C
  SegCong A B C D := dist A B = dist C D
  AngCong A B C D E F := EuclideanGeometry.angle A B C = EuclideanGeometry.angle D E F
  -- ## Incidence
  post_1 {A B} h := ⟨mkLine A B h, left_mem_affineSpan_pair ℝ A B,
    right_mem_affineSpan_pair ℝ A B⟩
  line_unique {A B l m} hAB hAl hBl hAm hBm := by
    obtain ⟨s, p, q, hpq, rfl⟩ := l
    obtain ⟨s', p', q', hpq', rfl⟩ := m
    apply Subtype.ext
    show line[ℝ, p, q] = line[ℝ, p', q']
    rw [line_eq_of_mem hpq hAB hAl hBl, line_eq_of_mem hpq' hAB hAm hBm]
  line_two_points l := by
    obtain ⟨s, p, q, hpq, rfl⟩ := l
    exact ⟨p, q, hpq, left_mem_affineSpan_pair ℝ p q, right_mem_affineSpan_pair ℝ p q⟩
  -- ## Order.  Statement-for-statement the `Euclid.NeutralPlane` fields, reused.
  btw_symm := Euclid.NeutralPlane.btw_symm (P := ℂ)
  btw_ne := Euclid.NeutralPlane.btw_ne (P := ℂ)
  btw_collinear := Euclid.NeutralPlane.btw_collinear (P := ℂ)
  btw_extend := Euclid.NeutralPlane.btw_extend (P := ℂ)
  btw_total := Euclid.NeutralPlane.btw_total (P := ℂ)
  btw_asymm := Euclid.NeutralPlane.btw_asymm (P := ℂ)
  pasch := Euclid.NeutralPlane.pasch (P := ℂ)
  two_sides := Euclid.NeutralPlane.two_sides (P := ℂ)
  -- ## Segment congruence
  segCong_rev A B := dist_comm A B
  segCong_trans h h' := by
    show dist _ _ = dist _ _
    rw [← h, h']
  cn2_seg {A B C A' B' C'} hb hb' h1 h2 := by
    show dist A C = dist A' C'
    have e1 : dist A B + dist B C = dist A C :=
      dist_add_dist_eq_iff.mpr (show Wbtw ℝ A B C from (show Sbtw ℝ A B C from hb).wbtw)
    have e2 : dist A' B' + dist B' C' = dist A' C' :=
      dist_add_dist_eq_iff.mpr (show Wbtw ℝ A' B' C' from (show Sbtw ℝ A' B' C' from hb').wbtw)
    have h1' : dist A B = dist A' B' := h1
    have h2' : dist B C = dist B' C' := h2
    rw [← e1, ← e2, h1', h2']
  cn3_seg {A B C A' B' C'} hb hb' h1 h2 := by
    show dist B C = dist B' C'
    have e1 : dist A B + dist B C = dist A C :=
      dist_add_dist_eq_iff.mpr (show Wbtw ℝ A B C from (show Sbtw ℝ A B C from hb).wbtw)
    have e2 : dist A' B' + dist B' C' = dist A' C' :=
      dist_add_dist_eq_iff.mpr (show Wbtw ℝ A' B' C' from (show Sbtw ℝ A' B' C' from hb').wbtw)
    have h1' : dist A B = dist A' B' := h1
    have h2' : dist A C = dist A' C' := h2
    linarith
  seg_asymm {A B C D E F} hCED hABCE hAFB hCDAF := by
    have key : ∀ {X Y Z : ℂ}, Sbtw ℝ X Y Z → dist X Y < dist X Z := by
      intro X Y Z h
      have e : dist X Y + dist Y Z = dist X Z := dist_add_dist_eq_iff.mpr h.wbtw
      have hp : 0 < dist Y Z := dist_pos.mpr h.ne_right
      linarith
    have h1 : dist A B = dist C E := hABCE
    have h2 : dist C D = dist A F := hCDAF
    have l1 : dist C E < dist C D := key hCED
    have l2 : dist A F < dist A B := key hAFB
    linarith
  -- ## Angle congruence
  angCong_rev A B C := EuclideanGeometry.angle_comm A B C
  angCong_trans h h' := by
    show EuclideanGeometry.angle _ _ _ = EuclideanGeometry.angle _ _ _
    rw [← h, h']

/-! ## Dimension -/

/-- **The `ElemDim` instance over ℂ.**  This is the field the one-point carrier `dotPlane`
cannot satisfy, and it is what makes the whole development non-vacuous. -/
instance instElemDim : Elements.ElemDim ℂ where
  three_noncollinear := Euclid.EuclidPlane.three_noncollinear_points (P := ℂ)

end

end ElementsModel
