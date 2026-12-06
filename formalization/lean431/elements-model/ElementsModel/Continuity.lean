import ElementsModel.Angles

/-!
# The continuity layer over ℂ

`ElemCircleRay` and `ElemCircleCircle`.  Both come from completeness of ℝ, via the
corresponding facts already established for the other track's `Euclid.ContinuityPlane`.

The bridge is `segLt_dist`: the metric-free `SegLt` of `elements/` is, in this model,
strict inequality of Euclidean distances — and conversely for non-degenerate segments
(`segLt_of_dist`).  That is what makes the interpretation genuine rather than a collapse.

**Note (recorded, not a defect).**  `SegLt A B C D` is *strictly stronger* than
`dist A B < dist C D`: it fails when `A = B`, because `Btw C E D` forces `E ≠ C`.  Euclid's
"less" is comparison of *straight-lines*, and a degenerate `AB` is not one.  This is why
`Circle.Inside` carries its `X = K.center` disjunct.
-/

namespace ElementsModel

noncomputable section

open Complex EuclidModel
open scoped NNReal InnerProductSpace Real

/-! ## `SegLt` and distance -/

/-- Euclid's "the less is equal to a part of the greater" implies strict inequality of
distances. -/
theorem segLt_dist {A B C D : ℂ} (h : Elements.SegLt A B C D) : dist A B < dist C D := by
  obtain ⟨E, hbtw, hcong⟩ := h
  have hb : Sbtw ℝ C E D := hbtw
  have e : dist C E + dist E D = dist C D := dist_add_dist_eq_iff.mpr hb.wbtw
  have hp : 0 < dist E D := dist_pos.mpr hb.ne_right
  have : dist A B = dist C E := hcong
  linarith

/-- The converse, for a non-degenerate segment `AB`. -/
theorem segLt_of_dist {A B C D : ℂ} (hAB : A ≠ B) (hlt : dist A B < dist C D) :
    Elements.SegLt A B C D := by
  have hAB0 : (0 : ℝ) < dist A B := dist_pos.mpr hAB
  have hCD : (0 : ℝ) < dist C D := lt_trans hAB0 hlt
  have hne : C ≠ D := by intro he; rw [he] at hCD; simp at hCD
  set t : ℝ := dist A B / dist C D with ht
  have ht0 : 0 < t := div_pos hAB0 hCD
  have ht1 : t < 1 := by rw [ht, div_lt_one hCD]; exact hlt
  refine ⟨C + t • (D - C), ?_, ?_⟩
  · show Sbtw ℝ C (C + t • (D - C)) D
    rw [sbtw_iff_param]
    exact ⟨hne, t, ht0, ht1, rfl⟩
  · show dist A B = dist C (C + t • (D - C))
    have key : dist C (C + t • (D - C)) = t * dist C D := by
      rw [dist_eq_norm C (C + t • (D - C))]
      have he : C - (C + t • (D - C)) = -(t • (D - C)) := by ring
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm D C, dist_comm D C]
    rw [key, ht]
    field_simp

/-! ## Circles -/

/-- The `Euclid.Circle` with the same centre and the same radius. -/
def toEuclidCircle (K : Elements.Circle ℂ) : Euclid.Circle ℂ where
  center := K.center
  radius := nndist K.center K.through
  radius_ne_zero := fun h => K.ne (nndist_eq_zero.mp h).symm

variable {K : Elements.Circle ℂ}

theorem mem_iff {X : ℂ} :
    Elements.Circle.Mem K X ↔ Euclid.Circle.Mem (toEuclidCircle K) X :=
  ⟨fun h => len_eq_of_dist h, fun h => dist_eq_of_len h⟩

theorem inside_of {X : ℂ} (h : Elements.Circle.Inside K X) :
    Euclid.Circle.Inside (toEuclidCircle K) X := by
  have hr : (0 : ℝ) < dist K.center K.through := dist_pos.mpr (Ne.symm K.ne)
  have hreal : dist K.center X < dist K.center K.through := by
    rcases h with rfl | hlt
    · simpa using hr
    · exact segLt_dist hlt
  show nndist K.center X < nndist K.center K.through
  rw [← NNReal.coe_lt_coe, coe_nndist, coe_nndist]
  exact hreal

theorem outside_of {X : ℂ} (h : Elements.Circle.Outside K X) :
    Euclid.Circle.Outside (toEuclidCircle K) X := by
  have hreal : dist K.center K.through < dist K.center X := segLt_dist h
  show nndist K.center K.through < nndist K.center X
  rw [← NNReal.coe_lt_coe, coe_nndist, coe_nndist]
  exact hreal

/-! ## The two instances -/

/-- **The `ElemCircleRay` instance over ℂ.**  Every ray from the centre meets the circle. -/
instance instElemCircleRay : Elements.ElemCircleRay ℂ where
  circle_ray K {X} hX := by
    have hr : nndist K.center K.through ≠ 0 := fun h => K.ne (nndist_eq_zero.mp h).symm
    obtain ⟨Y, ⟨hray, hdist⟩, -⟩ :=
      Euclid.OrderedPlane.segment_construction (P := ℂ) (nndist K.center K.through)
        (Ne.symm hX) hr
    have hd : nndist K.center Y = nndist K.center K.through := hdist
    refine ⟨Y, hray, ?_, dist_eq_of_len hd⟩
    intro he
    apply hr
    rw [he] at hd
    simpa using hd.symm

/-- **The `ElemCircleCircle` instance over ℂ.** -/
instance instElemCircleCircle : Elements.ElemCircleCircle ℂ where
  circle_circle K K' {l} _hcc hc hc' hin hout := by
    obtain ⟨X, hXmem, hXin⟩ := hin
    obtain ⟨Y, hYmem, hYout⟩ := hout
    obtain ⟨Z, W, Q, hZ, hZ', hW, hW', hZl, hWl, hQl, hbtw⟩ :=
      Euclid.ContinuityPlane.circle_circle_two_points (P := ℂ)
        (toEuclidCircle K) (toEuclidCircle K') l hc hc'
        ⟨X, mem_iff.mp hXmem, inside_of hXin⟩
        ⟨Y, mem_iff.mp hYmem, outside_of hYout⟩
    exact ⟨Z, W, Q, mem_iff.mpr hZ, mem_iff.mpr hZ', mem_iff.mpr hW, mem_iff.mpr hW',
      hZl, hWl, hQl, hbtw⟩

end

end ElementsModel
