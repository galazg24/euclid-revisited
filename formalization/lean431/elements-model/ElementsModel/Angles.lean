import ElementsModel.Plane

/-!
# The congruence and angle layer over ℂ

`ElemSAS`, `ElemAngleArm`, `ElemAngles` and `ElemAngleCN5`.
-/

namespace ElementsModel

noncomputable section

open Complex EuclidModel
open scoped NNReal InnerProductSpace Real

/-! ## SAS -/

/-- **The `ElemSAS` instance over ℂ.**  Genuine: `SegCong` is distance equality, `AngCong`
is Euclidean-angle equality, and the conclusion is the law of cosines. -/
instance instElemSAS : Elements.ElemSAS ℂ where
  sas {A B C D E F} hnc hnc' hAB hAC hang := by
    have hAB' : nndist A B = nndist D E := len_eq_of_dist hAB
    have hAC' : nndist A C = nndist D F := len_eq_of_dist hAC
    have hang' : ang B A C = ang E D F := ang_eq_iff.mpr hang
    obtain ⟨h1, h2, h3⟩ :=
      Euclid.CongruencePlane.sas_congruence (P := ℂ) hnc hnc' hAB' hAC' hang'
    exact ⟨dist_eq_of_len h1, ang_eq_iff.mp h2, ang_eq_iff.mp h3⟩

/-! ## Arm-invariance -/

/-- **The `ElemAngleArm` instance over ℂ.** -/
instance instElemAngleArm : Elements.ElemAngleArm ℂ where
  arm {V X Y X'} hray hne := by
    have h := Euclid.OrderedPlane.angle_ray_invariant (P := ℂ) (A := Y) hray hne
    have h' : EuclideanGeometry.angle Y V X' = EuclideanGeometry.angle Y V X :=
      ang_eq_iff.mp h
    show EuclideanGeometry.angle X V Y = EuclideanGeometry.angle X' V Y
    rw [EuclideanGeometry.angle_comm X V Y, EuclideanGeometry.angle_comm X' V Y, h']

/-! ## Post. 4 and crossbar -/

/-- In the model, a right angle in Euclid's Def. 1.10 sense has measure `π / 2`. -/
theorem isRight_value {A B C : ℂ} (h : Elements.IsRight A B C) :
    EuclideanGeometry.angle A B C = π / 2 := by
  obtain ⟨-, D, hbtw, hcong⟩ := h
  have hpi : EuclideanGeometry.angle A B D = π :=
    (show Sbtw ℝ A B D from hbtw).angle₁₂₃_eq_pi
  have hsum : EuclideanGeometry.angle C B A + EuclideanGeometry.angle C B D = π :=
    EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi C hpi
  have hc : EuclideanGeometry.angle A B C = EuclideanGeometry.angle D B C := hcong
  rw [EuclideanGeometry.angle_comm C B A, EuclideanGeometry.angle_comm C B D, ← hc] at hsum
  linarith

/-- **The `ElemAngles` instance over ℂ.** -/
instance instElemAngles : Elements.ElemAngles ℂ where
  post_4 h h' := by
    show EuclideanGeometry.angle _ _ _ = EuclideanGeometry.angle _ _ _
    rw [isRight_value h, isRight_value h']
  crossbar := Euclid.OrderedPlane.crossbar (P := ℂ)

/-! ## C.N. 5 for angles, and exclusivity of angle comparison -/

/-- An interior point of an angle spans a **strictly smaller** angle on the given arm.
This is what makes `AngLt` genuine in the model. -/
theorem angle_lt_of_interior {d e f X : ℂ} (h : Elements.InteriorAngle d e f X) :
    EuclideanGeometry.angle d e X < EuclideanGeometry.angle d e f := by
  have hadd : ang d e X + ang X e f = ang d e f :=
    Euclid.OrderedPlane.angle_add (P := ℂ) h
  have hreal : EuclideanGeometry.angle d e X + EuclideanGeometry.angle X e f
      = EuclideanGeometry.angle d e f := by
    have := congrArg NNReal.toReal hadd
    rwa [NNReal.coe_add, ang_coe, ang_coe, ang_coe] at this
  have hne : EuclideanGeometry.angle X e f ≠ 0 := by
    intro h0
    have hcol : Euclid.Collinear X e f := by
      by_contra hc
      exact Euclid.OrderedPlane.angle_ne_zero (P := ℂ) hc
        (by show ang X e f = 0; unfold ang; rw [h0]; simp)
    obtain ⟨l, hX, he, hf⟩ := hcol
    exact (h.2 l he hf).1 hX
  have hnn : 0 ≤ EuclideanGeometry.angle X e f := EuclideanGeometry.angle_nonneg _ _ _
  have : 0 < EuclideanGeometry.angle X e f := lt_of_le_of_ne hnn (Ne.symm hne)
  linarith

/-- In the model, `AngLt` is genuine strict inequality of angle measures. -/
theorem angLt_measure {a b c d e f : ℂ} (h : Elements.AngLt a b c d e f) :
    EuclideanGeometry.angle a b c < EuclideanGeometry.angle d e f := by
  obtain ⟨X, hint, hcong⟩ := h
  have : EuclideanGeometry.angle a b c = EuclideanGeometry.angle d e X := hcong
  rw [this]
  exact angle_lt_of_interior hint

/-- **The `ElemAngleCN5` instance over ℂ.** -/
instance instElemAngleCN5 : Elements.ElemAngleCN5 ℂ where
  angLt_asymm h h' := absurd (angLt_measure h) (not_lt.mpr (angLt_measure h').le)

end

end ElementsModel
