module

public import Elements.EuclidOrderI8.SideAngle

@[expose] public section


/-!
# Euclid-order I.8 — T12, triangle-sum witnesses

The local content of I.20 / `prop_I_20_exists`, as unnumbered lemmas, produced in exactly
the existential shape that the circle-circle interface needs at T13.

## What "the sum of two sides exceeds the third" means here

There is no segment addition in this base, so the sum is rendered existentially, as in V4:

```
SumSegGt a₁ a₂ b₁ b₂ c₁ c₂  :=  ∃ X Y Z, Btw X Y Z ∧ XY ≅ a ∧ YZ ≅ b ∧ c < XZ
```

— a single straight-line cut into a part congruent to `a` and a part congruent to `b`, of
which `c` is less.  `SumSegGt` is a *definition*, not an assumption.

## The named hypothesis is not used

V4 packages this content as `Elements.TriIneqHyp`, discharged by
`TriIneqNeutral.triIneqHyp_neutral`.  `TriIneqHyp` is on the research protocol's forbidden
list, so the content is stated directly below and the abbrev never appears; likewise
`I18Hyp`, whose binder in `Elements.prop_I_20` is replaced here by supplying T11d at the
point of use.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/--
**T12a — the triangle inequality, universally quantified form.**

For the triangle `ABC`, let `BA` be produced beyond `A` to any `D` with `AD ≅ AC` — so that
the single straight-line `BD` is `BA` and `AC` laid end to end.  Then `BC < BD`.

Euclid's I.20 proof: `ACD` is isosceles by construction, so `∠ACD ≅ ∠ADC` by **I.5**;
`∠DCB` exceeds its part `∠DCA` since `A` lies on the base `BD`; `∠ADC` and `∠BDC` are the
same angle because `D`, `A`, `B` lie on one ray from `D` (arm-invariance).  So in the
triangle `BCD` the angle at `D` is less than the angle at `C`, whence `BC < BD` by **T11d**.

Blueprint: `Elements.prop_I_20` (`Elements/BookI_19_21.lean`), with the `I18Hyp` binder
removed and `Elements.prop_I_19` replaced by T11d. -/
theorem triangle_sum_lt [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C D : P}
    (hnc : ¬ Collinear A B C) (hD : Btw B A D) (hAD : SegCong A D A C) :
    SegLt B C B D := by
  obtain ⟨g, hBg, hAg, hDg⟩ := ElemPlane.btw_collinear hD
  have hBD : B ≠ D := ne₁₃_of_btw hD
  have hAD' : A ≠ D := ne₂₃_of_btw hD
  have hCg : ¬ On C g := fun hCg => hnc ⟨g, hAg, hBg, hCg⟩
  have hnBDC : ¬ Collinear B D C := fun ⟨l, hBl, hDl, hCl⟩ =>
    hCg (ElemPlane.line_unique hBD hBl hDl hBg hDg ▸ hCl)
  have hnACD : ¬ Collinear A C D := fun ⟨l, hAl, hCl, hDl⟩ =>
    hCg (ElemPlane.line_unique hAD' hAl hDl hAg hDg ▸ hCl)
  have h5 : AngCong A C D A D C := prop_I_5 hnACD (segCong_symm hAD)
  have harm : AngCong A D C B D C :=
    ElemAngleArm.arm (onRay_of_btw (ElemPlane.btw_symm hD)) hBD
  have hpart : AngLt D C A D C B := angLt_of_btw hnBDC hD
  have hangle : AngLt B D C D C B :=
    angLt_congr_left hpart
      (angCong_trans' (ElemPlane.angCong_rev D C A) (angCong_trans' h5 harm))
  exact greater_angle_greater_side (fun hc => hnBDC hc.perm₂₃) hangle

/--
**T12b — the laid-out point exists.**

Produce `BA` beyond `A` (Post. 2) and transfer `AC` onto the production.  By uniqueness of
transfer on a ray such a `D` is unique, so T12a's universal form and this existential form
say the same thing.

Blueprint: `Elements.prop_I_20_exists`, with the `I18Hyp` binder removed. -/
theorem triangle_sum_exists [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C : P}
    (hnc : ¬ Collinear A B C) :
    ∃ D : P, Btw B A D ∧ SegCong A D A C ∧ SegLt B C B D := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨Z, hZ⟩ := ElemPlane.btw_extend (Ne.symm' hAB)
  obtain ⟨D, hDray, hDA, hDcong⟩ := segment_transfer (P := P) (ne₂₃_of_btw hZ) hAC
  have hBAD : Btw B A D := btw_of_onRay_extend hZ hDray hDA
  exact ⟨D, hBAD, hDcong, triangle_sum_lt hnc hBAD hDcong⟩

/--
**T12c — the side-sum witness, in the `SumSegGt` shape T13 consumes.**

For a triangle `XYZ`: `YX` and `XZ` laid end to end exceed `YZ`.  Cyclic relabelling at the
call site gives the other two side-sum inequalities.

This is exactly the content V4 packages as `TriIneqHyp P`, stated directly rather than
through the abbrev, so that the forbidden name never enters the dependency closure.

Blueprint: `TriIneqNeutral.triIneqHyp_neutral`, unpackaged. -/
theorem sumSegGt_of_triangle [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {X Y Z : P}
    (hnc : ¬ Collinear X Y Z) : SumSegGt Y X X Z Y Z := by
  obtain ⟨D, hD, hcong, hlt⟩ := triangle_sum_exists hnc
  exact ⟨Y, X, D, hD, segCong_refl Y X, hcong, hlt⟩

end EuclidOrderI8
