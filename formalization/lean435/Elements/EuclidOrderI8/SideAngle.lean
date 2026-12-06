module

public import Elements.EuclidOrderI8.Midpoint

@[expose] public section


/-!
# Euclid-order I.8 — T11, the exterior-angle and side-angle package

Four unnumbered lemmas carrying the local content of the I.16 / I.18 / I.19 chain:

  * **T11a** exterior angle greater than the remote interior angle;
  * **T11b** the adjacent variant;
  * **T11c** the lesser side subtends the lesser angle;
  * **T11d** the greater angle subtends the greater side.

None of I.16, I.18 or I.19 is called.  T11d is I.18's converse and Euclid's own proof of it
is a reduction to I.18, so the dependence T11c → T11d is his; what V4 makes of it — the
named hypothesis `I18Hyp` threaded as an explicit binder into `Elements.prop_I_19` — is the
artefact, and it is removed here by supplying T11c directly instead of a hypothesis.
`I18Hyp` therefore does not occur in this module or in the final closure.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/--
**T11a — the exterior angle exceeds the remote interior angle.**

If `ABC` is a triangle and `BC` is produced beyond `C` to `D`, then `∠BAC < ∠ACD`.

Euclid's I.16 proof, run on **T10** rather than on Prop. 1.10: bisect `AC` at `E`; produce
`BE` beyond `E` to `F` with `EF ≅ EB`; **T3** gives the vertical angles at `E` equal; SAS on
`AEB`, `CEF` gives `∠BAC ≅ ∠ACF`; plane separation puts `F` inside `∠ACD`, so
`∠ACF < ∠ACD`, and substituting the congruent angle on the lesser side finishes.

Numbered dependencies: I.1, I.2, I.5, I.7 (all inherited, mostly through T10).

Blueprint: `TriIneqNeutral.prop_I_16_remote_neutral`, with `Elements.prop_I_15` → T3 and
`NeutralMidpoint.prop_I_10_neutral` → T10. -/
theorem exterior_angle_remote [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P} (hnc : ¬ Collinear A B C) (hD : Btw B C D) :
    AngLt B A C A C D := by
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hBC : B ≠ C := ne₁₂_of_btw hD
  have hDC : D ≠ C := Ne.symm' (ne₂₃_of_btw hD)
  obtain ⟨k, hAk, hCk⟩ := ElemPlane.post_1 hAC
  have hBk : ¬ On B k := fun h => hnc ⟨k, hAk, h, hCk⟩
  obtain ⟨m, hBm, hCm⟩ := ElemPlane.post_1 hBC
  have hDm : On D m := on₃_of_btw hD hBm hCm
  have hAm : ¬ On A m := fun h => hnc ⟨m, h, hBm, hCm⟩
  have hDk : ¬ On D k := off_of_line hCk hBk hCm hBm hDm hDC
  obtain ⟨E, hAEC, hAEEC⟩ := midpoint_exists hAC
  have hEk : On E k := onMid_of_btw hAEC hAk hCk
  have hAE : A ≠ E := ne₁₂_of_btw hAEC
  have hEC : E ≠ C := ne₂₃_of_btw hAEC
  have hBE : B ≠ E := fun he => hBk (by rw [he]; exact hEk)
  have hEm : ¬ On E m := off_of_line hCm hAm hCk hAk hEk hEC
  obtain ⟨F₀, hBEF₀⟩ := ElemPlane.btw_extend hBE
  obtain ⟨F, hFray, hFE, hEFEB⟩ :=
    segment_transfer (P := P) (ne₂₃_of_btw hBEF₀) (Ne.symm' hBE)
  have hBEF : Btw B E F := btw_of_onRay_extend hBEF₀ hFray hFE
  have hFB : F ≠ B := Ne.symm' (ne₁₃_of_btw hBEF)
  obtain ⟨n, hBn, hEn, hFn⟩ := ElemPlane.btw_collinear hBEF
  have hFk : ¬ On F k := off_of_line hEk hBk hEn hBn hFn hFE
  have hFm : ¬ On F m := off_of_line hBm hEm hBn hEn hFn hFB
  have hFD : SameSide k F D :=
    sameSide_of_sep_of_sep ⟨hBk, hFk, E, hEk, hBEF⟩ ⟨hBk, hDk, C, hCk, hD⟩
  have hFA : SameSide m F A :=
    sameSide_trans (sameSide_of_onRay hBm (onRay_of_btw hBEF) hFB hEm hFm)
      (sameSide_of_btw_end hAEC hCm hAm)
  have hInt : InteriorAngle A C D F :=
    interiorAngle_mk hAC hDC hCk hAk hCm hDm hFD hFA
  have hncAEB : ¬ Collinear A E B := not_collinear_of_off_line hAE hAk hEk hBk
  have hncEAB : ¬ Collinear E A B := fun h => hncAEB (coll₁₂ h)
  have hncECF : ¬ Collinear E C F := not_collinear_of_off_line hEC hEk hCk hFk
  obtain ⟨-, hEAB, -⟩ :=
    ElemSAS.sas hncEAB hncECF (segCong_flip_left hAEEC) (segCong_symm hEFEB)
      (angCong_flip_right (vertical_angles hAEC hBEF hncAEB))
  have hchain : AngCong B A C A C F :=
    angCong_trans'
      (angCong_trans' (ElemPlane.angCong_rev B A C)
        (ElemAngleArm.arm (onRay_of_btw_mid hAEC) (Ne.symm' hAE) : AngCong C A B E A B))
      (angCong_trans' hEAB
        (ElemAngleArm.arm (onRay_of_btw (ElemPlane.btw_symm hAEC)) hAC :
          AngCong E C F A C F))
  exact angLt_congr_left (cn5_angLt_of_interior hInt) (angCong_symm hchain)

/--
**T11b — the adjacent variant.**

Same hypotheses; `∠ABC < ∠DCA`.  Produce `AC` beyond `C` and transport T11a's comparison
through the two pairs of vertical angles.

Blueprint: `TriIneqNeutral.prop_I_16_adjacent_neutral`. -/
theorem exterior_angle_adjacent [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P} (hnc : ¬ Collinear A B C) (hD : Btw B C D) :
    AngLt A B C D C A := by
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨G, hACG⟩ := ElemPlane.btw_extend hAC
  have hncBAC : ¬ Collinear B A C := fun h => hnc (coll₁₂ h)
  exact angLt_vertical hD (ElemPlane.btw_symm hACG)
    (exterior_angle_remote hncBAC hACG)

/--
**T11c — the lesser side subtends the lesser angle.**

If `ABC` is a triangle and `AB < AC`, then `∠ACB < ∠ABC`.

Choose `D` with `A-D-C` and `AD ≅ AB` (the witness of `SegLt` is the cut point).  T11b in
the triangle `BDC` gives `∠BCD < ∠ADB`, and arm-invariance replaces the arm `CD` by `CA`,
producing `∠ACB < ∠ADB`.

The `AngLt` witness is then *constructed*, not waved at.  Let `X` be the interior-ray
witness of `∠ACB ≅ ∠ADX` with `X` interior to `∠ADB`.  Crossbar gives `W` with `A-W-B` on
the ray `D→X`, so arm-invariance replaces `X` by `W`: `∠ACB ≅ ∠ADW`.  Since `AW < AD`
(transported from `AB ≅ AD` through `A-W-B`), I.3 cuts `W'` on `AD` with `A-W'-D` and
`AW' ≅ AW`.  Then `A-W'-C` by outer transitivity, and SAS on `ABW'` versus `ADW` — sides
`AB ≅ AD`, `AW' ≅ AW`, included angle `∠BAW' ≅ ∠DAW` by two arm-invariances — gives
`∠ABW' ≅ ∠ADW ≅ ∠ACB`.  Finally `W'` is interior to `∠ABC` because `A-W'-C`.  So `W'` is the
explicit witness: `⟨W', hint, hABW'⟩`.

Numbered dependencies: I.3 (the cut), plus I.1, I.2, I.5, I.7 inherited.

Blueprint: `TriIneqNeutral.prop_I_18_neutral`. -/
theorem lesser_side_lesser_angle [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C : P} (hnc : ¬ Collinear A B C) (hlt : SegLt A B A C) :
    AngLt A C B A B C := by
  obtain ⟨D, hADC, hABAD⟩ := hlt
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hAD : A ≠ D := ne₁₂_of_btw hADC
  have hDC : D ≠ C := ne₂₃_of_btw hADC
  obtain ⟨g, hAg, hCg⟩ := ElemPlane.post_1 hAC
  have hDg : On D g := onMid_of_btw hADC hAg hCg
  have hBg : ¬ On B g := fun h => hnc ⟨g, hAg, h, hCg⟩
  have hnABD : ¬ Collinear A B D := fun ⟨l, hAl, hBl, hDl⟩ =>
    hBg (ElemPlane.line_unique hAD hAl hDl hAg hDg ▸ hBl)
  have hnBCD : ¬ Collinear B C D := fun ⟨l, hBl, hCl, hDl⟩ =>
    hBg (ElemPlane.line_unique (Ne.symm' hDC) hCl hDl hCg hDg ▸ hBl)
  have h16 : AngLt B C D A D B :=
    exterior_angle_adjacent hnBCD (ElemPlane.btw_symm hADC)
  have harmC : AngCong A C B D C B :=
    ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hADC)) hDC
  have h16' : AngLt A C B A D B :=
    angLt_congr_left h16 (angCong_flip_left (angCong_symm harmC))
  obtain ⟨X, hXint, hXcong⟩ := h16'
  obtain ⟨W, hAWB, hDXW⟩ := ElemAngles.crossbar hXint
  have hAW : A ≠ W := ne₁₂_of_btw hAWB
  obtain ⟨n, hAn, hBn⟩ := ElemPlane.post_1 hAB
  have hWn : On W n := onMid_of_btw hAWB hAn hBn
  have hDn : ¬ On D n := fun h => hnABD ⟨n, hAn, hBn, h⟩
  have hWD : W ≠ D := fun he => hDn (he ▸ hWn)
  have harmD : AngCong A D X A D W :=
    angCong_flip_right (angCong_flip_left (ElemAngleArm.arm (Y := A) hDXW hWD))
  have hADW : AngCong A C B A D W := angCong_trans' hXcong harmD
  have hltWD : SegLt A W A D :=
    segLt_congr_greater ⟨W, hAWB, segCong_refl A W⟩ hABAD hAD
  obtain ⟨W', hAW'D, hAW'AW⟩ := prop_I_3 hAW hltWD
  have hAW' : A ≠ W' := ne₁₂_of_btw hAW'D
  have hAW'C : Btw A W' C := btw_outer hAW'D hADC
  have hW'g : On W' g := onMid_of_btw hAW'C hAg hCg
  have hnABW' : ¬ Collinear A B W' := fun ⟨l, hAl, hBl, hW'l⟩ =>
    hBg (ElemPlane.line_unique hAW' hAl hW'l hAg hW'g ▸ hBl)
  have hnADW : ¬ Collinear A D W := fun ⟨l, hAl, hDl, hWl⟩ =>
    hDn (ElemPlane.line_unique hAW hAl hWl hAn hWn ▸ hDl)
  have s1 : AngCong D A B W' A B :=
    ElemAngleArm.arm (onRay_of_btw_mid hAW'D) (Ne.symm' hAW')
  have s2 : AngCong B A D W A D :=
    ElemAngleArm.arm (onRay_of_btw_mid hAWB) (Ne.symm' hAW)
  have hangA : AngCong B A W' D A W :=
    angCong_trans' (angCong_flip_left (angCong_flip_right (angCong_symm s1)))
      (angCong_flip_right s2)
  have hsas := ElemSAS.sas hnABW' hnADW hABAD hAW'AW hangA
  have hABW' : AngCong A C B A B W' := angCong_trans' hADW (angCong_symm hsas.2.1)
  have hint : InteriorAngle A B C W' :=
    interiorAngle_symm (interiorAngle_of_btw (fun h => hnc h.perm₂₃) hAW'C)
  exact ⟨W', hint, hABW'⟩

/--
**T11d — the greater angle subtends the greater side.**

In the triangle `ABC`, if `∠ACB < ∠CBA` then `AB < AC`.

Euclid's trichotomy: if `AB ≅ AC` then I.5 makes the two base angles congruent, and an angle
cannot be both congruent to and less than another; if `AC < AB` then T11c in the triangle
`ACB` reverses the inequality, against `ElemAngleCN5.angLt_asymm`.  So `AB < AC`.

Blueprint: `Elements.prop_I_19` (`Elements/BookI_19_21.lean`), with its explicit `I18Hyp`
binder removed and **T11c supplied at the point of use instead**.  That is the change that
keeps `I18Hyp` out of the closure. -/
theorem greater_angle_greater_side [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C : P}
    (hnc : ¬ Collinear A B C) (hgt : AngLt A C B C B A) :
    SegLt A B A C := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  rcases segLt_trichotomy (P := P) hAB hAC with h | h | h
  · exact h
  · exact (not_angLt_of_angCong
      (angCong_symm (ElemPlane.angCong_trans (ElemPlane.angCong_rev A B C)
        (prop_I_5 hnc h))) hgt).elim
  · have hlt : AngLt A B C A C B := lesser_side_lesser_angle (fun hc => hnc hc.perm₂₃) h
    exact (ElemAngleCN5.angLt_asymm
      (angLt_congr_left hlt (ElemPlane.angCong_rev A B C)) hgt).elim

end EuclidOrderI8
