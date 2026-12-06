-- `TriIneqHyp`, discharged NEUTRALLY. `investigation/i8-neutral-status`, Phase 2 continuation.
--
-- The target's five-theorem chain
--   `triIneqHyp(sss,bis) <- prop_I_20_unconditional(sss,bis) <- i18Hyp(sss,bis)
--    <- prop_I_18(sss,bis) <- prop_I_16_adjacent(sss,bis) <- prop_I_16_remote(sss,bis)`
-- (`Elements/BookI_16_18.lean`, `Elements/BookI_18_21.lean`) threads `sss : SSSHyp P` and
-- `bis : EquidistOffLineHyp P` through every signature [STAGE-V4 NOTE (WS-E2): `bis` is no
-- longer threaded anywhere — `Elements/BookI_09_12.lean` discharges it at its two
-- application sites through `equidist_off_line`; this ported header is left verbatim as the
-- provenance record, and this file's proofs are unaffected], but each is actually APPLIED (as
-- opposed to merely passed along) at exactly ONE site: `prop_I_10 sss hAC`, inside
-- `prop_I_16_remote`. `NeutralMidpoint.prop_I_10_neutral` (previous file) proves that exact
-- fact with NEITHER hypothesis. This file re-derives the whole chain with that one call
-- substituted; every other line is copied verbatim from the target. The result,
-- `triIneqHyp_neutral`, carries no named hypothesis at all.
--
-- Checked against pinned target commit 7c6ee7a93a5e2a2e20413f1e61157b9efdff16c9. Zero
-- `sorry`. Built with the same `LEAN_PATH` recipe as `NeutralMidpoint.lean`, after it.
module

public import Elements.BookI_18_21
public import Elements.NeutralMidpoint

@[expose] public section


namespace TriIneqNeutral
open Elements

universe u
variable {P : Type u} [ElemPlane P]

/-- AUXILIARY, re-derived locally (the target's own copy is `private` to
`Elements.BookI_16_18`). `Collinear` is a property of the *set* of the three points; the one
transposition used here. -/
theorem coll₁₂ {A B C : P} (h : Collinear A B C) : Collinear B A C :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₂, h₁, h₃⟩

/-- AUXILIARY, re-derived locally (the target's own copy is `private` to
`Elements.BookI_16_18`). A line meets another line in at most one point. -/
theorem off_of_line {O A X : P} {l n : Line P} (hOl : On O l) (hAl : ¬ On A l)
    (hOn : On O n) (hAn : On A n) (hXn : On X n) (hXO : X ≠ O) : ¬ On X l := fun hXl =>
  hAl (by rw [ElemPlane.line_unique hXO hXl hOl hXn hOn]; exact hAn)

/-- **Prop. 1.16, first clause — NEUTRAL.** Verbatim copy of the target's `prop_I_16_remote`
except the one `prop_I_10 sss hAC` call, replaced by
`NeutralMidpoint.prop_I_10_neutral hAC`. -/
theorem prop_I_16_remote_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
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
  obtain ⟨E, hAEC, hAEEC⟩ := NeutralMidpoint.prop_I_10_neutral hAC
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
      (angCong_flip_right (prop_I_15 hAEC hBEF hncAEB))
  have hchain : AngCong B A C A C F :=
    angCong_trans'
      (angCong_trans' (ElemPlane.angCong_rev B A C)
        (ElemAngleArm.arm (onRay_of_btw_mid hAEC) (Ne.symm' hAE) : AngCong C A B E A B))
      (angCong_trans' hEAB
        (ElemAngleArm.arm (onRay_of_btw (ElemPlane.btw_symm hAEC)) hAC :
          AngCong E C F A C F))
  exact angLt_congr_left (cn5_angLt_of_interior hInt) (angCong_symm hchain)

/-- **Prop. 1.16, second clause — NEUTRAL.** -/
theorem prop_I_16_adjacent_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P} (hnc : ¬ Collinear A B C) (hD : Btw B C D) :
    AngLt A B C D C A := by
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨G, hACG⟩ := ElemPlane.btw_extend hAC
  have hncBAC : ¬ Collinear B A C := fun h => hnc (coll₁₂ h)
  exact angLt_vertical hD (ElemPlane.btw_symm hACG)
    (prop_I_16_remote_neutral hncBAC hACG)

/-- **Prop. 1.18 — NEUTRAL.** -/
theorem prop_I_18_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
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
    prop_I_16_adjacent_neutral hnBCD (ElemPlane.btw_symm hADC)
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

/-- **`I18Hyp`, discharged NEUTRALLY.** -/
theorem i18Hyp_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] : I18Hyp P :=
  fun hnc hlt => prop_I_18_neutral hnc hlt

/-- **Prop. 1.20 (exists-form) — NEUTRAL.**  [STAGE-V6 NOTE (WS-B2): `prop_I_20_exists`
no longer takes an `i18` parameter — it consumes `Elements.i18Hyp_order`
(`EuclidOrderI8.lesser_side_lesser_angle`) in place, a route that is itself neutral — so
this call supplies nothing and `i18Hyp_neutral` above survives only as the V4 chain's
record.  The ported header remains the provenance record of the original chain.] -/
theorem prop_I_20_unconditional_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C : P}
    (hnc : ¬ Collinear A B C) :
    ∃ D : P, Btw B A D ∧ SegCong A D A C ∧ SegLt B C B D :=
  prop_I_20_exists hnc

/-- **`TriIneqHyp` — a THEOREM of the neutral base, no named hypothesis anywhere.** -/
theorem triIneqHyp_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] : TriIneqHyp P := by
  intro X Y Z hnc
  obtain ⟨D, hD, hcong, hlt⟩ := prop_I_20_unconditional_neutral hnc
  exact ⟨Y, X, D, hD, segCong_refl Y X, hcong, hlt⟩

/-- info: 'TriIneqNeutral.triIneqHyp_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triIneqHyp_neutral

/--
info: @triIneqHyp_neutral : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P], TriIneqHyp P
-/
#guard_msgs in
#check @triIneqHyp_neutral

end TriIneqNeutral
