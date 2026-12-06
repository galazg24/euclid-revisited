-- `angCB_ADB` / `angCAB_DAB` — extracted to their own file so that both
-- `I8ConditionalDerivation.lean` and `NeutralMidpoint.lean` can import them without a
-- circular dependency (`NeutralMidpoint` needs `angCB_ADB`; `I8ConditionalDerivation`
-- needs both `NeutralMidpoint`'s consumer `TriIneqNeutral` AND these two theorems).
-- Moved verbatim from `I8ConditionalDerivation.lean`, no proof changes.
module

public import Elements.NeutralAngleCN

@[expose] public section


namespace AngCBADB
open Elements

universe u
variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  Rename the last point of an angle along a ray from the vertex (`arm`
renames the first point; this is the mirrored form, via two `angCong_rev` flips). -/
theorem armLast [ElemAngleArm P] {V Y X X' : P} (hray : OnRay V X X') (hX'V : X' ≠ V) :
    AngCong Y V X Y V X' :=
  angCong_trans' (ElemPlane.angCong_rev Y V X)
    (angCong_trans' (ElemAngleArm.arm hray hX'V) (ElemPlane.angCong_rev X' V Y))

/-- **Prop. 1.8, same-base case, angle at the shared base — the fragment PLAN-I7-I8.md §6.3
left half-blocked.**  Given `A ≠ B` and off-line points `C`, `D` each equidistant from `A`
and from `B`, the angles `∠ACB` and `∠ADB` are congruent.  This is the auxiliary step
`Elements/BookI_12_22_23.lean`'s `equidist_along_line` needs and currently gets from
`SSSHyp` (circularly, since `equidist_along_line` is itself a step towards a *dropped*
perpendicular).  Here it is proved instead from `AngSumCongrHyp` (existing, target's own
Prop. 1.47) and `AngDiffCongrHyp` (new, above) — no `SSSHyp`, no `[ElemParallel]`. -/
theorem angCB_ADB [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P} (hAB : A ≠ B) (hnABC : ¬ Collinear A B C) (hnABD : ¬ Collinear A B D)
    (hA : SegCong A C A D) (hB : SegCong B C B D) :
    AngCong A C B A D B := by
  obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
  have hCl : ¬ On C l := fun h => hnABC ⟨l, hAl, hBl, h⟩
  have hDl : ¬ On D l := fun h => hnABD ⟨l, hAl, hBl, h⟩
  rcases sameSide_or_sep hCl hDl with hs | hsep
  · -- `C = D` by Prop. 1.7; the conclusion is reflexivity.
    have hCD : C = D := prop_I_7 hAB hAl hBl hs hA hB
    subst hCD
    exact angCong_refl A C B
  · obtain ⟨-, -, X, hXl, hCXD⟩ := hsep
    have hCD : C ≠ D := ne₁₃_of_btw hCXD
    have hCX_ne : C ≠ X := ne₁₂_of_btw hCXD
    have hXD_ne : X ≠ D := ne₂₃_of_btw hCXD
    have hDXC : Btw D X C := ElemPlane.btw_symm hCXD
    have hCX : OnRay C D X := onRay_of_btw_mid hCXD
    have hDX : OnRay D C X := onRay_of_btw_mid hDXC
    -- `X` is the *unique* point of `l ∩ line CD`: if `Y ≠ X` is on both, `l = line CD ∋ C`.
    have hUniqueX : ∀ (Y : P) (n : Line P), On C n → On D n → On Y n → On Y l → Y = X := by
      intro Y n hCn hDn hYn hYl
      obtain ⟨m, hCm, hXm, hDm⟩ := ElemPlane.btw_collinear hCXD
      have hnm : n = m := ElemPlane.line_unique hCD hCn hDn hCm hDm
      have hYm : On Y m := hnm ▸ hYn
      by_contra hYX
      have hlm : l = m := ElemPlane.line_unique hYX hYl hXl hYm hXm
      exact hCl (hlm ▸ hCm)
    by_cases hXA : X = A
    · -- `A, C, D` collinear; only the `B`-indexed auxiliary fact is usable.
      have hnBCD : ¬ Collinear B C D := fun hcol => by
        obtain ⟨n, hBn, hCn, hDn⟩ := hcol
        exact hAB (hXA ▸ hUniqueX B n hCn hDn hBn hBl : B = A).symm
      have hI5 : AngCong B C D B D C := prop_I_5 hnBCD hB
      have step1 : AngCong B C D B C X := armLast hCX (Ne.symm hCX_ne)
      have step2 : AngCong B D C B D X := armLast hDX hXD_ne
      have hBCX_BDX : AngCong B C X B D X :=
        angCong_trans' (angCong_symm step1) (angCong_trans' hI5 step2)
      have hBCA_BDA : AngCong B C A B D A := hXA ▸ hBCX_BDX
      exact angCong_trans' (ElemPlane.angCong_rev A C B)
        (angCong_trans' hBCA_BDA (ElemPlane.angCong_rev B D A))
    · by_cases hXB : X = B
      · -- mirror: `B, C, D` collinear; only the `A`-indexed auxiliary fact is usable.
        have hnACD : ¬ Collinear A C D := fun hcol => by
          obtain ⟨n, hAn, hCn, hDn⟩ := hcol
          exact hAB (hXB ▸ hUniqueX A n hCn hDn hAn hAl : A = B)
        have hI5 : AngCong A C D A D C := prop_I_5 hnACD hA
        have step1 : AngCong A C D A C X := armLast hCX (Ne.symm hCX_ne)
        have step2 : AngCong A D C A D X := armLast hDX hXD_ne
        have hACX_ADX : AngCong A C X A D X :=
          angCong_trans' (angCong_symm step1) (angCong_trans' hI5 step2)
        exact hXB ▸ hACX_ADX
      · -- genuine case: `X ≠ A`, `X ≠ B`; both auxiliary facts are usable.
        have hnACD : ¬ Collinear A C D := fun hcol => by
          obtain ⟨n, hAn, hCn, hDn⟩ := hcol
          exact hXA (hUniqueX A n hCn hDn hAn hAl).symm
        have hnBCD : ¬ Collinear B C D := fun hcol => by
          obtain ⟨n, hBn, hCn, hDn⟩ := hcol
          exact hXB (hUniqueX B n hCn hDn hBn hBl).symm
        have hI5A : AngCong A C D A D C := prop_I_5 hnACD hA
        have hI5B : AngCong B C D B D C := prop_I_5 hnBCD hB
        have stepA1 : AngCong A C D A C X := armLast hCX (Ne.symm hCX_ne)
        have stepA2 : AngCong A D C A D X := armLast hDX hXD_ne
        have hACX_ADX : AngCong A C X A D X :=
          angCong_trans' (angCong_symm stepA1) (angCong_trans' hI5A stepA2)
        have stepB1 : AngCong B C D B C X := armLast hCX (Ne.symm hCX_ne)
        have stepB2 : AngCong B D C B D X := armLast hDX hXD_ne
        have hBCX_BDX : AngCong B C X B D X :=
          angCong_trans' (angCong_symm stepB1) (angCong_trans' hI5B stepB2)
        -- reorder both to the `X C _` / `X D _` shape shared by `AngSum`/`AngDiff`.
        have hXCA_XDA : AngCong X C A X D A :=
          angCong_trans' (ElemPlane.angCong_rev X C A)
            (angCong_trans' hACX_ADX (ElemPlane.angCong_rev A D X))
        have hXCB_XDB : AngCong X C B X D B :=
          angCong_trans' (ElemPlane.angCong_rev X C B)
            (angCong_trans' hBCX_BDX (ElemPlane.angCong_rev B D X))
        rcases ElemPlane.btw_total hAl hXl hBl (Ne.symm hXA) hXB hAB
          with hb | hb | hb
        · -- `Btw A X B`: `X` interior to `∠ACB`/`∠ADB` — Common Notion 2 (`cn2`).
          have hint1 : InteriorAngle A C B X := interiorAngle_symm (interiorAngle_of_btw hnABC hb)
          have hint2 : InteriorAngle A D B X := interiorAngle_symm (interiorAngle_of_btw hnABD hb)
          have hsum1 : AngSum A C X X C B A C B :=
            ⟨X, hint1, angCong_refl A C X, angCong_refl X C B⟩
          have hsum2 : AngSum A D X X D B A D B :=
            ⟨X, hint2, angCong_refl A D X, angCong_refl X D B⟩
          exact NeutralAngleCN.angSumCongr_neutral hsum1 hsum2 hACX_ADX hXCB_XDB
        · -- `Btw X A B`: `A` interior to `∠XCB`/`∠XDB` — Common Notion 3 (`cn3`).
          have hnBXC : ¬ Collinear B X C := by
            rintro ⟨n, hBn, hXn, hCn⟩
            have hnl : n = l := ElemPlane.line_unique (Ne.symm hXB) hBn hXn hBl hXl
            exact hCl (hnl ▸ hCn)
          have hnBXD : ¬ Collinear B X D := by
            rintro ⟨n, hBn, hXn, hDn⟩
            have hnl : n = l := ElemPlane.line_unique (Ne.symm hXB) hBn hXn hBl hXl
            exact hDl (hnl ▸ hDn)
          have hint1 : InteriorAngle X C B A := interiorAngle_of_btw hnBXC (ElemPlane.btw_symm hb)
          have hint2 : InteriorAngle X D B A := interiorAngle_of_btw hnBXD (ElemPlane.btw_symm hb)
          have hsum1 : AngSum X C A A C B X C B :=
            ⟨A, hint1, angCong_refl X C A, angCong_refl A C B⟩
          have hsum2 : AngSum X D A A D B X D B :=
            ⟨A, hint2, angCong_refl X D A, angCong_refl A D B⟩
          exact NeutralAngleCN.angDiffCongr_neutral hsum1 hsum2 hXCB_XDB hXCA_XDA
        · -- `Btw A B X`: `B` interior to `∠ACX`/`∠ADX` — Common Notion 3 (`cn3`), mirrored.
          have hnAXC : ¬ Collinear A X C := by
            rintro ⟨n, hAn, hXn, hCn⟩
            have hnl : n = l := ElemPlane.line_unique (Ne.symm hXA) hAn hXn hAl hXl
            exact hCl (hnl ▸ hCn)
          have hnAXD : ¬ Collinear A X D := by
            rintro ⟨n, hAn, hXn, hDn⟩
            have hnl : n = l := ElemPlane.line_unique (Ne.symm hXA) hAn hXn hAl hXl
            exact hDl (hnl ▸ hDn)
          have hint1 : InteriorAngle X C A B := interiorAngle_of_btw hnAXC hb
          have hint2 : InteriorAngle X D A B := interiorAngle_of_btw hnAXD hb
          have hsum1 : AngSum X C B B C A X C A :=
            ⟨B, hint1, angCong_refl X C B, angCong_refl B C A⟩
          have hsum2 : AngSum X D B B D A X D A :=
            ⟨B, hint2, angCong_refl X D B, angCong_refl B D A⟩
          have hBCA_BDA : AngCong B C A B D A := NeutralAngleCN.angDiffCongr_neutral hsum1 hsum2 hXCA_XDA hXCB_XDB
          exact angCong_trans' (ElemPlane.angCong_rev A C B)
            (angCong_trans' hBCA_BDA (ElemPlane.angCong_rev B D A))

/-- info: 'AngCBADB.angCB_ADB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angCB_ADB

/-- **Prop. 1.8, same-base case, angle at the shared base `A`.**  One `ElemSAS.sas` call on
top of `angCB_ADB`: this is exactly the fact `equidist_along_line` currently gets from
`SSSHyp`. -/
theorem angCAB_DAB [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P} (hAB : A ≠ B) (hnABC : ¬ Collinear A B C) (hnABD : ¬ Collinear A B D)
    (hA : SegCong A C A D) (hB : SegCong B C B D) :
    AngCong C A B D A B := by
  have hnCAB : ¬ Collinear C A B := fun ⟨m, h1, h2, h3⟩ => hnABC ⟨m, h2, h3, h1⟩
  have hnDAB : ¬ Collinear D A B := fun ⟨m, h1, h2, h3⟩ => hnABD ⟨m, h2, h3, h1⟩
  have hCA_DA : SegCong C A D A := segCong_flip_right (segCong_flip_left hA)
  have hCB_DB : SegCong C B D B := segCong_flip_right (segCong_flip_left hB)
  exact (ElemSAS.sas hnCAB hnDAB hCA_DA hCB_DB
    (angCB_ADB hAB hnABC hnABD hA hB)).2.1

/-- info: 'AngCBADB.angCAB_DAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angCAB_DAB

end AngCBADB
