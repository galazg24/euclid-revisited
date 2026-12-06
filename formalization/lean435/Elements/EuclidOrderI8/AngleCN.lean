module

public import Elements.EuclidOrderI8.Crossbar

@[expose] public section


/-!
# Euclid-order I.8 — T7, the Common Notions 2 and 3 for angles

Euclid applies C.N. 2 ("equals added to equals") and C.N. 3 ("equals subtracted from
equals") to angles.  The V4 base carries both for *segments* as the fields `cn2_seg` and
`cn3_seg`, and neither for angles; V4 therefore carries them as the named hypotheses
`Elements.AngSumCongrHyp` and `CopiedCrossbar.AngDiffCongrHyp`, discharged in
`Elements/NeutralAngleCN.lean`.

Here they are **theorems, stated without the named-hypothesis abbrevs**.  Spelling the
quantifiers out is not cosmetic: `AngSumCongrHyp` and `AngDiffCongrHyp` are on the research
protocol's forbidden list, and a declaration whose *type* mentions one of them would put
that constant into the final theorem's dependency closure even though it is discharged.
The audit in `research/DEPENDENCY_CLOSURE.json` tests for their absence.

Neither statement is an angle-transfer principle.  Both take two angles that are **already
dissected** and whose corresponding parts are **already congruent**, and conclude about the
remaining part.  Neither recognises a copy of an arbitrary ray inside a congruent angle;
that is exactly what they do not do, and why they are upstream of SSS.  See
`research/CIRCULARITY_REPORT.md` §3.

Blueprints: `NeutralAngleCN.angSumCongr_neutral` and `NeutralAngleCN.angDiffCongr_neutral`,
with `Elements.prop_I_26_asa` replaced by T5 (`early_asa`) and
`CopiedCrossbar.copy_crossbar_decomposition` by T6.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/--
**T7a — C.N. 2 for angles.**

If an interior ray dissects `∠ghi` into parts congruent to `∠abc` and `∠def`, and an
interior ray dissects `∠g'h'i'` into parts congruent to `∠a'b'c'` and `∠d'e'f'`, and the
corresponding parts are congruent, then the wholes are congruent.

Proof: take a crossbar point for the first dissection; copy its two pieces into the second
angle by T6, obtaining two whole triangles with congruent corresponding base, congruent
corresponding endpoint angles and one congruent included side; T5 (ASA) identifies the
remaining whole angle; arm-invariance renames the constructed points back to the original
arms.

Numbered dependencies: I.1, I.2 (inherited, through `segment_transfer`).

Blueprint: `NeutralAngleCN.angSumCongr_neutral`, restated without the `AngSumCongrHyp`
abbrev, with `prop_I_26_asa` → `early_asa` and the crossbar lemma → T6. -/
theorem angSum_congr [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {a b c d e f g h i a' b' c' d' e' f' g' h' i' : P}
    (hs : AngSum a b c d e f g h i) (hs' : AngSum a' b' c' d' e' f' g' h' i')
    (hac : AngCong a b c a' b' c') (hdf : AngCong d e f d' e' f') :
    AngCong g h i g' h' i' := by
  obtain ⟨X, hint, habc, hdef⟩ := hs
  obtain ⟨X', hint', habc', hdef'⟩ := hs'
  have hgX : AngCong g h X g' h' X' :=
    angCong_trans' (angCong_symm habc) (angCong_trans' hac habc')
  have hXi : AngCong X h i X' h' i' :=
    angCong_trans' (angCong_symm hdef) (angCong_trans' hdf hdef')
  obtain ⟨Y, hGYI, hHXY⟩ := ElemAngles.crossbar hint
  obtain ⟨G', Y', I', -, -, -, hG'ray, -, hI'ray, -, hangG, hangI, hgiSeg, hncH'G'I'⟩ :=
    copy_crossbar_decomposition hint hGYI hHXY hint' hgX hXi
  have hnc : ¬ Collinear g h i := notColl_of_interior hint
  have hncHgi : ¬ Collinear h g i := fun ⟨l, h1, h2, h3⟩ => hnc ⟨l, h2, h1, h3⟩
  have hG'ne : G' ≠ h' := Ne.symm (ne₁₂_of_not_collinear hncH'G'I')
  have hI'ne : I' ≠ h' := by
    have : ¬ Collinear h' I' G' := fun ⟨l, h1, h2, h3⟩ => hncH'G'I' ⟨l, h1, h3, h2⟩
    exact Ne.symm (ne₁₂_of_not_collinear this)
  have hcI : AngCong g i h G' I' h' :=
    angCong_trans' (angCong_symm (ElemPlane.angCong_rev h i g))
      (angCong_trans' hangI (ElemPlane.angCong_rev h' I' G'))
  obtain ⟨-, -, hraw⟩ := early_asa hncHgi hncH'G'I' hangG hcI hgiSeg
  have hi'ne : i' ≠ h' :=
    ne₁₂_of_not_collinear (fun ⟨l, h1, h2, h3⟩ => notColl_of_interior hint' ⟨l, h3, h2, h1⟩)
  exact angCong_trans' hraw
    (angCong_trans' (angCong_symm (ElemAngleArm.arm hG'ray hG'ne))
      (armLast (onRay_swap hI'ray hI'ne) hi'ne))

/--
**T7b — C.N. 3 for angles.**

Same two dissections; now the *wholes* and the *first* parts are congruent, and the
conclusion is that the second parts are congruent.

Proof (the blueprint's third-SAS route, which avoids matching a length-controlled point
against a length-uncontrolled crossbar point): copy the two outer radial segments of the
whole source angle onto the target arms and apply SAS to the whole triangles, giving
congruent bases and endpoint angles.  Place `Z` on the ray `G'→I'` at distance `G'Z ≅ gY`
by segment transfer; the strict comparison `gY < gi` transports through the congruent whole
bases, and uniqueness of a congruent point on a fixed ray puts `Z` strictly between `G'` and
`I'`.  A third SAS gives `hY ≅ h'Z`.  Independently transfer `hY` onto the target splitting
ray to get `Y'`; a fourth SAS gives `G'Y' ≅ G'Z`.  `Y'` and `Z` lie on the same side of the
line `h'G'` and are equidistant from both `h'` and `G'`, so **I.7** gives `Y' = Z`.  Segment
C.N. 3 then gives the remaining base pieces congruent, T1 transports the supplement at
`Y`/`Y'`, and T5 (ASA) on the two remainder triangles gives the required congruence.

Numbered dependencies: I.1, I.2 (through `segment_transfer`) and **I.7**.

Blueprint: `NeutralAngleCN.angDiffCongr_neutral`, restated without the `AngDiffCongrHyp`
abbrev, with `prop_I_26_asa` → `early_asa`. -/
theorem angDiff_congr [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {a b c d e f g h i a' b' c' d' e' f' g' h' i' : P}
    (hs : AngSum a b c d e f g h i) (hs' : AngSum a' b' c' d' e' f' g' h' i')
    (hgi : AngCong g h i g' h' i') (hac : AngCong a b c a' b' c') :
    AngCong d e f d' e' f' := by
  obtain ⟨X, hint, habc, hdef⟩ := hs
  obtain ⟨X', hint', habc', hdef'⟩ := hs'
  have hgX : AngCong g h X g' h' X' :=
    angCong_trans' (angCong_symm habc) (angCong_trans' hac habc')
  obtain ⟨Y, hGYI, hHXY⟩ := ElemAngles.crossbar hint
  have hnc : ¬ Collinear g h i := notColl_of_interior hint
  have hnc' : ¬ Collinear g' h' i' := notColl_of_interior hint'
  have hgh : g ≠ h := ne₁₂_of_not_collinear hnc
  have hih : i ≠ h := by
    have : ¬ Collinear i h g := fun ⟨l, h1, h2, h3⟩ => hnc ⟨l, h3, h2, h1⟩
    exact ne₁₂_of_not_collinear this
  have hg'h' : g' ≠ h' := ne₁₂_of_not_collinear hnc'
  have hi'h' : i' ≠ h' := by
    have : ¬ Collinear i' h' g' := fun ⟨l, h1, h2, h3⟩ => hnc' ⟨l, h3, h2, h1⟩
    exact ne₁₂_of_not_collinear this
  have hYh : Y ≠ h := by
    intro he
    obtain ⟨l, hgl, hYl, hil⟩ := ElemPlane.btw_collinear hGYI
    exact hnc ⟨l, hgl, he ▸ hYl, hil⟩
  have hgY : g ≠ Y := ne₁₂_of_btw hGYI
  have hYi : Y ≠ i := ne₂₃_of_btw hGYI
  obtain ⟨G', hG'ray, hG'ne, hG'seg⟩ :=
    segment_transfer (P := P) (Ne.symm hg'h') (Ne.symm hgh)
  obtain ⟨I', hI'ray, hI'ne, hI'seg⟩ :=
    segment_transfer (P := P) (Ne.symm hi'h') (Ne.symm hih)
  obtain ⟨lg', hg'lg', hh'lg'⟩ := ElemPlane.post_1 hg'h'
  have hi'lg' : ¬ On i' lg' := fun h => hnc' ⟨lg', hg'lg', hh'lg', h⟩
  have hG'lg' : On G' lg' := on_of_onRay hG'ray (Ne.symm hg'h') hh'lg' hg'lg'
  have hI'onLg'_of : On I' lg' → On i' lg' := by
    intro hI'lg'
    rcases hI'ray with he | he | hb | hb
    · exact absurd he hI'ne
    · exact he ▸ hI'lg'
    · obtain ⟨m, hh'm, hI'm, hi'm⟩ := ElemPlane.btw_collinear hb
      have hml : m = lg' := ElemPlane.line_unique hI'ne hI'm hh'm hI'lg' hh'lg'
      exact hml ▸ hi'm
    · obtain ⟨m, hh'm, hi'm, hI'm⟩ := ElemPlane.btw_collinear hb
      have hml : m = lg' := ElemPlane.line_unique hI'ne hI'm hh'm hI'lg' hh'lg'
      exact hml ▸ hi'm
  have hncH'G'I' : ¬ Collinear h' G' I' := by
    rintro ⟨l, hh'l, hG'l, hI'l⟩
    have hll : l = lg' := ElemPlane.line_unique (Ne.symm hG'ne) hh'l hG'l hh'lg' hG'lg'
    exact hi'lg' (hI'onLg'_of (hll ▸ hI'l))
  have hncHgi : ¬ Collinear h g i := fun ⟨l, h1, h2, h3⟩ => hnc ⟨l, h2, h1, h3⟩
  have hincWhole : AngCong g h i G' h' I' :=
    angCong_trans' hgi
      (angCong_trans' (ElemAngleArm.arm hG'ray hG'ne) (armLast hI'ray hI'ne))
  obtain ⟨hGIcong, hAngG_whole, hAngI_whole⟩ :=
    ElemSAS.sas hncHgi hncH'G'I' (segCong_symm hG'seg) (segCong_symm hI'seg) hincWhole
  have hncG'h'I' : ¬ Collinear G' h' I' :=
    fun ⟨l, h1, h2, h3⟩ => hncH'G'I' ⟨l, h2, h1, h3⟩
  have hG'I'ne : G' ≠ I' := ne₁₃_of_not_collinear hncG'h'I'
  obtain ⟨Z, hZray, hZne, hZseg⟩ := segment_transfer (P := P) hG'I'ne hgY
  have hltgYgi : SegLt g Y g i := ⟨Y, hGYI, segCong_refl g Y⟩
  have hltG'Z : SegLt G' Z g i := segLt_congr_left (segCong_symm hZseg) hltgYgi
  have hltG'Z' : SegLt G' Z G' I' := segLt_congr_greater hltG'Z hGIcong hG'I'ne
  have hBtw : Btw G' Z I' := by
    obtain ⟨W, hGWI, hZW⟩ := hltG'Z'
    have hWray : OnRay G' I' W := onRay_of_btw_mid hGWI
    have hWne : W ≠ G' := Ne.symm (ne₁₂_of_btw hGWI)
    have : Z = W := onRay_cong_unique hG'I'ne hZray hWray hZne hWne hZW
    exact this ▸ hGWI
  have hncGhY : ¬ Collinear g h Y := by
    rintro ⟨l, hgl, hhl, hYl⟩
    obtain ⟨m, hgm, hYm, him⟩ := ElemPlane.btw_collinear hGYI
    have hlm : l = m := ElemPlane.line_unique hgY hgl hYl hgm hYm
    exact hnc ⟨l, hgl, hhl, hlm ▸ him⟩
  have hncG'h'Z : ¬ Collinear G' h' Z := by
    rintro ⟨l, hG'l, hh'l, hZl⟩
    obtain ⟨m, hG'm, hZm, hI'm⟩ := ElemPlane.btw_collinear hBtw
    have hlm : l = m := ElemPlane.line_unique hZne hZl hG'l hZm hG'm
    exact hncH'G'I' ⟨m, hlm ▸ hh'l, hG'm, hI'm⟩
  have hnchGY : ¬ Collinear h g Y := fun ⟨l, h1, h2, h3⟩ => hncGhY ⟨l, h2, h1, h3⟩
  have hnch'G'Z : ¬ Collinear h' G' Z := fun ⟨l, h1, h2, h3⟩ => hncG'h'Z ⟨l, h2, h1, h3⟩
  have hincThird : AngCong h g Y h' G' Z :=
    angCong_trans' (angCong_symm (armLast (onRay_of_btw_mid hGYI) (Ne.symm hgY)))
      (angCong_trans' hAngG_whole (armLast hZray hZne))
  have hgY_seg : SegCong g Y G' Z := segCong_symm hZseg
  obtain ⟨hYZthird, -, -⟩ := ElemSAS.sas hncGhY hncG'h'Z
    (segCong_flip_right (segCong_flip_left (segCong_symm hG'seg))) hgY_seg hincThird
  have hX'h' : X' ≠ h' := by
    intro he
    obtain ⟨l, hgl, hhl⟩ := ElemPlane.post_1 hg'h'
    exact (hint'.1 l hhl hgl).1 (he ▸ hhl)
  obtain ⟨Y', hY'ray, hY'ne, hY'seg⟩ :=
    segment_transfer (P := P) (Ne.symm hX'h') (Ne.symm hYh)
  have hh'Y'h'Z : SegCong h' Y' h' Z := segCong_trans' hY'seg hYZthird
  have hX'lg' : ¬ On X' lg' := (hint'.1 lg' hh'lg' hg'lg').1
  have hX'onLg'_of_Y' : On Y' lg' → On X' lg' := by
    intro hY'lg'
    rcases hY'ray with he | he | hb | hb
    · exact absurd he hY'ne
    · exact he ▸ hY'lg'
    · obtain ⟨m, hh'm, hY'm, hX'm⟩ := ElemPlane.btw_collinear hb
      have hml : m = lg' := ElemPlane.line_unique hY'ne hY'm hh'm hY'lg' hh'lg'
      exact hml ▸ hX'm
    · obtain ⟨m, hh'm, hX'm, hY'm⟩ := ElemPlane.btw_collinear hb
      have hml : m = lg' := ElemPlane.line_unique hY'ne hY'm hh'm hY'lg' hh'lg'
      exact hml ▸ hX'm
  have hncG'h'Y' : ¬ Collinear G' h' Y' := by
    rintro ⟨l, hG'l, hh'l, hY'l⟩
    have hll : l = lg' := ElemPlane.line_unique (Ne.symm hG'ne) hh'l hG'l hh'lg' hG'lg'
    exact hX'lg' (hX'onLg'_of_Y' (hll ▸ hY'l))
  have hnch'G'Y' : ¬ Collinear h' G' Y' := fun ⟨l, h1, h2, h3⟩ => hncG'h'Y' ⟨l, h2, h1, h3⟩
  have hincFourth : AngCong g h Y G' h' Y' :=
    angCong_trans' (angCong_symm (armLast hHXY hYh))
      (angCong_trans' hgX
        (angCong_trans' (ElemAngleArm.arm hG'ray hG'ne) (armLast hY'ray hY'ne)))
  obtain ⟨hgYG'Y', -, hAngY_fourth⟩ := ElemSAS.sas hnchGY hnch'G'Y'
    (segCong_symm hG'seg) (segCong_symm hY'seg) hincFourth
  have hG'Y'G'Z : SegCong G' Y' G' Z :=
    segCong_trans' (segCong_symm hgYG'Y') hgY_seg
  have hI'lg' : ¬ On I' lg' := by
    intro hI'l
    rcases hI'ray with he | he | hb | hb
    · exact hI'ne he
    · exact hi'lg' (he ▸ hI'l)
    · obtain ⟨m, hh'm, hI'm, hi'm⟩ := ElemPlane.btw_collinear hb
      have hml : m = lg' := ElemPlane.line_unique hI'ne hI'm hh'm hI'l hh'lg'
      exact hi'lg' (hml ▸ hi'm)
    · obtain ⟨m, hh'm, hi'm, hI'm⟩ := ElemPlane.btw_collinear hb
      have hml : m = lg' := ElemPlane.line_unique hI'ne hI'm hh'm hI'l hh'lg'
      exact hi'lg' (hml ▸ hi'm)
  have hY'lg' : ¬ On Y' lg' := fun h => hX'lg' (hX'onLg'_of_Y' h)
  have hSS_Y'X' : SameSide lg' Y' X' :=
    sameSide_of_onRay hh'lg' hY'ray hY'ne hX'lg' hY'lg'
  have hSS_X'i' : SameSide lg' X' i' := (hint'.1 lg' hh'lg' hg'lg')
  have hSS_I'i' : SameSide lg' I' i' :=
    sameSide_of_onRay hh'lg' hI'ray hI'ne hi'lg' hI'lg'
  have hSS_Y'I' : SameSide lg' Y' I' :=
    sameSide_trans hSS_Y'X' (sameSide_trans hSS_X'i' (sameSide_symm hSS_I'i'))
  have hSS_ZI' : SameSide lg' Z I' :=
    sameSide_of_btw_end (ElemPlane.btw_symm hBtw) hG'lg' hI'lg'
  have hSS_Y'Z : SameSide lg' Y' Z :=
    sameSide_trans hSS_Y'I' (sameSide_symm hSS_ZI')
  -- I.7: two points (`h'`, `G'`) equidistant from `Y'` and `Z`, on one side, are the same
  have hY'eqZ : Y' = Z :=
    prop_I_7 (Ne.symm hG'ne) hh'lg' hG'lg' hSS_Y'Z hh'Y'h'Z hG'Y'G'Z
  have hBtwY' : Btw G' Y' I' := hY'eqZ ▸ hBtw
  have hYIseg : SegCong Y i Y' I' := ElemPlane.cn3_seg hGYI hBtwY' hgYG'Y' hGIcong
  have hcSupp : AngCong g Y h G' Y' h' :=
    angCong_trans' (angCong_symm (ElemPlane.angCong_rev h Y g))
      (angCong_trans' hAngY_fourth (ElemPlane.angCong_rev h' Y' G'))
  have hncGYh : ¬ Collinear g Y h := fun ⟨l, h1, h2, h3⟩ => hncGhY ⟨l, h1, h3, h2⟩
  have hncG'Y'h' : ¬ Collinear G' Y' h' := fun ⟨l, h1, h2, h3⟩ => hncG'h'Y' ⟨l, h1, h3, h2⟩
  have hSupp : AngCong h Y i h' Y' I' :=
    supplements_cong hGYI hBtwY' hncGYh hncG'Y'h' hcSupp
  have hY'I'ne : Y' ≠ I' := ne₂₃_of_btw hBtwY'
  have hAngI_remainder : AngCong h i Y h' I' Y' :=
    angCong_trans' (angCong_symm (armLast (onRay_of_btw_mid (ElemPlane.btw_symm hGYI)) hYi))
      (angCong_trans' hAngI_whole
        (armLast (onRay_of_btw_mid (ElemPlane.btw_symm hBtwY')) hY'I'ne))
  have hC_needed : AngCong Y i h Y' I' h' :=
    angCong_trans' (angCong_symm (ElemPlane.angCong_rev h i Y))
      (angCong_trans' hAngI_remainder (ElemPlane.angCong_rev h' I' Y'))
  have hncHYi : ¬ Collinear h Y i := by
    rintro ⟨l, hhl, hYl, hil⟩
    obtain ⟨m, hgm, hYm, him⟩ := ElemPlane.btw_collinear hGYI
    have hlm : l = m := ElemPlane.line_unique hYi hYl hil hYm him
    exact hnc ⟨l, hlm ▸ hgm, hhl, hil⟩
  have hnch'Y'I' : ¬ Collinear h' Y' I' := by
    rintro ⟨l, hh'l, hY'l, hI'l⟩
    obtain ⟨m, hG'm, hY'm, hI'm⟩ := ElemPlane.btw_collinear hBtwY'
    have hlm : l = m := ElemPlane.line_unique hY'I'ne hY'l hI'l hY'm hI'm
    exact hncH'G'I' ⟨l, hh'l, hlm ▸ hG'm, hI'l⟩
  obtain ⟨-, -, hFinal0⟩ := early_asa hncHYi hnch'Y'I' hSupp hC_needed hYIseg
  have hXh : X ≠ h := by
    intro he
    obtain ⟨l, hgl, hhl⟩ := ElemPlane.post_1 hgh
    exact (hint.1 l hhl hgl).1 (he ▸ hhl)
  have hFinal1 : AngCong Y h i Y' h' i' :=
    angCong_trans' hFinal0 (armLast (onRay_swap hI'ray hI'ne) hi'h')
  have hFinal2 : AngCong X h i Y' h' i' :=
    angCong_trans' (angCong_symm (ElemAngleArm.arm (onRay_swap hHXY hYh) hXh)) hFinal1
  have hFinalGoal : AngCong X h i X' h' i' :=
    angCong_trans' hFinal2 (ElemAngleArm.arm (onRay_swap hY'ray hY'ne) hX'h')
  exact angCong_trans' hdef (angCong_trans' hFinalGoal (angCong_symm hdef'))

end EuclidOrderI8
