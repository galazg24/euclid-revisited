-- UNTRUSTED SCRATCH — neutral derivations of AngSumCongrHyp / AngDiffCongrHyp using
-- `copy_crossbar_decomposition`, per the reopened investigation.
module

public import Elements.BookI_24_26
public import Elements.BookI_30_34
public import Elements.CopiedCrossbar

@[expose] public section


namespace NeutralAngleCN
open Elements CopiedCrossbar

universe u
variable {P : Type u} [ElemPlane P]

/-- **`AngSumCongrHyp`, NEUTRALLY, from `copy_crossbar_decomposition` and `prop_I_26_asa`.**
No `SSSHyp`, no `AngleTransferHyp`, no `[ElemParallel]`. -/
theorem angSumCongr_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] : AngSumCongrHyp P := by
  intro a b c d e f g h i a' b' c' d' e' f' g' h' i' hs hs' hac hdf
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
  obtain ⟨-, -, hraw⟩ := prop_I_26_asa hncHgi hncH'G'I' hangG hcI hgiSeg
  have hi'ne : i' ≠ h' :=
    ne₁₂_of_not_collinear (fun ⟨l, h1, h2, h3⟩ => notColl_of_interior hint' ⟨l, h3, h2, h1⟩)
  exact angCong_trans' hraw
    (angCong_trans' (angCong_symm (ElemAngleArm.arm hG'ray hG'ne))
      (armLast (onRay_swap hI'ray hI'ne) hi'ne))

/-- info: 'NeutralAngleCN.angSumCongr_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angSumCongr_neutral

/-!
## `AngDiffCongrHyp` — the third-SAS route

Instead of matching a length-controlled `Y'` against a crossbar-produced, length-
uncontrolled `Z`, construct `Z` DIRECTLY with the length that makes the match trivial:
place `Z` on the ray `G' → I'` (not `h' → X'`) at distance `SegCong G' Z g Y` by
`segment_transfer`, prove `Btw G' Z I'` from `Btw g Y i` transported through the two
whole-triangle side congruences via `segLt_congr_left`/`segLt_congr_greater` plus
`onRay_cong_unique`, then get `SegCong h Y h' Z` from a THIRD `SAS` application (apex `g`,
legs `gh`/`gY` vs `G'h'`/`G'Z`) — sidestepping the original two-vs-one sub-triangle-SAS
asymmetry entirely, since this route never needs a second sub-triangle SAS on the
`h`-side at all.
-/
theorem angDiffCongr_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] : AngDiffCongrHyp P := by
  intro a b c d e f g h i a' b' c' d' e' f' g' h' i' hs hs' hgi hac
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
  have hgi_ne : g ≠ i := ne₁₃_of_not_collinear hnc
  -- copy `G'`, `I'` (the outer legs)
  obtain ⟨G', hG'ray, hG'ne, hG'seg⟩ :=
    segment_transfer (P := P) (Ne.symm hg'h') (Ne.symm hgh)
  obtain ⟨I', hI'ray, hI'ne, hI'seg⟩ :=
    segment_transfer (P := P) (Ne.symm hi'h') (Ne.symm hih)
  -- `¬Collinear h' G' I'`, exactly as for `copy_crossbar_decomposition`'s `Y'`-version,
  -- but for `I'` on ray `h'i'` directly (no interior point needed).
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
  -- whole-triangle SAS: apex `h`/`h'`, legs `hg`/`h'G'`, `hi`/`h'I'`
  have hncHgi : ¬ Collinear h g i := fun ⟨l, h1, h2, h3⟩ => hnc ⟨l, h2, h1, h3⟩
  have hincWhole : AngCong g h i G' h' I' :=
    angCong_trans' hgi
      (angCong_trans' (ElemAngleArm.arm hG'ray hG'ne) (armLast hI'ray hI'ne))
  obtain ⟨hGIcong, hAngG_whole, hAngI_whole⟩ :=
    ElemSAS.sas hncHgi hncH'G'I' (segCong_symm hG'seg) (segCong_symm hI'seg) hincWhole
  -- `G' ≠ I'`
  have hncG'h'I' : ¬ Collinear G' h' I' :=
    fun ⟨l, h1, h2, h3⟩ => hncH'G'I' ⟨l, h2, h1, h3⟩
  have hG'I'ne : G' ≠ I' := ne₁₃_of_not_collinear hncG'h'I'
  -- `Z`, on ray `G' → I'`, at distance matching `g Y` — NOT via crossbar.
  obtain ⟨Z, hZray, hZne, hZseg⟩ := segment_transfer (P := P) hG'I'ne hgY
  -- `Btw G' Z I'`: transport `SegLt g Y g i` through the whole-triangle side congruences.
  have hltgYgi : SegLt g Y g i := ⟨Y, hGYI, segCong_refl g Y⟩
  have hltG'Z : SegLt G' Z g i := segLt_congr_left (segCong_symm hZseg) hltgYgi
  have hltG'Z' : SegLt G' Z G' I' := segLt_congr_greater hltG'Z hGIcong hG'I'ne
  have hBtw : Btw G' Z I' := by
    obtain ⟨W, hGWI, hZW⟩ := hltG'Z'
    have hWray : OnRay G' I' W := onRay_of_btw_mid hGWI
    have hWne : W ≠ G' := Ne.symm (ne₁₂_of_btw hGWI)
    have : Z = W := onRay_cong_unique hG'I'ne hZray hWray hZne hWne hZW
    exact this ▸ hGWI
  -- `¬Collinear g h Y` and `¬Collinear G' h' Z`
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
  -- included angle for the THIRD SAS: `∠h g Y ≅ ∠h' G' Z`
  have hincThird : AngCong h g Y h' G' Z :=
    angCong_trans' (angCong_symm (armLast (onRay_of_btw_mid hGYI) (Ne.symm hgY)))
      (angCong_trans' hAngG_whole (armLast hZray hZne))
  -- THIRD SAS: apex `g`/`G'`, legs `gh`/`G'h'`, `gY`/`G'Z`
  have hgY_seg : SegCong g Y G' Z := segCong_symm hZseg
  obtain ⟨hYZthird, -, -⟩ := ElemSAS.sas hncGhY hncG'h'Z
    (segCong_flip_right (segCong_flip_left (segCong_symm hG'seg))) hgY_seg hincThird
  -- Now identify `Y'` (the length-`hY`-matched point on ray `h'X'`) with `Z`.
  have hX'h' : X' ≠ h' := by
    intro he
    obtain ⟨l, hgl, hhl⟩ := ElemPlane.post_1 hg'h'
    exact (hint'.1 l hhl hgl).1 (he ▸ hhl)
  obtain ⟨Y', hY'ray, hY'ne, hY'seg⟩ :=
    segment_transfer (P := P) (Ne.symm hX'h') (Ne.symm hYh)
  -- `SegCong h' Y' h' Z`, chaining through `hY`.
  have hh'Y'h'Z : SegCong h' Y' h' Z :=
    segCong_trans' hY'seg hYZthird
  -- `¬Collinear G' h' Y'`: `Y'` is on ray `h'X'`, `X'` is off line `h'g'` (interiority),
  -- and line `h'g'` = line `h'G'`.
  obtain ⟨lg', hg'lg', hh'lg'⟩ := ElemPlane.post_1 hg'h'
  have hX'lg' : ¬ On X' lg' := (hint'.1 lg' hh'lg' hg'lg').1
  have hG'lg' : On G' lg' := on_of_onRay hG'ray (Ne.symm hg'h') hh'lg' hg'lg'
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
  -- FOURTH SAS (apex `h`/`h'`): `∠g h Y ≅ ∠G' h' Y'`, sides `hg≅h'G'`, `hY≅h'Y'` — gives
  -- `SegCong g Y G' Y'`, hence (with `hgY_seg`) `SegCong G' Y' G' Z` by transitivity.
  have hincFourth : AngCong g h Y G' h' Y' :=
    angCong_trans' (angCong_symm (armLast hHXY hYh))
      (angCong_trans' hgX
        (angCong_trans' (ElemAngleArm.arm hG'ray hG'ne) (armLast hY'ray hY'ne)))
  obtain ⟨hgYG'Y', -, hAngY_fourth⟩ := ElemSAS.sas hnchGY hnch'G'Y'
    (segCong_symm hG'seg) (segCong_symm hY'seg) hincFourth
  have hG'Y'G'Z : SegCong G' Y' G' Z :=
    segCong_trans' (segCong_symm hgYG'Y') hgY_seg
  -- `SameSide lg' Y' Z` (`lg'` = line `h'G' = h'g'`), to finish with `prop_I_7`.
  have hi'lg' : ¬ On i' lg' := fun h => hnc' ⟨lg', hg'lg', hh'lg', h⟩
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
  -- `prop_I_7`: two points (`h'`, `G'`) equidistant from `Y'` and `Z`, same side ⟹ equal.
  have hY'eqZ : Y' = Z :=
    prop_I_7 (Ne.symm hG'ne) hh'lg' hG'lg' hSS_Y'Z hh'Y'h'Z hG'Y'G'Z
  have hBtwY' : Btw G' Y' I' := hY'eqZ ▸ hBtw
  -- Segment C.N.3: `Y i ≅ Y' I'`.
  have hYIseg : SegCong Y i Y' I' := ElemPlane.cn3_seg hGYI hBtwY' hgYG'Y' hGIcong
  -- Supplement: the angle at `Y`/`Y'` toward `h`/`h'` and `g`/`G'` (from the fourth SAS)
  -- supplements to the angle toward `i`/`I'`.
  have hcSupp : AngCong g Y h G' Y' h' :=
    angCong_trans' (angCong_symm (ElemPlane.angCong_rev h Y g))
      (angCong_trans' hAngY_fourth (ElemPlane.angCong_rev h' Y' G'))
  have hncGYh : ¬ Collinear g Y h := fun ⟨l, h1, h2, h3⟩ => hncGhY ⟨l, h1, h3, h2⟩
  have hncG'Y'h' : ¬ Collinear G' Y' h' := fun ⟨l, h1, h2, h3⟩ => hncG'h'Y' ⟨l, h1, h3, h2⟩
  have hSupp : AngCong h Y i h' Y' I' :=
    supplements_cong hGYI hBtwY' hncGYh hncG'Y'h' hcSupp
  -- Arm-rename the whole-triangle base angle at `i`/`I'` to the remainder shape.
  have hY'I'ne : Y' ≠ I' := ne₂₃_of_btw hBtwY'
  have hAngI_remainder : AngCong h i Y h' I' Y' :=
    angCong_trans' (angCong_symm (armLast (onRay_of_btw_mid (ElemPlane.btw_symm hGYI)) hYi))
      (angCong_trans' hAngI_whole
        (armLast (onRay_of_btw_mid (ElemPlane.btw_symm hBtwY')) hY'I'ne))
  have hC_needed : AngCong Y i h Y' I' h' :=
    angCong_trans' (angCong_symm (ElemPlane.angCong_rev h i Y))
      (angCong_trans' hAngI_remainder (ElemPlane.angCong_rev h' I' Y'))
  -- `prop_I_26_asa` on the remainder triangles `h Y i` / `h' Y' I'`.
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
  obtain ⟨-, -, hFinal0⟩ := prop_I_26_asa hncHYi hnch'Y'I' hSupp hC_needed hYIseg
  -- Rename `Y → X`, `Y' → X'`, `I' → i'` to reach the exact `AngDiffCongrHyp` conclusion.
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

/-- info: 'NeutralAngleCN.angDiffCongr_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angDiffCongr_neutral

/-!
## `TriIneqHyp` — RESOLVED (see `TriIneqNeutral.lean`)

This section originally isolated `TriIneqHyp`'s remaining obstruction to one angle-
comparison fact, `AngCong A C D B C D`, inside the target's `prop_I_10` (segment bisection):
the apex angle at `C`, comparing the arm toward `A` against the arm toward `B`, across the
double-apex pair `C, D` from `exists_apex_pair`. That fact is a THIRD angle-comparison
shape, distinct from both `angCB_ADB` (angle at `C` vs angle at `D`) and `angCAB_DAB`
(angle at a shared base point) above.

It has since been proved — see `AngCBADB.angCB_ADB` applied with the two point-pairs
swapped (`(A, B, C, D) := (C, D, A, B)`), giving `AngCong C A D C B D` directly, then one
`ElemSAS.sas` for the target's exact shape. `prop_I_10` also needed a second, independently
discovered fix: the target's OTHER hypothesis there, `EquidistOffLineHyp`, is bypassed
entirely by calling the target's own unconditional `Elements.equidist_off_line`
(`Elements/BookI_Equidist.lean`) with trivial side conditions, rather than the
`SegNondegHyp`-dependent wrapper. See `NeutralMidpoint.lean` for the full construction and
`TriIneqNeutral.lean` for the rebuilt five-theorem chain, `triIneqHyp_neutral : TriIneqHyp P`
— no named hypothesis anywhere.
-/

end NeutralAngleCN
