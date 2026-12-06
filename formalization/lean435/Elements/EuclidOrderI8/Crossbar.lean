module

public import Elements.EuclidOrderI8.EarlyASA

@[expose] public section


/-!
# Euclid-order I.8 — T6, copied-crossbar decomposition

Given two angles, each cut by an interior ray, with the two pairs of subangles respectively
congruent, copy the three radial segments of the first figure onto the three rays of the
second and prove that the copied crossbar point still lies **between** the two copied arm
points.

This is a *decomposition* lemma, not a congruence criterion: it assumes both subangle
congruences.  It cannot compare two triangles given only their sides.

Blueprint: `CopiedCrossbar.copy_crossbar_decomposition` (`Elements/CopiedCrossbar.lean`),
reproduced with its single call to the numbered `Elements.prop_I_14` replaced by T2
(`straight_ray_recognition`).  That is the only change; the rest of the proof term is the
blueprint's.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/--
**T6 — copied-crossbar linearisation.**

Given a genuine angle `∠ghi` cut by an interior ray through `X`, with crossbar point `Y`
(`Btw g Y i`, `Y` on ray `h→X`), and a second genuine angle `∠g'h'i'` cut by an interior ray
through `X'` with `∠ghX ≅ ∠g'h'X'` and `∠Xhi ≅ ∠X'h'i'` — copy the three radial segments
`hg`, `hY`, `hi` onto the rays `h'g'`, `h'X'`, `h'i'`, obtaining `G'`, `Y'`, `I'` with
`Btw G' Y' I'`, congruent whole base `gi ≅ G'I'`, and congruent endpoint angles.

The delicate step, and the only place the blueprint reached forward, is the betweenness
`Btw G' Y' I'`: the transferred `Y'` is known only to lie on the intended *ray*.  Crossbar
supplies a point `Z` of that ray strictly between `G'` and `I'`, so the line `h'Y'` separates
`G'` from `I'`; T1 transports the supplement of `∠gYh` to `∠G'Y'h'`; and T2 then identifies
the produced ray, giving `Btw G' Y' I'`.  Segment C.N. 2 gives the whole base and
arm-invariance upgrades the endpoint angles from the subsegments.

Numbered dependencies: I.1, I.2 (through `segment_transfer`), inherited from T1/T2.

Interfaces: all eight; `[ElemAngles]` is used only through `crossbar`. -/
theorem copy_crossbar_decomposition [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g h i X Y g' h' i' X' : P}
    (hint : InteriorAngle g h i X) (hGYI : Btw g Y i) (hHXY : OnRay h X Y)
    (hint' : InteriorAngle g' h' i' X')
    (hgX : AngCong g h X g' h' X') (hXi : AngCong X h i X' h' i') :
    ∃ G' Y' I' : P, SegCong h g h' G' ∧ SegCong h Y h' Y' ∧ SegCong h i h' I' ∧
      OnRay h' g' G' ∧ OnRay h' X' Y' ∧ OnRay h' i' I' ∧ Btw G' Y' I' ∧
      AngCong h g i h' G' I' ∧ AngCong h i g h' I' G' ∧ SegCong g i G' I' ∧
      ¬ Collinear h' G' I' := by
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
  have hXh : X ≠ h := by
    intro he
    obtain ⟨l, hgl, hhl⟩ := ElemPlane.post_1 hgh
    exact (hint.1 l hhl hgl).1 (he ▸ hhl)
  have hX'h' : X' ≠ h' := by
    intro he
    obtain ⟨l, hgl, hhl⟩ := ElemPlane.post_1 hg'h'
    exact (hint'.1 l hhl hgl).1 (he ▸ hhl)
  have hYh : Y ≠ h := by
    intro he
    obtain ⟨l, hgl, hYl, hil⟩ := ElemPlane.btw_collinear hGYI
    exact hnc ⟨l, hgl, he ▸ hYl, hil⟩
  obtain ⟨G', hG'ray, hG'ne, hG'seg⟩ :=
    segment_transfer (P := P) (Ne.symm hg'h') (Ne.symm hgh)
  obtain ⟨I', hI'ray, hI'ne, hI'seg⟩ :=
    segment_transfer (P := P) (Ne.symm hi'h') (Ne.symm hih)
  obtain ⟨Y', hY'ray, hY'ne, hY'seg⟩ :=
    segment_transfer (P := P) (Ne.symm hX'h') (Ne.symm hYh)
  refine ⟨G', Y', I', segCong_symm hG'seg, segCong_symm hY'seg, segCong_symm hI'seg,
    hG'ray, hY'ray, hI'ray, ?_⟩
  have hgY : g ≠ Y := ne₁₂_of_btw hGYI
  have hYi : Y ≠ i := ne₂₃_of_btw hGYI
  have hncHGY : ¬ Collinear h g Y := by
    rintro ⟨l, hhl, hgl, hYl⟩
    obtain ⟨m, hgm, hYm, him⟩ := ElemPlane.btw_collinear hGYI
    have : l = m := ElemPlane.line_unique hgY hgl hYl hgm hYm
    exact hnc ⟨l, hgl, hhl, this ▸ him⟩
  have hncHYI : ¬ Collinear h Y i := by
    rintro ⟨l, hhl, hYl, hil⟩
    obtain ⟨m, hgm, hYm, him⟩ := ElemPlane.btw_collinear hGYI
    have : l = m := ElemPlane.line_unique hYi hYl hil hYm him
    exact hnc ⟨l, this ▸ hgm, hhl, hil⟩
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
  have hncH'G'Y' : ¬ Collinear h' G' Y' := by
    rintro ⟨l, hh'l, hG'l, hY'l⟩
    have hll : l = lg' := ElemPlane.line_unique (Ne.symm hG'ne) hh'l hG'l hh'lg' hG'lg'
    exact hX'lg' (hX'onLg'_of_Y' (hll ▸ hY'l))
  obtain ⟨li', hh'li', hi'li'⟩ := ElemPlane.post_1 (Ne.symm hi'h')
  have hX'li' : ¬ On X' li' := (hint'.2 li' hh'li' hi'li').1
  have hI'li' : On I' li' := on_of_onRay hI'ray (Ne.symm hi'h') hh'li' hi'li'
  have hX'onLi'_of_Y' : On Y' li' → On X' li' := by
    intro hY'li'
    rcases hY'ray with he | he | hb | hb
    · exact absurd he hY'ne
    · exact he ▸ hY'li'
    · obtain ⟨m, hh'm, hY'm, hX'm⟩ := ElemPlane.btw_collinear hb
      have hml : m = li' := ElemPlane.line_unique hY'ne hY'm hh'm hY'li' hh'li'
      exact hml ▸ hX'm
    · obtain ⟨m, hh'm, hX'm, hY'm⟩ := ElemPlane.btw_collinear hb
      have hml : m = li' := ElemPlane.line_unique hY'ne hY'm hh'm hY'li' hh'li'
      exact hml ▸ hX'm
  have hncH'Y'I' : ¬ Collinear h' Y' I' := by
    rintro ⟨l, hh'l, hY'l, hI'l⟩
    have hll : l = li' := ElemPlane.line_unique (Ne.symm hI'ne) hh'l hI'l hh'li' hI'li'
    exact hX'li' (hX'onLi'_of_Y' (hll ▸ hY'l))
  have hAngGhY : AngCong g h Y G' h' Y' :=
    angCong_trans' (angCong_symm (armLast hHXY hYh))
      (angCong_trans' hgX
        (angCong_trans' (armLast hY'ray hY'ne) (ElemAngleArm.arm hG'ray hG'ne)))
  obtain ⟨hGYcong, hAngG, hAngY1⟩ :=
    ElemSAS.sas hncHGY hncH'G'Y' (segCong_symm hG'seg) (segCong_symm hY'seg) hAngGhY
  have hAngYhi : AngCong Y h i Y' h' I' :=
    angCong_trans' (angCong_symm (ElemAngleArm.arm hHXY hYh))
      (angCong_trans' hXi
        (angCong_trans' (ElemAngleArm.arm hY'ray hY'ne) (armLast hI'ray hI'ne)))
  obtain ⟨hYIcong, hAngY2, hAngI⟩ :=
    ElemSAS.sas hncHYI hncH'Y'I' (segCong_symm hY'seg) (segCong_symm hI'seg) hAngYhi
  have hintG'I' : InteriorAngle G' h' I' Y' :=
    interiorAngle_of_onRay
      (interiorAngle_arm' (interiorAngle_arm hint' hG'ray hG'ne hg'h') hI'ray hI'ne hi'h')
      hY'ray hY'ne
  obtain ⟨Z, hG'ZI', hZray⟩ := ElemAngles.crossbar hintG'I'
  obtain ⟨lY', hY'lY', hh'lY'⟩ := ElemPlane.post_1 hY'ne
  have hZlY' : On Z lY' := on_of_onRay hZray (Ne.symm hY'ne) hh'lY' hY'lY'
  have hG'lY' : ¬ On G' lY' := fun h => hncH'G'Y' ⟨lY', hh'lY', h, hY'lY'⟩
  have hI'lY' : ¬ On I' lY' := by
    intro h
    exact hncH'Y'I' ⟨lY', hh'lY', hY'lY', h⟩
  have hsep : Sep lY' G' I' := sep_of_btw hZlY' hG'lY' hI'lY' hG'ZI'
  have hc : AngCong g Y h G' Y' h' :=
    angCong_trans' (angCong_symm (ElemPlane.angCong_rev h Y g))
      (angCong_trans' hAngY1 (ElemPlane.angCong_rev h' Y' G'))
  have hncGYh : ¬ Collinear g Y h := fun ⟨l, h1, h2, h3⟩ => hncHGY ⟨l, h3, h1, h2⟩
  have hncG'Y'h' : ¬ Collinear G' Y' h' := fun ⟨l, h1, h2, h3⟩ => hncH'G'Y' ⟨l, h3, h1, h2⟩
  obtain ⟨E, hG'Y'E⟩ := ElemPlane.btw_extend (ne₁₂_of_not_collinear hncG'Y'h')
  have hsupp : AngCong h Y i h' Y' E :=
    supplements_cong hGYI hG'Y'E hncGYh hncG'Y'h' hc
  have hEI : AngCong h' Y' I' h' Y' E := angCong_trans' (angCong_symm hAngY2) hsupp
  -- T2 replaces the blueprint's `Elements.prop_I_14`
  have hBtw : Btw G' Y' I' :=
    straight_ray_recognition (Ne.symm hY'ne) hh'lY' hY'lY' hsep hG'Y'E hEI
  have hangG_full : AngCong h g i h' G' I' :=
    angCong_trans' (angCong_symm (armLast (onRay_of_btw hGYI)
      (Ne.symm (ne₁₃_of_not_collinear hnc))))
      (angCong_trans' hAngG (armLast (onRay_of_btw hBtw) (Ne.symm (ne₁₃_of_btw hBtw))))
  have hangI_full : AngCong h i g h' I' G' :=
    angCong_trans' (angCong_symm (armLast (onRay_of_btw (ElemPlane.btw_symm hGYI))
      (ne₁₃_of_not_collinear hnc)))
      (angCong_trans' hAngI
        (armLast (onRay_of_btw (ElemPlane.btw_symm hBtw)) (ne₁₃_of_btw hBtw)))
  have hgi_seg : SegCong g i G' I' := ElemPlane.cn2_seg hGYI hBtw hGYcong hYIcong
  have hncH'G'I' : ¬ Collinear h' G' I' := by
    rintro ⟨l, hh'l, hG'l, hI'l⟩
    obtain ⟨m, hG'm, hY'm, hI'm⟩ := ElemPlane.btw_collinear hBtw
    have hlm : l = m := ElemPlane.line_unique (ne₁₃_of_btw hBtw) hG'l hI'l hG'm hI'm
    exact hncH'G'Y' ⟨l, hh'l, hG'l, hlm ▸ hY'm⟩
  exact ⟨hBtw, hangG_full, hangI_full, hgi_seg, hncH'G'I'⟩

end EuclidOrderI8
