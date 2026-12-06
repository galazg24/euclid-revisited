-- UNTRUSTED SCRATCH — constructive attempt at the "copied-crossbar" linearisation lemma,
-- per the reopened investigation. Goal: derive AngSumCongrHyp/AngDiffCongrHyp from the
-- neutral base using crossbar + segment_transfer + SAS + segment C.N.2/C.N.3 +
-- supplements_cong + prop_I_14 + prop_I_26_asa, instead of relying on exact?/apply?.
module

public import Elements.BookI_24_26
public import Elements.BookI_30_34

@[expose] public section


namespace CopiedCrossbar
open Elements

universe u
variable {P : Type u} [ElemPlane P]

/-- **C.N. 3 for angles (subtraction/cancellation) — NEW named hypothesis, not in the
target repository.** Modelled exactly on `AngSumCongrHyp` (C.N. 2 for angles, target's own
`Elements/BookI_30_34.lean`, relocated there from `BookI_46_48.lean` at WS-B3/V6): "if equals
be subtracted from equals, the remainders are equal." Placed here (not in
`I8ConditionalDerivation.lean`) so both that file and `NeutralAngleCN.lean` can share one
definition without a circular import. -/
abbrev AngDiffCongrHyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {a b c d e f g h i a' b' c' d' e' f' g' h' i' : P},
    AngSum a b c d e f g h i → AngSum a' b' c' d' e' f' g' h' i' →
    AngCong g h i g' h' i' → AngCong a b c a' b' c' → AngCong d e f d' e' f'

/-- AUXILIARY.  Rename the last point of an angle along a ray from the vertex. -/
theorem armLast [ElemAngleArm P] {V Y X X' : P} (hray : OnRay V X X') (hX'V : X' ≠ V) :
    AngCong Y V X Y V X' :=
  angCong_trans' (ElemPlane.angCong_rev Y V X)
    (angCong_trans' (ElemAngleArm.arm hray hX'V) (ElemPlane.angCong_rev X' V Y))

/-- **Copied-crossbar linearisation.** Given a genuine angle `∠g h i` cut by an interior
ray through `X`, with crossbar point `Y` (`Btw g Y i`, `Y` on ray `h→X`), and a SECOND
genuine angle `∠g' h' i'` cut by an interior ray through `X'` such that the two
sub-angles `∠g h X ≅ ∠g' h' X'` and `∠X h i ≅ ∠X' h' i'` — construct, by copying the three
radial segments `hg`, `hY`, `hi` onto the rays `h'g'`, `h'X'`, `h'i'`, points `G'`, `Y'`,
`I'` with `Btw G' Y' I'`. -/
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
  -- interior points are never the vertex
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
  -- copy the three radial segments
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
  -- non-collinearity for the two SAS calls in figure 1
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
  -- non-collinearity for the two SAS calls in figure 2: `G'` is on line `h'g'`, `Y'` is on
  -- line `h'X'`, and those two lines are different (`X'` is off `h'g'` by interiority).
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
  -- mirror for the second SAS pair: `X'` is off line `h'i'` too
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
  -- included angle for SAS #1: `∠g h Y ≅ ∠G' h' Y'`
  have hAngGhY : AngCong g h Y G' h' Y' :=
    angCong_trans' (angCong_symm (armLast hHXY hYh))
      (angCong_trans' hgX
        (angCong_trans' (armLast hY'ray hY'ne) (ElemAngleArm.arm hG'ray hG'ne)))
  -- SAS #1
  obtain ⟨hGYcong, hAngG, hAngY1⟩ :=
    ElemSAS.sas hncHGY hncH'G'Y' (segCong_symm hG'seg) (segCong_symm hY'seg) hAngGhY
  -- included angle for SAS #2: `∠Y h i ≅ ∠Y' h' I'`
  have hAngYhi : AngCong Y h i Y' h' I' :=
    angCong_trans' (angCong_symm (ElemAngleArm.arm hHXY hYh))
      (angCong_trans' hXi
        (angCong_trans' (ElemAngleArm.arm hY'ray hY'ne) (armLast hI'ray hI'ne)))
  -- SAS #2
  obtain ⟨hYIcong, hAngY2, hAngI⟩ :=
    ElemSAS.sas hncHYI hncH'Y'I' (segCong_symm hY'seg) (segCong_symm hI'seg) hAngYhi
  -- `G'`, `I'` are separated by line `h'Y'`: `Y'` is interior to `∠G' h' I'` (by
  -- ray-invariance of interiority from `hint'`), and crossbar puts a point of that line
  -- strictly between `G'` and `I'`.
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
  -- supplement of `∠g Y h` at `∠G' Y' h'`, and finish with `prop_I_14`
  have hc : AngCong g Y h G' Y' h' :=
    angCong_trans' (angCong_symm (ElemPlane.angCong_rev h Y g))
      (angCong_trans' hAngY1 (ElemPlane.angCong_rev h' Y' G'))
  have hncGYh : ¬ Collinear g Y h := fun ⟨l, h1, h2, h3⟩ => hncHGY ⟨l, h3, h1, h2⟩
  have hncG'Y'h' : ¬ Collinear G' Y' h' := fun ⟨l, h1, h2, h3⟩ => hncH'G'Y' ⟨l, h3, h1, h2⟩
  obtain ⟨E, hG'Y'E⟩ := ElemPlane.btw_extend (ne₁₂_of_not_collinear hncG'Y'h')
  have hsupp : AngCong h Y i h' Y' E :=
    supplements_cong hGYI hG'Y'E hncGYh hncG'Y'h' hc
  have hEI : AngCong h' Y' I' h' Y' E := angCong_trans' (angCong_symm hAngY2) hsupp
  have hBtw : Btw G' Y' I' := prop_I_14 (Ne.symm hY'ne) hh'lY' hY'lY' hsep hG'Y'E hEI
  have hangG_full : AngCong h g i h' G' I' :=
    angCong_trans' (angCong_symm (armLast (onRay_of_btw hGYI)
      (Ne.symm (ne₁₃_of_not_collinear hnc))))
      (angCong_trans' hAngG (armLast (onRay_of_btw hBtw) (Ne.symm (ne₁₃_of_btw hBtw))))
  have hangI_full : AngCong h i g h' I' G' :=
    angCong_trans' (angCong_symm (armLast (onRay_of_btw (ElemPlane.btw_symm hGYI))
      (ne₁₃_of_not_collinear hnc)))
      (angCong_trans' hAngI (armLast (onRay_of_btw (ElemPlane.btw_symm hBtw)) (ne₁₃_of_btw hBtw)))
  have hgi_seg : SegCong g i G' I' := ElemPlane.cn2_seg hGYI hBtw hGYcong hYIcong
  have hncH'G'I' : ¬ Collinear h' G' I' := by
    rintro ⟨l, hh'l, hG'l, hI'l⟩
    obtain ⟨m, hG'm, hY'm, hI'm⟩ := ElemPlane.btw_collinear hBtw
    have hlm : l = m := ElemPlane.line_unique (ne₁₃_of_btw hBtw) hG'l hI'l hG'm hI'm
    exact hncH'G'Y' ⟨l, hh'l, hG'l, hlm ▸ hY'm⟩
  exact ⟨hBtw, hangG_full, hangI_full, hgi_seg, hncH'G'I'⟩

/-- info: 'CopiedCrossbar.copy_crossbar_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms copy_crossbar_decomposition

end CopiedCrossbar
