module

public import Elements.EuclidOrderI8.AngleCN

@[expose] public section


/-!
# Euclid-order I.8 — T8, same-base congruence

Given `A ≠ B` and two off-line points `C`, `D` **each equidistant from `A` and from `B`**,
the angles `∠ACB` and `∠ADB` are congruent, and hence so are `∠CAB` and `∠DAB`.

## Why this is not SSS, and not a disguised form of it

The two triangles here share the **literal base endpoints** `A` and `B`.  The statement
therefore says nothing whatever about two triangles at unrelated vertices, which is exactly
what SSS is for and exactly what the rest of the spine (the perpendicular and
right-triangle-transfer machinery, T13–T15) exists to supply.  Concretely: T8 cannot copy a
triangle, cannot transfer an angle from `D` to `A`, and produces no point.  See
`research/CIRCULARITY_REPORT.md` §4 for the full argument, including the hostile check that
neither its statement nor its proof quantifies over a second, unrelated pair of base points.

In V4 the same fragment is `AngCBADB.angCB_ADB` / `AngCBADB.angCAB_DAB`, introduced
precisely to break the circularity by which `Elements.equidist_along_line` was getting this
fact from `SSSHyp`.

Blueprints: `AngCBADB.angCB_ADB`, `AngCBADB.angCAB_DAB`, with the two named-hypothesis
applications `NeutralAngleCN.angSumCongr_neutral` / `NeutralAngleCN.angDiffCongr_neutral`
redirected to T7a / T7b.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/--
**T8a — same-base congruence, apex angles.**

`A ≠ B`; `C`, `D` off the line `AB`; `AC ≅ AD` and `BC ≅ BD`.  Then `∠ACB ≅ ∠ADB`.

If `C`, `D` are on the same side of `AB`, **I.7** gives `C = D` and the conclusion is
reflexivity.  Otherwise `AB` separates them, so `C-X-D` for some `X` on `AB`, and `X` is the
unique common point of `AB` with the line `CD`.  If `X = A` (or `X = B`) the triangle `BCD`
(resp. `ACD`) is isosceles and **I.5** plus arm-invariance gives the conclusion directly.
Otherwise both isosceles triangles are available, and the three possible orders of `A`, `X`,
`B` on the line are handled by:

* `A-X-B`: the target angles are *sums* of the two congruent pieces — T7a;
* `X-A-B`: they are *remainders* after subtracting congruent pieces — T7b;
* `A-B-X`: the mirrored remainder argument — T7b.

Numbered dependencies: I.5, I.7, plus I.1/I.2 inherited through T7.

Blueprint: `AngCBADB.angCB_ADB`. -/
theorem angCB_ADB [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P} (hAB : A ≠ B) (hnABC : ¬ Collinear A B C) (hnABD : ¬ Collinear A B D)
    (hA : SegCong A C A D) (hB : SegCong B C B D) :
    AngCong A C B A D B := by
  obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
  have hCl : ¬ On C l := fun h => hnABC ⟨l, hAl, hBl, h⟩
  have hDl : ¬ On D l := fun h => hnABD ⟨l, hAl, hBl, h⟩
  rcases sameSide_or_sep hCl hDl with hs | hsep
  · have hCD : C = D := prop_I_7 hAB hAl hBl hs hA hB
    subst hCD
    exact angCong_refl A C B
  · obtain ⟨-, -, X, hXl, hCXD⟩ := hsep
    have hCD : C ≠ D := ne₁₃_of_btw hCXD
    have hCX_ne : C ≠ X := ne₁₂_of_btw hCXD
    have hXD_ne : X ≠ D := ne₂₃_of_btw hCXD
    have hDXC : Btw D X C := ElemPlane.btw_symm hCXD
    have hCX : OnRay C D X := onRay_of_btw_mid hCXD
    have hDX : OnRay D C X := onRay_of_btw_mid hDXC
    have hUniqueX : ∀ (Y : P) (n : Line P), On C n → On D n → On Y n → On Y l → Y = X := by
      intro Y n hCn hDn hYn hYl
      obtain ⟨m, hCm, hXm, hDm⟩ := ElemPlane.btw_collinear hCXD
      have hnm : n = m := ElemPlane.line_unique hCD hCn hDn hCm hDm
      have hYm : On Y m := hnm ▸ hYn
      by_contra hYX
      have hlm : l = m := ElemPlane.line_unique hYX hYl hXl hYm hXm
      exact hCl (hlm ▸ hCm)
    by_cases hXA : X = A
    · have hnBCD : ¬ Collinear B C D := fun hcol => by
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
      · have hnACD : ¬ Collinear A C D := fun hcol => by
          obtain ⟨n, hAn, hCn, hDn⟩ := hcol
          exact hAB (hXB ▸ hUniqueX A n hCn hDn hAn hAl : A = B)
        have hI5 : AngCong A C D A D C := prop_I_5 hnACD hA
        have step1 : AngCong A C D A C X := armLast hCX (Ne.symm hCX_ne)
        have step2 : AngCong A D C A D X := armLast hDX hXD_ne
        have hACX_ADX : AngCong A C X A D X :=
          angCong_trans' (angCong_symm step1) (angCong_trans' hI5 step2)
        exact hXB ▸ hACX_ADX
      · have hnACD : ¬ Collinear A C D := fun hcol => by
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
        have hXCA_XDA : AngCong X C A X D A :=
          angCong_trans' (ElemPlane.angCong_rev X C A)
            (angCong_trans' hACX_ADX (ElemPlane.angCong_rev A D X))
        have hXCB_XDB : AngCong X C B X D B :=
          angCong_trans' (ElemPlane.angCong_rev X C B)
            (angCong_trans' hBCX_BDX (ElemPlane.angCong_rev B D X))
        rcases ElemPlane.btw_total hAl hXl hBl (Ne.symm hXA) hXB hAB
          with hb | hb | hb
        · -- `Btw A X B`: `X` interior to both angles — C.N. 2 for angles (T7a)
          have hint1 : InteriorAngle A C B X :=
            interiorAngle_symm (interiorAngle_of_btw hnABC hb)
          have hint2 : InteriorAngle A D B X :=
            interiorAngle_symm (interiorAngle_of_btw hnABD hb)
          have hsum1 : AngSum A C X X C B A C B :=
            ⟨X, hint1, angCong_refl A C X, angCong_refl X C B⟩
          have hsum2 : AngSum A D X X D B A D B :=
            ⟨X, hint2, angCong_refl A D X, angCong_refl X D B⟩
          exact angSum_congr hsum1 hsum2 hACX_ADX hXCB_XDB
        · -- `Btw X A B`: `A` interior to `∠XCB`/`∠XDB` — C.N. 3 for angles (T7b)
          have hnBXC : ¬ Collinear B X C := by
            rintro ⟨n, hBn, hXn, hCn⟩
            have hnl : n = l := ElemPlane.line_unique (Ne.symm hXB) hBn hXn hBl hXl
            exact hCl (hnl ▸ hCn)
          have hnBXD : ¬ Collinear B X D := by
            rintro ⟨n, hBn, hXn, hDn⟩
            have hnl : n = l := ElemPlane.line_unique (Ne.symm hXB) hBn hXn hBl hXl
            exact hDl (hnl ▸ hDn)
          have hint1 : InteriorAngle X C B A :=
            interiorAngle_of_btw hnBXC (ElemPlane.btw_symm hb)
          have hint2 : InteriorAngle X D B A :=
            interiorAngle_of_btw hnBXD (ElemPlane.btw_symm hb)
          have hsum1 : AngSum X C A A C B X C B :=
            ⟨A, hint1, angCong_refl X C A, angCong_refl A C B⟩
          have hsum2 : AngSum X D A A D B X D B :=
            ⟨A, hint2, angCong_refl X D A, angCong_refl A D B⟩
          exact angDiff_congr hsum1 hsum2 hXCB_XDB hXCA_XDA
        · -- `Btw A B X`: mirrored remainder argument (T7b)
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
          have hBCA_BDA : AngCong B C A B D A :=
            angDiff_congr hsum1 hsum2 hXCA_XDA hXCB_XDB
          exact angCong_trans' (ElemPlane.angCong_rev A C B)
            (angCong_trans' hBCA_BDA (ElemPlane.angCong_rev B D A))

/--
**T8b — same-base congruence, base angles.**

One SAS application on top of T8a.

Blueprint: `AngCBADB.angCAB_DAB`. -/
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

end EuclidOrderI8
