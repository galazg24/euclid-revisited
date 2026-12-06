module

public import Elements.EuclidOrderI8.CircleCut

@[expose] public section


/-!
# Euclid-order I.8 — T14 and T15, the perpendicular machinery

  * **T14** — a perpendicular can be **dropped** from any off-line point (the content of
    I.12), via the mirror apex of T13.
  * **T15** — a perpendicular can be **erected** at any point of a line, on a chosen side;
    and the base angle of a right triangle can be transferred to any ray, on any chosen
    side.

## Why dropping, not erecting

The V4 Postulate-5 route (`Elements.angleTransfer_side_controlled`) erects a perpendicular
*at* a point of the source angle's arm and needs it to *meet* the other arm.  Neutrally that
can genuinely fail — it is the hyperbolic angle of parallelism — and that failure is exactly
where the parallel proof invokes Post. 5.  Dropping a perpendicular from the free arm point
onto the line of the other arm always produces a foot, so there is no "does it meet" step
at all.

## Where the single cross-vertex seed lives

T15b is the one place in the whole spine where an angle congruence between two *unrelated*
vertices is created from nothing, and it is created by **Postulate 4** — equality of right
angles, the field `ElemAngles.post_4`.  Every other cross-figure angle congruence in the
development is obtained by SAS from data that already contains one.  T15b is therefore
strictly weaker than arbitrary angle transfer: its source angle must already be the base
angle of a right triangle.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/-! ## §1  T14 — the dropped perpendicular -/

/--
**T14a — every point of the base line is equidistant from a mirror pair.**

If `A ≠ B` lie on `l`, `C` and `D` are off `l`, and `C`, `D` are equidistant from `A` and
from `B`, then *every* `H` on `l` is equidistant from `C` and `D`.

For `H = A` this is the hypothesis.  Otherwise T8b gives `∠CAB ≅ ∠DAB`, and the position of
`H` on `l` relative to the ray `A→B` decides how that is transported to `∠HAC ≅ ∠HAD`:
if `H` is on the ray `A→B`, by arm-invariance; if `H-A-B`, by **T1**'s supplement transport.
SAS on `HAC` versus `HAD` (common side `AH`, `AC ≅ AD`, that included angle) then gives
`HC ≅ HD`.

Blueprint: `I8Derivation.equidist_along_line'`, with `AngCBADB.angCAB_DAB` → T8b and
`Elements.supplements_cong` → T1. -/
theorem equidist_along_line [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {l : Line P} {A B C D H : P} (hAB : A ≠ B) (hAl : On A l) (hBl : On B l)
    (hCl : ¬ On C l) (hDl : ¬ On D l) (hHl : On H l)
    (hA : SegCong A C A D) (hB : SegCong B C B D) :
    SegCong H C H D := by
  by_cases hHA : H = A
  · rw [hHA]; exact hA
  · have hAH : A ≠ H := fun h => hHA h.symm
    have hnABC : ¬ Collinear A B C := not_collinear_of_off_line hAB hAl hBl hCl
    have hnABD : ¬ Collinear A B D := not_collinear_of_off_line hAB hAl hBl hDl
    have hbase : AngCong B A C B A D :=
      angCong_trans' (angCong_symm (ElemPlane.angCong_rev C A B))
        (angCong_trans' (angCAB_DAB hAB hnABC hnABD hA hB)
          (ElemPlane.angCong_rev D A B))
    have hkey : AngCong H A C H A D := by
      have hpos : OnRay A B H ∨ Btw H A B := by
        by_cases hHB : H = B
        · refine Or.inl ?_; rw [hHB]; exact onRay_self A B
        · rcases ElemPlane.btw_total hAl hBl hHl hAB (Ne.symm' hHB) hAH with h | h | h
          · exact Or.inl (onRay_of_btw h)
          · exact Or.inr (ElemPlane.btw_symm h)
          · exact Or.inl (onRay_of_btw_mid h)
      rcases hpos with hray | hbtw
      · have h1 : AngCong B A C H A C := ElemAngleArm.arm hray (Ne.symm' hAH)
        have h2 : AngCong B A D H A D := ElemAngleArm.arm hray (Ne.symm' hAH)
        exact angCong_comp (angCong_symm h1) (angCong_comp hbase h2)
      · have hnBAC : ¬ Collinear B A C := fun ⟨m, h₁, h₂, h₃⟩ => hnABC ⟨m, h₂, h₁, h₃⟩
        have hnBAD : ¬ Collinear B A D := fun ⟨m, h₁, h₂, h₃⟩ => hnABD ⟨m, h₂, h₁, h₃⟩
        have hBAH : Btw B A H := ElemPlane.btw_symm hbtw
        exact angCong_comp (ElemPlane.angCong_rev H A C)
          (angCong_comp (supplements_cong hBAH hBAH hnBAC hnBAD hbase)
            (ElemPlane.angCong_rev D A H))
    exact (ElemSAS.sas (not_collinear_of_off_line hAH hAl hHl hCl)
      (not_collinear_of_off_line hAH hAl hHl hDl) (segCong_refl A H) hA hkey).1

/--
**T14b — the foot of a mirror pair carries a right angle.**

If `C`, `D` are off `l`, `H` and `W ≠ H` are on `l`, `H` and `W` are each equidistant from
`C` and `D`, and `C-H-D`, then `∠WHC` is right.

T8b on the shared base `HW` gives `∠WHC ≅ ∠WHD`.  Produce `WH` beyond `H` to `Z`; since
`C-H-D`, **T3** identifies `∠WHD` with the adjacent `∠CHZ`.  So `∠WHC ≅ ∠CHZ` with
`Btw W H Z` — which is exactly `IsRight W H C` under Def. 1.10 as the base states it.

Blueprint: `I8Derivation.right_at_foot'`, with `AngCBADB.angCAB_DAB` → T8b and
`Elements.prop_I_15` → T3. -/
theorem right_at_foot [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {l : Line P} {C D H W : P} (hCl : ¬ On C l) (hDl : ¬ On D l)
    (hHl : On H l) (hWl : On W l) (hWH : W ≠ H)
    (hH : SegCong H C H D) (hW : SegCong W C W D) (hCHD : Btw C H D) :
    IsRight W H C := by
  have hnWHC : ¬ Collinear W H C := not_collinear_of_off_line hWH hWl hHl hCl
  have hnWHD : ¬ Collinear W H D := not_collinear_of_off_line hWH hWl hHl hDl
  have hnHWC : ¬ Collinear H W C := fun ⟨m, h₁, h₂, h₃⟩ => hnWHC ⟨m, h₂, h₁, h₃⟩
  have hnHWD : ¬ Collinear H W D := fun ⟨m, h₁, h₂, h₃⟩ => hnWHD ⟨m, h₂, h₁, h₃⟩
  have hkey : AngCong W H C W H D :=
    angCong_trans' (angCong_symm (ElemPlane.angCong_rev C H W))
      (angCong_trans' (angCAB_DAB (Ne.symm' hWH) hnHWC hnHWD hH hW)
        (ElemPlane.angCong_rev D H W))
  obtain ⟨Z, hWHZ⟩ := ElemPlane.btw_extend hWH
  have hvert : AngCong W H D C H Z := vertical_angles hWHZ (ElemPlane.btw_symm hCHD) hnWHD
  exact ⟨hnWHC, Z, hWHZ,
    angCong_comp (angCong_comp hkey hvert) (ElemPlane.angCong_rev C H Z)⟩

/--
**T14 — a perpendicular can be dropped from any off-line point.**

For `C` off `l` there are distinct `H`, `W` on `l` with `∠WHC` right.  This is the content
of Prop. 1.12, proved here as an unnumbered lemma and *without* the triangle-inequality
hypothesis: T12c supplies the three side-sums directly.

Take two points `A ≠ B` of `l` (`line_two_points`).  T13b produces the mirror apex `D`,
separated from `C` by `l`, with `AC ≅ AD` and `BC ≅ BD`; the separation gives the foot `H`
on `l` with `C-H-D`.  T14a shows `H` — indeed every point of `l` — is equidistant from `C`
and `D`.  For the second point of `l` choose `A`, unless `H = A`, in which case choose `B`;
either way `W ≠ H` and `W` is equidistant from `C` and `D` by hypothesis.  T14b then gives
`IsRight W H C`.

Numbered dependencies: I.1, I.2, I.3, I.5, I.7 (all inherited).

Blueprint: `I8Derivation.prop_I_12'`, with `TriIneqNeutral.triIneqHyp_neutral` replaced by
T12c, the circle/selection passage replaced by T13b, and the two helpers by T14a/T14b. -/
theorem dropped_perpendicular [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {l : Line P} {C : P} (hCl : ¬ On C l) :
    ∃ H W : P, On H l ∧ On W l ∧ W ≠ H ∧ IsRight W H C := by
  obtain ⟨A, B, hAB, hAl, hBl⟩ := ElemPlane.line_two_points (P := P) l
  obtain ⟨D, hDl, hAD, hBD, hsep⟩ := mirror_apex hAB hAl hBl hCl
  obtain ⟨-, -, H, hHl, hCHD⟩ := hsep
  have hH : SegCong H C H D := equidist_along_line hAB hAl hBl hCl hDl hHl hAD hBD
  by_cases hHA : H = A
  · have hBH : B ≠ H := by rw [hHA]; exact Ne.symm' hAB
    exact ⟨H, B, hHl, hBl, hBH, right_at_foot hCl hDl hHl hBl hBH hH hBD hCHD⟩
  · have hAH : A ≠ H := fun h => hHA h.symm
    exact ⟨H, A, hHl, hAl, hAH, right_at_foot hCl hDl hHl hAl hAH hH hAD hCHD⟩

/-! ## §2  T15 — erecting a perpendicular, and transferring a right-triangle base angle -/

/--
**T15a — a perpendicular erected at a chosen point, on a chosen side.**

At any point `F` of any line `l` a perpendicular can be erected whose apex `E` lies on the
same side of `l` as a given point `Q`; and the right angle stands against *every* other
point of `l`.

Euclid's I.11 proves `∠GFE ≅ ∠HFE` by I.8 (SSS), which would be flatly circular here.
Instead `F` is *constructed* as the equal-distance point between `W` and `H` rather than
found: produce `WF` through `F` to `H` with `FH ≅ FW`, take `E` on `Q`'s side with
`WE ≅ HE` (the two-circle construction of I.1, side-controlled), and let **I.5** in the
isosceles triangle `WEH` plus arm-invariance supply SAS's included angle.  SAS on `WEF`
versus `HEF` gives `∠WFE ≅ ∠HFE`, which with `Btw W F H` is Def. 1.10.

Propagation from `W` to an arbitrary `X` of `l` is by arm-invariance, the supplement rule
and congruence-of-right-angles — all early.

Blueprint: `Elements.exists_perp` (`Elements/BookI_transfer.lean`).  Its own closure was
already free of I.9+ and of `[ElemParallel]`; it is reproduced because its home module is
the Postulate-5 module. -/
theorem exists_perp [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] {l : Line P} {F Q : P} (hFl : On F l) (hQl : ¬ On Q l) :
    ∃ E : P, ¬ On E l ∧ SameSide l E Q ∧
      ∀ {X : P}, On X l → X ≠ F → IsRight X F E := by
  obtain ⟨P₁, P₂, h₁₂, h₁l, h₂l⟩ := ElemPlane.line_two_points (P := P) l
  obtain ⟨W, hWl, hWF⟩ : ∃ W, On W l ∧ W ≠ F := by
    by_cases h : P₁ = F
    · exact ⟨P₂, h₂l, fun he => h₁₂ (h.trans he.symm)⟩
    · exact ⟨P₁, h₁l, h⟩
  obtain ⟨V, hV⟩ := ElemPlane.btw_extend hWF
  have hFV : F ≠ V := ne₂₃_of_btw hV
  have hVl : On V l := on₃_of_btw hV hWl hFl
  obtain ⟨H, hHray, hHF, hHmem⟩ :=
    ElemCircleRay.circle_ray (P := P) (⟨F, W, hWF⟩ : Circle P) (Ne.symm' hFV)
  have hWFH : Btw W F H := btw_of_onRay_extend hV hHray hHF
  have hHl : On H l := on_of_onRay hHray hFV hFl hVl
  have hWH : W ≠ H := ne₁₃_of_btw hWFH
  obtain ⟨E, hEl, hEQ, hWE, hHE⟩ := exists_equidistant_apex hWH hWl hHl hQl
  have h1 : SegCong W E H E :=
    segCong_trans' hWE (segCong_trans' (ElemPlane.segCong_rev W H) (segCong_symm hHE))
  have hEWH : SegCong E W E H := segCong_flip_right (segCong_flip_left h1)
  have hncWHE : ¬ Collinear W H E := not_collinear_of_off_line hWH hWl hHl hEl
  have hncEWH : ¬ Collinear E W H := fun ⟨n, ha, hb, hc⟩ => hncWHE ⟨n, hb, hc, ha⟩
  have hI5 : AngCong E W H E H W := prop_I_5 hncEWH hEWH
  have harm₁ : AngCong H W E F W E :=
    ElemAngleArm.arm (onRay_of_btw_mid hWFH) (Ne.symm' hWF)
  have harm₂ : AngCong W H E F H E :=
    ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hWFH)) (Ne.symm' hHF)
  have hinc : AngCong E W F E H F :=
    angCong_trans' (ElemPlane.angCong_rev E W F)
      (angCong_trans' (angCong_symm harm₁)
        (angCong_trans' (ElemPlane.angCong_rev H W E)
          (angCong_trans' hI5
            (angCong_trans' (ElemPlane.angCong_rev E H W)
              (angCong_trans' harm₂ (ElemPlane.angCong_rev F H E))))))
  have hncWFE : ¬ Collinear W F E := not_collinear_of_off_line hWF hWl hFl hEl
  have hncWEF : ¬ Collinear W E F := fun ⟨n, ha, hb, hc⟩ => hncWFE ⟨n, ha, hc, hb⟩
  have hncHFE : ¬ Collinear H F E := not_collinear_of_off_line hHF hHl hFl hEl
  have hncHEF : ¬ Collinear H E F := fun ⟨n, ha, hb, hc⟩ => hncHFE ⟨n, ha, hc, hb⟩
  have hWF_HF : SegCong W F H F :=
    segCong_flip_right (segCong_flip_left (segCong_symm hHmem))
  obtain ⟨-, -, hkey⟩ := ElemSAS.sas hncWEF hncHEF h1 hWF_HF hinc
  have hbase : IsRight W F E := ⟨hncWFE, H, hWFH, hkey⟩
  refine ⟨E, hEl, hEQ, ?_⟩
  intro X hXl hXF
  by_cases hXW : X = W
  · exact hXW ▸ hbase
  rcases ElemPlane.btw_total hWl hFl hXl hWF (Ne.symm' hXF) (fun he => hXW he.symm)
    with hb | hb | hb
  · exact isRight_supp hbase hb
  · exact isRight_congr hbase (not_collinear_of_off_line hXF hXl hFl hEl)
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw hb) hXF))
  · exact isRight_congr hbase (not_collinear_of_off_line hXF hXl hFl hEl)
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hb)) hXF))

/--
**T15b — transfer of a right-triangle base angle.**

An angle `∠DCW` whose vertex-adjacent angle at `D` is right is copied onto the ray `A→R`,
on `Q`'s side of it: cut `AS ≅ CD` on the ray (segment transfer), erect the perpendicular
at `S` on `Q`'s side (T15a), cut `SW₂ ≅ DW` along it, and apply SAS with **Postulate 4**
supplying the included right angles.

This is the step where the base's single inter-figure angle principle is spent.  It is
**strictly weaker than arbitrary angle transfer**: the source angle must be a base angle of
a right triangle.  Making an arbitrary angle into one is T14's job, and it is done
separately, in `Main.lean`, only for the particular angle I.8 needs.

Blueprint: `Elements.transfer_of_right_leg` (`Elements/BookI_transfer.lean`); its own
closure was already free of I.9+ and of `[ElemParallel]`. -/
theorem transfer_of_right_leg [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngles P] {A R Q C D W : P} (hAR : A ≠ R)
    (hQ : ¬ Collinear A R Q) (hnc : ¬ Collinear D C W) (hright : IsRight C D W) :
    ∃ G : P, ¬ Collinear A R G ∧ AngCong D C W R A G ∧
      ∀ l : Line P, On A l → On R l → SameSide l G Q := by
  have hCD : C ≠ D := ne₁₂_of_not_collinear hright.1
  have hDW : D ≠ W := by
    intro he
    obtain ⟨n, hCn, hDn⟩ := ElemPlane.post_1 hCD
    exact hright.1 ⟨n, hCn, hDn, he ▸ hDn⟩
  obtain ⟨l, hAl, hRl⟩ := ElemPlane.post_1 hAR
  have hQl : ¬ On Q l := fun h => hQ ⟨l, hAl, hRl, h⟩
  obtain ⟨S, hSray, hSA, hAS_CD⟩ := segment_transfer (P := P) hAR hCD
  have hSl : On S l := on_of_onRay hSray hAR hAl hRl
  obtain ⟨U, hUl, hUQ, hperp⟩ := exists_perp hSl hQl
  have hSU : S ≠ U := fun he => hUl (he ▸ hSl)
  obtain ⟨W₂, hW₂ray, hW₂S, hW₂seg⟩ := segment_transfer (P := P) hSU hDW
  have hW₂l : ¬ On W₂ l := not_on_of_onRay_of_not_on hW₂ray hW₂S hSl hUl
  have hAS : A ≠ S := Ne.symm' hSA
  have hrA : IsRight A S U := hperp hAl hAS
  have hncASW₂ : ¬ Collinear A S W₂ := not_collinear_of_off_line hAS hAl hSl hW₂l
  have harmU : AngCong U S A W₂ S A := ElemAngleArm.arm hW₂ray hW₂S
  have hrW₂ : IsRight A S W₂ :=
    isRight_congr hrA hncASW₂
      (angCong_trans' (ElemPlane.angCong_rev A S W₂)
        (angCong_trans' (angCong_symm harmU) (ElemPlane.angCong_rev U S A)))
  have hpost : AngCong C D W A S W₂ := ElemAngles.post_4 hright hrW₂
  have hncSAW₂ : ¬ Collinear S A W₂ := fun ⟨n, h1, h2, h3⟩ => hncASW₂ ⟨n, h2, h1, h3⟩
  have hDC_SA : SegCong D C S A :=
    segCong_flip_right (segCong_flip_left (segCong_symm hAS_CD))
  obtain ⟨-, hang, -⟩ :=
    ElemSAS.sas hnc hncSAW₂ hDC_SA (segCong_symm hW₂seg) hpost
  have harmR : AngCong S A W₂ R A W₂ :=
    ElemAngleArm.arm (onRay_swap hSray hSA) (Ne.symm' hAR)
  refine ⟨W₂, not_collinear_of_off_line hAR hAl hRl hW₂l,
    angCong_trans' hang harmR, ?_⟩
  intro l' hAl' hRl'
  rw [ElemPlane.line_unique hAR hAl' hRl' hAl hRl]
  exact sameSide_trans (sameSide_of_onRay hSl hW₂ray hW₂S hUl hW₂l) hUQ

end EuclidOrderI8
