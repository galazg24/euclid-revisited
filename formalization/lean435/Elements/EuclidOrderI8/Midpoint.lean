module

public import Elements.EuclidOrderI8.SameBase

@[expose] public section


/-!
# Euclid-order I.8 — T9 and T10

  * **T9** — two points equidistant from `X` and `Y` cannot have `X` on their join.
  * **T10** — every segment has a midpoint, constructed **without** Prop. 1.10.

T9 is the fact Euclid reads off the diagram at I.9 and I.10 and never argues.  V4 carries
it both as the named hypothesis `EquidistOffLineHyp` (*unapplied* since stage V4) and as
the unconditional theorem `Elements.equidist_off_line`, which pays four non-degeneracy side
conditions in exchange for a proof.  This module reproduces the theorem, never the
hypothesis: neither `EquidistOffLineHyp` nor `SegNondegHyp` occurs anywhere below or in the
final closure, and both are tested for by the dependency audit.

The four `≠` side conditions are the non-degeneracy of the four segments named in the
premises and nothing else.  At T10's application site they are immediate — the two apexes
are off the line carrying the two base points — which is exactly why the weaker theorem is
sufficient and the hypothesis is not needed.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/-! ## §1  T9 — the three impossible configurations -/

section Configs

variable [ElemDim P]

omit [ElemDim P] in
/-- AUXILIARY for T9.  `U` equidistant from `X` and `Y`, all three in a straight-line,
forces `Btw X U Y`.

Blueprint: `Elements.btw_of_equidist` (private, `Elements/BookI_Equidist.lean`). -/
private theorem btw_of_equidist {U X Y : P} (hUX : U ≠ X) (hUY : U ≠ Y) (hXY : X ≠ Y)
    (hcol : Collinear U X Y) (hU : SegCong U X U Y) : Btw X U Y := by
  obtain ⟨l, hUl, hXl, hYl⟩ := hcol
  rcases ElemPlane.btw_total hUl hXl hYl hUX hXY hUY with h | h | h
  · exact absurd hU (not_segCong_of_btw h)
  · exact h
  · exact absurd (segCong_symm hU) (not_segCong_of_btw h)

/-- AUXILIARY for T9.  **Two distinct midpoints are impossible.**  Pure C.N. 5; no transfer,
no magnitude.

Blueprint: `Elements.two_midpoints_absurd` (private, `Elements/BookI_Equidist.lean`). -/
private theorem two_midpoints_absurd {U V X Y : P}
    (hXVY : Btw X V Y) (hU : SegCong U X U Y) (hV : SegCong V X V Y)
    (hXUV : Btw X U V) : False := by
  have hUVY : Btw U V Y := btw_inner hXUV hXVY
  have h1 : SegLt X U X V := ⟨U, hXUV, segCong_refl X U⟩
  have h2 : SegLt Y V Y U := ⟨V, ElemPlane.btw_symm hUVY, segCong_refl Y V⟩
  have cU : SegCong X U Y U := segCong_flip_right (segCong_flip_left hU)
  have cV : SegCong Y V X V := segCong_symm (segCong_flip_right (segCong_flip_left hV))
  exact segLt_asymm (segLt_congr_left cU h1) (segLt_congr_left cV h2)

variable [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P]

/-- AUXILIARY for T9.  **`X` cannot lie outside the segment `UV` with `Y` off the line.**
I.5 twice, arm-invariance once, and C.N. 5 for angles.

Blueprint: `Elements.equidist_outside_absurd` (private, `Elements/BookI_Equidist.lean`). -/
private theorem equidist_outside_absurd {U V X Y : P}
    (hncUXY : ¬ Collinear U X Y) (hncVXY : ¬ Collinear V X Y)
    (hU : SegCong U X U Y) (hV : SegCong V X V Y) (hXUV : Btw X U V) : False := by
  have hVX : V ≠ X := fun he => ne₁₃_of_btw hXUV he.symm
  have h5U : AngCong U X Y U Y X := prop_I_5 hncUXY hU
  have h5V : AngCong V X Y V Y X := prop_I_5 hncVXY hV
  have harm : AngCong U X Y V X Y := ElemAngleArm.arm (onRay_of_btw hXUV) hVX
  have t1 : AngCong U Y X V Y X :=
    angCong_trans' (angCong_trans' (angCong_symm h5U) harm) h5V
  have hcong : AngCong X Y U X Y V :=
    angCong_trans' (angCong_trans' (ElemPlane.angCong_rev X Y U) t1)
      (ElemPlane.angCong_rev V Y X)
  exact not_angLt_of_angCong hcong (angLt_of_btw hncVXY (ElemPlane.btw_symm hXUV))

variable [ElemCircleRay P] [ElemCircleCircle P]

/-- AUXILIARY for T9.  **`X` cannot lie between `U` and `V` with `Y` off the line.**

This is the case the exterior-angle route cannot reach without circularity.  The blueprint
discharges it with Prop. 1.14; here **T2** does it, which is the one dependency that had to
be replaced in this module.

**PUBLIC as of V6/WS-C** (`docs/PLAN-V6.md` §Phase O2, item C.1;
`handoff/book-i-v6-completion/V6_COMPLETION_SPEC.md` §C.1): this is the repair witness for
the canonical forward pairs I.9 → I.14 and I.10 → I.14.  `Elements.equidist_between_absurd`
(`Elements/BookI_Equidist.lean`) is rebased onto this declaration instead of proving the
`Btw U X V` step through `Elements.prop_I_14`, so canonical `Elements.prop_I_9` and
`Elements.prop_I_10` no longer reach I.14 through it.  This declaration's own numbered
dependencies remain exactly I.1, I.2 (via T1), I.5 — none ≥ 9 — since it consumes only T1
(`supplements_cong`) and T2 (`straight_ray_recognition`), both unnumbered and both proved in
this file's own import chain with no numbered dependency beyond I.1–I.3.

Blueprint: `Elements.equidist_between_absurd` (`Elements/BookI_Equidist.lean`),
with `Elements.prop_I_14` → T2 and `Elements.supplements_cong` → T1. -/
theorem equidist_between_absurd {U V X Y : P} {m : Line P}
    (hUm : On U m) (hVm : On V m) (hXm : On X m) (hYm : ¬ On Y m)
    (hncUXY : ¬ Collinear U X Y) (hncVXY : ¬ Collinear V X Y)
    (hU : SegCong U X U Y) (hV : SegCong V X V Y) (hUXV : Btw U X V) : False := by
  have hXY : X ≠ Y := fun he => hYm (he ▸ hXm)
  have hUY : U ≠ Y := fun he => hYm (he ▸ hUm)
  obtain ⟨g, hXg, hYg⟩ := ElemPlane.post_1 hXY
  obtain ⟨E, hUYE⟩ := ElemPlane.btw_extend hUY
  have h5U : AngCong U X Y U Y X := prop_I_5 hncUXY hU
  have h5V : AngCong V X Y V Y X := prop_I_5 hncVXY hV
  have hncUYX : ¬ Collinear U Y X := fun h => hncUXY h.perm₂₃
  have hsup : AngCong Y X V X Y E := supplements_cong hUXV hUYE hncUXY hncUYX h5U
  have h2 : AngCong Y X V X Y V :=
    angCong_trans' (angCong_trans' (ElemPlane.angCong_rev Y X V) h5V)
      (ElemPlane.angCong_rev V Y X)
  have hsum : AngCong X Y V X Y E := angCong_trans' (angCong_symm h2) hsup
  have hUg : ¬ On U g := fun h => hncUXY ⟨g, h, hXg, hYg⟩
  have hVg : ¬ On V g := fun h => hncVXY ⟨g, h, hXg, hYg⟩
  have hsep : Sep g U V := ⟨hUg, hVg, ⟨X, hXg, hUXV⟩⟩
  exact hYm (onMid_of_btw
    (straight_ray_recognition hXY hXg hYg hsep hUYE hsum) hUm hVm)

end Configs

/-! ## §2  T9 -/

section Main

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P]

/--
**T9 — equidistant points are off the base line.**

If `U ≠ V` are each equally distant from the distinct points `X` and `Y`, then `X` does not
lie on the straight-line `UV`.

Every line case is discharged explicitly.  If `Y` also lies on that line, `U` and `V` are
two distinct midpoints of `XY` and C.N. 5 forbids it.  If `Y` is off the line, the three
placements of `X` against `U`, `V` given by `btw_total` are: the two outside placements,
killed by I.5 plus arm-invariance plus angle C.N. 5; and `U-X-V`, killed by T1's supplement
transport followed by T2's straight-ray recognition, which would force `Y` onto the line.

The four `≠` side conditions are the non-degeneracy of the four premise segments.  None is a
geometric restriction, and all four are immediate at the T10 application site.

Numbered dependencies: I.1, I.2 (inherited via T1), I.5.

Blueprint: `Elements.equidist_off_line` (`Elements/BookI_Equidist.lean`).  Its home module
also declares `EquidistOffLineHyp` and `SegNondegHyp`; neither is reproduced here, and the
audit tests that neither is reachable. -/
theorem equidist_off_line {U V X Y : P} (hUV : U ≠ V) (hXY : X ≠ Y)
    (hUX : U ≠ X) (hUY : U ≠ Y) (hVX : V ≠ X) (hVY : V ≠ Y)
    (hU : SegCong U X U Y) (hV : SegCong V X V Y) : ¬ Collinear U V X := by
  rintro ⟨m, hUm, hVm, hXm⟩
  by_cases hYm : On Y m
  · have bU : Btw X U Y := btw_of_equidist hUX hUY hXY ⟨m, hUm, hXm, hYm⟩ hU
    have bV : Btw X V Y := btw_of_equidist hVX hVY hXY ⟨m, hVm, hXm, hYm⟩ hV
    rcases btw_or_btw_of_onRay hXY (onRay_of_btw_mid bU) (onRay_of_btw_mid bV)
      hUX hVX hUV with hb | hb
    · exact two_midpoints_absurd bV hU hV hb
    · exact two_midpoints_absurd bU hV hU hb
  · have hncUXY : ¬ Collinear U X Y := fun ⟨l, hUl, hXl, hYl⟩ =>
      hYm (ElemPlane.line_unique hUX hUl hXl hUm hXm ▸ hYl)
    have hncVXY : ¬ Collinear V X Y := fun ⟨l, hVl, hXl, hYl⟩ =>
      hYm (ElemPlane.line_unique hVX hVl hXl hVm hXm ▸ hYl)
    rcases ElemPlane.btw_total hUm hVm hXm hUV hVX hUX with h | h | h
    · exact equidist_outside_absurd hncVXY hncUXY hV hU (ElemPlane.btw_symm h)
    · exact equidist_outside_absurd hncUXY hncVXY hU hV (ElemPlane.btw_symm h)
    · exact equidist_between_absurd hUm hVm hXm hYm hncUXY hncVXY hU hV h

end Main

/-! ## §3  T10 — the early midpoint -/

/--
**T10 — every segment has a midpoint.**

For `A ≠ B` there is `M` with `A-M-B` and `AM ≅ MB`.  This is the content of Prop. 1.10,
proved here as an unnumbered lemma.

Construction: the two-apex form of the I.1 construction on `AB` yields both intersections
`C`, `D` of the two equilateral circles, on opposite sides of the line `AB`, together with
the crossing point `M` of `CD` with that line (`Btw C M D`, `On M l`).  Both apexes are
equidistant from `A` and from `B`.

* **Why `M` is neither `A` nor `B`.**  T9, applied to the pair `C ≠ D` equidistant from
  `A`, `B`, gives `¬ Collinear C D A` and `¬ Collinear C D B`; since `M` is on the line
  `CD`, `M ≠ A` and `M ≠ B`.  The four non-degeneracy side conditions T9 needs are exactly
  `C ≠ A`, `C ≠ B`, `D ≠ A`, `D ≠ B`, all immediate because `C` and `D` are off `l` while
  `A` and `B` are on it.
* **Which angle equalities feed each SAS.**  T8a, applied with the roles of the two
  point-pairs *interchanged* (`C`, `D` as the base, `A`, `B` as the equidistant pair), gives
  `∠CAD ≅ ∠CBD`.  The first SAS (apex `A` versus apex `B`, legs to `C` and `D`, that angle
  included) gives `∠ACD ≅ ∠BCD`; arm-invariance moves the arm from `D` to `M` along the ray
  `C→D`, giving `∠ACM ≅ ∠BCM`; the second SAS (apex `C`, legs `CA ≅ CB` and the common
  `CM`) gives `AM ≅ BM`.
* **Why `M` is strictly between.**  `btw_total` leaves three placements of `M` on `l`; the
  two outside ones would make `MA ≅ MB` with one of `A`, `B` strictly inside the other
  segment, i.e. a whole congruent to a proper part, which segment C.N. 5 forbids.

Numbered dependencies: I.1 (through the two-apex construction), I.5 and I.7 (through T8),
I.2 (through `segment_transfer`, inherited).

Blueprint: `NeutralMidpoint.prop_I_10_neutral`, with `Elements.exists_apex_pair`,
`Elements.equidist_off_line` and `AngCBADB.angCB_ADB` redirected to the research copies. -/
theorem midpoint_exists [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B : P} (hAB : A ≠ B) :
    ∃ D : P, Btw A D B ∧ SegCong A D D B := by
  obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
  obtain ⟨C, D, M, hCD, hCl, hDl, hMl, hCMD, hAC, hBC, hAD, hBD⟩ :=
    exists_apex_pair hAB hAl hBl
  have hCACB : SegCong C A C B :=
    segCong_trans' (ElemPlane.segCong_rev C A)
      (segCong_trans' hAC
        (segCong_trans' (ElemPlane.segCong_rev A B)
          (segCong_trans' (segCong_symm hBC) (ElemPlane.segCong_rev B C))))
  have hDADB : SegCong D A D B :=
    segCong_trans' (ElemPlane.segCong_rev D A)
      (segCong_trans' hAD
        (segCong_trans' (ElemPlane.segCong_rev A B)
          (segCong_trans' (segCong_symm hBD) (ElemPlane.segCong_rev B D))))
  have hCA : C ≠ A := fun h => hCl (h ▸ hAl)
  have hCB : C ≠ B := fun h => hCl (h ▸ hBl)
  have hDA : D ≠ A := fun h => hDl (h ▸ hAl)
  have hDB : D ≠ B := fun h => hDl (h ▸ hBl)
  have hCDA : ¬ Collinear C D A :=
    equidist_off_line hCD hAB hCA hCB hDA hDB hCACB hDADB
  have hCDB : ¬ Collinear C D B :=
    equidist_off_line hCD (Ne.symm' hAB) hCB hCA hDB hDA
      (segCong_symm hCACB) (segCong_symm hDADB)
  obtain ⟨m, hCm, hMm, hDm⟩ := ElemPlane.btw_collinear hCMD
  have hMA : M ≠ A := fun h => hCDA ⟨m, hCm, hDm, by rw [← h]; exact hMm⟩
  have hMB : M ≠ B := fun h => hCDB ⟨m, hCm, hDm, by rw [← h]; exact hMm⟩
  have hAM : A ≠ M := Ne.symm' hMA
  have hCAD : ¬ Collinear C A D := fun h => hCDA h.perm₂₃
  have hCBD : ¬ Collinear C B D := fun h => hCDB h.perm₂₃
  have hADBD : SegCong A D B D := segCong_flip_right (segCong_flip_left hDADB)
  have hCAD_CBD : AngCong C A D C B D := angCB_ADB hCD hCDA hCDB hCACB hDADB
  have hnACD : ¬ Collinear A C D := fun ⟨n, h1, h2, h3⟩ => hCAD ⟨n, h2, h1, h3⟩
  have hnBCD : ¬ Collinear B C D := fun ⟨n, h1, h2, h3⟩ => hCBD ⟨n, h2, h1, h3⟩
  have hACBC : SegCong A C B C := segCong_flip_right (segCong_flip_left hCACB)
  have hsss : AngCong A C D B C D :=
    (ElemSAS.sas hnACD hnBCD hACBC hADBD hCAD_CBD).2.1
  have hMC : M ≠ C := Ne.symm' (ne₁₂_of_btw hCMD)
  have harm₁ : AngCong D C A M C A := ElemAngleArm.arm (onRay_of_btw_mid hCMD) hMC
  have harm₂ : AngCong D C B M C B := ElemAngleArm.arm (onRay_of_btw_mid hCMD) hMC
  have hkey : AngCong A C M B C M :=
    angCong_trans'
      (angCong_trans'
        (angCong_trans'
          (angCong_trans'
            (angCong_trans' (ElemPlane.angCong_rev A C M) (angCong_symm harm₁))
            (ElemPlane.angCong_rev D C A))
          hsss)
        (ElemPlane.angCong_rev B C D))
      (angCong_trans' harm₂ (ElemPlane.angCong_rev M C B))
  have hAMC : ¬ Collinear A M C := not_collinear_of_off_line hAM hAl hMl hCl
  have hBMC : ¬ Collinear B M C := not_collinear_of_off_line (Ne.symm' hMB) hBl hMl hCl
  have hCAM : ¬ Collinear C A M := fun ⟨n, h₁, h₂, h₃⟩ => hAMC ⟨n, h₂, h₃, h₁⟩
  have hCBM : ¬ Collinear C B M := fun ⟨n, h₁, h₂, h₃⟩ => hBMC ⟨n, h₂, h₃, h₁⟩
  have hAMBM : SegCong A M B M :=
    (ElemSAS.sas hCAM hCBM hCACB (segCong_refl C M) hkey).1
  have hMAMB : SegCong M A M B := segCong_flip_right (segCong_flip_left hAMBM)
  rcases ElemPlane.btw_total hAl hMl hBl hAM hMB hAB with h | h | h
  · exact ⟨M, h, segCong_flip_right hAMBM⟩
  · exact absurd ⟨A, h, segCong_refl M A⟩ (not_segLt_of_segCong hMAMB)
  · exact absurd ⟨B, ElemPlane.btw_symm h, segCong_refl M B⟩
      (not_segLt_of_segCong (segCong_symm hMAMB))

end EuclidOrderI8
