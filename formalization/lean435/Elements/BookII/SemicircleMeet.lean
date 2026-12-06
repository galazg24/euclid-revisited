module

public import Elements.BookI_08_euclid_order
public import Elements.BookI_13_15
public import Elements.BookI_30_34
public import Elements.EuclidOrderI8.CircleCut

@[expose] public section


/-!
# II.14 — the semicircle meets the perpendicular at a non-central point of its diameter

Euclid's construction at II.14 (`vendor/fitzpatrick/Book02/Book2.tex`, Prop. 14): "with center
`G`, and radius one of the (straight-lines) `GB` or `GF`, let the semi-circle `BHF` be drawn.
And let `DE` be produced to `H`".  `DE` is perpendicular to `BF` at `E`, `E` is a point of `BF`
other than the centre `G`, and the meet at `H` is read off the diagram — exactly as at I.1.

This file **derives** the meet from the frozen Book I foundation.  No new class, no named
hypothesis.  The route is the classical reduction of line–circle continuity to circle–circle
continuity (cf. Hartshorne, *Geometry: Euclid and Beyond*, §11, circle–circle ⟹ line–circle), specialised to the
configuration II.14 actually has, where the foot of the perpendicular is the given point `E`:

* reflect the centre `G` through `E` to `G'` (Post. 2 + segment transfer, `segment_transfer`);
* the circle with centre `G'` and radius `GB` carries a point inside and a point outside the
  semicircle's circle, because `GG' = 2·GE < 2·GB`; this is discharged as the three side-sum
  premises of `EuclidOrderI8.two_circles_cut` (the wrapper of `ElemCircleCircle.circle_circle`);
* the two meeting points `H`, `H'` are each equidistant from `G` and `G'`; SSS (`prop_I_8`) on
  the triangles `E G H` and `E G' H` gives `∠GEH ≅ ∠G'EH`, which with `Btw G E G'` **is**
  Def. 1.10's `IsRight G E H`.

Everything consumed is a frozen Book I theorem or an `Axioms.lean` field.  The instance binders
are those of `prop_I_8` and `two_circles_cut`; Book II's II.14 already carries all of them
through I.47.
-/

namespace Elements
namespace BookII

open EuclidOrderI8

universe u

variable {P : Type u} [ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]

/-! ## §1  Segment-order helpers (all Book I material, restated locally) -/

/-- Strict segment comparison is transitive.  Same proof as
`Elements.I45Research.segLt_trans_s1` (`Elements/I45/FiniteSupport.lean`), restated here so
this file does not import the I.45 spine. -/
theorem segLt_trans' {A B C D E F : P} (h₁ : SegLt A B C D) (h₂ : SegLt C D E F) :
    SegLt A B E F := by
  obtain ⟨G, hCGD, hABCG⟩ := h₁
  obtain ⟨H, hEHF, hCDEH⟩ := h₂
  obtain ⟨K, hEKH, hCGEK⟩ := exists_part_of_segCong (ne₁₂_of_btw hEHF) hCGD hCDEH
  exact ⟨K, btw_outer hEKH hEHF, segCong_trans' hABCG hCGEK⟩

/-- Produce `GE` beyond `E` by a given straight-line: a point `V` with `G-E-V` and
`EV ≅ C₀C₁`.  Post. 2 (`btw_extend`) followed by segment transfer (`segment_transfer`). -/
theorem exists_extend_cong {G E C₀ C₁ : P} (hGE : G ≠ E) (hC : C₀ ≠ C₁) :
    ∃ V : P, Btw G E V ∧ SegCong E V C₀ C₁ := by
  obtain ⟨T, hT⟩ := ElemPlane.btw_extend hGE
  obtain ⟨V, hVray, hVE, hVcong⟩ := segment_transfer (ne₂₃_of_btw hT) hC
  exact ⟨V, btw_of_onRay_extend hT hVray hVE, hVcong⟩

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- On one ray from `E`, the nearer point lies between `E` and the farther one.  Ray
trichotomy (`btw_or_btw_of_onRay`) plus C.N. 5 (`segLt_asymm`, `cn5_not_segLt_self`). -/
theorem btw_of_segLt_onRay {E A Y Z : P} (hEA : E ≠ A)
    (hY : OnRay E A Y) (hYE : Y ≠ E) (hZ : OnRay E A Z) (hZE : Z ≠ E)
    (hlt : SegLt E Y E Z) : Btw E Y Z := by
  have hYZ : Y ≠ Z := by
    intro h
    subst h
    exact cn5_not_segLt_self E Y hlt
  rcases btw_or_btw_of_onRay hEA hY hZ hYE hZE hYZ with h | h
  · exact h
  · exact absurd hlt (fun hlt' => segLt_asymm hlt' ⟨Z, h, segCong_refl E Z⟩)

/-! ## §2  The meet -/

/--
**The semicircle on `BF` meets the perpendicular at a non-central point `E` of `BF` — on
both sides of `BF`.**

Data: `B`, `F` on the line `l`; `G` the midpoint of `BF` (`Btw B G F`, `BG ≅ GF`, as
`prop_I_10` delivers it); `E` a point of the segment `BF` (`Btw B E F`) other than `G`.

Conclusion: two points `H`, `H'`, separated by `l`, each on the circle with centre `G`
through `B` (`SegCong G H G B` is `(⟨G, B, _⟩ : Circle P).Mem H` by `Iff.rfl`), and each
making a right angle with `GE` at `E` — `IsRight G E H` in Def. 1.10's own form, which also
carries `¬ Collinear G E H`.

Existence, not uniqueness, is what II.14 consumes.  The excluded cases are exactly the ones
where the statement would be false or different: at an endpoint (`E = B` or `E = F`,
excluded by `Btw B E F`) the perpendicular is tangent; at the centre (`E = G`) the meet is
`ElemCircleRay.circle_ray` directly and II.14 is in its degenerate branch anyway.
-/
theorem semicircle_meets_perp_at_noncentral
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {l : Line P} {B F G E : P}
    (hBl : On B l) (hFl : On F l)
    (hBGF : Btw B G F) (hmid : SegCong B G G F)
    (hBEF : Btw B E F) (hEG : E ≠ G) :
    ∃ H H' : P, Sep l H H' ∧
      SegCong G H G B ∧ SegCong G H' G B ∧ IsRight G E H ∧ IsRight G E H' := by
  have hGl : On G l := onMid_of_btw hBGF hBl hFl
  have hEl : On E l := onMid_of_btw hBEF hBl hFl
  have hBG : B ≠ G := ne₁₂_of_btw hBGF
  have hGB : G ≠ B := Ne.symm hBG
  have hGE : G ≠ E := Ne.symm hEG
  have hGFB : SegCong G F G B := segCong_symm (segCong_flip_left hmid)
  -- §2.1  `GE < GB`: `E` lies strictly inside one of the two halves of the diameter.
  have hlt : SegLt G E G B := by
    rcases btw_or_btw_of_onRay (ne₁₃_of_btw hBEF) (onRay_of_btw_mid hBEF) (onRay_of_btw_mid hBGF)
        (Ne.symm (ne₁₂_of_btw hBEF)) (Ne.symm (ne₁₂_of_btw hBGF)) hEG with h | h
    · exact ⟨E, ElemPlane.btw_symm h, segCong_refl G E⟩
    · exact segLt_congr_right hGB ⟨E, btw_inner h hBEF, segCong_refl G E⟩ hGFB
  -- §2.2  Reflect `G` through `E`: `G-E-G'` with `EG' ≅ EG`.
  obtain ⟨G', hGEG', hEG'⟩ := exists_extend_cong hGE hEG
  have hGG' : G ≠ G' := ne₁₃_of_btw hGEG'
  have hG'G : G' ≠ G := Ne.symm hGG'
  have hEG'ne : E ≠ G' := ne₂₃_of_btw hGEG'
  have hG'l : On G' l := on₃_of_btw hGEG' hGl hEl
  -- §2.3  The second circle: centre `G'`, radius `GB` carried to `G'q`.
  obtain ⟨q, _, hqG', hq⟩ := segment_transfer hG'G hGB
  -- The two outer points of the second circle on the line of centres.
  obtain ⟨V, hGG'V, hG'V⟩ := exists_extend_cong hGG' hGB
  obtain ⟨V', hG'GV', hGV'⟩ := exists_extend_cong hG'G hGB
  -- The two points at distance `GB` from `E` along the line, on either side of `E`.
  obtain ⟨X, hG'EX, hEX⟩ := exists_extend_cong hEG'ne.symm hGB
  obtain ⟨Z, hGEZ, hEZ⟩ := exists_extend_cong hGE hGB
  have hXE : X ≠ E := Ne.symm (ne₂₃_of_btw hG'EX)
  have hZE : Z ≠ E := Ne.symm (ne₂₃_of_btw hGEZ)
  -- §2.4  The three side-sum premises of `two_circles_cut`.
  -- (i)  `GG' + G'q > GB`: witnessed by `G-G'-V`.
  have h₁ : SumSegGt G G' G' q G B := by
    refine ⟨G, G', V, hGG'V, segCong_refl G G', segCong_trans' hG'V (segCong_symm hq), ?_⟩
    have : SegLt G B V G :=
      segLt_congr_left (segCong_flip_left hG'V) ⟨G', ElemPlane.btw_symm hGG'V, segCong_refl V G'⟩
    exact segLt_congr_right (ne₁₃_of_btw hGG'V) this (ElemPlane.segCong_rev V G)
  -- (iii) `GG' + GB > G'q`: witnessed by `G'-G-V'`.
  have h₃ : SumSegGt G G' G B G' q := by
    refine ⟨G', G, V', hG'GV', ElemPlane.segCong_rev G' G, hGV', ?_⟩
    have : SegLt G' q V' G' :=
      segLt_congr_left (segCong_trans' (segCong_flip_left hGV') (segCong_symm hq))
        ⟨G, ElemPlane.btw_symm hG'GV', segCong_refl V' G⟩
    exact segLt_congr_right (ne₁₃_of_btw hG'GV') this (ElemPlane.segCong_rev V' G')
  -- (ii) `G'q + GB > GG'`: witnessed by `X-E-Z`, where `GG'` is a proper part of `XZ`.
  have h₂ : SumSegGt G' q G B G G' := by
    -- `Z` is on the ray `E→G'`, beyond `G'`, since `EG' ≅ EG < GB ≅ EZ`.
    have hrayZ : OnRay E G' Z := onRay_of_btw_of_btw hGEG' hGEZ
    have hEG'Z : Btw E G' Z := by
      refine btw_of_segLt_onRay hEG'ne (onRay_self E G') hEG'ne.symm hrayZ hZE ?_
      exact segLt_congr_right hZE.symm
        (segLt_congr_left (segCong_flip_left (segCong_symm hEG')) hlt) (segCong_symm hEZ)
    -- `X` is on the ray `E→G`, beyond `G`, since `EG < GB ≅ EX`.
    have hrayX : OnRay E G X := onRay_of_btw_of_btw (ElemPlane.btw_symm hGEG') hG'EX
    have hEGX : Btw E G X := by
      refine btw_of_segLt_onRay hEG (onRay_self E G) hEG.symm hrayX hXE ?_
      exact segLt_congr_right hXE.symm (segLt_congr_left (ElemPlane.segCong_rev G E) hlt)
        (segCong_symm hEX)
    -- Assemble the order `X-G-E-G'-Z`.
    have hXEZ : Btw X E Z :=
      btw_of_onRay_extend (ElemPlane.btw_symm hG'EX) hrayZ hZE
    have hGG'Z : Btw G G' Z :=
      ElemPlane.btw_symm
        (btw_of_onRay_extend (ElemPlane.btw_symm hEG'Z) (onRay_of_btw (ElemPlane.btw_symm hGEG')) hGG')
    have hXGZ : Btw X G Z := btw_outer (ElemPlane.btw_symm hEGX) hXEZ
    refine ⟨X, E, Z, hXEZ, segCong_trans' (segCong_flip_left hEX) (segCong_symm hq), hEZ, ?_⟩
    -- `GG' < GZ < XZ`.
    have hlt₁ : SegLt G G' G Z := ⟨G', hGG'Z, segCong_refl G G'⟩
    have hlt₂ : SegLt G Z X Z := by
      have : SegLt G Z Z X :=
        segLt_congr_left (ElemPlane.segCong_rev Z G) ⟨G, ElemPlane.btw_symm hXGZ, segCong_refl Z G⟩
      exact segLt_congr_right (ne₁₃_of_btw hXGZ) this (ElemPlane.segCong_rev Z X)
    exact segLt_trans' hlt₁ hlt₂
  -- §2.5  The two circles cut, one meeting point on each side of `l`.
  obtain ⟨C, D, M, hCl, hDl, hMl, hCMD, hGC, hG'C, hGD, hG'D⟩ :=
    two_circles_cut hGG' hGl hG'l hBG hqG' h₁ h₂ h₃
  -- §2.6  Each meeting point is equidistant from `G` and `G'`; SSS at `E` gives the right angle.
  have right_at : ∀ {H : P}, ¬ On H l → SegCong G H G B → SegCong G' H G' q → IsRight G E H := by
    intro H hHl hGH hG'H
    have hGH_G'H : SegCong G H G' H :=
      segCong_trans' hGH (segCong_symm (segCong_trans' hG'H hq))
    have ang : AngCong G E H G' E H :=
      prop_I_8 (not_collinear_of_off_line hEG hEl hGl hHl)
        (not_collinear_of_off_line hEG'ne hEl hG'l hHl)
        (segCong_symm hEG') (segCong_refl E H) hGH_G'H
    exact ⟨not_collinear_of_off_line hGE hGl hEl hHl, G', hGEG', ang⟩
  exact ⟨C, D, ⟨hCl, hDl, M, hMl, hCMD⟩, hGC, hGD, right_at hCl hGC hG'C, right_at hDl hGD hG'D⟩

/--
**Euclid's "let `DE` be produced to `H`."**  Given a point `D₀` off the diameter's line with
`∠GED₀` right (the rectangle's vertex), the meeting point on the far side of `l` from `D₀` is
on the production of `D₀E` beyond `E`: `Btw D₀ E H`.  Prop. I.14 (`prop_I_14`) with Post. 4
(`ElemAngles.post_4`) identifies the two right angles at `E`.
-/
theorem semicircle_meets_produced_perp
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {l : Line P} {B F G E D₀ : P}
    (hBl : On B l) (hFl : On F l)
    (hBGF : Btw B G F) (hmid : SegCong B G G F)
    (hBEF : Btw B E F) (hEG : E ≠ G)
    (hD₀l : ¬ On D₀ l) (hD₀ : IsRight G E D₀) :
    ∃ H : P, Btw D₀ E H ∧ SegCong G H G B ∧ IsRight G E H := by
  obtain ⟨H, H', ⟨hHl, hH'l, M, hMl, hHMH'⟩, hGH, hGH', hrH, hrH'⟩ :=
    semicircle_meets_perp_at_noncentral hBl hFl hBGF hmid hBEF hEG
  have hGl : On G l := onMid_of_btw hBGF hBl hFl
  have hEl : On E l := onMid_of_btw hBEF hBl hFl
  have hGE : G ≠ E := Ne.symm hEG
  have hD₀E : D₀ ≠ E := fun h => hD₀l (h ▸ hEl)
  -- Produce `D₀E` beyond `E`; the supplement of a right angle is right.
  obtain ⟨E', hD₀EE'⟩ := ElemPlane.btw_extend hD₀E
  have hrE' : IsRight G E E' := isRight_flip (isRight_supp (isRight_flip hD₀) hD₀EE')
  -- Pick the meeting point on the far side of `l` from `D₀`.
  have key : ∀ {K : P}, Sep l D₀ K → SegCong G K G B → IsRight G E K →
      ∃ H : P, Btw D₀ E H ∧ SegCong G H G B ∧ IsRight G E H := by
    intro K hsep hGK hrK
    refine ⟨K, prop_I_14 hGE hGl hEl hsep hD₀EE' (ElemAngles.post_4 hrK hrE'), hGK, hrK⟩
  rcases sameSide_or_sep hD₀l hHl with hs | hsp
  · -- `D₀` and `H` on the same side; `l` separates `H` from `H'`, hence `D₀` from `H'`.
    have hsep : Sep l H' D₀ := sep_of_sep_of_sameSide
      (sep_of_btw hMl hH'l hHl (ElemPlane.btw_symm hHMH')) (sameSide_symm hs)
    obtain ⟨-, -, Y, hYl, hbtw⟩ := hsep
    exact key ⟨hD₀l, hH'l, Y, hYl, ElemPlane.btw_symm hbtw⟩ hGH' hrH'
  · exact key hsp hGH hrH

end BookII
end Elements
