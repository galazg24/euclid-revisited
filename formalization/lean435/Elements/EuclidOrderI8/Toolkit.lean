module

public import Elements.BookI_07

@[expose] public section


/-!
# Euclid-order I.8 — early toolkit

**Research module.**  Part of the investigation recorded in
`research/FORMALISATION_REPORT.md`: does canonical V4 `Elements.prop_I_8` admit a proof
whose numbered-proposition dependencies stop at I.7?

## The import firewall

This module imports `Elements.BookI_07` **and nothing else**.  Transitively that is

```
Elements.Prelude → Elements.Axioms → Elements.Basic → Elements.Order
                 → Elements.BookI  → Elements.BookI_07
```

whose entire numbered content is I.1–I.7.  No module defining a numbered proposition I.9 or
later is reachable from any module of the `Elements.EuclidOrderI8.*` hierarchy, so
proposition-order purity here is *structural*, not merely audited.  Every module below
inherits that firewall by importing only its siblings.

## What this file contains

The unnumbered, foundation-only helper lemmas that the later V4 modules keep in whichever
file first needed them.  Each is reproduced here from its V4 original **because importing
its home module would import later propositions with it** — never because the original is
wrong.  Every entry records its blueprint in the doc-comment, and
`research/BLUEPRINT_REUSE.tsv` carries the same information mechanically.

Each proof body below was checked against its original and is reproduced verbatim unless
the entry says otherwise; none of these helpers had a numbered dependency to remove.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/-! ## §1  Collinearity and off-line bookkeeping -/

/-- Swap the first two points of a collinear triple.

Blueprint: `Elements.collPerm₁₂` (private, `Elements/BookI_13_15.lean`); identical to the
private `Elements.coll₁₂` of `Elements/BookI_24_26.lean` and `TriIneqNeutral.coll₁₂`. -/
theorem coll₁₂ {A B C : P} (h : Collinear A B C) : Collinear B A C :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₂, h₁, h₃⟩

/-- Reverse a collinear triple.

Blueprint: `Elements.collPerm₁₃` (private, `Elements/BookI_13_15.lean`). -/
theorem coll₁₃ {A B C : P} (h : Collinear A B C) : Collinear C B A :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₃, h₂, h₁⟩

/-- **Producing a side of a triangle leaves a triangle.**

Blueprint: `Elements.not_collinear_shift` (private, `Elements/BookI_13_15.lean`). -/
theorem not_collinear_shift {A B C D : P} (hnc : ¬ Collinear A B C) (h : Btw A B D) :
    ¬ Collinear D B C := by
  intro hcol
  obtain ⟨k, hDk, hBk, hCk⟩ := hcol
  obtain ⟨l, hAl, hBl, hDl⟩ := ElemPlane.btw_collinear h
  exact hnc ⟨l, hAl, hBl, ElemPlane.line_unique (Ne.symm' (ne₂₃_of_btw h)) hDl hBl hDk hBk ▸ hCk⟩

/-- A non-origin point of a ray whose defining point is off a line through the origin is
itself off that line.

Blueprint: `Elements.not_on_of_onRay` (private, `Elements/BookI_13_15.lean`). -/
theorem not_on_of_onRay {B C X : P} {g : Line P} (hBC : B ≠ C) (hBg : On B g)
    (hCg : ¬ On C g) (h : OnRay B C X) (hXB : X ≠ B) : ¬ On X g := by
  intro hXg
  obtain ⟨k, hBk, hCk⟩ := ElemPlane.post_1 hBC
  exact hCg (ElemPlane.line_unique hXB hXg hBg (on_of_onRay h hBC hBk hCk) hBk ▸ hCk)

/-- A non-origin point of the ray `A→G` is off any line through `A` that misses `G`.

Blueprint: `Elements.not_on_of_onRay_of_not_on` (`Elements/BookI_08.lean`). -/
theorem not_on_of_onRay_of_not_on {A G X : P} {l : Line P}
    (hray : OnRay A G X) (hXA : X ≠ A) (hAl : On A l) (hGl : ¬ On G l) : ¬ On X l := by
  intro hXl
  rcases hray with rfl | rfl | hb | hb
  · exact hXA rfl
  · exact hGl hXl
  · exact hGl (on₃_of_btw hb hAl hXl)
  · exact hGl (onMid_of_btw hb hAl hXl)

/-- The far end of a produced segment is off any line that carries the production point but
misses the near end.

Blueprint: `Elements.not_on_extend` (`Elements/BookI_transfer.lean`). -/
theorem not_on_extend {l : Line P} {X O Y : P} (h : Btw X O Y) (hOl : On O l)
    (hXl : ¬ On X l) : ¬ On Y l := by
  intro hYl
  obtain ⟨k, hXk, hOk, hYk⟩ := ElemPlane.btw_collinear h
  exact hXl (ElemPlane.line_unique (ne₂₃_of_btw h) hOk hYk hOl hYl ▸ hXk)

/-- **Move the second point of a non-collinear triple along its own line.**

Blueprint: `Elements.notColl_mid` (private, `Elements/BookI_24_26.lean`). -/
theorem notColl_mid {A B C X : P} (_hAB : A ≠ B) (hAX : A ≠ X)
    (hX : Collinear A B X) (hnc : ¬ Collinear A B C) : ¬ Collinear A X C := by
  intro hc
  obtain ⟨l, hAl, hXl, hCl⟩ := hc
  obtain ⟨g, hAg, hBg, hXg⟩ := hX
  have hlg : l = g := ElemPlane.line_unique hAX hAl hXl hAg hXg
  exact hnc ⟨g, hAg, hBg, hlg ▸ hCl⟩

/-- A line meets another line in at most one point.

Blueprint: `TriIneqNeutral.off_of_line` (`Elements/TriIneqNeutral.lean`). -/
theorem off_of_line {O A X : P} {l n : Line P} (hOl : On O l) (hAl : ¬ On A l)
    (hOn : On O n) (hAn : On A n) (hXn : On X n) (hXO : X ≠ O) : ¬ On X l := fun hXl =>
  hAl (by rw [ElemPlane.line_unique hXO hXl hOl hXn hOn]; exact hAn)

/-! ## §2  Rays, arms and interiors -/

/-- **A ray is determined by any of its non-origin points.**

Blueprint: `Elements.onRay_swap` (`Elements/BookI_AngTri0.lean`). -/
theorem onRay_swap {O A X : P} (h : OnRay O A X) (hXO : X ≠ O) : OnRay O X A := by
  rcases h with he | he | hb | hb
  · exact absurd he hXO
  · exact Or.inr (Or.inl he.symm)
  · exact Or.inr (Or.inr (Or.inr hb))
  · exact Or.inr (Or.inr (Or.inl hb))

/-- **Arm-invariance on the second arm.**

Blueprint: `Elements.angCong_arm₂` (private, `Elements/BookI_13_15.lean`). -/
theorem angCong_arm₂ [ElemAngleArm P] {V X Y Y' : P} (h : OnRay V Y Y') (hne : Y' ≠ V) :
    AngCong X V Y X V Y' :=
  angCong_trans' (ElemPlane.angCong_rev X V Y)
    (angCong_trans' (ElemAngleArm.arm h hne) (ElemPlane.angCong_rev Y' V X))

/-- Rename the *last* point of an angle along a ray from the vertex (`ElemAngleArm.arm`
renames the first).

Blueprint: `CopiedCrossbar.armLast` = `AngCBADB.armLast` (identical bodies). -/
theorem armLast [ElemAngleArm P] {V Y X X' : P} (hray : OnRay V X X') (hX'V : X' ≠ V) :
    AngCong Y V X Y V X' :=
  angCong_trans' (ElemPlane.angCong_rev Y V X)
    (angCong_trans' (ElemAngleArm.arm hray hX'V) (ElemPlane.angCong_rev X' V Y))

/-- Chaining form of C.N. 1 for angles.

Blueprint: `Elements.angCong_comp` (`Elements/BookI_12_22_23.lean`). -/
theorem angCong_comp {A B C D E F G H I : P}
    (h₁ : AngCong A B C D E F) (h₂ : AngCong D E F G H I) : AngCong A B C G H I :=
  ElemPlane.angCong_trans (angCong_symm h₁) h₂

/-- Chaining form of C.N. 1 for segments.

Blueprint: `Elements.segCong_comp` (`Elements/BookI_12_22_23.lean`). -/
theorem segCong_comp {A B C D E F : P} (h₁ : SegCong A B C D) (h₂ : SegCong C D E F) :
    SegCong A B E F :=
  ElemPlane.segCong_trans (segCong_symm h₁) h₂

/-- **A genuine angle has a genuine vertex triple.**

Blueprint: `Elements.notColl_of_interior` (`Elements/BookI_AngTri0.lean`). -/
theorem notColl_of_interior {D E F X : P} (h : InteriorAngle D E F X) :
    ¬ Collinear D E F :=
  fun ⟨l, hD, hE, hF⟩ => (h.1 l hE hD).2.1 hF

/-- **Interiority does not see which point of an arm is named.**

Blueprint: `Elements.interiorAngle_arm` (`Elements/BookI_AngTri0.lean`). -/
theorem interiorAngle_arm {A C B A' X : P} (h : InteriorAngle A C B X)
    (hray : OnRay C A A') (hA'C : A' ≠ C) (hAC : A ≠ C) : InteriorAngle A' C B X := by
  obtain ⟨g, hCg, hAg⟩ := ElemPlane.post_1 (Ne.symm' hAC)
  have hA'g : On A' g := on_of_onRay hray (Ne.symm' hAC) hCg hAg
  constructor
  · intro l hCl hA'l
    have : l = g := ElemPlane.line_unique hA'C hA'l hCl hA'g hCg
    exact this ▸ h.1 g hCg hAg
  · intro m hCm hBm
    have hs := h.2 m hCm hBm
    have hA'm : ¬ On A' m := by
      intro hA'm
      have : m = g := ElemPlane.line_unique hA'C hA'm hCm hA'g hCg
      exact hs.2.1 (this ▸ hAg)
    exact sameSide_trans hs (sameSide_symm (sameSide_of_onRay hCm hray hA'C hs.2.1 hA'm))

/-- The same on the second arm.

Blueprint: `Elements.interiorAngle_arm'` (`Elements/BookI_AngTri0.lean`). -/
theorem interiorAngle_arm' {A C B B' X : P} (h : InteriorAngle A C B X)
    (hray : OnRay C B B') (hB'C : B' ≠ C) (hBC : B ≠ C) : InteriorAngle A C B' X :=
  interiorAngle_symm (interiorAngle_arm (interiorAngle_symm h) hray hB'C hBC)

/-! ## §3  Order -/

/-- **Outer transitivity of betweenness** (Hilbert's Theorem 3).

Blueprint: `Elements.btw_outer` (`Elements/BookI_18_21.lean`). -/
theorem btw_outer [ElemDim P] {A X D C : P} (h₁ : Btw A X D) (h₂ : Btw A D C) :
    Btw A X C := by
  have hAX : A ≠ X := ne₁₂_of_btw h₁
  have hAD : A ≠ D := ne₁₂_of_btw h₂
  have hAC : A ≠ C := ne₁₃_of_btw h₂
  have hXC : X ≠ C := by
    intro he
    rw [← he] at h₂
    exact absurd rfl (ne₁₃_of_btw (btw_inner h₁ h₂))
  obtain ⟨g, hAg, hXg, hDg⟩ := ElemPlane.btw_collinear h₁
  obtain ⟨m, hAm, hDm, hCm⟩ := ElemPlane.btw_collinear h₂
  have hmg : m = g := ElemPlane.line_unique hAD hAm hDm hAg hDg
  have hCg : On C g := hmg ▸ hCm
  rcases ElemPlane.btw_total hAg hXg hCg hAX hXC hAC with h | h | h
  · exact h
  · exact absurd h₁ (ElemPlane.btw_asymm
      (ElemPlane.btw_symm (btw_inner (ElemPlane.btw_symm h₂) (ElemPlane.btw_symm h))))
  · exact absurd (btw_inner h h₁)
      (ElemPlane.btw_asymm (ElemPlane.btw_symm (btw_inner h₂ h)))

/-! ## §4  Segment comparison — **T4, segment trichotomy** -/

/-- **A congruent straight-line may replace the GREATER side of `<`.**

Blueprint: `Elements.segLt_congr_greater` (`Elements/BookI_12_22_23.lean`). -/
theorem segLt_congr_greater [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D E F : P} (h : SegLt A B C D) (hc : SegCong C D E F) (hEF : E ≠ F) :
    SegLt A B E F := by
  obtain ⟨W, hCWD, hABCW⟩ := h
  have hCW : C ≠ W := ne₁₂_of_btw hCWD
  obtain ⟨Y, hYray, hYE, hEY⟩ := segment_transfer (P := P) hEF hCW
  rcases hYray with rfl | rfl | hb | hb
  · exact absurd rfl hYE
  · exact absurd (segCong_comp (segCong_symm hEY) (segCong_symm hc))
      (not_segCong_of_btw hCWD)
  · exact ⟨Y, hb, segCong_comp hABCW (segCong_symm hEY)⟩
  · exact absurd (segLt_congr_left (segCong_symm hc) ⟨F, hb, segCong_refl E F⟩)
      (fun hlt => segLt_asymm hlt
        (segLt_congr_left (segCong_symm hEY) ⟨W, hCWD, segCong_refl C W⟩))

/-- **A part of a segment has a corresponding part in any congruent segment.**

Blueprint: `Elements.exists_part_of_segCong` (`Elements/BookI_19_21.lean`). -/
theorem exists_part_of_segCong [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {C G D E F : P} (hEF : E ≠ F) (hCGD : Btw C G D) (hcong : SegCong C D E F) :
    ∃ H : P, Btw E H F ∧ SegCong C G E H := by
  have hCG : C ≠ G := ne₁₂_of_btw hCGD
  have hCD : C ≠ D := ne₁₃_of_btw hCGD
  obtain ⟨H, hHray, hHE, hHcong⟩ := segment_transfer (P := P) hEF hCG
  rcases hHray with h | h | h | h
  · exact absurd h hHE
  · exact absurd (ElemPlane.segCong_trans (h ▸ hHcong) (segCong_symm hcong))
      (not_segCong_of_btw hCGD)
  · exact ⟨H, h, segCong_symm hHcong⟩
  · have hFH : F ≠ H := ne₂₃_of_btw h
    obtain ⟨Z, hZ⟩ := ElemPlane.btw_extend hCD
    obtain ⟨K, hKray, hKD, hKcong⟩ := segment_transfer (P := P) (ne₂₃_of_btw hZ) hFH
    have hCDK : Btw C D K := btw_of_onRay_extend hZ hKray hKD
    have hEHCK : SegCong E H C K :=
      ElemPlane.cn2_seg h hCDK (segCong_symm hcong) (segCong_symm hKcong)
    have hGK : G = K :=
      onRay_cong_unique hCD (onRay_of_btw_mid hCGD) (onRay_of_btw hCDK)
        (Ne.symm' hCG) (Ne.symm' (ne₁₃_of_btw hCDK))
        (ElemPlane.segCong_trans hHcong hEHCK)
    exact absurd (hGK ▸ hCDK) (not_btw_acb hCGD)

/-- **Right-hand substitution in segment comparison.**

Blueprint: `Elements.segLt_congr_right` (`Elements/BookI_19_21.lean`). -/
theorem segLt_congr_right [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D E F : P} (hEF : E ≠ F) (hlt : SegLt A B C D) (hc : SegCong C D E F) :
    SegLt A B E F := by
  obtain ⟨G, hG, hAG⟩ := hlt
  obtain ⟨H, hH, hGH⟩ := exists_part_of_segCong hEF hG hc
  exact ⟨H, hH, segCong_trans' hAG hGH⟩

/--
**T4 — trichotomy of segment comparison.**

Of two genuine straight-lines, either the first is less than the second, or they are equal,
or the second is less than the first.  The *exclusivity* half is the Block B field
`seg_asymm` (`segLt_asymm`, `not_segLt_of_segCong`), already in the foundation.

Numbered dependencies: I.1, I.2 (through `segment_transfer`) only.

Blueprint: `Elements.segLt_trichotomy` (`Elements/BookI_19_21.lean`), verbatim.  The
blueprint's own closure was already free of I.9+; it is reproduced here because
`Elements/BookI_19_21.lean` also defines I.19–I.21. -/
theorem segLt_trichotomy [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D : P} (hAB : A ≠ B) (hCD : C ≠ D) :
    SegLt A B C D ∨ SegCong A B C D ∨ SegLt C D A B := by
  obtain ⟨X, hXray, hXC, hXcong⟩ := segment_transfer (P := P) hCD hAB
  rcases hXray with h | h | h | h
  · exact absurd h hXC
  · exact Or.inr (Or.inl (segCong_symm (h ▸ hXcong)))
  · exact Or.inl ⟨X, h, segCong_symm hXcong⟩
  · exact Or.inr (Or.inr (segLt_congr_right hAB ⟨D, h, segCong_refl C D⟩ hXcong))

/-! ## §5  Segment sums -/

/-- **Euclid's "the sum of `a` and `b` is greater than `c`", metric-free.**

Blueprint: `Elements.SumSegGt` (`Elements/BookI_12_22_23.lean`). -/
def SumSegGt (a₁ a₂ b₁ b₂ c₁ c₂ : P) : Prop :=
  ∃ X Y Z : P, Btw X Y Z ∧ SegCong X Y a₁ a₂ ∧ SegCong Y Z b₁ b₂ ∧ SegLt c₁ c₂ X Z

/-- `SumSegGt` respects congruence in each of its three slots.

Blueprint: `Elements.sumSegGt_congr` (`Elements/BookI_12_22_23.lean`). -/
theorem sumSegGt_congr {a₁ a₂ b₁ b₂ c₁ c₂ a₁' a₂' b₁' b₂' c₁' c₂' : P}
    (h : SumSegGt a₁ a₂ b₁ b₂ c₁ c₂)
    (ha : SegCong a₁ a₂ a₁' a₂') (hb : SegCong b₁ b₂ b₁' b₂')
    (hc : SegCong c₁ c₂ c₁' c₂') :
    SumSegGt a₁' a₂' b₁' b₂' c₁' c₂' := by
  obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := h
  exact ⟨X, Y, Z, hXYZ, segCong_comp hXY ha, segCong_comp hYZ hb,
    segLt_congr_left hc hlt⟩

/-- **The subtraction step.**

Blueprint: `Elements.diff_lt_of_sum_gt` (`Elements/BookI_12_22_23.lean`). -/
theorem diff_lt_of_sum_gt [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {F U V c₁ c₂ : P} (hc : c₁ ≠ c₂) (hb : Btw F U V)
    (hsum : SumSegGt F U c₁ c₂ F V) : SegLt U V c₁ c₂ := by
  obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := hsum
  obtain ⟨S, hXSZ, hFV⟩ := hlt
  have hXS : SegCong X S F V := segCong_symm hFV
  have hFU : F ≠ U := ne₁₂_of_btw hb
  have hYS : Y ≠ S := by
    intro he
    subst he
    exact (not_segCong_of_btw hb) (segCong_comp (segCong_symm hXY) hXS)
  have hXYS : Btw X Y S := by
    rcases btw_or_btw_of_onRay (ne₁₃_of_btw hXYZ) (onRay_of_btw_mid hXYZ)
      (onRay_of_btw_mid hXSZ) (Ne.symm' (ne₁₂_of_btw hXYZ))
      (Ne.symm' (ne₁₂_of_btw hXSZ)) hYS with h | h
    · exact h
    · exact absurd (segLt_congr_greater (segLt_congr_left hXS ⟨S, h, segCong_refl X S⟩) hXY hFU)
        (fun hlt' => segLt_asymm hlt' ⟨U, hb, segCong_refl F U⟩)
  have hcong : SegCong Y S U V := ElemPlane.cn3_seg hXYS hb hXY hXS
  exact segLt_congr_greater
    (segLt_congr_left hcong ⟨S, btw_inner hXYS hXSZ, segCong_refl Y S⟩) hYZ hc

/-! ## §6  Angle dissection -/

/-- **"The angle `∠ghi` is equal to the two angles `∠abc` and `∠def` together."**

A ray from the vertex, *interior* to `∠ghi`, cuts it into two parts respectively congruent
to `∠abc` and to `∠def`.  Dissection, not arithmetic.

Blueprint: `Elements.AngSum` (`Elements/BookI_30_34.lean`). -/
def AngSum (a b c d e f g h i : P) : Prop :=
  ∃ X : P, InteriorAngle g h i X ∧ AngCong a b c g h X ∧ AngCong d e f X h i

/-! ## §7  Right angles -/

/-- **The supplement of a right angle is right.**

Blueprint: `Elements.isRight_supp` (`Elements/BookI_30_34.lean`). -/
theorem isRight_supp [ElemDim P] [ElemAngleArm P] {A B C A' : P}
    (h : IsRight A B C) (hA' : Btw A B A') : IsRight A' B C := by
  obtain ⟨hnc, D, hABD, hcong⟩ := h
  have hray : OnRay B D A' := onRay_of_btw_of_btw hABD hA'
  have hA'B : A' ≠ B := Ne.symm' (ne₂₃_of_btw hA')
  have hncA' : ¬ Collinear A' B C := by
    intro hx
    obtain ⟨k, hAk, hBk, hA'k⟩ := ElemPlane.btw_collinear hA'
    obtain ⟨n, hA'n, hBn, hCn⟩ := hx
    exact hnc ⟨k, hAk, hBk, ElemPlane.line_unique hA'B hA'k hBk hA'n hBn ▸ hCn⟩
  refine ⟨hncA', A, ElemPlane.btw_symm hA', ?_⟩
  exact angCong_symm (angCong_trans' hcong (ElemAngleArm.arm hray hA'B))

/-! ## §8  The two-circle constructions of Prop. 1.1 -/

/-- **Prop. 1.1, keeping both intersection points.**

Blueprint: `Elements.exists_apex_pair` (`Elements/BookI_09_12.lean`).  Its own closure was
already free of I.9+ — the declaration is early material that happens to live in a module
named for I.9–I.12. -/
theorem exists_apex_pair [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B : P} (hAB : A ≠ B) {l : Line P} (hAl : On A l) (hBl : On B l) :
    ∃ C D M : P, C ≠ D ∧ ¬ On C l ∧ ¬ On D l ∧ On M l ∧ Btw C M D ∧
      SegCong A C A B ∧ SegCong B C B A ∧ SegCong A D A B ∧ SegCong B D B A := by
  let K : Circle P := ⟨A, B, Ne.symm' hAB⟩
  let K' : Circle P := ⟨B, A, hAB⟩
  have hin : ∃ X : P, K'.Mem X ∧ K.Inside X :=
    ⟨A, segCong_refl B A, Or.inl rfl⟩
  obtain ⟨F, hF⟩ := ElemPlane.btw_extend hAB
  obtain ⟨G, hGray, hGB, hGmem⟩ :=
    ElemCircleRay.circle_ray (P := P) K' (Ne.symm' (ne₂₃_of_btw hF))
  have hABG : Btw A B G := btw_of_onRay_extend hF hGray hGB
  have hout : ∃ Y : P, K'.Mem Y ∧ K.Outside Y :=
    ⟨G, hGmem, B, hABG, segCong_refl A B⟩
  obtain ⟨C, D, M, hCK, hCK', hDK, hDK', hCl, hDl, hMl, hCMD⟩ :=
    ElemCircleCircle.circle_circle (P := P) K K' hAB hAl hBl hin hout
  exact ⟨C, D, M, ne₁₃_of_btw hCMD, hCl, hDl, hMl, hCMD, hCK, hCK', hDK, hDK'⟩

/-- **Both intersection points of the two circles on a base, and the side is chosen.**

Blueprint: `Elements.exists_equidistant_apex` (`Elements/BookI_transfer.lean`).  Its own
closure was already free of I.9+ and of `[ElemParallel]`; the module it lives in is the
Postulate-5 module, which is exactly why it is reproduced rather than imported. -/
theorem exists_equidistant_apex [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {l : Line P} {G H Q : P} (hGH : G ≠ H) (hGl : On G l) (hHl : On H l)
    (hQl : ¬ On Q l) :
    ∃ E : P, ¬ On E l ∧ SameSide l E Q ∧ SegCong G E G H ∧ SegCong H E H G := by
  let K : Circle P := ⟨G, H, Ne.symm' hGH⟩
  let K' : Circle P := ⟨H, G, hGH⟩
  have hin : ∃ X : P, K'.Mem X ∧ K.Inside X := ⟨G, segCong_refl H G, Or.inl rfl⟩
  obtain ⟨F, hF⟩ := ElemPlane.btw_extend hGH
  obtain ⟨Z, hZray, hZH, hZmem⟩ :=
    ElemCircleRay.circle_ray (P := P) K' (Ne.symm' (ne₂₃_of_btw hF))
  have hGHZ : Btw G H Z := btw_of_onRay_extend hF hZray hZH
  have hout : ∃ Y : P, K'.Mem Y ∧ K.Outside Y := ⟨Z, hZmem, H, hGHZ, segCong_refl G H⟩
  obtain ⟨C, D, M, hCK, hCK', hDK, hDK', hCl, hDl, hMl, hCMD⟩ :=
    ElemCircleCircle.circle_circle (P := P) K K' hGH hGl hHl hin hout
  rcases sameSide_or_sep hCl hQl with hs | hsep
  · exact ⟨C, hCl, hs, hCK, hCK'⟩
  · exact ⟨D, hDl, ⟨hDl, hQl,
      ElemPlane.two_sides hCl hDl hQl ⟨M, hMl, hCMD⟩ hsep.2.2⟩, hDK, hDK'⟩

end EuclidOrderI8
