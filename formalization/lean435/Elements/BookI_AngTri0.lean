module

public import Elements.BookI_24_26
public import Elements.BookI_18_21

@[expose] public section


/-!
# Angle trichotomy, PROVED — the upstream copy

This file carries the trichotomy proof at a point in the import graph where its consumers
(Props. 1.25, 1.29, 1.30, 1.32-1.34) can actually use it.  It holds, verbatim:

* §0/§1  the interiority conveniences and `angLt_congr_right` (right-hand substitution of
  `AngCong` into `AngLt`), moved here from `Elements/BookI_21_24_25.lean`;
* §2  `ray_trichotomy`, the half-plane ray-ordering lemma;
* §3  `prop_I_23_two_sided` and `angTrichotomy_raw`.

`angTrichotomy_raw` is the trichotomy statement written out in full.  The abbreviations
`AngTrichotomyHyp` and `AngTotalityHyp` are declared downstream, so they cannot be named
here; being `abbrev`s, `angTrichotomy_raw` discharges either of them on sight.

Nothing here is metric.
-/

namespace Elements

universe u

/-! ############################################################################
    # §0  Collinearity and interiority conveniences
    ############################################################################ -/

section Aux

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  Swap the first two points of a collinear triple. -/
private theorem coll₁₂' {A B C : P} (h : Collinear A B C) : Collinear B A C :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₂, h₁, h₃⟩

/-- AUXILIARY.  Reverse a collinear triple. -/
private theorem coll₁₃' {A B C : P} (h : Collinear A B C) : Collinear C B A :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₃, h₂, h₁⟩

/-- AUXILIARY.  **A ray is determined by any of its non-origin points.**  If `X` is a
non-origin point of the ray `O→A`, then `A` is a point of the ray `O→X`. -/
theorem onRay_swap {O A X : P} (h : OnRay O A X) (hXO : X ≠ O) : OnRay O X A := by
  rcases h with he | he | hb | hb
  · exact absurd he hXO
  · exact Or.inr (Or.inl he.symm)
  · exact Or.inr (Or.inr (Or.inr hb))
  · exact Or.inr (Or.inr (Or.inl hb))

/-- AUXILIARY.  **Move the third point of a triple along the line of the first and third.**
If `A ≠ X` and `A`, `C`, `X` are collinear, then `¬ Collinear A B C` gives
`¬ Collinear A B X`.  The step "the cut point lies off the third side" that every
cut-the-longer-side argument reads off the diagram. -/
private theorem notColl_third {A B C X : P} (hAX : A ≠ X)
    (hcol : Collinear A C X) (hnc : ¬ Collinear A B C) : ¬ Collinear A B X := by
  intro hc
  obtain ⟨l, hAl, hBl, hXl⟩ := hc
  obtain ⟨g, hAg, hCg, hXg⟩ := hcol
  have : l = g := ElemPlane.line_unique hAX hAl hXl hAg hXg
  exact hnc ⟨g, hAg, this ▸ hBl, hCg⟩

/-- AUXILIARY.  **A genuine angle has a genuine vertex triple.**  If anything at all is
interior to `∠D E F` then `D`, `E`, `F` are not collinear — a line through all three would
carry `F`, which the first interiority clause forbids. -/
theorem notColl_of_interior {D E F X : P} (h : InteriorAngle D E F X) :
    ¬ Collinear D E F :=
  fun ⟨l, hD, hE, hF⟩ => (h.1 l hE hD).2.1 hF

/-- AUXILIARY.  **Interiority does not see which point of an arm is named.**  Replacing the
arm point `A` of `∠A C B` by any other non-vertex point `A'` of the ray `C→A` leaves the
interior unchanged.  The arm analogue of `interiorAngle_of_onRay`, which does the same for
the interior point itself. -/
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

/-- AUXILIARY.  The same on the second arm. -/
theorem interiorAngle_arm' {A C B B' X : P} (h : InteriorAngle A C B X)
    (hray : OnRay C B B') (hB'C : B' ≠ C) (hBC : B ≠ C) : InteriorAngle A C B' X :=
  interiorAngle_symm (interiorAngle_arm (interiorAngle_symm h) hray hB'C hBC)

end Aux

/-! ############################################################################
    # §1  The angle-magnitude toolkit: right substitution, and transitivity
    ############################################################################ -/

section Toolkit

variable {P : Type u} [ElemPlane P]

/--
**RIGHT-HAND SUBSTITUTION OF `AngCong` INTO `AngLt` — a THEOREM.**

`∠abc < ∠def` and `∠def ≅ ∠ghi` give `∠abc < ∠ghi`.

Recorded as underivable by `ElemAngleCN5`'s doc-comment and by three stage reports, on the
ground that it transports `AngLt`'s interior witness across a congruence and so wants the
uniqueness clause of Hilbert III.4.  It does not: the witness is **rebuilt**, never
recognised.

Euclid's own materials do the whole job.  Let `X` be interior to `∠def` with `∠abc ≅ ∠deX`.
Crossbar [`ElemAngles.crossbar`] runs the ray `e→X` down to a point `X₁` of the base `df`,
and arm-invariance keeps `∠abc ≅ ∠deX₁`.  On the arms of `∠ghi` lay off `hg' ≅ ed` and
`hi' ≅ ef` [Prop. 1.3 as `segment_transfer`]; then `∠def ≅ ∠g'hi'` by arm-invariance, and
SAS [Prop. 1.4] makes `d e f` and `g' h i'` congruent triangles.  Their bases are congruent,
so the part `dX₁` of `df` has a corresponding part `g'X₂` of `g'i'` [C.N. 2 for segments, as
`exists_part_of_segCong`], and a second SAS on `e d X₁` and `h g' X₂` gives
`∠deX₁ ≅ ∠g'hX₂`.  `X₂` is a point of the base `g'i'`, hence interior to `∠g'hi'` and so to
`∠ghi`; and `∠abc ≅ ∠ghX₂`.  That is the definition of `∠abc < ∠ghi`.
-/
theorem angLt_congr_right [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngles P]
    {a b c d e f g h i : P} (hncG : ¬ Collinear g h i)
    (hlt : AngLt a b c d e f) (hcong : AngCong d e f g h i) :
    AngLt a b c g h i := by
  obtain ⟨X, hint, habc⟩ := hlt
  have hncD : ¬ Collinear d e f := notColl_of_interior hint
  have hde : d ≠ e := ne₁₂_of_not_collinear hncD
  have hef : e ≠ f := ne₁₃_of_not_collinear (fun hc => hncD (coll₁₂' hc))
  have hgh : g ≠ h := ne₁₂_of_not_collinear hncG
  have hhi : h ≠ i := ne₁₃_of_not_collinear (fun hc => hncG (coll₁₂' hc))
  -- crossbar: run the interior ray down to the base `df`
  obtain ⟨X₁, hdX₁f, hrayX⟩ := ElemAngles.crossbar hint
  have hX₁e : X₁ ≠ e := by
    intro he
    obtain ⟨m, hdm, hX₁m, hfm⟩ := ElemPlane.btw_collinear hdX₁f
    exact hncD ⟨m, hdm, he ▸ hX₁m, hfm⟩
  have hdX₁ : d ≠ X₁ := ne₁₂_of_btw hdX₁f
  have habc1 : AngCong a b c d e X₁ :=
    angCong_trans' habc
      (angCong_flip_right (angCong_flip_left (ElemAngleArm.arm hrayX hX₁e)))
  -- lay the arms of `∠def` off on the arms of `∠ghi`
  obtain ⟨g', hg'ray, hg'h, hg'c⟩ := segment_transfer (P := P) (Ne.symm' hgh) (Ne.symm' hde)
  obtain ⟨i', hi'ray, hi'h, hi'c⟩ := segment_transfer (P := P) hhi hef
  have hncG' : ¬ Collinear g' h i' := by
    intro hc
    obtain ⟨l, hg'l, hhl, hi'l⟩ := hc
    obtain ⟨p, hhp, hgp⟩ := ElemPlane.post_1 (Ne.symm' hgh)
    obtain ⟨q, hhq, hiq⟩ := ElemPlane.post_1 hhi
    have hg'p : On g' p := on_of_onRay hg'ray (Ne.symm' hgh) hhp hgp
    have hi'q : On i' q := on_of_onRay hi'ray hhi hhq hiq
    have hlp : l = p := ElemPlane.line_unique hg'h hg'l hhl hg'p hhp
    have hlq : l = q := ElemPlane.line_unique hi'h hi'l hhl hi'q hhq
    exact hncG ⟨p, hgp, hhp, hlp ▸ hlq ▸ hiq⟩
  have hg'i' : g' ≠ i' := ne₁₂_of_not_collinear (fun hc => hncG' hc.perm₂₃)
  -- `∠def ≅ ∠g'hi'`
  have hdefg' : AngCong d e f g' h i' :=
    angCong_trans' (angCong_trans' hcong (ElemAngleArm.arm hg'ray hg'h))
      (angCong_flip_right (angCong_flip_left (ElemAngleArm.arm hi'ray hi'h)))
  -- SAS on the two triangles
  have hsas1 := ElemSAS.sas (fun hc => hncD (coll₁₂' hc)) (fun hc => hncG' (coll₁₂' hc))
    (segCong_symm hg'c) (segCong_symm hi'c) hdefg'
  -- carry the crossbar point into the corresponding base
  obtain ⟨X₂, hg'X₂i', hX₂c⟩ := exists_part_of_segCong (P := P) hg'i' hdX₁f hsas1.1
  have hg'X₂ : g' ≠ X₂ := ne₁₂_of_btw hg'X₂i'
  -- non-collinearity of the two small triangles
  have hncdeX₁ : ¬ Collinear d e X₁ := by
    refine notColl_third hdX₁ ?_ hncD
    obtain ⟨m, hdm, hX₁m, hfm⟩ := ElemPlane.btw_collinear hdX₁f
    exact ⟨m, hdm, hfm, hX₁m⟩
  have hncg'hX₂ : ¬ Collinear g' h X₂ := by
    refine notColl_third hg'X₂ ?_ hncG'
    obtain ⟨m, hg'm, hX₂m, hi'm⟩ := ElemPlane.btw_collinear hg'X₂i'
    exact ⟨m, hg'm, hi'm, hX₂m⟩
  -- the included angles agree, by arm-invariance on each side of the first SAS
  have hincl : AngCong e d X₁ h g' X₂ := by
    have h1 : AngCong e d f e d X₁ :=
      angCong_flip_right (angCong_flip_left
        (ElemAngleArm.arm (onRay_of_btw_mid hdX₁f) (Ne.symm' hdX₁)))
    have h2 : AngCong h g' i' h g' X₂ :=
      angCong_flip_right (angCong_flip_left
        (ElemAngleArm.arm (onRay_of_btw_mid hg'X₂i') (Ne.symm' hg'X₂)))
    exact angCong_trans' (angCong_trans' (angCong_symm h1) hsas1.2.1) h2
  have hsas2 := ElemSAS.sas hncdeX₁ hncg'hX₂
    (segCong_flip_right (segCong_flip_left (segCong_symm hg'c)))
    hX₂c hincl
  -- assemble
  have hX₂int : InteriorAngle g h i X₂ := by
    have h0 : InteriorAngle g' h i' X₂ :=
      interiorAngle_symm (interiorAngle_of_btw (fun hc => hncG' hc.perm₂₃) hg'X₂i')
    exact interiorAngle_arm'
      (interiorAngle_arm h0 (onRay_swap hg'ray hg'h) hgh hg'h)
      (onRay_swap hi'ray hi'h) (Ne.symm' hhi) hi'h
  refine ⟨X₂, hX₂int, ?_⟩
  exact angCong_trans' (angCong_trans' habc1 hsas2.2.1)
    (angCong_symm (ElemAngleArm.arm hg'ray hg'h))

end Toolkit

/-! ## §2  The half-plane ray-ordering lemma -/

section RayOrdering

variable {P : Type u} [ElemPlane P]

/--
**Half-plane ray ordering — the lemma `Elements/Order.lean` does not have.**

Let `g` be a line carrying two distinct points `a` and `b`, let `c` lie off `g`, and let `G`
lie on the *same side* of `g` as `c`.  Then the ray `b→G` stands in exactly one of three
relations to the ray `b→c`:

* it *is* that ray (`OnRay b c G`);
* it falls strictly *inside* the angle `∠abc` (`InteriorAngle a b c G`);
* it falls strictly *outside* it, which is to say `c` falls inside `∠abG`
  (`InteriorAngle a b G c`).

This is the ordering of the rays emanating from a point of a line's edge into one of its
half-planes — the "one of the angles is greater" step Euclid reads off every diagram, and
the exact shape consumed by the angle-trichotomy argument (Props. 1.25, 1.29).

The proof is pure plane separation.  Writing `h` for the line `bc`: if `G` lies on `h` then
line trichotomy puts it on the ray `b→c` or on the opposite ray, and the opposite ray is
killed because `b ∈ g` would then separate `G` from `c`.  If `G` lies off `h` then either
`G` and `a` are on one side of `h` — which *is* interiority to `∠abc` — or `h` separates
them, at a point `Z`; and then `Z` lies on the ray `b→c` (the alternative would separate `Z`
from `c` across `g`, while `Btw G Z a` puts `Z` on `G`'s side of `g`), so `Z` is on the same
side of the line `bG` as `c`, and `Btw G Z a` puts it on the same side as `a` too.
-/
theorem ray_trichotomy [ElemDim P] {g : Line P} {a b c G : P}
    (hag : On a g) (hbg : On b g) (hab : a ≠ b)
    (hss : SameSide g c G) :
    OnRay b c G ∨ InteriorAngle a b c G ∨ InteriorAngle a b G c := by
  have hcg : ¬ On c g := hss.1
  have hGg : ¬ On G g := hss.2.1
  have hss' : SameSide g c G := hss
  have hbc : b ≠ c := fun he => hcg (he ▸ hbg)
  have hbG : b ≠ G := fun he => hGg (he ▸ hbg)
  obtain ⟨h, hbh, hch⟩ := ElemPlane.post_1 hbc
  -- Every line through `b` and `a` is `g`; every line through `b` and `c` is `h`.
  have hg_of : ∀ l : Line P, On b l → On a l → l = g := fun l hbl hal =>
    ElemPlane.line_unique (fun he => hab he.symm) hbl hal hbg hag
  have hh_of : ∀ m : Line P, On b m → On c m → m = h := fun m hbm hcm =>
    ElemPlane.line_unique hbc hbm hcm hbh hch
  have hah : ¬ On a h := by
    intro ha
    exact hcg (by rw [← hg_of h hbh ha]; exact hch)
  by_cases hGh : On G h
  · -- `G` on the line `bc`: line trichotomy, and the opposite ray is separated from `c`.
    left
    by_cases hGc : G = c
    · exact Or.inr (Or.inl hGc)
    rcases ElemPlane.btw_total hGh hbh hch (fun he => hbG he.symm) hbc hGc with hb1 | hb2 | hb3
    · exact absurd (sep_of_btw hbg hGg hcg hb1).2.2 (sameSide_symm hss').2.2
    · exact Or.inr (Or.inr (Or.inl hb2))
    · exact Or.inr (Or.inr (Or.inr (ElemPlane.btw_symm hb3)))
  · rcases sameSide_or_sep hGh hah with hsGa | hsep
    · -- `G` and `a` on one side of `bc`: that is interiority to `∠abc`.
      refine Or.inr (Or.inl ⟨fun l hbl hal => ?_, fun m hbm hcm => ?_⟩)
      · rw [hg_of l hbl hal]; exact sameSide_symm hss'
      · rw [hh_of m hbm hcm]; exact hsGa
    · -- `h` separates `G` from `a`, at `Z`.  Then `c` is interior to `∠abG`.
      obtain ⟨-, -, Z, hZh, hGZa⟩ := hsep
      have hZb : Z ≠ b := by
        intro he
        rw [he] at hGZa
        obtain ⟨n, hGn, hbn, han⟩ := ElemPlane.btw_collinear hGZa
        exact hGg (by rw [← hg_of n hbn han]; exact hGn)
      have hZg : ¬ On Z g := by
        intro hZ
        have hgh : g = h := ElemPlane.line_unique hZb hZ hbg hZh hbh
        exact hcg (by rw [hgh]; exact hch)
      -- `Z` is not on the ray opposite to `b→c`.
      have hnZbc : ¬ Btw Z b c := by
        intro hb1
        have h1 : SameSide g Z G := sameSide_of_btw_end hGZa hag hGg
        exact (sameSide_trans h1 (sameSide_symm hss')).2.2 (sep_of_btw hbg hZg hcg hb1).2.2
      -- The line `bG`, and the three points off it.
      obtain ⟨m, hbm, hGm⟩ := ElemPlane.post_1 hbG
      have ham : ¬ On a m := by
        intro ha
        exact hGg (by rw [← hg_of m hbm ha]; exact hGm)
      have hcm : ¬ On c m := by
        intro hc
        exact hGh (by rw [← hh_of m hbm hc]; exact hGm)
      have hZm : ¬ On Z m := by
        intro hZ
        have hmh : m = h := ElemPlane.line_unique hZb hZ hbm hZh hbh
        exact hGh (by rw [← hmh]; exact hGm)
      -- `Z` is on `a`'s side of `bG` (from `Btw G Z a`) and on `c`'s side (from the ray).
      have hZa : SameSide m Z a := sameSide_of_btw_end (ElemPlane.btw_symm hGZa) hGm ham
      have hcZ : SameSide m c Z := by
        by_cases hZc : Z = c
        · rw [hZc]; exact sameSide_refl hcm
        rcases ElemPlane.btw_total hZh hbh hch hZb hbc hZc with hb1 | hb2 | hb3
        · exact absurd hb1 hnZbc
        · exact sameSide_symm (sameSide_of_btw_end (ElemPlane.btw_symm hb2) hbm hcm)
        · exact sameSide_of_btw_end hb3 hbm hZm
      have hca : SameSide m c a := sameSide_trans hcZ hZa
      refine Or.inr (Or.inr ⟨fun l hbl hal => ?_, fun m' hbm' hGm' => ?_⟩)
      · rw [hg_of l hbl hal]; exact hss'
      · rw [ElemPlane.line_unique hbG hbm' hGm' hbm hGm]; exact hca

end RayOrdering

/-- info: 'Elements.ray_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ray_trichotomy

/-! ## §3  Side-controlled angle transfer, and the trichotomy -/

section Trichotomy

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.23, TWO-SIDED — the side control Euclid's own statement lacks.**

`prop_I_23` throws away half of what (CC) delivers.  `ElemCircleCircle.circle_circle`
returns *two* intersection points, **one on each side of the line through the centres**, and
`two_circles_cut` carries that clause faithfully; only `prop_I_22` discards the second point.
Keeping it costs nothing and repairs the narrowing recorded in `prop_I_23`'s doc-comment and
in `DESIGN.md` §8.4: the transferred angle is produced *on both sides at once*, so a caller
may pick whichever copy it needs.

Given `∠DCE` and a ray `A→R`, there are `F` on that ray and two points `G`, `G'` **separated
by the line `AF`**, with `∠DCE ≅ ∠FAG` and `∠DCE ≅ ∠FAG'`.

Assumption-wise this is exactly `prop_I_23`: since V6/WS-B1–B2 both former named
hypotheses (`sss`, Prop. 1.8, and `tri`, Prop. 1.20) are discharged in place
(`sssHyp_neutral`, `triIneqHyp_order`), leaving only the classes.  Uniqueness of the copy on
a given side is still not claimed — Euclid's construction cannot deliver it — but *existence
on a named side* now is, and that is all the trichotomy argument consumes.
-/
theorem prop_I_23_two_sided [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A R C D E : P} (hAR : A ≠ R) (hnc : ¬ Collinear D C E) :
    ∃ F G G' : P, OnRay A R F ∧ A ≠ F ∧
      ¬ Collinear A F G ∧ ¬ Collinear A F G' ∧
      AngCong D C E F A G ∧ AngCong D C E F A G' ∧
      ∀ l : Line P, On A l → On F l → Sep l G G' := by
  have nDCE : ¬ Collinear D C E := hnc
  have nCDE : ¬ Collinear C D E := fun ⟨m, h₁, h₂, h₃⟩ => hnc ⟨m, h₂, h₁, h₃⟩
  have nCED : ¬ Collinear C E D := fun ⟨m, h₁, h₂, h₃⟩ => hnc ⟨m, h₃, h₁, h₂⟩
  have nEDC : ¬ Collinear E D C := fun ⟨m, h₁, h₂, h₃⟩ => hnc ⟨m, h₂, h₃, h₁⟩
  have nDEC : ¬ Collinear D E C := fun ⟨m, h₁, h₂, h₃⟩ => hnc ⟨m, h₁, h₃, h₂⟩
  have hCD : C ≠ D := Ne.symm' (ne₁₂_of_not_collinear nDCE)
  have hDE : D ≠ E := ne₁₂_of_not_collinear nDEC
  have hCE : C ≠ E := ne₁₃_of_not_collinear nCDE
  have hab : SumSegGt C D D E C E := triIneqHyp_order nDCE
  have hbc : SumSegGt D E C E C D :=
    sumSegGt_congr (triIneqHyp_order nEDC) (segCong_refl D E) (ElemPlane.segCong_rev E C)
      (ElemPlane.segCong_rev D C)
  have hca : SumSegGt C E C D D E :=
    sumSegGt_congr (triIneqHyp_order nCED) (ElemPlane.segCong_rev E C) (segCong_refl C D)
      (ElemPlane.segCong_rev E D)
  -- Prop. 1.22's construction, with **both** circle intersections retained
  obtain ⟨F, hFray, hFA, hAFa⟩ := segment_transfer (P := P) hAR hCD
  have hAF : A ≠ F := Ne.symm' hFA
  obtain ⟨p, -, hpA, hApc⟩ := segment_transfer (P := P) hAR hCE
  obtain ⟨q, -, hqF, hFqb⟩ := segment_transfer (P := P) hFA hDE
  obtain ⟨l, hAl, hFl⟩ := ElemPlane.post_1 hAF
  obtain ⟨G, G', M, hGl, hG'l, hMl, hGMG', hAG, hFG, hAG', hFG'⟩ :=
    two_circles_cut hAF hAl hFl hpA hqF
      (sumSegGt_congr hab (segCong_symm hAFa) (segCong_symm hFqb) (segCong_symm hApc))
      (sumSegGt_congr hbc (segCong_symm hFqb) (segCong_symm hApc) (segCong_symm hAFa))
      (sumSegGt_congr (sumSegGt_comm hca) (segCong_symm hAFa) (segCong_symm hApc)
        (segCong_symm hFqb))
  have hn : ¬ Collinear A F G := not_collinear_of_off_line hAF hAl hFl hGl
  have hn' : ¬ Collinear A F G' := not_collinear_of_off_line hAF hAl hFl hG'l
  refine ⟨F, G, G', hFray, hAF, hn, hn', ?_, ?_, ?_⟩
  · exact sssHyp_neutral nCDE hn (segCong_symm hAFa) (segCong_symm (segCong_comp hAG hApc))
      (segCong_symm (segCong_comp hFG hFqb))
  · exact sssHyp_neutral nCDE hn' (segCong_symm hAFa) (segCong_symm (segCong_comp hAG' hApc))
      (segCong_symm (segCong_comp hFG' hFqb))
  · intro l' hAl' hFl'
    rw [ElemPlane.line_unique hAF hAl' hFl' hAl hFl]
    exact ⟨hGl, hG'l, M, hMl, hGMG'⟩

/--
**Angle trichotomy — PROVED**, hence both `AngTrichotomyHyp` and (by §1) `AngTotalityHyp`.

Given two genuine angles `∠abc` and `∠def`, one of `∠abc ≅ ∠def`, `∠abc < ∠def`,
`∠def < ∠abc` holds.

The proof is the one the two hypotheses' doc-comments say is missing, now that both missing
pieces exist.  Transfer `∠abc` to the ray `e→d` **on both sides at once**
[`prop_I_23_two_sided`], obtaining copies `∠FeG` and `∠FeG'` with `G`, `G'` separated by the
line `ed`.  The point `f` lies off that line, so `two_sides` picks out the copy — call its
apex `H` — lying on `f`'s side.  Now `ray_trichotomy` (§2) orders the ray `e→H` against the
ray `e→f` inside that half-plane, and the three cases are exactly the three disjuncts:

* `OnRay e f H` — the two rays coincide, so `∠abc ≅ ∠FeH ≅ ∠def` by arm-invariance;
* `InteriorAngle d e f H` — `H` witnesses `∠abc < ∠def` by the definition of `AngLt`;
* `InteriorAngle d e H f` — `f` is interior to `∠deH ≅ ∠abc`, so `∠def < ∠abc` by C.N. 5
  [`cn5_angLt_of_interior`] and right-substitution [`angLt_congr_right`].

Consumes the same assumptions as `prop_I_23` — the classes only, both former named
hypotheses (`sss`, `tri`) being discharged in place since V6/WS-B1–B2.  No metric enters.
-/
theorem angTrichotomy_raw [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] :
    ∀ {a b c d e f : P}, ¬ Collinear a b c → ¬ Collinear d e f →
      AngCong a b c d e f ∨ AngLt a b c d e f ∨ AngLt d e f a b c := by
  intro a b c d e f h₁ h₂
  have hde : d ≠ e := ne₁₂_of_not_collinear h₂
  obtain ⟨F, G, G', hFray, heF, hnG, hnG', hcG, hcG', hsepGG'⟩ :=
    prop_I_23_two_sided (Ne.symm' hde) h₁
  obtain ⟨l, hel, hdl⟩ := ElemPlane.post_1 (Ne.symm' hde)
  have hFl : On F l := on_of_onRay hFray (Ne.symm' hde) hel hdl
  have hsep : Sep l G G' := hsepGG' l hel hFl
  have hfl : ¬ On f l := fun hf => h₂ ⟨l, hdl, hel, hf⟩
  -- pick the copy of the transferred angle that lies on `f`'s side of `ed`
  have hpick : ∃ H : P, SameSide l f H ∧ AngCong a b c F e H := by
    rcases sameSide_or_sep hfl hsep.1 with hs | hs
    · exact ⟨G, hs, hcG⟩
    · refine ⟨G', ⟨hfl, hsep.2.1, ?_⟩, hcG'⟩
      obtain ⟨X, hXl, hfXG⟩ := hs.2.2
      exact ElemPlane.two_sides hsep.1 hfl hsep.2.1
        ⟨X, hXl, ElemPlane.btw_symm hfXG⟩ hsep.2.2
  obtain ⟨H, hssH, hcH⟩ := hpick
  have hHe : H ≠ e := fun he => hssH.2.1 (he ▸ hel)
  -- swing the first arm from `F` back to `d`  [arm-invariance]
  have harm : AngCong a b c d e H :=
    angCong_trans' hcH (angCong_symm (ElemAngleArm.arm hFray heF.symm))
  rcases ray_trichotomy hdl hel hde hssH with hray | hint | hint
  · -- the two rays coincide: swing the second arm from `H` to `f`
    have harm2 : AngCong f e d H e d := ElemAngleArm.arm hray hHe
    have h2 : AngCong d e H d e f :=
      angCong_trans' (ElemPlane.angCong_rev d e H)
        (angCong_trans' (angCong_symm harm2) (ElemPlane.angCong_rev f e d))
    exact Or.inl (angCong_trans' harm h2)
  · exact Or.inr (Or.inl ⟨H, hint, harm⟩)
  · exact Or.inr (Or.inr
      (angLt_congr_right h₁ (cn5_angLt_of_interior hint) (angCong_symm harm)))

end Trichotomy

/-- info: 'Elements.angLt_congr_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angLt_congr_right

/-- info: 'Elements.prop_I_23_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_23_two_sided

/-- info: 'Elements.angTrichotomy_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angTrichotomy_raw

end Elements
