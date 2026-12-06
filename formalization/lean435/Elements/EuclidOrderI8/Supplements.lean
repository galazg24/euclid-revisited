module

public import Elements.EuclidOrderI8.Toolkit

@[expose] public section


/-!
# Euclid-order I.8 — T1, T2, T3

Supplement transport, straight-ray recognition and vertical angles, as **unnumbered**
lemmas whose own dependency closures stop at I.1–I.3.

The V4 development obtains these three facts from `Elements.supplements_cong`,
`Elements.prop_I_14` and `Elements.prop_I_15`.  The last two are numbered propositions I.14
and I.15, so the research firewall forbids calling them.  What the firewall does *not*
forbid is establishing the same mathematical content earlier, and the measurement recorded
in `research/FORMALISATION_REPORT.md` §3 is that both blueprints' proof bodies are already
free of any numbered dependency beyond I.3: neither ever needed to be as late as it is.
They are therefore reproduced here under unnumbered names.

**This is not aliasing.**  An alias would retain the blueprint's transitive closure through
`Elements/BookI_13_15.lean`.  These are independent declarations in a module that cannot
see that file.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/-! ## §1  T1 — supplement transport -/

/--
**T1 — supplements of equal angles are equal.**

If `BC` stands on the straight-line `AD` at `B`, and `B'C'` stands on `A'D'` at `B'`, and
`∠ABC ≅ ∠A'B'C'`, then the remaining adjacent angles are equal: `∠CBD ≅ ∠C'B'D'`.

This is the mathematical content of Prop. 1.13, obtained *without* angle addition and
without Prop. 1.11: transfer `B'A'`, `B'C'`, `B'D'` onto the rays `BA`, `BC`, `BD` by
`segment_transfer` (a theorem, from I.1/I.2), then walk three SAS applications across the
figure, using **C.N. 2 for segments** for the whole base `A₁D₁ ≅ A'D'`, and arm-invariance
to rename each angle between its two descriptions.

Numbered dependencies: I.1, I.2 only (through `segment_transfer`).

Interfaces: `[ElemDim]`, `[ElemSAS]`, `[ElemAngleArm]`, `[ElemCircleRay]`,
`[ElemCircleCircle]`.  Not `[ElemAngles]`, not `[ElemAngleCN5]`, not `[ElemParallel]`.

Blueprint: `Elements.supplements_cong` (`Elements/BookI_13_15.lean`), reproduced verbatim.
The blueprint had no numbered dependency to remove; it is copied because its home module
also defines I.13, I.14 and I.15. -/
theorem supplements_cong [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D A' B' C' D' : P}
    (h : Btw A B D) (h' : Btw A' B' D')
    (hnc : ¬ Collinear A B C) (hnc' : ¬ Collinear A' B' C')
    (hc : AngCong A B C A' B' C') :
    AngCong C B D C' B' D' := by
  have hBA : B ≠ A := Ne.symm' (ne₁₂_of_btw h)
  have hBD : B ≠ D := ne₂₃_of_btw h
  have hB'A' : B' ≠ A' := Ne.symm' (ne₁₂_of_btw h')
  have hB'D' : B' ≠ D' := ne₂₃_of_btw h'
  have hBC : B ≠ C := ne₁₃_of_not_collinear (fun hx => hnc (coll₁₂ hx))
  have hB'C' : B' ≠ C' := ne₁₃_of_not_collinear (fun hx => hnc' (coll₁₂ hx))
  obtain ⟨A₁, hA₁ray, hA₁B, hA₁seg⟩ := segment_transfer (P := P) hBA hB'A'
  obtain ⟨C₁, hC₁ray, hC₁B, hC₁seg⟩ := segment_transfer (P := P) hBC hB'C'
  obtain ⟨D₁, hD₁ray, hD₁B, hD₁seg⟩ := segment_transfer (P := P) hBD hB'D'
  obtain ⟨g, hBg, hAg⟩ := ElemPlane.post_1 hBA
  have hCg : ¬ On C g := fun hx => hnc ⟨g, hAg, hBg, hx⟩
  have hA₁g : On A₁ g := on_of_onRay hA₁ray hBA hBg hAg
  have hDg : On D g := on₃_of_btw h hAg hBg
  have hD₁g : On D₁ g := on_of_onRay hD₁ray hBD hBg hDg
  have hC₁g : ¬ On C₁ g := not_on_of_onRay hBC hBg hCg hC₁ray hC₁B
  obtain ⟨g', hB'g', hA'g'⟩ := ElemPlane.post_1 hB'A'
  have hC'g' : ¬ On C' g' := fun hx => hnc' ⟨g', hA'g', hB'g', hx⟩
  have hD'g' : On D' g' := on₃_of_btw h' hA'g' hB'g'
  have hA₁BD : Btw A₁ B D :=
    ElemPlane.btw_symm (btw_of_onRay_extend (ElemPlane.btw_symm h) hA₁ray hA₁B)
  have hA₁BD₁ : Btw A₁ B D₁ := btw_of_onRay_extend hA₁BD hD₁ray hD₁B
  have e1 : AngCong A₁ B C₁ A' B' C' :=
    angCong_trans'
      (angCong_symm (angCong_trans' (ElemAngleArm.arm hA₁ray hA₁B :
        AngCong A B C A₁ B C) (angCong_arm₂ hC₁ray hC₁B))) hc
  have nc1 : ¬ Collinear B A₁ C₁ := not_collinear_of_off_line (Ne.symm' hA₁B) hBg hA₁g hC₁g
  have nc1' : ¬ Collinear B' A' C' := fun hx => hnc' (coll₁₂ hx)
  obtain ⟨s1, a1, -⟩ := ElemSAS.sas nc1 nc1' hA₁seg hC₁seg e1
  have hbase : SegCong A₁ D₁ A' D' :=
    ElemPlane.cn2_seg hA₁BD₁ h' (segCong_flip_right (segCong_flip_left hA₁seg)) hD₁seg
  have e2 : AngCong D₁ A₁ C₁ D' A' C' :=
    angCong_trans'
      (angCong_trans' (ElemAngleArm.arm (onRay_of_btw_mid hA₁BD₁)
        (Ne.symm' (ne₁₂_of_btw hA₁BD₁)) : AngCong D₁ A₁ C₁ B A₁ C₁) a1)
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid h') (Ne.symm' (ne₁₂_of_btw h')) :
        AngCong D' A' C' B' A' C'))
  have nc2 : ¬ Collinear A₁ D₁ C₁ :=
    not_collinear_of_off_line (ne₁₃_of_btw hA₁BD₁) hA₁g hD₁g hC₁g
  have nc2' : ¬ Collinear A' D' C' :=
    not_collinear_of_off_line (ne₁₃_of_btw h') hA'g' hD'g' hC'g'
  obtain ⟨s2, a2, -⟩ := ElemSAS.sas nc2 nc2' hbase s1 e2
  have e3 : AngCong B D₁ C₁ B' D' C' :=
    angCong_trans'
      (angCong_trans' (angCong_symm (ElemAngleArm.arm
        (onRay_of_btw_mid (ElemPlane.btw_symm hA₁BD₁)) (ne₂₃_of_btw hA₁BD₁) :
          AngCong A₁ D₁ C₁ B D₁ C₁)) a2)
      (ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm h')) (ne₂₃_of_btw h') :
        AngCong A' D' C' B' D' C')
  have nc3 : ¬ Collinear D₁ B C₁ := not_collinear_of_off_line hD₁B hD₁g hBg hC₁g
  have nc3' : ¬ Collinear D' B' C' :=
    not_collinear_of_off_line (Ne.symm' hB'D') hD'g' hB'g' hC'g'
  obtain ⟨-, a3, -⟩ :=
    ElemSAS.sas nc3 nc3' (segCong_flip_right (segCong_flip_left hD₁seg)) s2 e3
  have final : AngCong D B C D' B' C' :=
    angCong_trans'
      (angCong_trans' (angCong_arm₂ hC₁ray hC₁B : AngCong D B C D B C₁)
        (ElemAngleArm.arm hD₁ray hD₁B : AngCong D B C₁ D₁ B C₁)) a3
  exact angCong_trans' (angCong_trans' (ElemPlane.angCong_rev C B D) final)
    (ElemPlane.angCong_rev D' B' C')

/-! ## §2  T2 — straight-ray recognition -/

/--
**T2 — straight-ray recognition.**

Let `A ≠ B` lie on `g`; let `g` separate `C` from `D`; let `CB` be produced beyond `B` to
`E`; and let `∠ABD ≅ ∠ABE`.  Then `C`, `B`, `D` are straight-on: `Btw C B D`.

This is the mathematical content of Prop. 1.14, in the supplement form.  `E` is universally
quantified over productions of `CB`, which is equivalent to the `∃` form and is the form
that composes.

The proof is Euclid's, run as a reductio against `BD` and discharging "similarly we can show
that neither is any other" in full.  `D` and `E` lie on the same side of `g` (`two_sides`,
both being cut off from `C`).  Either `D` lies on the line `BE`, and line trichotomy leaves
only positions putting `D` on the ray `BE` — the position `Btw E B D` would make `g` cross
`DE`, contradicting same-sidedness — or `D` is off that line, and then:

* if `A` and `D` are on the same side of line `BE`, then `D` is interior to `∠ABE`, so
  `∠ABD < ∠ABE`, contradicting the hypothesis by `ElemAngleCN5`;
* if line `BE` separates `A` from `D`, the crossing point `X` of `AD` with it is shown to
  lie on the ray `BE` (the alternative would separate points already known same-sided), and
  `X` is interior to `∠ABD`, so a proper subangle of `∠ABD` is congruent to `∠ABE ≅ ∠ABD` —
  a whole angle congruent to a proper part of itself.

Every off-line obligation, same-side conversion, intersection placement, interior-angle
witness and proper-subangle contradiction is discharged in the term below; none is assumed.

Numbered dependencies: **none**.

Interfaces: `[ElemDim]`, `[ElemAngleArm]`, `[ElemAngleCN5]`.  Not SAS, not the circle
axioms, not `[ElemAngles]`, not `[ElemParallel]`.

Blueprint: `Elements.prop_I_14` (`Elements/BookI_13_15.lean`), reproduced verbatim under an
unnumbered name.  The blueprint's own closure contains no numbered proposition at all — the
measurement is in `research/FORMALISATION_REPORT.md` §3 — so nothing had to be replaced.
Its lateness in V4 is Euclid's ordering, not a dependency. -/
theorem straight_ray_recognition [ElemDim P] [ElemAngleArm P] [ElemAngleCN5 P]
    {A B C D E : P} {g : Line P}
    (hAB : A ≠ B) (hAg : On A g) (hBg : On B g)
    (hsep : Sep g C D) (hCBE : Btw C B E)
    (hsum : AngCong A B D A B E) :
    Btw C B D := by
  have hCg : ¬ On C g := hsep.1
  have hDg : ¬ On D g := hsep.2.1
  have hBE : B ≠ E := ne₂₃_of_btw hCBE
  have hDB : D ≠ B := fun he => hDg (by rw [he]; exact hBg)
  have hEg : ¬ On E g := by
    intro hEg
    obtain ⟨k, hCk, hBk, hEk⟩ := ElemPlane.btw_collinear hCBE
    exact hCg (ElemPlane.line_unique hBE hBg hEg hBk hEk ▸ hCk)
  have hDE : SameSide g D E :=
    ⟨hDg, hEg, ElemPlane.two_sides hCg hDg hEg hsep.2.2 ⟨B, hBg, hCBE⟩⟩
  obtain ⟨m, hBm, hEm⟩ := ElemPlane.post_1 hBE
  have hAm : ¬ On A m := fun hAm =>
    hEg (ElemPlane.line_unique hAB hAg hBg hAm hBm ▸ hEm)
  have key : OnRay B E D := by
    by_cases hDm : On D m
    · by_cases hDE' : D = E
      · rw [hDE']; exact onRay_self B E
      · rcases ElemPlane.btw_total hBm hEm hDm hBE (Ne.symm' hDE') (Ne.symm' hDB)
          with hb | hb | hb
        · exact onRay_of_btw hb
        · exact absurd ⟨B, hBg, ElemPlane.btw_symm hb⟩ hDE.2.2
        · exact onRay_of_btw_mid hb
    · exfalso
      have hncABD : ¬ Collinear A B D := not_collinear_of_off_line hAB hAg hBg hDg
      rcases sameSide_or_sep hDm hAm with hs | hsp
      · have hint : InteriorAngle A B E D := by
          refine ⟨fun l hBl hAl => ?_, fun n hBn hEn => ?_⟩
          · rw [ElemPlane.line_unique hAB hAl hBl hAg hBg]; exact hDE
          · rw [ElemPlane.line_unique hBE hBn hEn hBm hEm]; exact hs
        exact not_angLt_of_angCong hsum (cn5_angLt_of_interior hint)
      · obtain ⟨-, -, X, hXm, hDXA⟩ := hsp
        have hXB : X ≠ B := by
          intro he
          subst he
          exact hDg (on₃_of_btw (ElemPlane.btw_symm hDXA) hAg hBg)
        have hsXD : SameSide g X D := sameSide_of_btw_end hDXA hAg hDg
        have hsXE : SameSide g X E := sameSide_trans hsXD hDE
        have hrayX : OnRay B E X := by
          by_cases hXE : X = E
          · rw [hXE]; exact onRay_self B E
          · rcases ElemPlane.btw_total hBm hEm hXm hBE (Ne.symm' hXE) (Ne.symm' hXB)
              with hb | hb | hb
            · exact onRay_of_btw hb
            · exact absurd ⟨B, hBg, ElemPlane.btw_symm hb⟩ hsXE.2.2
            · exact onRay_of_btw_mid hb
        have hncDAB : ¬ Collinear D A B := fun ⟨l, h₁, h₂, h₃⟩ => hncABD ⟨l, h₂, h₃, h₁⟩
        have hlt : AngLt A B X A B D :=
          cn5_angLt_of_interior (interiorAngle_of_btw hncDAB hDXA)
        exact not_angLt_of_angCong (angCong_symm hsum)
          (angLt_congr_left hlt (angCong_symm (angCong_arm₂ hrayX hXB)))
  exact btw_of_onRay_extend hCBE key hDB

/-! ## §3  T3 — vertical angles -/

/--
**T3 — vertically opposite angles are equal.**

Two straight-lines cutting at `E` — `Btw A E B` and `Btw C E D` — make `∠AEC ≅ ∠DEB`.

Derived from T1 alone: `∠AEC` and `∠CEB` are the adjacent angles of `AB` at `E`, `∠DEB` and
`∠BEC` the adjacent angles of `CD` at `E`; the first members coincide by `angCong_rev`, so
the second members are equal by supplement transport.

Numbered dependencies: I.1, I.2 (inherited from T1).

Blueprint: `Elements.prop_I_15` (`Elements/BookI_13_15.lean`), reproduced under an
unnumbered name with its one call to `Elements.supplements_cong` redirected to T1. -/
theorem vertical_angles [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D E : P} (h₁ : Btw A E B) (h₂ : Btw C E D) (hnc : ¬ Collinear A E C) :
    AngCong A E C D E B := by
  have n1 : ¬ Collinear B E C := not_collinear_shift hnc h₁
  have n2 : ¬ Collinear C E B := fun hx => n1 (coll₁₃ hx)
  have key : AngCong B E D C E A :=
    supplements_cong h₂ (ElemPlane.btw_symm h₁) n2 n1 (ElemPlane.angCong_rev C E B)
  exact angCong_trans' (angCong_trans' (ElemPlane.angCong_rev A E C) (angCong_symm key))
    (ElemPlane.angCong_rev B E D)

/-! ## §4  Consequences: right angles and vertical transport of `AngLt` -/

/-- **An angle equal to a right angle is right.**

Blueprint: `Elements.isRight_congr` (`Elements/BookI_43_46.lean`), with its
`Elements.supplements_cong` call redirected to T1.  No numbered call. -/
theorem isRight_congr [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] {a b c d e f : P}
    (h : IsRight a b c) (hnc : ¬ Collinear d e f) (hc : AngCong d e f a b c) :
    IsRight d e f := by
  obtain ⟨hnc', X, hbtw, hcong⟩ := h
  obtain ⟨Z, hZ⟩ := ElemPlane.btw_extend (ne₁₂_of_not_collinear hnc)
  have hsupp : AngCong c b X f e Z :=
    supplements_cong hbtw hZ hnc' hnc (angCong_symm hc)
  refine ⟨hnc, Z, hZ, ?_⟩
  exact angCong_trans' hc
    (angCong_trans' hcong
      (angCong_trans' (ElemPlane.angCong_rev X b c)
        (angCong_trans' hsupp (ElemPlane.angCong_rev f e Z))))

/-- **A right angle at a point of a line is right against every other point of that line.**

Blueprint: `Elements.isRight_of_onLine` (`Elements/BookI_transfer.lean`); its calls to
`isRight_supp`/`isRight_congr` now resolve to the research copies.  No numbered call. -/
theorem isRight_of_onLine [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] {m : Line P} {U D C X : P}
    (hUm : On U m) (hDm : On D m) (hXm : On X m) (hUD : U ≠ D) (hXD : X ≠ D)
    (hCm : ¬ On C m) (h : IsRight U D C) : IsRight X D C := by
  by_cases hXU : X = U
  · exact hXU ▸ h
  rcases ElemPlane.btw_total hUm hDm hXm hUD (Ne.symm' hXD) (fun he => hXU he.symm)
    with hb | hb | hb
  · exact isRight_supp h hb
  · exact isRight_congr h (not_collinear_of_off_line hXD hXm hDm hCm)
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw hb) hXD))
  · exact isRight_congr h (not_collinear_of_off_line hXD hXm hDm hCm)
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hb)) hXD))

/-- **`AngLt` transports across vertical angles**, with the witness on the corresponding
arm.

Nothing is transported into a merely *congruent* angle (right-hand substitution for `AngLt`
is unavailable in this base): the interior witness `X` of `∠def` is produced through the
vertex to `X'`, plane separation puts `X'` inside `∠d'ef'`, and T3 identifies `∠deX` with
`∠d'eX'`.

Blueprint: `Elements.angLt_vertical` (`Elements/BookI_16_18.lean`), with its `prop_I_15`
call redirected to T3. -/
theorem angLt_vertical [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P]
    {a b c d e f d' f' : P}
    (hd : Btw d e d') (hf : Btw f e f') (h : AngLt a b c d e f) :
    AngLt a b c d' e f' := by
  obtain ⟨X, hint, hcong⟩ := h
  have hde : d ≠ e := ne₁₂_of_btw hd
  have hfe : f ≠ e := ne₁₂_of_btw hf
  have hed' : e ≠ d' := ne₂₃_of_btw hd
  have hef' : e ≠ f' := ne₂₃_of_btw hf
  obtain ⟨p, hdp, hep, hd'p⟩ := ElemPlane.btw_collinear hd
  obtain ⟨q, hfq, heq, hf'q⟩ := ElemPlane.btw_collinear hf
  obtain ⟨g, hdg, heg⟩ := ElemPlane.post_1 hde
  have hsg : SameSide g X f := hint.1 g heg hdg
  have hXg : ¬ On X g := hsg.1
  have hXe : X ≠ e := fun he => hXg (by rw [he]; exact heg)
  obtain ⟨X', hXX'⟩ := ElemPlane.btw_extend hXe
  obtain ⟨n, hXn, hen, hX'n⟩ := ElemPlane.btw_collinear hXX'
  have hX'e : X' ≠ e := Ne.symm' (ne₂₃_of_btw hXX')
  have key : ∀ (l : Line P), On e l → ¬ On X l → ¬ On X' l := by
    intro l hel hXl hX'l
    exact hXl (by rw [ElemPlane.line_unique hX'e hX'l hel hX'n hen]; exact hXn)
  refine ⟨X', ⟨fun l hel hd'l => ?_, fun l hel hf'l => ?_⟩, ?_⟩
  · have hdl : On d l := by
      rw [ElemPlane.line_unique hed' hel hd'l hep hd'p]; exact hdp
    have hs : SameSide l X f := hint.1 l hel hdl
    have hX'l : ¬ On X' l := key l hel hs.1
    have hf'l : ¬ On f' l := by
      intro hf'l
      exact hs.2.1 (by rw [ElemPlane.line_unique hef' hel hf'l heq hf'q]; exact hfq)
    have s₁ : Sep l X' f :=
      sep_of_sep_of_sameSide (sep_symm ⟨hs.1, hX'l, e, hel, hXX'⟩) hs
    exact sameSide_of_sep_of_sep (sep_symm s₁) ⟨hs.2.1, hf'l, e, hel, hf⟩
  · have hfl : On f l := by
      rw [ElemPlane.line_unique hef' hel hf'l heq hf'q]; exact hfq
    have hs : SameSide l X d := hint.2 l hel hfl
    have hX'l : ¬ On X' l := key l hel hs.1
    have hd'l : ¬ On d' l := by
      intro hd'l
      exact hs.2.1 (by rw [ElemPlane.line_unique hed' hel hd'l hep hd'p]; exact hdp)
    have s₁ : Sep l X' d :=
      sep_of_sep_of_sameSide (sep_symm ⟨hs.1, hX'l, e, hel, hXX'⟩) hs
    exact sameSide_of_sep_of_sep (sep_symm s₁) ⟨hs.2.1, hd'l, e, hel, hd⟩
  · have hncdeX : ¬ Collinear d e X := not_collinear_of_off_line hde hdg heg hXg
    have hvert : AngCong d e X X' e d' := vertical_angles hd hXX' hncdeX
    exact angCong_trans' (angCong_trans' hcong hvert) (ElemPlane.angCong_rev X' e d')

end EuclidOrderI8
