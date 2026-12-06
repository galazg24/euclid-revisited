-- DERIVABLE. Euclid I.8 (SSS) is a THEOREM of this formalisation's neutral base alone —
-- `[ElemPlane] [ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS] [ElemAngleArm]
-- [ElemAngleCN5] [ElemAngles]` — with NO `[ElemParallel P]` and NO named hypothesis of any
-- kind anywhere in `prop_I_8_neutral`'s elaborated type. Confirmed directly, not by this
-- prose: `#check @prop_I_8_neutral` (bottom of this file) elaborates with exactly the eight
-- classes above and the plain SSS conclusion — no `SSSHyp`, `EquidistOffLineHyp`,
-- `TriIneqHyp`, `AngSumCongrHyp`, `AngDiffCongrHyp`, or `AngleTransferHyp` in the type.
--
-- `investigation/i8-neutral-status`. History: originally committed at `d69b3bb` with three
-- named hypotheses (`AngSumCongrHyp`, `AngDiffCongrHyp`, `TriIneqHyp`), reclassified out of
-- `audit/` to `experiments/derivation/` at `bb8b2b6` pending discharge of each; discharged
-- in order — `AngSumCongrHyp` at `f0b3c17`/`923c327`, `AngDiffCongrHyp` at `652dbbd`,
-- `TriIneqHyp` last, via `NeutralMidpoint.prop_I_10_neutral` (segment bisection, proved with
-- neither `SSSHyp` nor a second, previously-undetected hypothesis `EquidistOffLineHyp`) and
-- `TriIneqNeutral.triIneqHyp_neutral` (the target's own five-theorem chain rebuilt on top of
-- it). Promoted back to `audit/` — this file — once all four were discharged and the whole
-- chain re-verified with zero named hypotheses remaining.
--
-- WHAT IS PROVED, PRECISELY.
--   * `prop_I_8_neutral` — Prop. 1.8 (SSS) itself, in the target's own statement shape.
--   * `sssHyp_neutral : SSSHyp P` — the target's own named-hypothesis abbreviation,
--     discharged, so every OTHER target theorem that is conditional on `SSSHyp` becomes
--     available too by supplying this term.
-- Both via: `angleTransferNeutral : AngleTransferHyp P` (Hilbert III.4, existence half),
-- itself via a perpendicular that ALWAYS exists neutrally (`prop_I_12'`, using
-- `TriIneqNeutral.triIneqHyp_neutral` to certify `two_circles_cut`'s three premises) in
-- place of the target's own route (erect-and-hope-it-meets, which needs Post. 5 in its
-- failure case), plus `angCB_ADB`/`angCAB_DAB` (`AngCBADB.lean`, via `AngSumCongrHyp`/
-- `AngDiffCongrHyp`) in place of `SSSHyp` at the two points the target's own
-- `equidist_along_line`/`right_at_foot` need it.
--
-- CLASSIFICATION. Per the project's verdict discipline:
--   * `DERIVABLE` — MET. I.8 compiles from precisely the recovered neutral base, with no
--     additional named hypothesis anywhere in the chain.
--
-- Checked against pinned target commit 7c6ee7a93a5e2a2e20413f1e61157b9efdff16c9, built with:
--   cd target/euclids-elements/elements && lake build
--   LEAN_PATH=target/euclids-elements/elements/.lake/build/lib/lean:audit \
--     elan run leanprover/lean4:v4.31.0 lean -o audit/CopiedCrossbar.olean audit/CopiedCrossbar.lean && \
--     elan run leanprover/lean4:v4.31.0 lean -o audit/NeutralAngleCN.olean audit/NeutralAngleCN.lean && \
--     elan run leanprover/lean4:v4.31.0 lean -o audit/AngCBADB.olean audit/AngCBADB.lean && \
--     elan run leanprover/lean4:v4.31.0 lean -o audit/NeutralMidpoint.olean audit/NeutralMidpoint.lean && \
--     elan run leanprover/lean4:v4.31.0 lean -o audit/TriIneqNeutral.olean audit/TriIneqNeutral.lean && \
--     elan run leanprover/lean4:v4.31.0 lean audit/I8Derivation.lean
-- Zero `sorry`/`admit`/`axiom` anywhere across this six-file chain (grep-checked, not just
-- asserted). Every theorem below carries a `#guard_msgs`-checked `#print axioms` call
-- confirming its dependency set is exactly [propext, Classical.choice, Quot.sound] — the
-- absence of a named hypothesis is confirmed separately, by the explicit `#check` calls at
-- the bottom of this file showing the fully elaborated type of `prop_I_8_neutral` and
-- `sssHyp_neutral`, not by the axiom guard (which would not catch an ordinary function
-- parameter).
module

public import Elements.BookI_12_22_23
public import Elements.BookI_46_48
public import Elements.BookI_transfer
public import Elements.NeutralAngleCN
public import Elements.AngCBADB
public import Elements.TriIneqNeutral

@[expose] public section


namespace I8Derivation
open Elements

universe u
variable {P : Type u} [ElemPlane P]

-- `angCB_ADB` / `angCAB_DAB` moved to `AngCBADB.lean` (shared with `NeutralMidpoint.lean`,
-- which needs `angCB_ADB` too; keeping both copies would have meant a circular import once
-- this file also needed `NeutralMidpoint`'s consumer `TriIneqNeutral`). Referenced below as
-- `AngCBADB.angCB_ADB` / `AngCBADB.angCAB_DAB`, no proof changes.

/-- **`equidist_along_line`, WITHOUT `SSSHyp`.**  Line-for-line
`Elements/BookI_12_22_23.lean`'s original, with its one `sss hnABC hnABD (segCong_refl A B)
hA hB` call replaced by `angCAB_DAB hAB hnABC hnABD hA hB` (re-ordered by
`angCong_rev`, since the two are the same angle read with arms flipped). Everything below
that line is unchanged from the target. -/
theorem equidist_along_line' [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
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
        (angCong_trans' (AngCBADB.angCAB_DAB hAB hnABC hnABD hA hB)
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

/-- info: 'I8Derivation.equidist_along_line'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms equidist_along_line'

/-- **`right_at_foot`, WITHOUT `SSSHyp`.**  Same replacement as `equidist_along_line'`. -/
theorem right_at_foot' [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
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
      (angCong_trans' (AngCBADB.angCAB_DAB (Ne.symm' hWH) hnHWC hnHWD hH hW)
        (ElemPlane.angCong_rev D H W))
  obtain ⟨Z, hWHZ⟩ := ElemPlane.btw_extend hWH
  have hvert : AngCong W H D C H Z := prop_I_15 hWHZ (ElemPlane.btw_symm hCHD) hnWHD
  exact ⟨hnWHC, Z, hWHZ,
    angCong_comp (angCong_comp hkey hvert) (ElemPlane.angCong_rev C H Z)⟩

/-- info: 'I8Derivation.right_at_foot'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms right_at_foot'

/-- **Prop. 1.12 (dropped perpendicular from an external point) — WITHOUT `SSSHyp`.**
The `sss` calls at `equidist_along_line`/`right_at_foot` are replaced throughout by
`cn2`/`cn3`; everything else, including `TriIneqHyp`, is unchanged from the target. This is
the "no analogue has been found (or refuted) here" gap `docs/NOTE-I8.md` §5.4 names —
Tarski's Gupta-powered continuity-free dropped perpendicular, ported to this base's own
primitives instead of the five-segment axiom. -/
theorem prop_I_12' [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {l : Line P} {C : P} (hCl : ¬ On C l) :
    ∃ H W : P, On H l ∧ On W l ∧ W ≠ H ∧ IsRight W H C := by
  obtain ⟨A, B, hAB, hAl, hBl⟩ := ElemPlane.line_two_points (P := P) l
  have hCA : C ≠ A := by intro h; exact hCl (by rw [h]; exact hAl)
  have hCB : C ≠ B := by intro h; exact hCl (by rw [h]; exact hBl)
  have nABC : ¬ Collinear A B C := not_collinear_of_off_line hAB hAl hBl hCl
  have nBAC : ¬ Collinear B A C := fun ⟨m, h₁, h₂, h₃⟩ => nABC ⟨m, h₂, h₁, h₃⟩
  have nCBA : ¬ Collinear C B A := fun ⟨m, h₁, h₂, h₃⟩ => nABC ⟨m, h₃, h₂, h₁⟩
  have h₁ : SumSegGt A B B C A C := TriIneqNeutral.triIneqHyp_neutral nBAC
  have h₂ : SumSegGt B C A C A B :=
    sumSegGt_congr (TriIneqNeutral.triIneqHyp_neutral nCBA) (segCong_refl B C)
      (ElemPlane.segCong_rev C A) (ElemPlane.segCong_rev B A)
  have h₃ : SumSegGt A B A C B C :=
    sumSegGt_congr (TriIneqNeutral.triIneqHyp_neutral nABC) (ElemPlane.segCong_rev B A)
      (segCong_refl A C) (segCong_refl B C)
  obtain ⟨C', D', M, hC'l, hD'l, hMl, hC'MD', hAC', hBC', hAD', hBD'⟩ :=
    two_circles_cut hAB hAl hBl hCA hCB h₁ h₂ h₃
  have hpick : ∃ D : P, ¬ On D l ∧ SegCong A C A D ∧ SegCong B C B D ∧ Sep l C D := by
    rcases sameSide_or_sep hCl hC'l with hs | hsp
    · have hsep : Sep l D' C := sep_of_sep_of_sameSide
        (sep_of_btw hMl hD'l hC'l (ElemPlane.btw_symm hC'MD')) (sameSide_symm hs)
      obtain ⟨-, -, X, hXl, hbtw⟩ := hsep
      exact ⟨D', hD'l, segCong_symm hAD', segCong_symm hBD',
        ⟨hCl, hD'l, X, hXl, ElemPlane.btw_symm hbtw⟩⟩
    · exact ⟨C', hC'l, segCong_symm hAC', segCong_symm hBC', hsp⟩
  obtain ⟨D, hDl, hAD, hBD, hsep⟩ := hpick
  obtain ⟨-, -, H, hHl, hCHD⟩ := hsep
  have hH : SegCong H C H D := equidist_along_line' hAB hAl hBl hCl hDl hHl hAD hBD
  by_cases hHA : H = A
  · have hBH : B ≠ H := by rw [hHA]; exact Ne.symm' hAB
    exact ⟨H, B, hHl, hBl, hBH, right_at_foot' hCl hDl hHl hBl hBH hH hBD hCHD⟩
  · have hAH : A ≠ H := fun h => hHA h.symm
    exact ⟨H, A, hHl, hAl, hAH, right_at_foot' hCl hDl hHl hAl hAH hH hAD hCHD⟩

/-- info: 'I8Derivation.prop_I_12'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_12'

/-- **`AngleTransferHyp` (Hilbert III.4, existence half) — NEUTRAL, no `[ElemParallel]`.**

The route `BookI_transfer.lean` uses (`angleTransfer_side_controlled`) erects a
perpendicular *at* a point of the given angle's arm and needs it to *meet* the other arm —
which can genuinely fail neutrally (hyperbolic angle of parallelism; its own Case 3,
resolved only by Post. 5). This instead *drops* a perpendicular from the angle's free arm
point `E` onto the line of the other arm (`prop_I_12'` above) — a foot which, by
`prop_I_12'`, always exists, with no "does it meet" step at all. `transfer_of_right_leg`
(target's own, unconditional and neutral) then copies the resulting right triangle's base
angle onto the target ray, same as the target's route; only the source of the right
triangle differs. Price: `AngSumCongrHyp` (existing) and `AngDiffCongrHyp` (new, §top of
this file) in place of `[ElemParallel]`. -/
theorem angleTransferNeutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] :
    AngleTransferHyp P := by
  intro A R Q C D E hAR hnc hARQ
  obtain ⟨l, hAl, hRl⟩ := ElemPlane.post_1 hAR
  have hQl : ¬ On Q l := fun h => hARQ ⟨l, hAl, hRl, h⟩
  by_cases hRt : IsRight D C E
  -- Case 0: the given angle is already right — erect at `A`, cite Post. 4 (as target's own).
  · obtain ⟨U, hUl, hUQ, hperp⟩ := exists_perp hAl hQl
    refine ⟨U, not_collinear_of_off_line hAR hAl hRl hUl,
      ElemAngles.post_4 hRt (hperp hRl (Ne.symm' hAR)), ?_⟩
    intro l' hAl' hRl'
    rw [ElemPlane.line_unique hAR hAl' hRl' hAl hRl]
    exact hUQ
  · -- General case: drop the perpendicular from `E` to line `CD` — this ALWAYS exists
    -- (`prop_I_12'`), unlike the target's erected-and-hope-it-meets construction.
    have hDC : D ≠ C := ne₁₂_of_not_collinear hnc
    have hCD : C ≠ D := Ne.symm' hDC
    obtain ⟨l₀, hCl₀, hDl₀⟩ := ElemPlane.post_1 hCD
    have hEl₀ : ¬ On E l₀ := fun h => hnc ⟨l₀, hDl₀, hCl₀, h⟩
    obtain ⟨F, W, hFl₀, hWl₀, hWF, hrWFE⟩ := prop_I_12' hEl₀
    -- `F ≠ C`: else, by propagation along `l₀`, `∠DCE` would be right — excluded by `hRt`.
    have hFC : F ≠ C := by
      intro he
      have hWC : W ≠ C := he ▸ hWF
      exact hRt (isRight_of_onLine hWl₀ hCl₀ hDl₀ hWC hDC hEl₀ (he ▸ hrWFE))
    have hCF : C ≠ F := Ne.symm' hFC
    have hrCFE : IsRight C F E := isRight_of_onLine hWl₀ hFl₀ hCl₀ hWF hCF hEl₀ hrWFE
    have hncFCE : ¬ Collinear F C E := by
      rintro ⟨n, hFn, hCn, hEn⟩
      have hnl₀ : n = l₀ := ElemPlane.line_unique hFC hFn hCn hFl₀ hCl₀
      exact hEl₀ (hnl₀ ▸ hEn)
    by_cases hFray : OnRay C D F
    · -- `F` on ray `C → D`: transfer `∠FCE` directly and rename `F → D` (arm-invariance).
      obtain ⟨G, hGnc, hGang, hGside⟩ := transfer_of_right_leg hAR hARQ hncFCE hrCFE
      exact ⟨G, hGnc, angCong_trans' (ElemAngleArm.arm hFray hFC) hGang, hGside⟩
    · -- `F` on the opposite ray: `∠DCE` is the supplement of `∠FCE` — transfer on `Q'`'s
      -- side (opposite `Q`) and flip through `A`, exactly as the target's own Case 2, but
      -- with no further case that can fail: the foot always exists, so there is no analogue
      -- of the target's Case 3 here at all.
      have hDF : D ≠ F := fun he => hFray (he ▸ onRay_self C D : OnRay C D F)
      rcases ElemPlane.btw_total hCl₀ hDl₀ hFl₀ hCD hDF hCF with hb | hb | hb
      · exact absurd (onRay_of_btw hb) hFray
      · -- `Btw D C F`
        have hQA : Q ≠ A := fun he => hQl (he ▸ hAl)
        obtain ⟨Q', hQQ'⟩ := ElemPlane.btw_extend hQA
        have hQ'l : ¬ On Q' l := not_on_extend hQQ' hAl hQl
        obtain ⟨G₁, hG₁nc, hG₁ang, hG₁side⟩ :=
          transfer_of_right_leg hAR (not_collinear_of_off_line hAR hAl hRl hQ'l) hncFCE hrCFE
        have hG₁l : ¬ On G₁ l := fun h => hG₁nc ⟨l, hAl, hRl, h⟩
        have hG₁A : G₁ ≠ A := fun he => hG₁l (he ▸ hAl)
        obtain ⟨G, hG₁AG⟩ := ElemPlane.btw_extend hG₁A
        have hGl : ¬ On G l := not_on_extend hG₁AG hAl hG₁l
        have hncG₁AR : ¬ Collinear G₁ A R := fun ⟨n, h1, h2, h3⟩ => hG₁nc ⟨n, h2, h3, h1⟩
        have hc : AngCong F C E G₁ A R :=
          angCong_trans' hG₁ang (ElemPlane.angCong_rev R A G₁)
        have hsupp : AngCong E C D R A G :=
          supplements_cong (ElemPlane.btw_symm hb) hG₁AG hncFCE hncG₁AR hc
        refine ⟨G, not_collinear_of_off_line hAR hAl hRl hGl,
          angCong_trans' (angCong_symm (ElemPlane.angCong_rev E C D)) hsupp, ?_⟩
        intro l' hAl' hRl'
        rw [ElemPlane.line_unique hAR hAl' hRl' hAl hRl]
        have hsG₁Q' : SameSide l G₁ Q' := hG₁side l hAl hRl
        have hsepQQ' : Sep l Q Q' := ⟨hQl, hQ'l, A, hAl, hQQ'⟩
        have hsepG₁G : Sep l G₁ G := ⟨hG₁l, hGl, A, hAl, hG₁AG⟩
        have hsepG₁Q : Sep l G₁ Q :=
          sep_symm (sep_of_sep_of_sameSide hsepQQ' (sameSide_symm hsG₁Q'))
        exact ⟨hGl, hQl, ElemPlane.two_sides hG₁l hGl hQl hsepG₁G.2.2 hsepG₁Q.2.2⟩
      · exact absurd (onRay_of_btw_mid hb) hFray

/-- info: 'I8Derivation.angleTransferNeutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angleTransferNeutral

/-- **Prop. 1.8 (SSS) — NEUTRAL.**  Closes the loop through the target's own
`BookI_08.lean` equivalence: full SSS, with no `[ElemParallel]` anywhere, at the price of
`cn2`/`cn3`/`tri` (all named hypotheses; `cn2`/`tri` already used elsewhere in the target,
`cn3` new and modest — see the file header). Compare `prop_I_8_parallel`
(`Elements/BookI_transfer.lean`), which pays with `[ElemParallel]` instead. -/
theorem prop_I_8_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D E F : P} (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hAB : SegCong A B D E) (hAC : SegCong A C D F) (hBC : SegCong B C E F) :
    AngCong B A C E D F :=
  prop_I_8_of_angle_transfer angleTransferNeutral hABC hDEF hAB hAC hBC

/-- **`SSSHyp`, discharged NEUTRALLY.** -/
theorem sssHyp_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] : SSSHyp P :=
  sssHyp_of_angle_transfer angleTransferNeutral

/-- info: 'I8Derivation.prop_I_8_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_8_neutral

/-- info: 'I8Derivation.sssHyp_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sssHyp_neutral

/--
info: @prop_I_8_neutral : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C D E F : P},
  ¬Collinear A B C → ¬Collinear D E F → SegCong A B D E → SegCong A C D F → SegCong B C E F → AngCong B A C E D F
-/
#guard_msgs in
#check @prop_I_8_neutral

/--
info: @sssHyp_neutral : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P], SSSHyp P
-/
#guard_msgs in
#check @sssHyp_neutral

end I8Derivation
