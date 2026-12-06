-- `prop_I_10_neutral` — segment bisection (Euclid I.10), WITHOUT `SSSHyp` and WITHOUT
-- `EquidistOffLineHyp`. `investigation/i8-neutral-status`, Phase 2 continuation.
--
-- STAGE-V4 NOTE (WS-E2), added above the ported header, which is otherwise left verbatim as
-- the provenance record it is: the target's `prop_I_10` no longer takes `bis` either. Route
-- 1 below — replacing `bis` by a direct call to `Elements.equidist_off_line` — was adopted
-- in `Elements/BookI_09_12.lean` itself, for the whole development (84 binder sites → 0);
-- see `docs/WS-E2-REPORT.md`. This file's own proof is unchanged and still carries neither
-- hypothesis; what has changed is that its route-1 half is no longer a difference from the
-- target. Route 2 (`sss`) is still what distinguishes this theorem.
--
-- The target's own `prop_I_10` (`Elements/BookI_09_12.lean`) takes two named hypotheses,
-- `sss : SSSHyp P` and `bis : EquidistOffLineHyp P`, and consumes each of them at exactly
-- one point in its body:
--   * `sss hCAD hCBD hCACB (segCong_refl C D) hADBD : AngCong A C D B C D` — the apex-angle
--     SSS step.
--   * `bis hCD hAB hCACB hDADB : ¬ Collinear C D A` (and its mirror for `B`) — excluding the
--     degenerate case where the two equilateral-triangle apexes `C`, `D` and a base point
--     are collinear.
--
-- BOTH are eliminated here, by DIFFERENT routes:
--
-- 1. `bis` is replaced by a DIRECT call to `Elements.equidist_off_line`
--    (`Elements/BookI_Equidist.lean`) — the target's own fully unconditional theorem, not
--    the `EquidistOffLineHyp`-shaped wrapper `equidistOffLineHyp` (which needs the extra,
--    apparently-underivable `SegNondegHyp`). `equidist_off_line` needs four side conditions
--    `U ≠ X, U ≠ Y, V ≠ X, V ≠ Y` beyond what the abbreviated hypothesis carries; in THIS
--    specific configuration all four are immediate (`C`, `D` are off the line `l = AB`,
--    while `A`, `B` are on it, so `C ≠ A`, `C ≠ B`, `D ≠ A`, `D ≠ B` are trivial). No
--    `SegNondegHyp`, no `EquidistOffLineHyp`, needed at all for this specific use.
--
-- 2. `sss` is replaced by reusing this project's OWN already-proven, unconditional theorem
--    `I8ConditionalDerivation.angCB_ADB` — with the roles of the two point-pairs SWAPPED.
--    `angCB_ADB hAB hnABC hnABD hA hB : AngCong A C B A D B` needs `A ≠ B`, `C`, `D` each
--    equidistant from `A` and from `B`, off the line `AB`. Applying it with
--    `(A, B, C, D) := (C, D, A, B)` needs exactly `C ≠ D`, `¬ Collinear C D A`,
--    `¬ Collinear C D B`, `SegCong C A C B`, `SegCong D A D B` — ALL already in hand from
--    step 1 and the target's own `hCACB`/`hDADB` chain — and yields
--    `AngCong C A D C B D` (the two apex points, C and D, as VERTICES this time, each
--    looking at the SAME pair of arms A, B... no — looking again: `AngCong C A D C B D` is
--    the angle AT `A` between arms `C`, `D`, congruent to the angle AT `B` between the same
--    arms `C`, `D`). One further `ElemSAS.sas` application (apex `A` vs apex `B`, legs
--    `A-C`/`A-D` vs `B-C`/`B-D`, included angle the fact just derived) then gives exactly
--    the target's own `hsss : AngCong A C D B C D`.
--
-- Everything from `harm₁` onward is copied VERBATIM from the target's `prop_I_10`: it
-- depends only on `hCACB` and `hsss`, neither of which is a named hypothesis any more.
--
-- RESULT: `prop_I_10_neutral` carries NEITHER `SSSHyp` NOR `EquidistOffLineHyp`. Since both
-- are threaded but each is actually APPLIED (as opposed to merely passed through) only
-- inside `prop_I_10` itself, within the whole five-theorem `TriIneqHyp` chain
-- (`Elements/BookI_16_18.lean`, `Elements/BookI_18_21.lean`), this is expected to discharge
-- `TriIneqHyp` completely once the chain is rebuilt with this theorem substituted for the
-- target's `prop_I_10` — see `TriIneqNeutral.lean` (next file).
--
-- Checked against pinned target commit 7c6ee7a93a5e2a2e20413f1e61157b9efdff16c9. Zero
-- `sorry`. Built with:
--   LEAN_PATH=target/euclids-elements/elements/.lake/build/lib/lean:experiments/derivation \
--     elan run leanprover/lean4:v4.31.0 lean experiments/derivation/NeutralMidpoint.lean
-- (after CopiedCrossbar.olean, NeutralAngleCN.olean, I8ConditionalDerivation.olean are built,
-- same LEAN_PATH, in that order).
module

public import Elements.BookI_09_12
public import Elements.BookI_Equidist
public import Elements.AngCBADB

@[expose] public section


namespace NeutralMidpoint
open Elements

universe u
variable {P : Type u} [ElemPlane P]

/-- **Prop. 1.10 (segment bisection) — fully NEUTRAL.** Identical statement to the target's
`prop_I_10`, with neither `SSSHyp` nor `EquidistOffLineHyp` as a hypothesis. -/
theorem prop_I_10_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B : P} (hAB : A ≠ B) :
    ∃ D : P, Btw A D B ∧ SegCong A D D B := by
  obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
  obtain ⟨C, D, M, hCD, hCl, hDl, hMl, hCMD, hAC, hBC, hAD, hBD⟩ :=
    exists_apex_pair hAB hAl hBl
  -- `C` and `D` are each equidistant from `A` and `B`  [C.N. 1 chains through Def. 1.15]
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
  -- trivial off-line/on-line non-degeneracy, no hypothesis needed
  have hCA : C ≠ A := fun h => hCl (h ▸ hAl)
  have hCB : C ≠ B := fun h => hCl (h ▸ hBl)
  have hDA : D ≠ A := fun h => hDl (h ▸ hAl)
  have hDB : D ≠ B := fun h => hDl (h ▸ hBl)
  -- neither `A` nor `B` lies on the straight-line `CD`  [`equidist_off_line`, UNCONDITIONAL]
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
  -- `AngCong C A D C B D`  [reuse `angCB_ADB`, roles of the two point-pairs swapped]
  have hCAD_CBD : AngCong C A D C B D :=
    AngCBADB.angCB_ADB hCD hCDA hCDB hCACB hDADB
  -- one SAS application: apex `A` vs apex `B`, legs to `C`, `D`, included angle above
  have hnACD : ¬ Collinear A C D := fun ⟨n, h1, h2, h3⟩ => hCAD ⟨n, h2, h1, h3⟩
  have hnBCD : ¬ Collinear B C D := fun ⟨n, h1, h2, h3⟩ => hCBD ⟨n, h2, h1, h3⟩
  have hACBC : SegCong A C B C := segCong_flip_right (segCong_flip_left hCACB)
  have hsss : AngCong A C D B C D :=
    (ElemSAS.sas hnACD hnBCD hACBC hADBD hCAD_CBD).2.1
  -- EVERYTHING BELOW IS VERBATIM FROM THE TARGET'S `prop_I_10` — depends only on `hCACB`
  -- and `hsss`, neither a named hypothesis.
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

/-- info: 'NeutralMidpoint.prop_I_10_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_10_neutral

/--
info: @prop_I_10_neutral : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B : P}, A ≠ B → ∃ D, Btw A D B ∧ SegCong A D D B
-/
#guard_msgs in
#check @prop_I_10_neutral

end NeutralMidpoint
