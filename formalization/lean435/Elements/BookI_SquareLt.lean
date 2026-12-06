module

public import Elements.BookI_square
public import Elements.BookI_43_45
public import Elements.BookI_47_assembly

@[expose] public section


/-!
# The square on the lesser straight-line is less than the square on the greater

Stage V6, workstream **WS-A6**.  Euclid is cited by number against
`vendor/fitzpatrick/Book01`; every statement below is phrased in my own words.

## The headline

`squareLtHyp_neutral` **discharges `SquareLtHyp`** — the last named hypothesis of Prop. 1.48
that was not mathematics already present in this development.  It is proved over the generic
declared base, in the axiomatic theory: no coordinates, no complex numbers, no metric, no
arithmetic, and no appeal to `ElementsModel`.  Stage E22 named the hypothesis and stated
exactly what its discharge would cost — *"cut off on the greater a part equal to the lesser,
draw the two parallels through the cut point, and the square on the greater falls into the
corner square and a gnomon"*.  This file carries that construction out, and it carries it out
**without the gnomon**: nothing here decomposes the L-shaped remainder, because `FigLt` asks
only that the greater be divided into at least two parts, one of which is equal to the
lesser.  Two chords suffice, and the two remaining parts are left standing as they fall.

## The construction

`EFGH` is the square on the greater straight-line, `ABCD` the square on the lesser, and
`AB < EF`.

1. **Prop. 1.3, twice.**  Cut off `EX ≅ AB` on the side `EF` and `EM ≅ AB` on the side `EH`.
   The second cut-off is legitimate because `EF ≅ EH` (the square is equilateral) and a
   congruent straight-line may replace the greater side of `<` (`segLt_congr_right`).
2. **Prop. 1.31.**  Draw through `X` the parallel `m` to `EH`; Prop. 1.30 carries it to `FG`.
   Pasch, applied twice (`exists_transversal_meet`), produces the point `Y` where `m` meets
   the far side `GH`, *already interior to it* — Euclid reads `Btw G Y H` off his figure.
3. **First chord** (`dissect_parallelogram_transversal`).  `m` divides the square into
   `[X, F, G, Y]` and `[Y, H, E, X]`.
4. **Prop. 1.46, on a prescribed side** (`square_of_right_isosceles`, the construction behind
   `prop_I_46_side`).  On `EX`, on the side of `EF` on which `M` lies, stands the square
   `EXWM` — the corner square.  Its right angle at `E` is the square's own right angle
   `∠HEF`, renamed along both arms; its two sides at `E` are `EX` and `EM`, equal by C.N. 1
   since both are equal to `AB`.
5. `W` **is** the point where the second chord meets the first.  The side `XW` of the corner
   square is parallel to `EH` (Prop. 1.34 for the square, `square_parallels_of_square`), and
   so is `m`; two parallels to one straight-line through the one point `X` coincide
   [Prop. 1.30], so `W` lies on `m`.  That `W` falls *between* `X` and `Y` is plane
   separation: the chord `MW` is parallel to `EF` and to `GH`, and `E`, `H` lie on opposite
   sides of it because `Btw E M H`.
6. **Second chord** (`dissect_parallelogram_chord`).  `MW` divides the piece `[Y, H, E, X]`
   into the corner square `[M, E, X, W]` and the remaining strip `[W, Y, H, M]`.
7. `dissect_refine` composes the two: the square on the greater falls into **three** parts,
   one of which is a square on a straight-line equal to `AB`, hence equal to the square
   `ABCD` [`figEq_square`, C.N. 4].  That is `FigLt`.

## What is *not* used

No `ElemAreaCN5`, no `ElemAreaHalves`, no C.N. 2 and no C.N. 3 for figures: the only area
principle consumed is **C.N. 4** (through `figEq_square`), and the dissection relation
itself, which is a definition.  So the discharge cannot be circular against the C.N.-5 step
of `segCong_of_figEq_square`, which is the step Prop. 1.48 turns on.

## DISCLOSED DEVIATION — which chord lemma the second cut uses

`docs/PLAN-V6.md` §3 (WS-A6) prescribes *two* uses of `dissect_parallelogram_transversal`.
The second cut here is `dissect_parallelogram_chord` (`Elements/BookI_46_48.lean`) instead,
and the substitution is one of labelling, not of mathematics: the two lemmas are the same
theorem — a parallelogram divided by a chord joining interior points of two opposite sides,
the chord parallel to the other two — stated for the two complementary vertex orders.
`dissect_parallelogram_transversal` cuts the **first and third** edges of the vertex list it
is given, and the piece the first cut leaves is `[Y, H, E, X]`, whose first and third edges
are `YH` and `EX`; the corner square needs the *other* cut, across `HE` and `XY`, which is
exactly the pair `dissect_parallelogram_chord` cuts.  Forcing the transversal form a second
time would have required transporting `Dissect` along a cyclic rotation of the piece's vertex
list — list surgery with no geometric content, and a strictly larger proof.  Both lemmas are
reused verbatim; neither is reimplemented, and no new dissection producer is introduced.

`[ElemParallel P]` **is** consumed — through Props. 1.30, 1.31 and 1.34, exactly as Euclid's
own construction of a square (Prop. 1.46) consumes it.  The stage-E22 note that `prop_I_48`
does not carry `[ElemParallel P]` therefore lapses once this witness is threaded; Prop. 1.46,
which Euclid cites at Prop. 1.48 by name, carries it too.

## Integration point — done (WS-A6, wired by the coordinator)

`squareLtHyp_neutral` discharges the former `sqlt : SquareLtHyp P` binder of
`segCong_of_figEq_square` and of `prop_I_48` (`Elements/BookI_48.lean`, stage E22).  This
file sits **above** the whole I.42–I.47 layer (it needs `dissect_parallelogram_transversal`,
`square_of_right_isosceles` and `square_parallels_of_square`) and **below** the canonical
I.48, which after WS-A5 also needs `prop_I_47_full`; `Elements/BookI_48.lean` now
`import`s this file and calls `squareLtHyp_neutral` directly at both former binder sites —
neither signature carries `sqlt` any longer.  Nothing in this file refers to Prop. 1.48
itself, and nothing in it may: the dependency runs one way.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  Refining a dissection

Euclid divides a figure, and then divides one of the parts.  `Dissect`'s `cut` constructor
does exactly that for a single chord; `dissect_refine` is the same statement for a whole
dissection of one part, and it is proved by induction on that dissection with no geometry at
all.

**MOVED at V6 (WS-A4).**  `dissect_refine` now lives in `Elements/Area.lean`, beside the
other dissection producers, because Prop. 1.45's assembly
(`Elements/BookI_45_exists.lean`) needs it far below this file in the import order.  Nothing
about it changed; this file uses it exactly as before. -/

/-! ## §2  The transversal meets the opposite side, and meets it inside

Euclid draws the parallel through the cut point and reads off his figure that it crosses the
far side of the parallelogram between that side's endpoints.  Here that is two applications
of Pasch: the first carries the transversal across the diagonal triangle `EFG`, the second
across `EGH`; in each the excluded alternative is excluded because the transversal is
parallel to the side it would have had to meet. -/

/--
AUXILIARY.  **A straight-line through an interior point of one side of a parallelogram,
parallel to the two adjacent sides, meets the opposite side between its endpoints.**

`EFGH` is the parallelogram — `E`, `F` on `g`; `H`, `G` on `h`; `E`, `H` on `k`; `F`, `G` on
`l`; `g ∥ h` and `k ∥ l` — and `m` is a straight-line through `X`, parallel to `k` and to `l`,
with `X` between `E` and `F`.  Then `m` meets `h` at a point `Y` with `Btw G Y H`.
-/
theorem exists_transversal_meet {g h k l m : Line P} {E F G H X : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hEg : On E g) (hFg : On F g) (hHh : On H h) (hGh : On G h)
    (hEk : On E k) (hHk : On H k) (hFl : On F l) (hGl : On G l)
    (hmk : Parallel m k) (hml : Parallel m l) (hXm : On X m)
    (hEXF : Btw E X F) :
    ∃ Y : P, On Y m ∧ On Y h ∧ Btw G Y H := by
  -- the four vertices are off the transversal, each because it is on a parallel of it
  have hEm : ¬ On E m := off_of_parallel (parallel_symm hmk) hEk
  have hHm : ¬ On H m := off_of_parallel (parallel_symm hmk) hHk
  have hFm : ¬ On F m := off_of_parallel (parallel_symm hml) hFl
  have hGm : ¬ On G m := off_of_parallel (parallel_symm hml) hGl
  have hEh : ¬ On E h := off_of_parallel hpar₁ hEg
  have hGg : ¬ On G g := off_of_parallel (parallel_symm hpar₁) hGh
  have hEF : E ≠ F := ne₁₃_of_btw hEXF
  have hGH : G ≠ H := Ne.symm' (ne_of_parallel hpar₂ hHk hGl)
  -- Pasch on the triangle `EFG`: the transversal cuts `EF`, and cannot cut `FG`
  obtain ⟨N, hNm, hENG⟩ : ∃ N : P, On N m ∧ Btw E N G := by
    rcases ElemPlane.pasch (not_collinear_of_off_line hEF hEg hFg hGg) hEm hFm hGm
      ⟨X, hXm, hEXF⟩ with hres | ⟨Z, hZm, hFZG⟩
    · exact hres
    · exact absurd ⟨Z, hZm, onMid_of_btw hFZG hFl hGl⟩ hml.2
  -- Pasch on the triangle `EGH`: the transversal cuts `EG`, and cannot cut `EH`
  have hncEGH : ¬ Collinear E G H := fun ⟨n, hEn, hGn, hHn⟩ =>
    hEh (ElemPlane.line_unique hGH hGn hHn hGh hHh ▸ hEn)
  rcases ElemPlane.pasch hncEGH hEm hGm hHm ⟨N, hNm, hENG⟩ with ⟨Y, hYm, hEYH⟩ | ⟨Y, hYm, h⟩
  · exact absurd ⟨Y, hYm, onMid_of_btw hEYH hEk hHk⟩ hmk.2
  · exact ⟨Y, hYm, onMid_of_btw h hGh hHh, h⟩

/-! ## §3  The proposition -/

/--
**The square on the lesser straight-line is less than the square on the greater — PROVED.**

This is `SquareLtHyp` (`Elements/BookI_48.lean`), the named hypothesis of Prop. 1.48,
discharged unconditionally over the generic base.  See the file header for the construction
and for the integration point.

> If `ABCD` and `EFGH` are squares and `AB < EF`, then the figure `ABCD` is less than the
> figure `EFGH` — that is, `EFGH` divides into parts one of which is equal to `ABCD`.
-/
theorem squareLtHyp_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P] :
    SquareLtHyp P := by
  intro A B C D E F G H hsq hsq' hlt
  -- ## the data of the two squares
  have hrDAB : IsRight D A B := hsq.2.2.2.1
  have hncADB : ¬ Collinear A D B := fun ⟨n, hA, hD, hB⟩ => hrDAB.1 ⟨n, hD, hA, hB⟩
  have hAB : A ≠ B := ne₁₃_of_not_collinear hncADB
  have hrHEF : IsRight H E F := hsq'.2.2.2.1
  have hrEFG : IsRight E F G := hsq'.2.2.2.2.1
  have hrFGH : IsRight F G H := hsq'.2.2.2.2.2.1
  have hncEHF : ¬ Collinear E H F := fun ⟨n, hE, hH, hF⟩ => hrHEF.1 ⟨n, hH, hE, hF⟩
  have hncEFH : ¬ Collinear E F H := fun ⟨n, hE, hF, hH⟩ => hrHEF.1 ⟨n, hH, hE, hF⟩
  have hncFEG : ¬ Collinear F E G := fun ⟨n, hF, hE, hG⟩ => hrEFG.1 ⟨n, hE, hF, hG⟩
  have hncGFH : ¬ Collinear G F H := fun ⟨n, hG, hF, hH⟩ => hrFGH.1 ⟨n, hF, hG, hH⟩
  have hEF : E ≠ F := ne₁₃_of_not_collinear hncEHF
  have hEH : E ≠ H := ne₁₃_of_not_collinear hncEFH
  have hFG : F ≠ G := ne₁₃_of_not_collinear hncFEG
  have hGH : G ≠ H := ne₁₃_of_not_collinear hncGFH
  -- ## the four straight-lines of the greater square, and its two parallelisms  [Prop. 1.34]
  obtain ⟨ef, hEef, hFef⟩ := ElemPlane.post_1 hEF
  obtain ⟨eh, hEeh, hHeh⟩ := ElemPlane.post_1 hEH
  obtain ⟨fg, hFfg, hGfg⟩ := ElemPlane.post_1 hFG
  obtain ⟨hg, hGhg, hHhg⟩ := ElemPlane.post_1 hGH
  obtain ⟨hpar₂, hparhg⟩ :=
    square_parallels_of_square hsq' hEef hFef hEeh hHeh hFfg hGfg hGhg hHhg
  -- `hpar₂ : Parallel eh fg`, `hparhg : Parallel hg ef`
  have hpar₁ : Parallel ef hg := parallel_symm hparhg
  -- ## Prop. 1.3, twice: the lesser straight-line cut off on two sides of the greater square
  obtain ⟨X, hEXF, hEXAB⟩ := prop_I_3 hAB hlt
  have hEFEH : SegCong E F E H :=
    segCong_flip_right
      (segCong_trans' (segCong_trans' hsq'.1 hsq'.2.1) hsq'.2.2.1)
  obtain ⟨M, hEMH, hEMAB⟩ := prop_I_3 hAB (segLt_congr_right hEH hlt hEFEH)
  have hEX : E ≠ X := ne₁₂_of_btw hEXF
  have hXF : X ≠ F := ne₂₃_of_btw hEXF
  have hEM : E ≠ M := ne₁₂_of_btw hEMH
  have hMH : M ≠ H := ne₂₃_of_btw hEMH
  have hXef : On X ef := onMid_of_btw hEXF hEef hFef
  have hMeh : On M eh := onMid_of_btw hEMH hEeh hHeh
  have hEhg : ¬ On E hg := off_of_parallel hpar₁ hEef
  -- `M` is off the base line, `X` is off the side line
  have hMef : ¬ On M ef := fun hx =>
    hpar₁.2 ⟨H, ElemPlane.line_unique hEM hEeh hMeh hEef hx ▸ hHeh, hHhg⟩
  have hXeh : ¬ On X eh := fun hx =>
    hpar₂.2 ⟨F, ElemPlane.line_unique hEX hEef hXef hEeh hx ▸ hFef, hFfg⟩
  -- ## Prop. 1.31: the parallel to `EH` through the cut point `X`
  obtain ⟨m, hXm, hmeh⟩ := prop_I_31 hXeh
  have hXfg : ¬ On X fg := fun hx =>
    hpar₂.2 ⟨E, hEeh, ElemPlane.line_unique hXF hXef hFef hx hFfg ▸ hEef⟩
  have hmfg : Parallel m fg :=
    prop_I_30' hmeh (parallel_symm hpar₂) (fun he => hXfg (he ▸ hXm))
  -- ## the far end `Y` of the transversal, interior to `GH`  [Pasch, twice]
  obtain ⟨Y, hYm, hYhg, hGYH⟩ :=
    exists_transversal_meet hpar₁ hpar₂ hEef hFef hHhg hGhg hEeh hHeh hFfg hGfg
      hmeh hmfg hXm hEXF
  -- ## the first chord: the square falls into two parallelograms
  have hdis₁ : Dissect ([E, F, G, H] : Fig P) [[X, F, G, Y], [Y, H, E, X]] :=
    dissect_parallelogram_transversal hpar₁ hpar₂ hmeh hmfg hEef hFef hHhg hGhg
      hEeh hHeh hFfg hGfg hXef hYhg hXm hYm hEXF hGYH
  -- ## the corner square on `EX`, standing on the side of `EF` that `M` is on  [Prop. 1.46]
  have hncMEF : ¬ Collinear M E F := fun ⟨n, hM, hE, hF⟩ =>
    hpar₂.2 ⟨F, ElemPlane.line_unique hEM hE hM hEeh hMeh ▸ hF, hFfg⟩
  have hrMEF : IsRight M E F :=
    isRight_congr hrHEF hncMEF
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid hEMH) (Ne.symm' hEM)))
  have hncXEM : ¬ Collinear X E M := fun ⟨n, hX, hE, hM⟩ =>
    hXeh (ElemPlane.line_unique hEM hE hM hEeh hMeh ▸ hX)
  have hrMEX : IsRight M E X :=
    isRight_flip
      (isRight_congr (isRight_flip hrMEF) hncXEM
        (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid hEXF) (Ne.symm' hEX))))
  have hEMEX : SegCong E M E X := segCong_trans' hEMAB (segCong_symm hEXAB)
  obtain ⟨W, hsqc, -⟩ :=
    square_of_right_isosceles hEX hEef hXef hMef hrMEX hEMEX
  -- `hsqc : Square E X W M`
  have hrEXW : IsRight E X W := hsqc.2.2.2.2.1
  have hrXWM : IsRight X W M := hsqc.2.2.2.2.2.1
  have hncXEW : ¬ Collinear X E W := fun ⟨n, hX, hE, hW⟩ => hrEXW.1 ⟨n, hE, hX, hW⟩
  have hncWMX : ¬ Collinear W M X := fun ⟨n, hW, hM, hX⟩ => hrXWM.1 ⟨n, hX, hW, hM⟩
  have hXW : X ≠ W := ne₁₃_of_not_collinear hncXEW
  have hWM : W ≠ M := ne₁₂_of_not_collinear hncWMX
  -- ## the two straight-lines of the corner square that are not already drawn
  obtain ⟨xw, hXxw, hWxw⟩ := ElemPlane.post_1 hXW
  obtain ⟨al, hWal, hMal⟩ := ElemPlane.post_1 hWM
  obtain ⟨hparehxw, hparalef⟩ :=
    square_parallels_of_square hsqc hEef hXef hEeh hMeh hXxw hWxw hWal hMal
  -- `hparehxw : Parallel eh xw`, `hparalef : Parallel al ef`
  -- ## `W` lies on the transversal: two parallels to `EH` through `X`  [Prop. 1.30]
  have hWm : On W m := by
    rcases prop_I_30 hmeh (parallel_symm hparehxw) with he | hp
    · rw [he]; exact hWxw
    · exact absurd ⟨X, hXm, hXxw⟩ hp.2
  -- ## the chord `MW`, parallel to both sides of the square that `EF` and `GH` carry
  have hMhg : ¬ On M hg := fun hx =>
    hEhg (ElemPlane.line_unique hMH hMeh hHeh hx hHhg ▸ hEeh)
  have hparalhg : Parallel al hg :=
    prop_I_30' hparalef hparhg (fun he => hMhg (he ▸ hMal))
  -- ## `W` falls between `X` and `Y`  [plane separation, from `Btw E M H`]
  have hEal : ¬ On E al := off_of_parallel (parallel_symm hparalef) hEef
  have hXal : ¬ On X al := off_of_parallel (parallel_symm hparalef) hXef
  have hHal : ¬ On H al := off_of_parallel (parallel_symm hparalhg) hHhg
  have hsepXY : Sep al X Y :=
    sep_symm
      (sep_of_sep_of_sameSide
        (sep_symm (sep_of_sep_of_sameSide (sep_of_btw hMal hEal hHal hEMH)
          (sameSide_of_parallel hparalhg hHhg hYhg)))
        (sameSide_symm (sameSide_of_parallel hparalef hXef hEef)))
  have hmal : m ≠ al := fun he => hXal (he ▸ hXm)
  have hXWY : Btw X W Y :=
    btw_of_sep_along_line hmal hWm hWal hXm hYm hsepXY
  -- ## the second chord: the corner square is cut off
  have hdis₂ : Dissect ([Y, H, E, X] : Fig P) [[M, E, X, W], [W, Y, H, M]] :=
    dissect_parallelogram_chord hparhg hmeh hparalhg hparalef hYhg hHhg hXef hEef
      hYm hXm hWm hHeh hEeh hMeh hWal hMal hXWY (ElemPlane.btw_symm hEMH)
  -- ## the two chords compose: the greater square falls into three parts
  have hdis : Dissect ([E, F, G, H] : Fig P)
      [[X, F, G, Y], [M, E, X, W], [W, Y, H, M]] :=
    dissect_refine (pre := [[X, F, G, Y]]) (post := []) hdis₂ hdis₁
  -- ## the corner part is a square on a straight-line equal to `AB`  [C.N. 4]
  have hsqc' : Square M E X W :=
    ⟨segCong_symm (segCong_trans' (segCong_trans' hsqc.1 hsqc.2.1) hsqc.2.2.1),
      hsqc.1, hsqc.2.1, hsqc.2.2.2.2.2.2, hsqc.2.2.2.1, hrEXW, hrXWM⟩
  have hfe : FigEq ([A, B, C, D] : Fig P) [M, E, X, W] :=
    figEq_square hsq hsqc' (segCong_flip_right (segCong_symm hEMAB))
  exact ⟨[[X, F, G, Y], [M, E, X, W], [W, Y, H, M]], hdis, Nat.le_succ 2,
    [M, E, X, W], by simp, hfe⟩

section Audit

/-- info: 'Elements.squareLtHyp_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareLtHyp_neutral

end Audit

end Elements
