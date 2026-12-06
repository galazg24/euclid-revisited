module

public import Elements.BookI_08
public import Elements.BookI_30_34
public import Elements.BookI_43_46

@[expose] public section


/-!
# Side-controlled angle transfer — DERIVED, at the price of Post. 5

> **V4 STATUS NOTE — READ FIRST.**  This file is no longer the repository's route to
> `AngleTransferHyp`, and its concluding judgement below ("whether `AngleTransferHyp` is
> neutrally derivable on this base remains exactly as open as REPORT-E31 §3 left it") is
> **false as of V4**.  `Elements/BookI_08_neutral.lean` proves
> `Elements.angleTransferNeutral : AngleTransferHyp P` and `Elements.prop_I_8` (SSS)
> from the eight neutral classes with **no `[ElemParallel]`**, by *dropping* a
> perpendicular (`I8Derivation.prop_I_12'`) instead of erecting one — which is exactly the
> failure case step 4 below needs Post. 5 for.
>
> Nothing in this file is retracted or deleted.  Its results are still true, still
> `sorry`-free, and still worth keeping: the E33 route is an independent derivation of
> transfer, and the *contrast* between the two routes is what localises where Post. 5 was
> really being spent.  What changes is only its status — it is now an alternative, not the
> only known way, and `prop_I_8_parallel`/`sssHyp_parallel` are superseded by
> `Elements.prop_I_8`/`Elements.sssHyp_neutral` for every purpose except that contrast.
>
> Consequence for the fidelity invariant: `prop_I_8_parallel` remains the one and only
> declaration numbered below I.29 whose closure reaches `ElemParallel`, and it is
> deliberately marked so.  See `docs/NOTE-I8.md` (top box) and `docs/WS-A-REPORT.md`.

Stage E33.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

## What this file settles

`Elements/BookI_08.lean` (stage E31) reduced Prop. 1.8 to the named hypothesis
`AngleTransferHyp` — side-controlled angle transfer, the existence half of Hilbert III.4 —
and proved the two equivalent over this base.  This file **derives `AngleTransferHyp`**,
with no new assumption, from the base **plus `[ElemParallel]`** (Post. 5):

* `angleTransfer_side_controlled : AngleTransferHyp P`, whence
* `prop_I_8_parallel` (SSS) and `sssHyp_parallel : SSSHyp P`.

**The one deviation, stated loudly: Post. 5 is consumed.**  Euclid's I.8 is Post.-5-free,
so by the fidelity invariant of `ElemParallel`'s doc-comment ("no declaration for Props.
1.1–1.28 may carry `[ElemParallel P]`") the derived SSS carries the suffix `_parallel` and
is PARTIAL in the naming rule's sense.  Post. 5 enters at exactly **one** step — the final
case of the transfer proof, where a perpendicular erected on one arm of the given angle
must be shown to meet the other arm's straight-line unless the angle is right.  In neutral
geometry that meet can genuinely fail (in a hyperbolic plane an acute angle wider than the
angle of parallelism of the chosen foot misses the perpendicular), so *this construction*
cannot close neutrally; ~~whether `AngleTransferHyp` is neutrally derivable on this base
remains exactly as open as REPORT-E31 §3 left it.~~  **[V4: it is derivable — see the
status note at the top of this file.  The sentence before the strike-through is still
correct and is the precise reason: it is *this construction*, the erected perpendicular,
that cannot close neutrally.  The neutral route drops the perpendicular instead.]**

## The route (no midpoint, no Prop. 1.9–1.12, no trichotomy)

1. **A perpendicular can be erected at any point of any line, on any chosen side, without
   SSS** (`exists_perp`).  Take `W`, `H` on the line with the given point `F` *constructed
   between them* at equal distances (Post. 2 + (CR)), and the double intersection of the
   circles `(W, radius WH)` and `(H, radius HW)` — the (CC) axiom hands over one apex on
   each side of the line, so the side is *chosen*, not found.  The apex `E` is equidistant
   from `W` and `H`; Prop. 1.5 gives `∠EWH ≅ ∠EHW`; SAS on `W E F ↔ H E F` (legs `WE ≅ HE`,
   `WF ≅ HF`, included angles equal by arm-invariance) gives `∠WFE ≅ ∠HFE` — Def. 1.10's
   right angle.  Euclid's own I.11 does this last step by I.8; Prop. 1.5 suffices.
2. **Right angles transfer** (Post. 4 is the base's one inter-figure angle seed), and with
   them **any angle presented as a base angle of a right triangle** transfers, with side
   control (`transfer_of_right_leg`): copy the two legs onto the target ray and onto a
   perpendicular erected on the chosen side, and SAS with Post. 4 as the included angle.
3. Given `∠DCE`, erect the perpendicular `m` at `D` to the line `CD`.  If a point of `m`
   lies on the ray `C→E`, step 2 applies directly; on the opposite ray, apply step 2 to the
   supplement on the *opposite* side and flip (`supplements_cong`, Prop. 1.13's engine).
4. If `m` misses the line `CE` altogether, the two are parallel, and **Post. 5** refutes
   `¬ IsRight D C E`: erect a second perpendicular at `C` to the line `CE`, on `D`'s side;
   its apex `T` lies on `E`'s side of `CD` or on `E`'s-opposite side (or on `CD` itself,
   which makes `∠DCE` right at once), and in either case `T` witnesses the strict `AngLt`
   hypothesis of `post_5` for one of the two transversal readings — whose meet conclusion
   contradicts the parallelism.  No angle trichotomy and no angle-sum apparatus is used:
   the interior witness is *constructed*, and `post_5` is applied contrapositively.

Everything below Prop. 1.8 that the route consumes is unconditional: Props. 1.1–1.5,
segment transfer (1.2/1.3), `supplements_cong` (1.13's engine), `isRight_supp`/`flip`/
`congr`, and the plane-separation toolkit.  **No `SSSHyp`, no `EquidistOffLineHyp`, no
`TriIneqHyp` anywhere in this file.**
-/

universe u

namespace Elements

variable {P : Type u} [ElemPlane P]

/-! ## §0  Small order/incidence helpers -/

/-- AUXILIARY.  The far end of a produced segment is off any line that carries the
production point but misses the near end.  (`onRay_swap` and `sep_symm`, which this file
also needs, already exist — `Elements/BookI_AngTri0.lean`, `Elements/BookI_07.lean`.) -/
theorem not_on_extend {l : Line P} {X O Y : P} (h : Btw X O Y) (hOl : On O l)
    (hXl : ¬ On X l) : ¬ On Y l := by
  intro hYl
  obtain ⟨k, hXk, hOk, hYk⟩ := ElemPlane.btw_collinear h
  exact hXl (ElemPlane.line_unique (ne₂₃_of_btw h) hOk hYk hOl hYl ▸ hXk)

/--
AUXILIARY.  **A right angle at a point of a line is right against every other point of
that line** — the moving arm on the line, the fixed arm off it.  The public counterpart of
the `private` steps of `Elements/BookI_square.lean` and `Elements/BookI_diagram.lean`,
reproved here because those are `private` and this file may not edit theirs.
-/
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

/-! ## §1  The double apex, on a chosen side -/

/--
**Both intersection points of the two circles on a base, and the side is chosen.**

Given `G ≠ H` on `l` and `Q` off `l`, there is a point `E` on `Q`'s side of `l` with
`GE ≅ GH` and `HE ≅ HG` — the apex of Prop. 1.1's equilateral triangle, on whichever side
is wanted.  The (CC) axiom's conclusion carries both apexes *and* the crossing point of
the common chord with the centre line, which is what makes the two apexes provably
separated; `two_sides` then picks.  The (CC) premises are discharged exactly as at
Prop. 1.1: the centre of the first circle is inside it, and a produced point is outside.
-/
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

/-! ## §2  The perpendicular, erected without SSS -/

/--
**Prop. 1.11 with side control, and without Prop. 1.8.**

At any point `F` of any line `l` a perpendicular can be erected whose apex `E` lies on the
same side of `l` as a given point `Q`; and the right angle stands against *every* other
point of `l`.  Euclid's I.11 proves `∠GFE ≅ ∠HFE` by I.8 (SSS); here Prop. 1.5 plus SAS
does it, because `F` is *constructed* as the equal-distance point between `G := W` and `H`
rather than found: the isosceles apex angle bookkeeping replaces the third-side argument.
This is the theorem that makes Post. 4 usable as an inter-figure seed below.
-/
theorem exists_perp [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] {l : Line P} {F Q : P} (hFl : On F l) (hQl : ¬ On Q l) :
    ∃ E : P, ¬ On E l ∧ SameSide l E Q ∧
      ∀ {X : P}, On X l → X ≠ F → IsRight X F E := by
  -- a second point of `l`
  obtain ⟨P₁, P₂, h₁₂, h₁l, h₂l⟩ := ElemPlane.line_two_points (P := P) l
  obtain ⟨W, hWl, hWF⟩ : ∃ W, On W l ∧ W ≠ F := by
    by_cases h : P₁ = F
    · exact ⟨P₂, h₂l, fun he => h₁₂ (h.trans he.symm)⟩
    · exact ⟨P₁, h₁l, h⟩
  -- `H` on the far side of `F`, with `FH ≅ FW`  [Post. 2 + (CR)]
  obtain ⟨V, hV⟩ := ElemPlane.btw_extend hWF
  have hFV : F ≠ V := ne₂₃_of_btw hV
  have hVl : On V l := on₃_of_btw hV hWl hFl
  obtain ⟨H, hHray, hHF, hHmem⟩ :=
    ElemCircleRay.circle_ray (P := P) (⟨F, W, hWF⟩ : Circle P) (Ne.symm' hFV)
  have hWFH : Btw W F H := btw_of_onRay_extend hV hHray hHF
  have hHl : On H l := on_of_onRay hHray hFV hFl hVl
  have hWH : W ≠ H := ne₁₃_of_btw hWFH
  -- the apex, on `Q`'s side  [(CC), §1]
  obtain ⟨E, hEl, hEQ, hWE, hHE⟩ := exists_equidistant_apex hWH hWl hHl hQl
  -- `WE ≅ HE`
  have h1 : SegCong W E H E :=
    segCong_trans' hWE (segCong_trans' (ElemPlane.segCong_rev W H) (segCong_symm hHE))
  have hEWH : SegCong E W E H := segCong_flip_right (segCong_flip_left h1)
  -- Prop. 1.5 at the apex
  have hncWHE : ¬ Collinear W H E := not_collinear_of_off_line hWH hWl hHl hEl
  have hncEWH : ¬ Collinear E W H := fun ⟨n, ha, hb, hc⟩ => hncWHE ⟨n, hb, hc, ha⟩
  have hI5 : AngCong E W H E H W := prop_I_5 hncEWH hEWH
  -- arm renames towards `F`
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
  -- SAS on `W E F ↔ H E F`
  have hncWFE : ¬ Collinear W F E := not_collinear_of_off_line hWF hWl hFl hEl
  have hncWEF : ¬ Collinear W E F := fun ⟨n, ha, hb, hc⟩ => hncWFE ⟨n, ha, hc, hb⟩
  have hncHFE : ¬ Collinear H F E := not_collinear_of_off_line hHF hHl hFl hEl
  have hncHEF : ¬ Collinear H E F := fun ⟨n, ha, hb, hc⟩ => hncHFE ⟨n, ha, hc, hb⟩
  have hWF_HF : SegCong W F H F :=
    segCong_flip_right (segCong_flip_left (segCong_symm hHmem))
  obtain ⟨-, -, hkey⟩ := ElemSAS.sas hncWEF hncHEF h1 hWF_HF hinc
  -- `∠WFE ≅ ∠HFE` with `Btw W F H` is Def. 1.10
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

/-! ## §3  Transfer of a right-triangle base angle, with side control -/

/--
**Any angle given as the base angle of a right triangle transfers to any ray, on any
chosen side.**  `∠DCW` with a right angle at `D` is copied onto the ray `A→R` on `Q`'s
side of it: cut `AS ≅ CD` on the ray [Prop. 1.3], erect the perpendicular at `S` on `Q`'s
side [§2], cut `SW₂ ≅ DW` along it [Prop. 1.3], and SAS with **Post. 4** supplying the
included right angles.  This is the step where the base's single inter-figure angle
principle is spent.
-/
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
  -- the copied leg on the given ray  [Prop. 1.3]
  obtain ⟨S, hSray, hSA, hAS_CD⟩ := segment_transfer (P := P) hAR hCD
  have hSl : On S l := on_of_onRay hSray hAR hAl hRl
  -- the perpendicular at its end, on `Q`'s side  [§2]
  obtain ⟨U, hUl, hUQ, hperp⟩ := exists_perp hSl hQl
  have hSU : S ≠ U := fun he => hUl (he ▸ hSl)
  -- the copied second leg along it  [Prop. 1.3]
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
  -- Post. 4: the two right angles are the included angles of SAS
  have hpost : AngCong C D W A S W₂ := ElemAngles.post_4 hright hrW₂
  have hncSAW₂ : ¬ Collinear S A W₂ := fun ⟨n, h1, h2, h3⟩ => hncASW₂ ⟨n, h2, h1, h3⟩
  have hDC_SA : SegCong D C S A :=
    segCong_flip_right (segCong_flip_left (segCong_symm hAS_CD))
  obtain ⟨-, hang, -⟩ :=
    ElemSAS.sas hnc hncSAW₂ hDC_SA (segCong_symm hW₂seg) hpost
  -- move the arm point from `S` to the given `R`  [arm-invariance]
  have harmR : AngCong S A W₂ R A W₂ :=
    ElemAngleArm.arm (onRay_swap hSray hSA) (Ne.symm' hAR)
  refine ⟨W₂, not_collinear_of_off_line hAR hAl hRl hW₂l,
    angCong_trans' hang harmR, ?_⟩
  intro l' hAl' hRl'
  rw [ElemPlane.line_unique hAR hAl' hRl' hAl hRl]
  exact sameSide_trans (sameSide_of_onRay hSl hW₂ray hW₂S hUl hW₂l) hUQ

/-! ## §4  The theorem -/

/--
**Side-controlled angle transfer (Hilbert III.4, existence half) — DERIVED**, from the
base plus `[ElemParallel]`.  See the file doc-comment for the route and for the loud
disclosure that Post. 5 is consumed (in the final case only).
-/
theorem angleTransfer_side_controlled [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngles P] [ElemParallel P] :
    AngleTransferHyp P := by
  intro A R Q C D E hAR hnc hARQ
  obtain ⟨l, hAl, hRl⟩ := ElemPlane.post_1 hAR
  have hQl : ¬ On Q l := fun h => hARQ ⟨l, hAl, hRl, h⟩
  by_cases hRt : IsRight D C E
  -- Case 0: the given angle is right — erect at `A` and cite Post. 4
  · obtain ⟨U, hUl, hUQ, hperp⟩ := exists_perp hAl hQl
    refine ⟨U, not_collinear_of_off_line hAR hAl hRl hUl,
      ElemAngles.post_4 hRt (hperp hRl (Ne.symm' hAR)), ?_⟩
    intro l' hAl' hRl'
    rw [ElemPlane.line_unique hAR hAl' hRl' hAl hRl]
    exact hUQ
  -- the base line `CD` of the angle, and the perpendicular `m` erected at `D`
  have hDC : D ≠ C := ne₁₂_of_not_collinear hnc
  have hCD : C ≠ D := Ne.symm' hDC
  have hCE : C ≠ E := by
    intro he
    obtain ⟨n, hDn, hCn⟩ := ElemPlane.post_1 hDC
    exact hnc ⟨n, hDn, hCn, he ▸ hCn⟩
  have hEC : E ≠ C := Ne.symm' hCE
  obtain ⟨l₀, hCl₀, hDl₀⟩ := ElemPlane.post_1 hCD
  have hEl₀ : ¬ On E l₀ := fun h => hnc ⟨l₀, hDl₀, hCl₀, h⟩
  obtain ⟨U, hUl₀, hUE, hperp₀⟩ := exists_perp hDl₀ hEl₀
  have hUD : U ≠ D := fun he => hUl₀ (he ▸ hDl₀)
  have hrCDU : IsRight C D U := hperp₀ hCl₀ hCD
  obtain ⟨m, hDm, hUm⟩ := ElemPlane.post_1 (Ne.symm' hUD)
  have hCm : ¬ On C m := by
    intro h
    exact hUl₀ (ElemPlane.line_unique hCD h hDm hCl₀ hDl₀ ▸ hUm)
  obtain ⟨cE, hCcE, hEcE⟩ := ElemPlane.post_1 hCE
  have hDcE : ¬ On D cE := fun h => hnc ⟨cE, h, hCcE, hEcE⟩
  by_cases hW : ∃ W, On W m ∧ W ≠ C ∧ OnRay C E W
  -- Case 1: the perpendicular meets the ray `C→E` — transfer the right triangle directly
  · obtain ⟨W, hWm, hWC, hWray⟩ := hW
    have hWcE : On W cE := on_of_onRay hWray hCE hCcE hEcE
    have hWD : W ≠ D := fun he => hDcE (he ▸ hWcE)
    have hncDCW : ¬ Collinear D C W := by
      rintro ⟨n, hDn, hCn, hWn⟩
      have hWl₀ : On W l₀ := ElemPlane.line_unique hDC hDn hCn hDl₀ hCl₀ ▸ hWn
      exact hUl₀ (ElemPlane.line_unique hWD hWm hDm hWl₀ hDl₀ ▸ hUm)
    have hrCDW : IsRight C D W :=
      isRight_flip (isRight_of_onLine hUm hDm hWm hUD hWD hCm (isRight_flip hrCDU))
    obtain ⟨G, hGnc, hGang, hGside⟩ := transfer_of_right_leg hAR hARQ hncDCW hrCDW
    have harm : AngCong W C D E C D := ElemAngleArm.arm (onRay_swap hWray hWC) hEC
    have hDCE_DCW : AngCong D C E D C W :=
      angCong_trans' (ElemPlane.angCong_rev D C E)
        (angCong_trans' (angCong_symm harm) (ElemPlane.angCong_rev W C D))
    exact ⟨G, hGnc, angCong_trans' hDCE_DCW hGang, hGside⟩
  by_cases hY : ∃ Y, On Y m ∧ Y ≠ C ∧ Btw Y C E
  -- Case 2: it meets the opposite ray — transfer the supplement, on the opposite side
  · obtain ⟨Y, hYm, hYC, hYbtw⟩ := hY
    have hYcE : On Y cE := by
      obtain ⟨k, hYk, hCk, hEk⟩ := ElemPlane.btw_collinear hYbtw
      exact ElemPlane.line_unique hCE hCk hEk hCcE hEcE ▸ hYk
    have hYD : Y ≠ D := fun he => hDcE (he ▸ hYcE)
    have hncDCY : ¬ Collinear D C Y := by
      rintro ⟨n, hDn, hCn, hYn⟩
      have hYl₀ : On Y l₀ := ElemPlane.line_unique hDC hDn hCn hDl₀ hCl₀ ▸ hYn
      exact hUl₀ (ElemPlane.line_unique hYD hYm hDm hYl₀ hDl₀ ▸ hUm)
    have hrCDY : IsRight C D Y :=
      isRight_flip (isRight_of_onLine hUm hDm hYm hUD hYD hCm (isRight_flip hrCDU))
    -- a point on the side of `AR` opposite to `Q`
    have hQA : Q ≠ A := fun he => hQl (he ▸ hAl)
    obtain ⟨Q', hQQ'⟩ := ElemPlane.btw_extend hQA
    have hQ'l : ¬ On Q' l := not_on_extend hQQ' hAl hQl
    obtain ⟨G₁, hG₁nc, hG₁ang, hG₁side⟩ :=
      transfer_of_right_leg hAR (not_collinear_of_off_line hAR hAl hRl hQ'l) hncDCY hrCDY
    have hG₁l : ¬ On G₁ l := fun h => hG₁nc ⟨l, hAl, hRl, h⟩
    have hG₁A : G₁ ≠ A := fun he => hG₁l (he ▸ hAl)
    obtain ⟨G, hG₁AG⟩ := ElemPlane.btw_extend hG₁A
    have hGl : ¬ On G l := not_on_extend hG₁AG hAl hG₁l
    -- supplements of equal angles are equal  [Prop. 1.13's engine]
    have hncYCD : ¬ Collinear Y C D := fun ⟨n, h1, h2, h3⟩ => hncDCY ⟨n, h3, h2, h1⟩
    have hncG₁AR : ¬ Collinear G₁ A R := fun ⟨n, h1, h2, h3⟩ => hG₁nc ⟨n, h2, h3, h1⟩
    have hcc : AngCong Y C D G₁ A R :=
      angCong_trans' (ElemPlane.angCong_rev Y C D)
        (angCong_trans' hG₁ang (ElemPlane.angCong_rev R A G₁))
    refine ⟨G, not_collinear_of_off_line hAR hAl hRl hGl,
      supplements_cong hYbtw hG₁AG hncYCD hncG₁AR hcc, ?_⟩
    intro l' hAl' hRl'
    rw [ElemPlane.line_unique hAR hAl' hRl' hAl hRl]
    -- `G` is on `Q`'s side: `G₁` is on `Q'`'s, and both pairs are separated through `A`
    have hsG₁Q' : SameSide l G₁ Q' := hG₁side l hAl hRl
    have hsepQQ' : Sep l Q Q' := ⟨hQl, hQ'l, A, hAl, hQQ'⟩
    have hsepG₁G : Sep l G₁ G := ⟨hG₁l, hGl, A, hAl, hG₁AG⟩
    have hsepG₁Q : Sep l G₁ Q :=
      sep_symm (sep_of_sep_of_sameSide hsepQQ' (sameSide_symm hsG₁Q'))
    exact ⟨hGl, hQl,
      ElemPlane.two_sides hG₁l hGl hQl hsepG₁G.2.2 hsepG₁Q.2.2⟩
  -- Case 3: no meet at all — `m` is parallel to the line `CE`, and Post. 5 refutes it
  · exfalso
    obtain ⟨E', hECE'⟩ := ElemPlane.btw_extend hEC
    have hE'cE : On E' cE := on₃_of_btw hECE' hEcE hCcE
    have hE'l₀ : ¬ On E' l₀ := not_on_extend hECE' hCl₀ hEl₀
    have hCE' : C ≠ E' := ne₂₃_of_btw hECE'
    have hE'C : E' ≠ C := Ne.symm' hCE'
    obtain ⟨U', hUDU'⟩ := ElemPlane.btw_extend hUD
    have hU'm : On U' m := on₃_of_btw hUDU' hUm hDm
    have hU'l₀ : ¬ On U' l₀ := not_on_extend hUDU' hDl₀ hUl₀
    -- the parallelism, as a refutation of every candidate meet
    have hnomeet : ∀ X : P, On X cE → On X m → False := by
      intro X hXcE hXm
      have hXC : X ≠ C := fun he => hCm (he ▸ hXm)
      by_cases hXE : X = E
      · exact hW ⟨E, hXE ▸ hXm, hEC, onRay_self C E⟩
      rcases ElemPlane.btw_total hCcE hXcE hEcE (Ne.symm' hXC) hXE hCE with hb | hb | hb
      · exact hW ⟨X, hXm, hXC, onRay_of_btw_mid hb⟩
      · exact hY ⟨X, hXm, hXC, hb⟩
      · exact hW ⟨X, hXm, hXC, onRay_of_btw hb⟩
    have hcEm : cE ≠ m := fun he => hnomeet E hEcE (he ▸ hEcE)
    -- the second perpendicular: at `C`, to the line `CE`, on `D`'s side
    obtain ⟨T, hTcE, hTD, hperp₂⟩ := exists_perp hCcE hDcE
    have hrECT : IsRight E C T := hperp₂ hEcE hEC
    have hrE'CT : IsRight E' C T := hperp₂ hE'cE hE'C
    have hTC : T ≠ C := fun he => hTcE (he ▸ hCcE)
    -- separations along the two lines, used by both Post. 5 readings
    have hsepEE' : Sep l₀ E E' := ⟨hEl₀, hE'l₀, C, hCl₀, hECE'⟩
    have hsepUU' : Sep l₀ U U' := ⟨hUl₀, hU'l₀, D, hDl₀, hUDU'⟩
    by_cases hTl₀ : On T l₀
    -- if the apex lands on the base line, `∠DCE` was right after all
    · exact hRt (isRight_of_onLine hTl₀ hCl₀ hDl₀ hTC hDC hEl₀ (isRight_flip hrECT))
    rcases sameSide_or_sep hTl₀ hEl₀ with hs | hsep
    -- `T` on `E`'s side of the base: `T` is interior to `∠ECD`, and it is right
    · have hlt : AngLt U' D C E C D := by
        refine ⟨T, ⟨?_, ?_⟩, ?_⟩
        · intro k hCk hEk
          rw [ElemPlane.line_unique hCE hCk hEk hCcE hEcE]
          exact hTD
        · intro k hCk hDk
          rw [ElemPlane.line_unique hCD hCk hDk hCl₀ hDl₀]
          exact hs
        · exact ElemAngles.post_4 (isRight_supp (isRight_flip hrCDU) hUDU') hrECT
      have hsepE'U : Sep l₀ E' U :=
        sep_of_sep_of_sameSide (sep_symm hsepEE') (sameSide_symm hUE)
      have hsE'U' : SameSide l₀ E' U' :=
        ⟨hE'l₀, hU'l₀,
          ElemPlane.two_sides hUl₀ hE'l₀ hU'l₀ (sep_symm hsepE'U).2.2 hsepUU'.2.2⟩
      obtain ⟨X, hXcE, hXm, -⟩ :=
        ElemParallel.post_5 hcEm hCcE hCl₀ hDm hDl₀ hCD hDcE hCm hE'cE hU'm hsE'U'
          hEcE (ElemPlane.btw_symm hECE') hlt
      exact hnomeet X hXcE hXm
    -- `T` on the far side: it is interior to the supplement `∠E'CD`, and it is right
    · have hsTE' : SameSide l₀ T E' :=
        ⟨hTl₀, hE'l₀,
          ElemPlane.two_sides hEl₀ hTl₀ hE'l₀ (sep_symm hsep).2.2 hsepEE'.2.2⟩
      have hlt : AngLt U D C E' C D := by
        refine ⟨T, ⟨?_, ?_⟩, ?_⟩
        · intro k hCk hE'k
          rw [ElemPlane.line_unique hCE' hCk hE'k hCcE hE'cE]
          exact hTD
        · intro k hCk hDk
          rw [ElemPlane.line_unique hCD hCk hDk hCl₀ hDl₀]
          exact hsTE'
        · exact ElemAngles.post_4 (isRight_flip hrCDU) hrE'CT
      obtain ⟨X, hXcE, hXm, -⟩ :=
        ElemParallel.post_5 hcEm hCcE hCl₀ hDm hDl₀ hCD hDcE hCm hEcE hUm
          (sameSide_symm hUE) hE'cE hECE' hlt
      exact hnomeet X hXcE hXm

/-! ## §5  Prop. 1.8 and the discharged `SSSHyp` -/

/--
**Prop. 1.8 (SSS) — PARTIAL: proved, but through Post. 5.**

The suffix records the fidelity deviation, not a missing clause: the statement is Euclid's
full I.8, and the proof is `Elements/BookI_08.lean`'s Hilbert route with the transfer
hypothesis discharged by `angleTransfer_side_controlled`.  Euclid's own I.8 does not use
Post. 5; the class `[ElemParallel P]` in this signature is the machine-readable record
that this derivation does (once, at Case 3 of the transfer).
-/
theorem prop_I_8_parallel [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {A B C D E F : P} (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hAB : SegCong A B D E) (hAC : SegCong A C D F) (hBC : SegCong B C E F) :
    AngCong B A C E D F :=
  prop_I_8_of_angle_transfer angleTransfer_side_controlled hABC hDEF hAB hAC hBC

/-- **`SSSHyp`, discharged under Post. 5.**  Every one of the named hypothesis's consumers
can be fed this term at the price of `[ElemParallel P]` in its own signature. -/
theorem sssHyp_parallel [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] : SSSHyp P :=
  sssHyp_of_angle_transfer angleTransfer_side_controlled

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else. -/

/-- info: 'Elements.exists_perp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_perp

/--
info: 'Elements.angleTransfer_side_controlled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms angleTransfer_side_controlled

/-- info: 'Elements.prop_I_8_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_8_parallel

/-- info: 'Elements.sssHyp_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sssHyp_parallel

end Elements
