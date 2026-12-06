module

public import Elements.BookII.CommonBase
public import Elements.BookII.ObtuseCells

@[expose] public section


/-!
# Book II — Props. II.12 and II.13, at the base their construction consumes  (`B2-RR08`)

The two propositions' conclusions, **verbatim**, proved.  `PII_12.lean` and `PII_13.lean`
discharge themselves by `exact` against these; the only change to those two files besides the
proof is the **binder widening** the constructions below measure, `[ElemParallel]` and
`[ElemAreaHalves]`.

## What each demonstration is

**II.12** (`Book2.tex:987-999`).  Row 4 is Euclid's three citations, and each is now available
on *whichever* squares the caller designates, not only on the ones Euclid draws:

* Prop. 1.47 on `BDC` — `i47_sumOf_of_sqOn` (`CommonBase.lean` §5), the theorem that closes
  the `∀`/`∃` gap of `books/book-ii/repair-v2/RR03_II12_ROW4.md` §5;
* Prop. 2.4 on `CD` cut at `A` — `ii4_cells_of_sqOn` (`RectGrid.lean`), already `∀`;
* Prop. 1.47 on `BDA` — `i47_sumOf_of_sqOn` again.

Row 5 compares the carrier `Q` with the square `S` as magnitudes, Route β (`S1`/`D-6`), and
that comparison runs entirely through the measures of `CommonBase.lean`: nothing dissects
`Q`, `S` or `T`.

**II.13** (`Book2.tex:1074-1083`).  Euclid's own four steps — Prop. 2.7 on `CB` cut at `D`
(here in its drawn cell order, `ii4_cells_of_sqOn`), Prop. 2.3 for the rectangle
(`prop_II_3_construction`), and Prop. 1.47 twice on `ADB` and `ADC` — then the same
measure comparison.  The conclusion is `FallsShortBy` in its Route β form (`1535095`), and the
hypothesis carrier `L` is never re-dissected.

## What is **not** used

`figEq_head_of_stack` (`StackedCarrier.lean`).  Neither demonstration performs a gnomon
subtraction: both replace it by the measure, which is available at the same base and needs no
C.N. 3 on a figure whose remainder is an L.  `StackedCarrier.lean` §3b's two pinned
instance-synthesis controls stand unchanged and stay green; what they measure is what *that*
carrier costs, which is no longer what these two propositions cost.

No class, no field and no axiom is added; nothing under `elements/Elements/BookI*` is touched.
-/
namespace Elements

namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

section Obtuse

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaHalves P] [ElemAreaCN5 P]

/-- **Prop. II.12**, the conclusion, proved. -/
theorem prop_II_12_construction {A B C D : P} (hnc : ¬ Collinear A B C)
    (hpf : PerpFootOutside A C D B)
    {S S₁ S₂ R T Q : Fig P}
    (hS : SqOn S B C) (hS₁ : SqOn S₁ B A) (hS₂ : SqOn S₂ A C)
    (hR : RectOn R C A A D) (hT : NTimes 2 T R) (hQ : SumOf Q [S₁, S₂]) :
    (∀ S_CD : Fig P, SqOn S_CD C D →
      ∀ S_AD : Fig P, SqOn S_AD A D →
      ∀ S_DB : Fig P, SqOn S_DB D B →
        SumOf S [S_CD, S_DB] ∧ SumOf S_CD [S₂, R, R, S_AD] ∧ SumOf S₁ [S_AD, S_DB]) ∧
    ExceedsBy Q T S := by
  obtain ⟨hCAD, hrBDC⟩ := hpf
  -- ## the configuration:  `CA` produced to `D`, `B` off that straight-line
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hCA : C ≠ A := Ne.symm hAC
  have hBC : B ≠ C := ne₂₃_of_not_collinear hnc
  obtain ⟨l, hCl, hAl⟩ := ElemPlane.post_1 hCA
  have hDl : On D l := on₃_of_btw hCAD hCl hAl
  have hBl : ¬ On B l := fun h => hnc ⟨l, hAl, h, hCl⟩
  have hAD : A ≠ D := ne₂₃_of_btw hCAD
  have hCD : C ≠ D := ne₁₃_of_btw hCAD
  have hDA : D ≠ A := Ne.symm hAD
  have hDC : D ≠ C := Ne.symm hCD
  have hDB : D ≠ B := fun he => hBl (he ▸ hDl)
  have hncDBC : ¬ Collinear D B C := fun h =>
    not_collinear_of_off_line hDC hDl hCl hBl h.perm₂₃
  have hncDBA : ¬ Collinear D B A := fun h =>
    not_collinear_of_off_line hDA hDl hAl hBl h.perm₂₃
  have hncADB : ¬ Collinear A D B := not_collinear_of_off_line hAD hAl hDl hBl
  -- `∠BDA` is right too:  `A` stands on the arm `D → C`  [arm-invariance]
  have harm : AngCong C D B A D B :=
    ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hCAD)) hAD
  have hrBDA : IsRight B D A :=
    isRight_flip (isRight_congr (isRight_flip hrBDC) hncADB (angCong_symm harm))
  -- ## Row 4 — the three citations, on whichever squares the caller designates
  have row4 : ∀ S_CD : Fig P, SqOn S_CD C D →
      ∀ S_AD : Fig P, SqOn S_AD A D →
      ∀ S_DB : Fig P, SqOn S_DB D B →
        SumOf S [S_CD, S_DB] ∧ SumOf S_CD [S₂, R, R, S_AD] ∧ SumOf S₁ [S_AD, S_DB] := by
    intro S_CD hS_CD S_AD hS_AD S_DB hS_DB
    exact ⟨i47_sumOf_of_sqOn hncDBC hrBDC hS hS_DB (sqOn_flip hS_CD),
      ii4_cells_of_sqOn hCAD hS_CD (sqOn_flip hS₂) hR hS_AD,
      i47_sumOf_of_sqOn hncDBA hrBDA hS₁ hS_DB (sqOn_flip hS_AD)⟩
  refine ⟨row4, ?_⟩
  -- ## Row 5 — the comparison, through the measures on the base `BC`
  obtain ⟨sqCD, hsqCD⟩ := exists_sqOn hCD
  obtain ⟨sqAD, hsqAD⟩ := exists_sqOn hAD
  obtain ⟨sqDB, hsqDB⟩ := exists_sqOn hDB
  obtain ⟨h1, h2, h3⟩ := row4 sqCD hsqCD sqAD hsqAD sqDB hsqDB
  have hT2 : SumOf T [R, R] := sumOf_pair_iff_nTimes_two.2 hT
  obtain ⟨Of, hray⟩ := ElemPlane.btw_extend hBC
  obtain ⟨s2, hs2b, hms2⟩ := mr_exists hray hBC (rectOn_of_sqOn hS₂)
  obtain ⟨r, hrb, hmr⟩ := mr_exists hray hBC hR
  obtain ⟨aa, haab, hmaa⟩ := mr_exists hray hBC (rectOn_of_sqOn hsqAD)
  obtain ⟨dd, hddb, hmdd⟩ := mr_exists hray hBC (rectOn_of_sqOn hsqDB)
  obtain ⟨Kc, hKc⟩ := rsum_exists₄ hs2b hrb hrb haab
  have hmCD : Meas B C sqCD C Kc := meas_of_sumOf₄ hBC hKc hms2 hmr hmr hmaa h2
  obtain ⟨Ks, hKs⟩ := rsum_exists₂ (rsum_rpt hKc) hddb
  have hmS : Meas B C S C Ks := meas_of_sumOf₂ hBC hKs hmCD hmdd h1
  obtain ⟨Ks1, hKs1⟩ := rsum_exists₂ haab hddb
  have hmS₁ : Meas B C S₁ C Ks1 := meas_of_sumOf₂ hBC hKs1 hmaa hmdd h3
  obtain ⟨Kq, hKq⟩ := rsum_exists₂ (rsum_rpt hKs1) hs2b
  have hmQ : Meas B C Q C Kq := meas_of_sumOf₂ hBC hKq hmS₁ hms2 hQ
  obtain ⟨Kt, hKt⟩ := rsum_exists₂ hrb hrb
  have hmT : Meas B C T C Kt := meas_of_sumOf₂ hBC hKt hmr hmr hT2
  refine ⟨fun W hW => ?_, fun W hW => figLt_of_sumOf_pair hW⟩
  obtain ⟨Kw, hKw⟩ := rsum_exists₂ (rsum_rpt hKq) (rsum_rpt hKt)
  have hmW : Meas B C W C Kw := meas_of_sumOf₂ hBC hKw hmQ hmT hW
  have e1 : RSum B C [s2, r, r, aa, dd] Ks := by simpa using rsum_expand [] hKs hKc
  have f1 : RSum B C [Ks1, s2, Kt] Kw := by simpa using rsum_expand [] hKw hKq
  have f2 : RSum B C [aa, dd, s2, Kt] Kw := by simpa using rsum_expand [] f1 hKs1
  have f3 : RSum B C [aa, dd, s2, r, r] Kw := by
    simpa using rsum_expand [aa, dd, s2] f2 hKt
  have g1 : RSum B C [aa, s2, dd, r, r] Kw := by simpa using rsum_swap [aa] f3
  have g2 : RSum B C [s2, aa, dd, r, r] Kw := by simpa using rsum_swap [] g1
  have g3 : RSum B C [s2, aa, r, dd, r] Kw := by simpa using rsum_swap [s2, aa] g2
  have g4 : RSum B C [s2, aa, r, r, dd] Kw := by simpa using rsum_swap [s2, aa, r] g3
  have g5 : RSum B C [s2, r, aa, r, dd] Kw := by simpa using rsum_swap [s2] g4
  have g6 : RSum B C [s2, r, r, aa, dd] Kw := by simpa using rsum_swap [s2, r] g5
  have hKsw : Ks = Kw := rsum_unique e1 g6
  exact meas_figEq hmS hmW (hKsw ▸ segCong_refl C Ks)

/-- **Prop. II.13**, the conclusion, proved. -/
theorem prop_II_13_construction {A B C D : P} (hABC : ¬ Collinear A B C)
    (hpf : PerpFootInside A B C D)
    {S₁ S₂ T R R₂ L : Fig P}
    (hS₁ : SqOn S₁ C B) (hS₂ : SqOn S₂ B A) (hT : SqOn T A C)
    (hR : RectOn R C B B D) (hR₂ : NTimes 2 R₂ R) (hL : SumOf L [S₁, S₂]) :
    FallsShortBy L R₂ T := by
  obtain ⟨hBDC, hrADB⟩ := hpf
  -- ## the configuration
  have hBC : B ≠ C := ne₂₃_of_not_collinear hABC
  have hBD : B ≠ D := ne₁₂_of_btw hBDC
  have hDC : D ≠ C := ne₂₃_of_btw hBDC
  have hCD : C ≠ D := Ne.symm hDC
  have hDB : D ≠ B := Ne.symm hBD
  obtain ⟨l, hBl, hCl⟩ := ElemPlane.post_1 hBC
  have hDl : On D l := onMid_of_btw hBDC hBl hCl
  have hAl : ¬ On A l := fun h => hABC ⟨l, h, hBl, hCl⟩
  have hncDAB : ¬ Collinear D A B := fun h =>
    not_collinear_of_off_line hDB hDl hBl hAl h.perm₂₃
  have hncDAC : ¬ Collinear D A C := fun h =>
    not_collinear_of_off_line hDC hDl hCl hAl h.perm₂₃
  have hDA : D ≠ A := ne₁₂_of_not_collinear hncDAB
  have hrADC : IsRight A D C := isRight_flip (isRight_supp (isRight_flip hrADB) hBDC)
  have hCDB : Btw C D B := ElemPlane.btw_symm hBDC
  -- ## the auxiliary squares and rectangle Euclid's citations name
  obtain ⟨sqCD, hsqCD⟩ := exists_sqOn hCD
  obtain ⟨sqDB, hsqDB⟩ := exists_sqOn hDB
  obtain ⟨sqDA, hsqDA⟩ := exists_sqOn hDA
  obtain ⟨Xr, hXr⟩ := exists_rectOn hCD hDB
  -- ## the four citations
  have hF1 : SumOf S₁ [sqCD, Xr, Xr, sqDB] := ii4_cells_of_sqOn hCDB hS₁ hsqCD hXr hsqDB
  have hF2 : SumOf R [Xr, sqDB] :=
    prop_II_3_construction C B D hCDB R hR Xr hXr sqDB (sqOn_flip hsqDB)
  have hF3 : SumOf S₂ [sqDB, sqDA] :=
    i47_sumOf_of_sqOn hncDAB hrADB (sqOn_flip hS₂) hsqDA hsqDB
  have hF4 : SumOf T [sqCD, sqDA] :=
    i47_sumOf_of_sqOn hncDAC hrADC hT hsqDA (sqOn_flip hsqCD)
  have hF5 : SumOf R₂ [R, R] := sumOf_pair_iff_nTimes_two.2 hR₂
  -- ## the ruler, and the measure of each magnitude on the base `BC`
  obtain ⟨Of, hray⟩ := ElemPlane.btw_extend hBC
  obtain ⟨c, hcb, hmc⟩ := mr_exists hray hBC (rectOn_of_sqOn hsqCD)
  obtain ⟨x, hxb, hmx⟩ := mr_exists hray hBC hXr
  obtain ⟨d, hdb, hmd⟩ := mr_exists hray hBC (rectOn_of_sqOn hsqDB)
  obtain ⟨a, hab, hma⟩ := mr_exists hray hBC (rectOn_of_sqOn hsqDA)
  obtain ⟨K, hK⟩ := rsum_exists₄ hcb hxb hxb hdb
  have hmS₁ : Meas B C S₁ C K := meas_of_sumOf₄ hBC hK hmc hmx hmx hmd hF1
  obtain ⟨Mr, hMr⟩ := rsum_exists₂ hxb hdb
  have hmR : Meas B C R C Mr := meas_of_sumOf₂ hBC hMr hmx hmd hF2
  obtain ⟨Mr2, hMr2⟩ := rsum_exists₂ (rsum_rpt hMr) (rsum_rpt hMr)
  have hmR₂ : Meas B C R₂ C Mr2 := meas_of_sumOf₂ hBC hMr2 hmR hmR hF5
  obtain ⟨Ms2, hMs2⟩ := rsum_exists₂ hdb hab
  have hmS₂ : Meas B C S₂ C Ms2 := meas_of_sumOf₂ hBC hMs2 hmd hma hF3
  obtain ⟨Mt, hMt⟩ := rsum_exists₂ hcb hab
  have hmT : Meas B C T C Mt := meas_of_sumOf₂ hBC hMt hmc hma hF4
  obtain ⟨ML, hML⟩ := rsum_exists₂ (rsum_rpt hK) (rsum_rpt hMs2)
  have hmL : Meas B C L C ML := meas_of_sumOf₂ hBC hML hmS₁ hmS₂ hL
  -- ## the conclusion
  refine ⟨fun W hW => ?_, fun W hW => figLt_of_sumOf_pair hW⟩
  obtain ⟨MW, hMW⟩ := rsum_exists₂ (rsum_rpt hMt) (rsum_rpt hMr2)
  have hmW : Meas B C W C MW := meas_of_sumOf₂ hBC hMW hmT hmR₂ hW
  -- the two totals are the same six magnitudes, in two orders
  have e1 : RSum B C [c, x, x, d, Ms2] ML := by simpa using rsum_expand [] hML hK
  have e2 : RSum B C [c, x, x, d, d, a] ML := by
    simpa using rsum_expand [c, x, x, d] e1 hMs2
  have f1 : RSum B C [c, a, Mr2] MW := by simpa using rsum_expand [] hMW hMt
  have f2 : RSum B C [c, a, Mr, Mr] MW := by simpa using rsum_expand [c, a] f1 hMr2
  have f3 : RSum B C [c, a, x, d, Mr] MW := by simpa using rsum_expand [c, a] f2 hMr
  have f4 : RSum B C [c, a, x, d, x, d] MW := by
    simpa using rsum_expand [c, a, x, d] f3 hMr
  have g1 : RSum B C [c, x, a, d, x, d] MW := by simpa using rsum_swap [c] f4
  have g2 : RSum B C [c, x, d, a, x, d] MW := by simpa using rsum_swap [c, x] g1
  have g3 : RSum B C [c, x, d, x, a, d] MW := by simpa using rsum_swap [c, x, d] g2
  have g4 : RSum B C [c, x, d, x, d, a] MW := by simpa using rsum_swap [c, x, d, x] g3
  have g5 : RSum B C [c, x, x, d, d, a] MW := by simpa using rsum_swap [c, x] g4
  have hMLW : ML = MW := rsum_unique e2 g5
  exact meas_figEq hmL hmW (hMLW ▸ segCong_refl C ML)

end Obtuse

/-! ## Audit — both closures are the allowed one, no `sorryAx` -/

section Audit

/--
info: 'Elements.BookII.prop_II_12_construction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_II_12_construction

/--
info: 'Elements.BookII.prop_II_13_construction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_II_13_construction

end Audit

end BookII

end Elements
