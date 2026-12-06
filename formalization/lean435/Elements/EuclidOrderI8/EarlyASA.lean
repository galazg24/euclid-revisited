module

public import Elements.EuclidOrderI8.Supplements

@[expose] public section


/-!
# Euclid-order I.8 — T5, early ASA

The angle-side-angle congruence criterion, as an **unnumbered** lemma.

V4 obtains it as `Elements.prop_I_26_asa`, a numbered proposition I.26, which the research
firewall forbids calling.  The measurement recorded in `research/FORMALISATION_REPORT.md` §3
is that the blueprint's own closure contains no numbered proposition beyond I.3: its only
non-early ingredients are `Elements.asa_lt_absurd` and `Elements.segLt_trichotomy`, both of
which are themselves early.  It is therefore reproduced here under an unnumbered name.

**Why ASA is admissible at all.**  It assumes *two* angle congruences and one side; it is
not SSS and cannot be used to compare two triangles given only their three sides.  Its
Euclidean proof is a cut-the-longer-side reductio against angle C.N. 5 and needs no third
side.

**Deviation from the blueprint.**  Both bodies call `Elements.prop_I_4`.  Per the research
protocol, and because `Elements.prop_I_4` is *definitionally* `ElemSAS.sas` (see
`Elements/BookI.lean`: its proof term is `ElemSAS.sas h₁ h₂ hAB hAC hA` and nothing else),
those calls are replaced here by the foundational field itself.  This removes I.4 from the
certificate without changing the mathematics, and drops the `[ElemDim P]` that the
`prop_I_4` wrapper carries but `ElemSAS.sas` does not.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY for T5 — **Euclid's reductio, isolated so it can be used twice.**

Given the ASA data (`∠ABC ≅ ∠DEF`, `∠BCA ≅ ∠EFD`, `BC ≅ EF`), the side `DE` cannot be
*less* than the side `BA`.

If `DE < BA`, cut `BG ≅ DE` off `BA` (the witness of `SegLt` *is* the cut point, so I.3 is
not even called) and join `GC`.  Then `GB`, `BC` equal `DE`, `EF` and the enclosed angles
agree — `∠GBC` is `∠ABC` because `G` is on the ray `B→A`, by arm-invariance — so
`∠BCG ≅ ∠EFD` by SAS.  But `∠EFD ≅ ∠BCA`, so `∠BCG ≅ ∠BCA`: the lesser equal to the
greater, since `G` lies strictly inside the base `AB` and therefore `∠BCG < ∠BCA`.

Blueprint: `Elements.asa_lt_absurd` (`Elements/BookI_24_26.lean`), with `prop_I_4` replaced
by `ElemSAS.sas`. -/
theorem asa_lt_absurd [ElemDim P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P]
    {A B C D E F : P}
    (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hB : AngCong A B C D E F) (hC : AngCong B C A E F D)
    (hBC : SegCong B C E F) (hlt : SegLt D E B A) : False := by
  obtain ⟨G, hBGA, hDEBG⟩ := hlt
  have hBA : B ≠ A := ne₁₃_of_btw hBGA
  have hBG : B ≠ G := ne₁₂_of_btw hBGA
  obtain ⟨g, hBg, hGg, hAg⟩ := ElemPlane.btw_collinear hBGA
  have hnBAC : ¬ Collinear B A C := fun h => hABC (coll₁₂ h)
  have hnBGC : ¬ Collinear B G C := notColl_mid hBA hBG ⟨g, hBg, hAg, hGg⟩ hnBAC
  have hnEDF : ¬ Collinear E D F := fun h => hDEF (coll₁₂ h)
  have hGBC : AngCong G B C D E F :=
    angCong_trans' (ElemAngleArm.arm (onRay_of_btw hBGA) (Ne.symm' hBA)) hB
  have h4 := ElemSAS.sas hnBGC hnEDF (segCong_flip_right (segCong_symm hDEBG)) hBC hGBC
  have hcong : AngCong B C G B C A := angCong_trans' h4.2.2 (angCong_symm hC)
  have hpart : AngLt B C G B C A := angLt_of_btw hABC (ElemPlane.btw_symm hBGA)
  exact not_angLt_of_angCong hcong hpart

/--
**T5 — early ASA.**

Triangles `ABC` and `DEF` with `∠ABC ≅ ∠DEF`, `∠BCA ≅ ∠EFD` and the *included* side
`BC ≅ EF`.  Then `AB ≅ DE`, `AC ≅ DF` and `∠BAC ≅ ∠EDF`.

Euclid's proof exactly: `BA` is less than, equal to, or greater than `ED` (T4); both strict
cases are impossible by the reductio above, applied once each way round; so the two are
equal and SAS delivers the remaining conclusions.

Numbered dependencies: I.1, I.2 (through `segment_transfer`, inside T4).  Not I.4 — SAS is
used through its foundational field.  Not I.26.

Interfaces: `[ElemDim]`, `[ElemCircleRay]`, `[ElemCircleCircle]`, `[ElemSAS]`,
`[ElemAngleArm]`, `[ElemAngleCN5]`.  Not `[ElemAngles]`, not `[ElemParallel]`.

Blueprint: `Elements.prop_I_26_asa` (`Elements/BookI_24_26.lean`), reproduced under an
unnumbered name with `prop_I_4` replaced by `ElemSAS.sas`.  Euclid's figure-equality clause
is absent in the blueprint too; it plays no part in this investigation. -/
theorem early_asa [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] {A B C D E F : P}
    (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hB : AngCong A B C D E F) (hC : AngCong B C A E F D) (hBC : SegCong B C E F) :
    SegCong A B D E ∧ SegCong A C D F ∧ AngCong B A C E D F := by
  have hBA : B ≠ A := Ne.symm' (ne₁₂_of_not_collinear hABC)
  have hED : E ≠ D := Ne.symm' (ne₁₂_of_not_collinear hDEF)
  have hAB : SegCong A B D E := by
    rcases segLt_trichotomy (P := P) hBA hED with h | h | h
    · exact (asa_lt_absurd hDEF hABC (angCong_symm hB) (angCong_symm hC)
        (segCong_symm hBC) (segLt_flip_left h)).elim
    · exact segCong_flip_right (segCong_flip_left h)
    · exact (asa_lt_absurd hABC hDEF hB hC hBC (segLt_flip_left h)).elim
  have hnBAC : ¬ Collinear B A C := fun h => hABC (coll₁₂ h)
  have hnEDF : ¬ Collinear E D F := fun h => hDEF (coll₁₂ h)
  have h4 := ElemSAS.sas hnBAC hnEDF (segCong_flip_right (segCong_flip_left hAB)) hBC hB
  exact ⟨hAB, h4.1, h4.2.1⟩

end EuclidOrderI8
