module

public import Elements.BookI_12_22_23
public import Elements.BookI_16_18
public import Elements.BookI_19_21

@[expose] public section


/-!
# Book I, Propositions 24–26 — the end of the neutral congruence theory

Stage E11.

* `prop_I_26_asa` / `prop_I_26_aas` / `prop_I_26` — **PROVED**, both of Euclid's cases.
  This is the last congruence criterion of Book I, and with it the neutral congruence
  theory (I.4, I.8-as-hypothesis, I.26) is complete in this development.
* `prop_I_24`, `prop_I_25` — **not in this file.**  Both were proved at the very next stage,
  E12: `prop_I_24` and `prop_I_25` (`Elements/BookI_21_24_25.lean`), the latter
  unconditionally.  The stage-E11 diagnosis is in "What is not in this file" below and is
  kept — but **it was wrong at the time**, not overtaken: see the correction box there.  The
  two gaps it names are the same two that `ElemAngleCN5`'s doc-comment recorded as
  deliberately unassumed; they are unassumed still, and they are also *theorems*.

**Post.-5 neutrality.**  Nothing in this file carries `[ElemParallel P]`, and that is
readable off every signature below.  This file is the last one before the boundary
(I.27 is the first proposition of the parallel theory), so the invariant is stated here
one final time: I.1–I.26 as formalized in this repository are neutral geometry.

Everything that quantifies over triangles carries `[ElemDim P]`, without which
`Model.dotPlane` — the one-point interpretation — satisfies the hypotheses and the
theorems are vacuous.

## What I.26 costs, and what it does not

The **ASA** case (`prop_I_26_asa`, side *between* the equal angles) consumes **no named
hypothesis at all**.  Its ingredients are exactly Euclid's: Prop. 1.4 (SAS, the
`ElemSAS` field), Prop. 1.3 in the form of `segLt_trichotomy` (stage E8's segment
toolkit), arm-invariance, and C.N. 5 for angles in its configuration form
(`angLt_of_btw`) together with `not_angLt_of_angCong`.  That is a clean result: the
strongest congruence criterion this base can state is proved outright.

The **AAS** case (`prop_I_26_aas`, side *subtending* one of the equal angles) consumes
Prop. 1.16 — Euclid's own citation, and the only place he cites anything beyond I.4 in
this proposition.  I.16 is proved in this repository under the named hypothesis
`sss` (Prop. 1.8), so that parameter is threaded through AAS and no further.  When I.8 lands
it disappears from AAS exactly as it will disappear from I.16.  (A second hypothesis, `bis`
— the perpendicular-bisector non-degeneracy — travelled the same route until stage V4, when
WS-E2 discharged it; `[ElemAngleCN5 P]` is the class it left behind.)

Neither case uses Prop. 1.23 (angle transfer), because neither case needs to *construct*
anything: both are "cut the longer side down to the shorter" arguments, and cutting is
Prop. 1.3, which is a theorem here.

## What is not in this file — I.24 and I.25, and why

**Scope, and a correction that is not a mere rescoping.**  Neither proposition is stated in
*this file*, which is stage E11.  Both are proved one stage later, `prop_I_24` at
`Elements/BookI_21_24_25.lean`, as is `prop_I_25`.

> **THE DIAGNOSIS BELOW WAS WRONG WHEN IT WAS WRITTEN — flagged, not silently rewritten.**
> Its load-bearing claim is that transitivity of `AngLt` and right-hand substitution of
> `AngCong` into `AngLt` are *underivable* on this base.  They are not.  Both are theorems:
> `angLt_congr_right` (`Elements/BookI_AngTri0.lean`) and `angLt_trans`
> (`Elements/BookI_21_24_25.lean`).  The reason the "underivable" reading fails is
> stated in `Elements/BookI_21_24_25.lean`'s header and repeated in `angLt_congr_right`'s own
> doc-comment: **uniqueness of angle transfer is needed only to *recognise* a witness one is
> handed; it is not needed to *build* one.**  The witness is rebuilt — crossbar down to the
> base, segment transfer onto the arms of the target angle, C.N. 2 for segments to carry the
> crossbar point across, and SAS to read the copied angle off.
>
> **And every one of those ingredients was already available at stage E11.**  Crossbar and
> arm-invariance are fields; `segment_transfer` is in `Elements/BookI.lean`;
> `exists_part_of_segCong` is in `Elements/BookI_19_21.lean`, which **this file imports**.
> So this is not a diagnosis overtaken by later machinery — it is a diagnosis that was
> mistaken about the base it was describing, and E12 needed no new principle to refute it.
> `Elements/BookI_21_24_25.lean`'s header calls the reading "too pessimistic"; that is the same
> verdict.
>
> What survives untouched is item 1 below — the gap in **Euclid's own** proof of I.24, which
> is real, is Simson's and Heath's, and is *repaired* rather than assumed at
> `Elements/BookI_21_24_25.lean` §3.  Item 2 and the whole of the I.25 paragraph are the
> mistaken part.  The stage-E11 text follows verbatim, and its reasoning below this box is
> **unreviewed** except as to the point this box makes.

**I.24** ("two sides equal to two sides; the greater included angle subtends the greater
base") is blocked twice over, and both blocks are in the angle-magnitude layer.

1. *Euclid's own proof is incomplete.*  He constructs `∠EDG ≅ ∠BAC` at `D` with
   `DG ≅ DF`, and then argues in the triangle `EFG` using the isosceles triangle `DFG`.
   The argument reads off his figure that `F` falls on the far side of `EG` from `D`.
   That is not forced: with `DE` long relative to `DG`, `F` falls *inside* the triangle
   `DEG` and every one of the three angle comparisons in his proof reverses.  This is the
   gap Simson repaired and Heath discusses at length; it is not an artefact of
   formalization.
2. *Even granting the configuration, the final chain is not available in this base.*
   Euclid's conclusion comes from `∠EGF < ∠DGF ≅ ∠DFG < ∠EFG`, which needs **transitivity
   of `AngLt`** and **right-hand substitution of `AngCong` into `AngLt`**.  Neither is
   derivable here and neither is assumed: `Elements/Basic.lean` derives only the *left*
   substitution `angLt_congr_left`, and `ElemAngleCN5`'s doc-comment records the
   right-hand one as underivable, because transporting the interior witness of `AngLt`
   across a congruence is Hilbert III.4's **uniqueness** clause — precisely the clause
   `prop_I_23` had to disclose as absent.  The segment side has both properties only
   because `cn2_seg` gives them (`exists_part_of_segCong`, `segLt_congr_right`); there is
   no angle C.N. 2 in this base.

Rather than state I.24 in a laid-out form under three named hypotheses (two angle
magnitude common notions plus Euclid's diagram), this stage leaves it out.  The honest
summary is that **I.24 is waiting on an angle-magnitude layer**, not on a construction.

**I.25** is I.24's converse and Euclid proves it by trichotomy of *angle* comparison
against I.24 and I.4.  It therefore inherits I.24's blockers and adds one of its own:
angle trichotomy.  Segment trichotomy is a theorem here (`segLt_trichotomy`, stage E8)
because segment transfer is a theorem; angle trichotomy is not, because angle transfer
(`prop_I_23`) delivers neither a side nor uniqueness.  So I.25 was judged blocked three
times over, and left out here.

*End of the stage-E11 text.*  All three of those blocks fell at E12 without a new principle:
the two inherited from I.24 by the correction box above, and angle trichotomy by
`angTrichotomy_raw` (`Elements/BookI_AngTri0.lean`), which is fed by `sss` and
`triIneqHyp` — both already threaded through this file.  `docs/REPORT-E11.md`, which
records the same two failing steps, is stale in the same way and is outside this file's remit.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ############################################################################
    # §0  Two collinearity conveniences
    ############################################################################ -/

section Aux

/-- AUXILIARY.  Swap the first two points of a collinear triple. -/
private theorem coll₁₂ {A B C : P} (h : Collinear A B C) : Collinear B A C :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₂, h₁, h₃⟩

/--
AUXILIARY.  **Move the second point of a non-collinear triple along its own line.**

If `A`, `B`, `X` are collinear with `A ≠ B` and `A ≠ X`, then `¬ Collinear A B C` gives
`¬ Collinear A X C`.  Euclid never remarks this; it is the step "the cut point `G` of `BA`
is not on the line `BC`" that every one of his cut-the-longer-side arguments needs.
-/
private theorem notColl_mid {A B C X : P} (_hAB : A ≠ B) (hAX : A ≠ X)
    (hX : Collinear A B X) (hnc : ¬ Collinear A B C) : ¬ Collinear A X C := by
  intro hc
  obtain ⟨l, hAl, hXl, hCl⟩ := hc
  obtain ⟨g, hAg, hBg, hXg⟩ := hX
  have hlg : l = g := ElemPlane.line_unique hAX hAl hXl hAg hXg
  exact hnc ⟨g, hAg, hBg, hlg ▸ hCl⟩

/-- AUXILIARY.  The same, moving the **third** point of the triple along the line of the
last two. -/
private theorem notColl_last {A B C X : P} (hBX : B ≠ X)
    (hX : Collinear B C X) (hnc : ¬ Collinear A B C) : ¬ Collinear A B X := by
  intro hc
  obtain ⟨l, hAl, hBl, hXl⟩ := hc
  obtain ⟨g, hBg, hCg, hXg⟩ := hX
  have hlg : l = g := ElemPlane.line_unique hBX hBl hXl hBg hXg
  exact hnc ⟨g, hlg ▸ hAl, hBg, hCg⟩

end Aux

/-! ############################################################################
    # §1  Proposition 1.26, first case: ASA
    ############################################################################ -/

section ASA

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY for the ASA case — **Euclid's reductio, isolated so it can be used twice.**

Given the ASA data (`∠ABC ≅ ∠DEF`, `∠BCA ≅ ∠EFD`, `BC ≅ EF`), the side `DE` cannot be
*less* than the side `BA`.

**Euclid's argument verbatim.**  If `DE < BA`, cut `BG ≅ DE` off `BA` [Prop. 1.3, here the
witness of `SegLt`] and join `GC`.  Then `GB`, `BC` equal `DE`, `EF` and the enclosed
angles agree — `∠GBC` is `∠ABC` because `G` is on the ray `B→A` [arm-invariance] — so
`∠BCG ≅ ∠EFD` [Prop. 1.4].  But `∠EFD ≅ ∠BCA`, so `∠BCG ≅ ∠BCA`, "the lesser to the
greater", since `G` lies strictly inside the base `AB` and therefore `∠BCG < ∠BCA`
[C.N. 5 for angles in configuration form, `angLt_of_btw`].

Stated so that the *symmetric* case — `BA` less than `DE` — is this same lemma with the
two triangles exchanged; that is why the two triangles enter symmetrically.
-/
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
  -- `∠GBC ≅ ∠DEF`  [arm-invariance: `A` is on the ray `B→G`]
  have hGBC : AngCong G B C D E F :=
    angCong_trans' (ElemAngleArm.arm (onRay_of_btw hBGA) (Ne.symm' hBA)) hB
  -- SAS on `BGC ↔ EDF`  [Prop. 1.4]
  have h4 := prop_I_4 hnBGC hnEDF (segCong_flip_right (segCong_symm hDEBG)) hBC hGBC
  -- `∠BCG ≅ ∠BCA`, the lesser equal to the greater
  have hcong : AngCong B C G B C A := angCong_trans' h4.2.2 (angCong_symm hC)
  have hpart : AngLt B C G B C A := angLt_of_btw hABC (ElemPlane.btw_symm hBGA)
  exact not_angLt_of_angCong hcong hpart

/--
**Proposition 1.26, first case — ASA.**

> "If two triangles have two angles equal to two angles, respectively, and one side equal
> to one side — namely, that by the equal angles — then the remaining sides are equal to
> the remaining sides and the remaining angle to the remaining angle."

Triangles `ABC` and `DEF` with `∠ABC ≅ ∠DEF`, `∠BCA ≅ ∠EFD` and the *included* side
`BC ≅ EF`.  Then `AB ≅ DE`, `AC ≅ DF` and `∠BAC ≅ ∠EDF`.

**Euclid's proof, followed exactly**, and it is a trichotomy: `BA` is less than, equal to,
or greater than `ED` [`segLt_trichotomy`].  Both strict cases are impossible
[`asa_lt_absurd`, applied once each way round], so the two are equal, and SAS on
`BAC ↔ EDF` delivers the two remaining conclusions [Prop. 1.4].

**No named hypothesis.**  In particular this does *not* go through I.8, I.16 or I.23; the
class bundle is `[ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS] [ElemAngleArm]
[ElemAngleCN5]`, the two continuity classes entering only through `segLt_trichotomy`
(i.e. through Prop. 1.3).  **No `[ElemParallel P]`.**

**DISCLOSED NARROWING.**  Euclid's clause "and the triangle will be equal to the
triangle" (figure equality) is absent: this file stands below the area layer, where `FigEq`
is not in scope.  Every *congruence* clause he states is here.  (At Prop. 1.4 the same
narrowing has since been repaired one layer up, by the sibling `prop_I_4_figure`
(`Elements/Area.lean`); a sibling of that kind for this proposition would be the analogous
repair here, and is an open item.)
-/
theorem prop_I_26_asa [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] {A B C D E F : P}
    (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hB : AngCong A B C D E F) (hC : AngCong B C A E F D) (hBC : SegCong B C E F) :
    SegCong A B D E ∧ SegCong A C D F ∧ AngCong B A C E D F := by
  have hBA : B ≠ A := Ne.symm' (ne₁₂_of_not_collinear hABC)
  have hED : E ≠ D := Ne.symm' (ne₁₂_of_not_collinear hDEF)
  have hAB : SegCong A B D E := by
    rcases segLt_trichotomy (P := P) hBA hED with h | h | h
    · -- `BA < ED`: the lemma with the triangles exchanged
      exact (asa_lt_absurd hDEF hABC (angCong_symm hB) (angCong_symm hC)
        (segCong_symm hBC) (segLt_flip_left h)).elim
    · exact segCong_flip_right (segCong_flip_left h)
    · exact (asa_lt_absurd hABC hDEF hB hC hBC (segLt_flip_left h)).elim
  have hnBAC : ¬ Collinear B A C := fun h => hABC (coll₁₂ h)
  have hnEDF : ¬ Collinear E D F := fun h => hDEF (coll₁₂ h)
  have h4 := prop_I_4 hnBAC hnEDF (segCong_flip_right (segCong_flip_left hAB)) hBC hB
  exact ⟨hAB, h4.1, h4.2.1⟩

end ASA

/-! ############################################################################
    # §2  Proposition 1.26, second case: AAS
    ############################################################################ -/

section AAS

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY for the AAS case — **Euclid's second reductio, isolated so it can be used
twice.**

Given the AAS data (`∠ABC ≅ ∠DEF`, `∠BCA ≅ ∠EFD`, `AB ≅ DE`), the side `EF` cannot be
*less* than the side `BC`.

**Euclid's argument verbatim.**  If `EF < BC`, cut `BH ≅ EF` off `BC` and join `AH`.  Then
`AB`, `BH` equal `DE`, `EF` with equal enclosed angles — `∠ABH` is `∠ABC` because `H` is on
the ray `B→C` [arm-invariance] — so `∠BHA ≅ ∠EFD` [Prop. 1.4].  But `∠EFD ≅ ∠BCA`; so in
the triangle `AHC` the exterior angle `∠BHA` (the side `CH` produced beyond `H` to `B`)
would be *equal* to the interior and opposite angle `∠ACH`, whereas I.16 makes it strictly
greater.  "The very thing is impossible."

This is the only step of I.26 that reaches past Prop. 1.4, and it is Euclid's own
citation of I.16; the named hypothesis `sss` is I.16's, not this proof's.
-/
theorem aas_lt_absurd [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D E F : P}
    (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hB : AngCong A B C D E F) (hC : AngCong B C A E F D)
    (hAB : SegCong A B D E) (hlt : SegLt E F B C) : False := by
  obtain ⟨H, hBHC, hEFBH⟩ := hlt
  have hBC : B ≠ C := ne₁₃_of_btw hBHC
  have hBH : B ≠ H := ne₁₂_of_btw hBHC
  have hCH : C ≠ H := Ne.symm' (ne₂₃_of_btw hBHC)
  obtain ⟨g, hBg, hHg, hCg⟩ := ElemPlane.btw_collinear hBHC
  have hnBCA : ¬ Collinear B C A := fun h => hABC (coll₁₂ h.perm₂₃)
  have hnACB : ¬ Collinear A C B := fun h => hABC h.perm₂₃
  have hnBHA : ¬ Collinear B H A := notColl_mid hBC hBH ⟨g, hBg, hCg, hHg⟩ hnBCA
  have hnBAH : ¬ Collinear B A H := fun h => hnBHA h.perm₂₃
  have hnEDF : ¬ Collinear E D F := fun h => hDEF (coll₁₂ h)
  have hnACH : ¬ Collinear A C H := notColl_last hCH ⟨g, hCg, hBg, hHg⟩ hnACB
  -- `∠ABH ≅ ∠DEF`  [arm-invariance: `C` is on the ray `B→H`]
  have hABH : AngCong A B H D E F :=
    angCong_trans'
      (angCong_trans' (ElemPlane.angCong_rev A B H)
        (angCong_trans' (ElemAngleArm.arm (onRay_of_btw hBHC) (Ne.symm' hBC))
          (ElemPlane.angCong_rev C B A)))
      hB
  -- SAS on `BAH ↔ EDF`  [Prop. 1.4]
  have h4 := prop_I_4 hnBAH hnEDF (segCong_flip_right (segCong_flip_left hAB))
    (segCong_symm hEFBH) hABH
  -- `∠BHA ≅ ∠BCA`
  have hcong : AngCong B H A B C A := angCong_trans' h4.2.2 (angCong_symm hC)
  -- I.16 in the triangle `ACH`, with `CH` produced beyond `H` to `B`
  have h16 : AngLt A C H B H A := prop_I_16_adjacent hnACH (ElemPlane.btw_symm hBHC)
  -- `∠ACH` is `∠ACB`  [arm-invariance: `B` is on the ray `C→H`]
  have harmC : AngCong A C H A C B :=
    angCong_flip_right (angCong_flip_left
      (ElemAngleArm.arm (onRay_of_btw (ElemPlane.btw_symm hBHC)) (Ne.symm' (Ne.symm' hBC))))
  exact not_angLt_of_angCong (angCong_flip_left (angCong_symm hcong))
    (angLt_congr_left h16 harmC)

/--
**Proposition 1.26, second case — AAS.**

> "… or that subtending one of the equal angles …"

Triangles `ABC` and `DEF` with `∠ABC ≅ ∠DEF`, `∠BCA ≅ ∠EFD` and the *non-included* side
`AB ≅ DE` (which subtends `∠BCA` and `∠EFD` respectively).  Then `BC ≅ EF`, `AC ≅ DF` and
`∠BAC ≅ ∠EDF`.

**Euclid's proof, followed exactly**: trichotomy on `BC` against `EF`
[`segLt_trichotomy`], both strict cases killed by `aas_lt_absurd` (once each way round),
then SAS.

**Consumes Prop. 1.16**, hence the named hypothesis that I.16 carries in this
repository — `sss` (Prop. 1.8, `docs/PLAN-I7-I8.md` §6).  It is I.16's debt, discharged the
moment I.16's is; this proof adds none of its own.  (I.16 also carried `bis`, the
perpendicular-bisector non-degeneracy, until stage V4's WS-E2 discharged it.)
**No `[ElemParallel P]`.**

**DISCLOSED NARROWING**: the figure-equality clause, exactly as in the ASA case.
-/
theorem prop_I_26_aas [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D E F : P}
    (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hB : AngCong A B C D E F) (hC : AngCong B C A E F D) (hAB : SegCong A B D E) :
    SegCong B C E F ∧ SegCong A C D F ∧ AngCong B A C E D F := by
  have hBC' : B ≠ C :=
    ne₁₂_of_not_collinear (P := P) (fun h => hABC (coll₁₂ h.perm₂₃))
  have hEF' : E ≠ F :=
    ne₁₂_of_not_collinear (P := P) (fun h => hDEF (coll₁₂ h.perm₂₃))
  have hBC : SegCong B C E F := by
    rcases segLt_trichotomy (P := P) hBC' hEF' with h | h | h
    · -- `BC < EF`: the lemma with the triangles exchanged
      exact (aas_lt_absurd hDEF hABC (angCong_symm hB) (angCong_symm hC)
        (segCong_symm hAB) h).elim
    · exact h
    · exact (aas_lt_absurd hABC hDEF hB hC hAB h).elim
  have hnBAC : ¬ Collinear B A C := fun h => hABC (coll₁₂ h)
  have hnEDF : ¬ Collinear E D F := fun h => hDEF (coll₁₂ h)
  have h4 := prop_I_4 hnBAC hnEDF (segCong_flip_right (segCong_flip_left hAB)) hBC hB
  exact ⟨hBC, h4.1, h4.2.1⟩

end AAS

/-! ############################################################################
    # §3  Proposition 1.26, as Euclid states it
    ############################################################################ -/

section TwentySix

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.26 — the last congruence criterion.**

> "If two triangles have two angles equal to two angles, respectively, and one side equal
> to one side — in fact, either that by the equal angles, or that subtending one of the
> equal angles — then the triangles will also have the remaining sides equal to the
> remaining sides, and the remaining angle equal to the remaining angle."

Euclid's single proposition with his own disjunctive side hypothesis: *either* the
included side `BC ≅ EF` (ASA) *or* the subtending side `AB ≅ DE` (AAS).  Under either, all
three remaining congruences hold.

Proved from `prop_I_26_asa` and `prop_I_26_aas`; see those two for the proofs, the exact
debts, and the disclosed narrowing (figure equality).  **No `[ElemParallel P]`** — I.26 is
the last proposition of the neutral congruence theory and it stays neutral.
-/
theorem prop_I_26 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D E F : P}
    (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hB : AngCong A B C D E F) (hC : AngCong B C A E F D)
    (hside : SegCong B C E F ∨ SegCong A B D E) :
    SegCong A B D E ∧ SegCong B C E F ∧ SegCong A C D F ∧ AngCong B A C E D F := by
  rcases hside with h | h
  · obtain ⟨h₁, h₂, h₃⟩ := prop_I_26_asa hABC hDEF hB hC h
    exact ⟨h₁, h, h₂, h₃⟩
  · obtain ⟨h₁, h₂, h₃⟩ := prop_I_26_aas hABC hDEF hB hC h
    exact ⟨h, h₁, h₂, h₃⟩

end TwentySix

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom` and `sorry` reaching these theorems, and
nothing else; the semantic guard is `Elements/Model.lean`.  The **Post.-5-neutrality**
invariant is enforced by the class boundary and is readable off the signatures above: no
theorem in this file takes `[ElemParallel P]`. -/

/-- info: 'Elements.prop_I_26_asa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_26_asa

/-- info: 'Elements.prop_I_26_aas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_26_aas

/-- info: 'Elements.prop_I_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_26

end Elements
