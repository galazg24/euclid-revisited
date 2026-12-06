module

public import Elements.Order

@[expose] public section


/-!
# Book I, Propositions 1–3: segment transfer is a THEOREM

This file is the decisive test of the Euclid-shaped foundation (doc 08 §6, and the whole
reason stage E0 exists): the old track **assumes** segment transfer
(`OrderedPlane.segment_construction`, Hilbert III.1, with uniqueness); Euclid **proves** it,
and so does this file.  No `sorry`; the proofs below follow Euclid's own constructions
step for step, with every tacit diagrammatic step named.

* `prop_I_1` — the equilateral triangle, from circle–circle continuity (CC).
* `prop_I_2` — placing a segment at a point, from I.1 + circle-meets-ray (CR) + C.N. 1/3/5.
* `prop_I_3` — cutting off the lesser from the greater, from I.2 + (CR) + C.N. 5.
* `segment_transfer` — Hilbert III.1, existence, **as a theorem** (I.2 + (CR)).
* `segment_transfer_unique` — Hilbert III.1's uniqueness clause, **as a theorem**
  (ray trichotomy + C.N. 5; proved in `Elements/Order.lean`, restated here).

Stage E1a adds:

* `prop_I_4` — SAS: **the `ElemSAS.sas` assumption under Euclid's number**, not a proof
  (superposition is not formalizable; see the class doc-comment), WITHOUT Euclid's
  figure-equality clause (disclosed narrowing).
* `prop_I_5` — isosceles base angles, proved via **Pappus'** mirror application of SAS.
* `prop_I_5_under_base` — Euclid's second clause, proved from arm-invariance of `AngCong`
  (a named hypothesis at stage E1a; the field `ElemAngleArm.arm` since stage E2).

Stage E2 settles the angle-comparison layer and **retrofits** I.5's under-base clause and
I.6 to consume the two new fields (`ElemAngleArm`, `ElemAngleCN5`) instead of carrying
named hypotheses.  The assumption content of both propositions is unchanged — each class
has exactly one field, and it is exactly the hypothesis that was there before.

## PROVED vs. ASSUMED — read this before citing anything here

| Result | Status |
|---|---|
| `prop_I_1`, `prop_I_2`, `prop_I_3` | **PROVED**, following Euclid's own constructions |
| `segment_transfer`, `segment_transfer_unique` | **PROVED** (this file's headline) |
| `prop_I_4` | **NOT proved — it IS `ElemSAS.sas`**, under Euclid's number, minus his figure-equality clause (which is `prop_I_4_figure`, `Elements/Area.lean`) |
| `prop_I_5` (base clause) | **PROVED**, by Pappus' route, not Euclid's |
| `prop_I_5_under_base` | **PROVED from `[ElemAngleArm]`** — the stage-E1a hypothesis `arm` became a field at stage E2; not provable without it |
| `prop_I_6`, `prop_I_6_cut_absurd` | **PROVED from `[ElemAngleArm] [ElemAngleCN5]`** — likewise; the two stage-E1b2 named hypotheses became fields at stage E2 |
| Post. 3 | its *existence* content is definitional under the collapsing-compass representation (`Basic.post_3` is the structure constructor); its *usable* content is (CR), which is **assumed** (stage-E1 audit, F-6) |

What each proposition consumes is visible in its signature; note that nothing here carries
`[ElemParallel P]` (the Post. 5 neutrality invariant) and nothing anywhere consumes a
distance function, because none exists.  `prop_I_4`/`prop_I_5` carry `[ElemDim P]` although
their proofs do not need it — see their doc-comments and `Model.dotPlane` (audit F-1).
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.1.**

> "To construct an equilateral triangle on a given finite straight-line."

Given `A ≠ B`, there is a point `C`, not on the line of `A` and `B` (so that `ABC` is a
genuine trilateral figure, Def. 1.19), with `ABC` equilateral (Def. 1.20).

**Euclid's proof, followed exactly**: draw the circle `BCD` with centre `A` and radius `AB`
[Post. 3 — here the `Circle.mk` constructor], and the circle `ACE` with centre `B` and
radius `BA` [Post. 3]; take `C` where the circles cut one another [the (CC) axiom — the
step Fitzpatrick's footnote says "should be counted as an additional postulate"]; then
`AC ≅ AB` and `BC ≅ BA` [Def. 1.15 — here the circles' membership predicate], and things
equal to the same thing are equal to one another [C.N. 1], so the three sides are equal.

**What the formal proof adds to the prose** (each step disclosed):
* discharging (CC)'s hypotheses — that circle `ACE` has a point inside circle `BCD` (its
  centre... in fact the point `A`, which is *the centre* of `BCD`) and a point outside it
  (a point `G` of circle `ACE` beyond `B` on the production of `AB`, built from Post. 2 +
  (CR) + the produced-ray lemma).  Euclid's diagram carries this silently;
* non-collinearity of `C` with `A, B`, which (CC) supplies as "off the line of centres" —
  Euclid never remarks that his triangle is a genuine triangle.
-/
theorem prop_I_1 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B : P} (hAB : A ≠ B) :
    ∃ C : P, ¬ Collinear A B C ∧ Equilateral A B C := by
  -- the two circles of the construction
  let K : Circle P := ⟨A, B, Ne.symm' hAB⟩       -- centre A, radius AB
  let K' : Circle P := ⟨B, A, hAB⟩               -- centre B, radius BA
  obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
  -- K' carries a point inside K: the point A itself (the centre of K)
  have hin : ∃ X : P, K'.Mem X ∧ K.Inside X :=
    ⟨A, segCong_refl B A, Or.inl rfl⟩
  -- K' carries a point outside K: produce AB beyond B [Post. 2], meet K' there [(CR)]
  obtain ⟨F, hF⟩ := ElemPlane.btw_extend hAB
  obtain ⟨G, hGray, hGB, hGmem⟩ :=
    ElemCircleRay.circle_ray (P := P) K' (Ne.symm' (ne₂₃_of_btw hF))
  have hABG : Btw A B G := btw_of_onRay_extend hF hGray hGB
  have hout : ∃ Y : P, K'.Mem Y ∧ K.Outside Y :=
    ⟨G, hGmem, B, hABG, segCong_refl A B⟩
  -- the circles cut one another [(CC); Fitzpatrick's additional postulate]
  obtain ⟨C, -, -, hCK, hCK', -, -, hCl, -, -, -⟩ :=
    ElemCircleCircle.circle_circle (P := P) K K' hAB hAl hBl hin hout
  refine ⟨C, ?_, ?_, ?_⟩
  · -- C is off the line AB, so ABC is a genuine triangle
    rintro ⟨m, hAm, hBm, hCm⟩
    exact hCl (ElemPlane.line_unique hAB hAm hBm hAl hBl ▸ hCm)
  · -- AB ≅ BC:  BC ≅ BA [Def. 1.15 at K'] gives AB ≅ BC by the notation convention
    exact segCong_flip_left (segCong_symm hCK')
  · -- BC ≅ CA:  BC ≅ BA ≅ AB ≅ AC ≅ CA [C.N. 1 chain, through Def. 1.15 at K]
    exact segCong_trans' hCK'
      (segCong_trans' (ElemPlane.segCong_rev B A)
        (segCong_trans' (segCong_symm hCK) (ElemPlane.segCong_rev A C)))

/--
**Proposition 1.2.**

> "To place a straight-line equal to a given straight-line at a given point (as an
> extremity)."

Given a point `A` and a straight-line `BC` (`B ≠ C`), there is a segment `AL` at `A`
(a genuine one: `L ≠ A`) with `AL ≅ BC`.

**Euclid's construction, followed with one deviation** (stage-E1 audit, F-7 — the earlier
"followed exactly" overstated it).  Euclid produces *both* `DA` beyond `A` (to `E`) and `DB`
beyond `B` (to `F`) [Post. 2], and takes `L` on the production `AE`; the proof below produces
only `DB` and applies (CR) to the ray `D→A` directly, so `Btw D A L` is **proved** rather than
read off a production.  That makes the formal proof more rigorous than the prose, not less;
the extra step is itemized in "What the formal proof adds" below.  Otherwise, step for step:
join `AB` [Post. 1]; construct the equilateral
triangle `DAB` on it [Prop. 1.1]; produce `DB` [Post. 2]; draw the circle with centre `B`
and radius `BC` [Post. 3], meeting the production at `G` [(CR)]; draw the circle with
centre `D` and radius `DG` [Post. 3], meeting the ray `DA` produced at `L` [(CR)]; then
`BC ≅ BG` and `DL ≅ DG` [Def. 1.15], and `DA ≅ DB`, so the remainder `AL` equals the
remainder `BG` [C.N. 3], and `AL ≅ BC` [C.N. 1].

**What the formal proof adds to the prose** (each step disclosed):
* the case `A = B` — Fitzpatrick's footnote: "this proposition admits of a number of
  different cases … Euclid invariably only considers one".  Here the degenerate case is
  discharged by taking `L := C`;
* `Btw D B G` — Euclid reads it off the diagram; here the produced-ray lemma
  (plane separation);
* **`Btw D A L` — the load-bearing tacit step, and the headline finding of this stage**
  (REPORT-E0 §0.1): that `L` falls *beyond* `A` needs the exclusivity of segment
  comparison, the Block B field `seg_asymm`.  The excluded cases: `L = A` would make
  `DA ≅ DG` against `DA < DG` (C.N. 5 in congruence form), and `Btw D L A` would make
  `DG < DA < DG` (`seg_asymm`).  Euclid's diagram carries this; no Common Notion he
  states covers it.
-/
theorem prop_I_2 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    (A : P) {B C : P} (hBC : B ≠ C) :
    ∃ L : P, L ≠ A ∧ SegCong A L B C := by
  by_cases hAB : A = B
  · -- degenerate case, not in Euclid (disclosed above): the segment BC itself works
    subst hAB
    exact ⟨C, Ne.symm' hBC, segCong_refl A C⟩
  -- the equilateral triangle DAB on AB [Prop. 1.1]
  obtain ⟨D, hncol, hE₁, hE₂⟩ := prop_I_1 hAB
  -- DA ≅ DB, from the triangle's sides [C.N. 1 and the notation convention]
  have hDADB : SegCong D A D B := by
    -- DA ≅ AD?  chain: D A ≅ A D ≅ ... ;  from  AB ≅ BD  and  BD ≅ DA:
    --   hE₁ : AB ≅ BC(triangle) — here: SegCong A B B D;  hE₂ : SegCong B D D A
    exact segCong_flip_right (segCong_symm hE₂)
  have hDB : D ≠ B := fun h => by
    obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
    exact hncol ⟨l, hAl, hBl, h ▸ hBl⟩
  have hDA : D ≠ A := fun h => by
    obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
    exact hncol ⟨l, hAl, hBl, h ▸ hAl⟩
  -- produce DB beyond B [Post. 2]
  obtain ⟨F, hF⟩ := ElemPlane.btw_extend hDB
  -- circle centre B, radius BC, meets the production at G [(CR)]
  let Kc : Circle P := ⟨B, C, Ne.symm' hBC⟩
  obtain ⟨G, hGray, hGB, hGmem⟩ :=
    ElemCircleRay.circle_ray (P := P) Kc (Ne.symm' (ne₂₃_of_btw hF))
  have hDBG : Btw D B G := btw_of_onRay_extend hF hGray hGB
  -- circle centre D, radius DG, meets the ray DA at L [(CR)]
  let Kg : Circle P := ⟨D, G, Ne.symm' (ne₁₃_of_btw hDBG)⟩
  obtain ⟨L, hLray, hLD, hLmem⟩ :=
    ElemCircleRay.circle_ray (P := P) Kg (Ne.symm' hDA)
  -- hLmem : DL ≅ DG
  -- DA < DG, witnessed by B [Def. 1.15 and the diagram]:
  have hlt : SegLt D A D G := ⟨B, hDBG, hDADB⟩
  -- THE TACIT STEP:  A lies between D and L
  have hDAL : Btw D A L := by
    rcases hLray with h | h | h | h
    · exact absurd h hLD                      -- L = D: excluded by (CR)'s Def. 1.15 clause
    · -- L = A:  then DA ≅ DG, against DA < DG  [C.N. 5, congruence form]
      exact absurd hlt (not_segLt_of_segCong (h ▸ hLmem))
    · -- Btw D L A:  then DG ≅ DL gives DG < DA, against DA < DG  [seg_asymm, BLOCK B]
      exact absurd hlt (fun hlt' => segLt_asymm hlt' ⟨L, h, segCong_symm hLmem⟩)
    · exact h
  -- C.N. 3:  from DL ≅ DG and DA ≅ DB, the remainder AL equals the remainder BG
  have hALBG : SegCong A L B G := ElemPlane.cn3_seg hDAL hDBG hDADB hLmem
  -- C.N. 1:  AL ≅ BG ≅ BC
  exact ⟨L, Ne.symm' (ne₂₃_of_btw hDAL), segCong_trans' hALBG hGmem⟩

/--
**Proposition 1.3.**

> "For two given unequal straight-lines, to cut off from the greater a straight-line equal
> to the lesser."

Given `AB` and a lesser straight-line `C₀C₁` (`C₀ ≠ C₁`, and `C₀C₁ < AB` in Euclid's sense
`SegLt` — "the lesser is equal to a part of the greater"), there is a point `E` **on the
segment** `AB` (`Btw A E B`; "cut off from `AB`") with `AE ≅ C₀C₁`.

**Euclid's proof, followed exactly**: place `AD ≅ C₀C₁` at `A` [Prop. 1.2]; draw the circle
with centre `A` and radius `AD` [Post. 3], meeting `AB` at `E` [(CR)]; then `AE ≅ AD`
[Def. 1.15] and `AE ≅ C₀C₁` [C.N. 1].

**What the formal proof adds**: that `E` falls strictly *inside* `AB` — Euclid's "cut off"
— comes from the `SegLt` hypothesis's witness `W` (`Btw A W B`, `AW ≅ C₀C₁`) and
**uniqueness of transfer on the ray** (`onRay_cong_unique`, i.e. ray trichotomy + C.N. 5):
`E` and `W` sit on the ray `AB` at congruent distances from `A`, so `E = W`.
-/
theorem prop_I_3 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C₀ C₁ : P} (hC : C₀ ≠ C₁) (hlt : SegLt C₀ C₁ A B) :
    ∃ E : P, Btw A E B ∧ SegCong A E C₀ C₁ := by
  obtain ⟨W, hW, hcW⟩ := hlt
  have hAB : A ≠ B := ne₁₃_of_btw hW
  -- place AD ≅ C₀C₁ at A [Prop. 1.2]
  obtain ⟨D, hDA, hAD⟩ := prop_I_2 A hC
  -- circle centre A radius AD meets the ray AB at E [(CR)]
  let K : Circle P := ⟨A, D, hDA⟩
  obtain ⟨E, hEray, hEA, hEmem⟩ := ElemCircleRay.circle_ray (P := P) K (Ne.symm' hAB)
  -- AE ≅ AW [C.N. 1 chain through AD ≅ C₀C₁ ≅ AW]
  have hEW : SegCong A E A W :=
    segCong_trans' hEmem (segCong_trans' hAD hcW)
  -- E = W by uniqueness of transfer on the ray [ray trichotomy + C.N. 5]
  have hEeqW : E = W :=
    onRay_cong_unique hAB hEray (onRay_of_btw_mid hW) hEA
      (Ne.symm' (ne₁₂_of_btw hW)) hEW
  exact ⟨E, hEeqW ▸ hW, segCong_trans' hEmem hAD⟩

/-!
## The headline: Hilbert III.1 as a theorem

The old track's `OrderedPlane.segment_construction` — segment transfer with uniqueness,
an *axiom* there, Block C — is derived here in full.  This is where doc 08 §6.5's
"strictly weaker base" claim is cashed: what is assumed instead is (CR), transfer's own
special case at the centre of a circle, and the Block B comparison field `seg_asymm`.
-/

/--
**Segment transfer (Hilbert III.1, existence) — a THEOREM.**

On the ray from `A` through `B` there is a point `X ≠ A` with `AX` equal to any given
straight-line `C₀C₁`.  Proof: place `AD ≅ C₀C₁` at `A` [Prop. 1.2], and swing the circle
with centre `A` through `D` around onto the ray [(CR)] — which is exactly Euclid's own
route in Prop. 1.3, without the "lesser than `AB`" hypothesis, since (CR) reaches any ray
point regardless of length.
-/
theorem segment_transfer [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C₀ C₁ : P} (hAB : A ≠ B) (hC : C₀ ≠ C₁) :
    ∃ X : P, OnRay A B X ∧ X ≠ A ∧ SegCong A X C₀ C₁ := by
  obtain ⟨D, hDA, hAD⟩ := prop_I_2 A hC
  obtain ⟨X, hXray, hXA, hXmem⟩ :=
    ElemCircleRay.circle_ray (P := P) (⟨A, D, hDA⟩ : Circle P) (Ne.symm' hAB)
  exact ⟨X, hXray, hXA, segCong_trans' hXmem hAD⟩

/--
**Segment transfer, uniqueness clause — a THEOREM, from C.N. 5.**

Two points of the ray `AB`, both ≠ `A`, with `AX ≅ AY`, coincide.  In the old track this
was the uniqueness clause of the `segment_construction` *axiom* (Block C, ours); here it is
`onRay_cong_unique` — ray trichotomy plus Euclid's own C.N. 5.  Uniqueness of transfer has
moved from Block C to Block A/B, as doc 08 §6.4 predicted.
-/
theorem segment_transfer_unique [ElemDim P] {A B X Y : P} (hAB : A ≠ B)
    (hX : OnRay A B X) (hXA : X ≠ A) (hY : OnRay A B Y) (hYA : Y ≠ A)
    (hc : SegCong A X A Y) : X = Y :=
  onRay_cong_unique hAB hX hY hXA hYA hc

/-!
## Propositions 1.4 and 1.5 (stage E1a)
-/

/--
**Proposition 1.4 (SAS).**

> "If two triangles have two sides equal to two sides, respectively, and have the angle(s)
> enclosed by the equal straight-lines equal, they will also have the base equal to the
> base, and the triangle will be equal to the triangle, and the remaining angles subtended
> by the equal sides will be equal to the corresponding remaining angles."

**This proposition is not proved; it is the `ElemSAS.sas` assumption, undisguised.**
Euclid proves it by superposition — applying triangle to triangle and reading equality off
coincidence via C.N. 4 — and superposition is not formalizable in this language (no group
of motions exists to "apply" anything); Fitzpatrick's footnote: "the application of one
figure to another should be counted as an additional postulate."  The full decision record,
Euclid's superposition argument as informal justification, and the C.N. 4 provenance are
in `ElemSAS`'s doc-comment (`Elements/Axioms.lean`).  Stated under Euclid's number so
later files cite `prop_I_4` exactly as Fitzpatrick's apparatus cites `[Prop. 1.4]`, and
so that its `#print axioms` guard covers the wiring.

**THE SELECTED PRIMARY FOR PROP. 1.4 IS `prop_I_4_figure`** (`Elements/Area.lean`), which
states all three of Euclid's conclusions, the middle one included.  *This* declaration is
the **family variant** without the figure-equality clause, and it is the one every consumer
below the area layer calls; it is retained because it is literally `ElemSAS.sas` and because
widening it would put `[ElemArea P]` into the signature of the most consumed theorem in the
development.

**DISCLOSED DEVIATION OF THIS DECLARATION (a narrowing, stated loudly).**  Euclid's
conclusion "the triangle will be equal to the triangle" (figure equality) is **absent
here**: this file sits below the area layer, where `FigEq` is not yet in scope.  It is not
absent from the repository — see `prop_I_4_figure`, which is this theorem plus one
application of C.N. 4 for figures, and which repairs audit finding **V3-CUR-001**.  Euclid
uses the clause at Prop. 1.6; the I.6 stage re-proves I.6 via angles (doc 08 §5.3), a
decision that stands independently of the repair.

**Why `[ElemDim P]`** (stage E1 audit, F-1).  The SAS field alone does not need it, but
without it this statement's assumption bundle is `[ElemPlane][ElemSAS]` — of which
`Model.dotPlane`, the one-point interpretation, is a **model** in which every angle is
congruent to every angle and every segment to every segment, and in which SAS's premises
are inhabited (`Model.dot_sas_premises_inhabited`).  I.4 would then hold for wholly
degenerate reasons.  `ElemDim` refutes that reading (`Model.dot_no_dim`) and is faithful:
Euclid's triangles live in a plane, and Def. 1.19's `¬ Collinear` side condition is only
meaningful given a non-degenerate supply of lines.  Adding a hypothesis is a
*strengthening* of the statement's premises, i.e. it claims strictly less.
-/
theorem prop_I_4 [ElemDim P] [ElemSAS P] {A B C D E F : P}
    (h₁ : ¬ Collinear A B C) (h₂ : ¬ Collinear D E F)
    (hAB : SegCong A B D E) (hAC : SegCong A C D F)
    (hA : AngCong B A C E D F) :
    SegCong B C E F ∧ AngCong A B C D E F ∧ AngCong A C B D F E :=
  ElemSAS.sas h₁ h₂ hAB hAC hA

/--
**Proposition 1.5, first clause (isosceles base angles).**

> "For isosceles triangles, the angles at the base are equal to one another …"

For a genuine triangle `ABC` with `AB ≅ AC`: `∠ABC ≅ ∠ACB`.

**Proved by Pappus' proof, not Euclid's** (Proclus, *in Eucl.* 250–251): apply SAS
[Prop. 1.4] to the correspondence `(A,B,C) ↔ (A,C,B)` — the triangle and its mirror
listing.  The premises are `AB ≅ AC` (given), `AC ≅ AB` (symmetry), and
`∠BAC ≅ ∠CAB`, which is the notation convention `angCong_rev`; the second conclusion of
SAS is the theorem.

**Why not Euclid's own proof** (disclosed): his route consumes two assumptions this base
does not have — (i) C.N. 3 *for angles in configuration form* ("the whole angle `ABG` …
within which `CBG` … the remainder `ABC`"), whose shape is reserved for the I.13 stage,
and (ii) arm-invariance of `AngCong` (the "common angle `FAG`" step; see
`prop_I_5_under_base`).  Pappus consumes neither.  The old track took the same route for
the same reason.  Note what Pappus exploits: our SAS field is stated on ordered vertex
triples, and nothing in it forbids a *mirror* correspondence — the same latitude Euclid's
own superposition takes silently at Prop. 1.8 ("silently allows a flip", doc 08 §5.3).

**Why `[ElemDim P]`**: exactly as for `prop_I_4` above — see that doc-comment and
`Model.dotPlane`.  Not consumed by the proof; carried so that the statement is not
satisfiable by the one-point interpretation, in which `AngCong` is all-`True`.
-/
theorem prop_I_5 [ElemDim P] [ElemSAS P] {A B C : P}
    (hnc : ¬ Collinear A B C) (h : SegCong A B A C) :
    AngCong A B C A C B :=
  (ElemSAS.sas hnc (fun hc => hnc hc.perm₂₃) h (segCong_symm h)
    (ElemPlane.angCong_rev B A C)).2.1

/--
**Proposition 1.5, second clause (angles under the base) — from an explicit
arm-invariance hypothesis.**

> "… and if the equal sides are produced then the angles under the base will be equal to
> one another."

With `AB` produced beyond `B` to `D` and `AC` beyond `C` to `E`: `∠DBC ≅ ∠ECB` (Euclid
writes `∠CBD ≅ ∠BCE`; vertices are the middle letters).

**The named-hypothesis protocol (lesson L5), applied.**  This clause is **not provable
from the current base**: Euclid's proof takes `F` "at random" on `BD`, silently names
the angle `∠FAG` "common" to `∠FAC` and `∠GAB`, and at the end silently identifies
`∠FBC` with `∠CBD` — every one of these steps moves a defining point along an arm of an
angle, i.e. consumes **arm-invariance of `AngCong`**, which Euclid never states and the
base does not contain (DESIGN.md §5.3 predicted exactly this: "expected to be forced by
the SAS applications", as the old track's stage L1 found for its `angle_ray_invariant`).
Per the protocol, the missing assumption is NOT added as a field here; it is isolated as
the explicit hypothesis `arm`, this theorem proves it **sufficient**, and the necessity
argument and the handover (its final form belongs to the stage that sees all its
consumers: I.5, I.7, I.8) are in REPORT-E1a.

**The proof is otherwise Euclid's own**, with his tacit steps named: `F` is placed on the
ray `A→B` with `AF ≅ AE` [`segment_transfer`, so this clause — unlike the first —
consumes (CR)+(CC)]; that `F` falls *beyond* `B` is the comparison `AB < AE ≅ AF`
[C.N. 5 + `seg_asymm`, the same pattern as Prop. 1.2's tacit step]; his `G` is our `E`
itself (his "cut off `AG ≅ AF` from the greater `AE`" becomes transfer of `AE` to the
other side, avoiding a case split his diagram hides); SAS on `AFC ↔ AEB`; `BF ≅ CE`
[C.N. 3]; SAS on `FBC ↔ ECB`; and that `D` and `F` name the same angle at `B` is
`onRay_of_btw_of_btw` [plane separation — the first consumer of `two_sides`] plus `arm`.
-/
theorem prop_I_5_under_base [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P]
    {A B C D E : P} (hnc : ¬ Collinear A B C) (hbc : SegCong A B A C)
    (hD : Btw A B D) (hE : Btw A C E) :
    AngCong D B C E C B := by
  -- arm-invariance: a FIELD since stage E2 (`ElemAngleArm`), no longer a named hypothesis.
  -- Bound locally under its old name so that Euclid's proof below is unchanged.
  have arm : ∀ {V X Y X' : P}, OnRay V X X' → X' ≠ V → AngCong X V Y X' V Y :=
    fun h hne => ElemAngleArm.arm h hne
  have hAB : A ≠ B := ne₁₂_of_btw hD
  have hAC : A ≠ C := ne₁₂_of_btw hE
  have hAE : A ≠ E := ne₁₃_of_btw hE
  -- the two lines of the figure, and the off-line facts Euclid's diagram carries
  obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
  obtain ⟨m, hAm, hCm⟩ := ElemPlane.post_1 hAC
  have hCl : ¬ On C l := fun h => hnc ⟨l, hAl, hBl, h⟩
  have hBm : ¬ On B m := fun h => hnc ⟨m, hAm, h, hCm⟩
  have hEm : On E m := on₃_of_btw hE hAm hCm
  -- AB < AE, witnessed by C  [Def. of SegLt; Euclid: AE is "the greater"]
  have hltE : SegLt A B A E := ⟨C, hE, hbc⟩
  -- place F on the ray A→B with AF ≅ AE  [Props. 1.1–1.2 + (CR), i.e. segment_transfer]
  obtain ⟨F, hFray, hFA, hFcong⟩ := segment_transfer (P := P) hAB hAE
  -- F falls BEYOND B — Euclid reads this off the diagram; formally it is the comparison
  -- AB < AE ≅ AF, by the same C.N. 5 / seg_asymm pattern as Prop. 1.2's tacit step:
  have hABF : Btw A B F := by
    rcases hFray with h | h | h | h
    · exact absurd h hFA
    · -- F = B: then AB ≅ AE against AB < AE  [C.N. 5, congruence form]
      exact absurd hltE (not_segLt_of_segCong (h ▸ hFcong))
    · -- Btw A F B: then AE ≅ AF sits within AB, i.e. AE < AB against AB < AE  [seg_asymm]
      exact absurd hltE fun hlt' => segLt_asymm hlt' ⟨F, h, segCong_symm hFcong⟩
    · exact h
  have hFl : On F l := on₃_of_btw hABF hAl hBl
  -- Euclid's G is our E itself; Btw A C E and AF ≅ AG(=AE) hold by construction.
  -- SAS #1 on AFC ↔ AEB.  The "common angle FAG" is arm-invariance, twice:
  have harm₁ : AngCong B A C F A C := arm hFray hFA
  have harm₂ : AngCong C A B E A B := arm (onRay_of_btw hE) (Ne.symm' hAE)
  have hFAC_EAB : AngCong F A C E A B :=
    angCong_trans' (angCong_symm harm₁)
      (angCong_trans' (ElemPlane.angCong_rev B A C) harm₂)
  have hncAFC : ¬ Collinear A F C :=
    not_collinear_of_off_line (ne₁₃_of_btw hABF) hAl hFl hCl
  have hncAEB : ¬ Collinear A E B :=
    not_collinear_of_off_line hAE hAm hEm hBm
  obtain ⟨hFC_EB, hAFC_AEB, -⟩ :=
    ElemSAS.sas hncAFC hncAEB hFcong (segCong_symm hbc) hFAC_EAB
  -- C.N. 3: the remainder BF equals the remainder CE
  have hBF_CE : SegCong B F C E := ElemPlane.cn3_seg hABF hE hbc hFcong
  -- SAS #2 on FBC ↔ ECB.  ∠BFC ≅ ∠CEB from SAS #1's ∠AFC ≅ ∠AEB, moving A inward
  -- along each arm  [arm-invariance again, twice]:
  have harm₃ : AngCong A F C B F C :=
    arm (onRay_of_btw_mid (ElemPlane.btw_symm hABF)) (ne₂₃_of_btw hABF)
  have harm₄ : AngCong A E B C E B :=
    arm (onRay_of_btw_mid (ElemPlane.btw_symm hE)) (ne₂₃_of_btw hE)
  have hBFC_CEB : AngCong B F C C E B :=
    angCong_trans' (angCong_symm harm₃) (angCong_trans' hAFC_AEB harm₄)
  have hncFBC : ¬ Collinear F B C :=
    not_collinear_of_off_line (Ne.symm' (ne₂₃_of_btw hABF)) hFl hBl hCl
  have hncECB : ¬ Collinear E C B :=
    not_collinear_of_off_line (Ne.symm' (ne₂₃_of_btw hE)) hEm hCm hBm
  obtain ⟨-, hFBC_ECB, -⟩ :=
    ElemSAS.sas hncFBC hncECB
      (segCong_flip_left (segCong_flip_right hBF_CE)) hFC_EB hBFC_CEB
  -- D and F name the same angle at B: both lie beyond B on AB produced, hence on one
  -- ray from B  [onRay_of_btw_of_btw — plane separation, `two_sides`'s first consumer]
  have harm₅ : AngCong F B C D B C :=
    arm (onRay_of_btw_of_btw hABF hD) (Ne.symm' (ne₂₃_of_btw hD))
  exact angCong_trans' (angCong_symm harm₅) hFBC_ECB

/--
**Proposition 1.5, complete** — the canonical I.5 of this development.

> "For isosceles triangles, the angles at the base are equal to one another, and if the
> equal sides are produced then the angles under the base will be equal to one another."

Both of Euclid's clauses, in one statement, on Euclid's own data: a genuine triangle `ABC`
with `AB ≅ AC`.  The first conjunct is the base-angle equality `∠ABC ≅ ∠ACB`; the second is
the under-base clause, quantified over *every* production of the equal sides — `AB` beyond
`B` to any `D` and `AC` beyond `C` to any `E` — because Euclid's "if the equal sides are
produced" names no particular pair of points.

**Composed, not reproved.**  The proof is `⟨prop_I_5 …, prop_I_5_under_base …⟩`: the two
existing proofs of this file, paired.  No geometry is added here, and neither component is
touched — `prop_I_5` remains the minimal-context base-angle theorem (`[ElemDim] [ElemSAS]`
only), which is what its consumers throughout Book I use, and `prop_I_5_under_base` remains
the separately consumable second clause.  This declaration's instance context is exactly the
union of theirs: the produced-side clause is what costs `[ElemCircleRay]` and
`[ElemCircleCircle]` (Euclid's cut-off step, Prop. 1.3) and `[ElemAngleArm]` (his tacit
arm-invariance step), which is precisely why the two clauses are proved apart and only
*stated* together here.

The pattern is the one `prop_I_4_figure` (`Elements/Area.lean`) sets for Prop. 1.4: the
proposition's full statement is assembled above the clause whose interface it costs, and the
most-consumed narrow theorem keeps its narrow signature.
-/
theorem prop_I_5_full [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] {A B C : P}
    (hnc : ¬ Collinear A B C) (h : SegCong A B A C) :
    AngCong A B C A C B ∧ ∀ {D E : P}, Btw A B D → Btw A C E → AngCong D B C E C B :=
  ⟨prop_I_5 hnc h, fun hD hE => prop_I_5_under_base hnc h hD hE⟩

/-!
## Proposition 1.6 (stage E1b2)
-/

/--
AUXILIARY for Prop. 1.6 — **Euclid's absurdity, in angle form.**

Configuration: a genuine triangle `ABC` with `∠ABC ≅ ∠ACB`, and a point `D` cut off on the
side `BA` (`Btw B D A`) with `BD ≅ AC`.  Then a contradiction follows.

**Euclid's own step, with his area clause replaced.**  Euclid applies Prop. 1.4 to the
triangles `DBC` and `ACB` and concludes "the triangle `DBC` will be equal to the triangle
`ACB`, the lesser to the greater; the very notion is absurd [C.N. 5]" — an appeal to
**figure equality**.  The development *does* now have that primitive — `ElemArea.FigEq`
(the `ElemArea` class of `Elements/Axioms.lean`), arriving with the I.35 block — but it is
not available
*here*: this file sits below the area layer, and `prop_I_4` does not conclude the area
clause anyway (`ElemSAS`'s disclosed narrowing, which is still in force; see
`Elements/Axioms.lean` at the `sas` field and audit finding A-P0-01).  The route taken here
is the
angle route, which uses the *third* conclusion of SAS instead of the area clause:
`∠BCD ≅ ∠CBA ≅ ∠ABC ≅ ∠ACB`, so the *part* `∠BCD` equals the *whole* `∠BCA` — and `D` is
interior to `∠BCA` because it lies on the base `AB` (`interiorAngle_of_btw`).  That is
C.N. 5 for angles, in exactly the same "whole greater than the part" sense in which Euclid
uses it; it is taken here as the named hypothesis `cn5_ang`, not as a field.
-/
theorem prop_I_6_cut_absurd [ElemDim P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P]
    {A B C D : P} (hnc : ¬ Collinear A B C) (hang : AngCong A B C A C B)
    (hD : Btw B D A) (hDcong : SegCong B D A C) : False := by
  -- both were named hypotheses before stage E2; they are fields now (see their classes)
  have arm : ∀ {V X Y X' : P}, OnRay V X X' → X' ≠ V → AngCong X V Y X' V Y :=
    fun h hne => ElemAngleArm.arm h hne
  have cn5_ang : ∀ {X Y Z : P}, ¬ AngLt X Y Z X Y Z := fun hlt => ElemAngleCN5.cn5_ang hlt
  have hADB : Btw A D B := ElemPlane.btw_symm hD
  have hDB : D ≠ B := Ne.symm' (ne₁₂_of_btw hD)
  -- `D` is on the ray `B→A`, so `∠DBC` is `∠ABC` [arm-invariance], hence `≅ ∠ACB`
  have harm : AngCong A B C D B C := arm (onRay_of_btw_mid hD) hDB
  have hDBC : AngCong D B C A C B := angCong_trans' (angCong_symm harm) hang
  have hncBDC : ¬ Collinear B D C := fun ⟨l, hBl, hDl, hCl⟩ =>
    hnc ⟨l, on₃_of_btw hD hBl hDl, hBl, hCl⟩
  have hncCAB : ¬ Collinear C A B := fun ⟨l, hCl, hAl, hBl⟩ => hnc ⟨l, hAl, hBl, hCl⟩
  -- SAS on `DBC ↔ ACB`: `BD ≅ CA`, `BC ≅ CB`, `∠DBC ≅ ∠ACB`  [Prop. 1.4]
  obtain ⟨-, -, hBCD⟩ :=
    ElemSAS.sas hncBDC hncCAB (segCong_flip_right hDcong) (ElemPlane.segCong_rev B C) hDBC
  -- `∠BCD ≅ ∠CBA ≅ ∠ABC ≅ ∠ACB ≅ ∠BCA`  [C.N. 1 chain]
  have hCBA : AngCong C B A A C B :=
    ElemPlane.angCong_trans (ElemPlane.angCong_rev A B C) hang
  have hkey : AngCong B C A B C D :=
    angCong_symm (angCong_trans' (angCong_trans' hBCD hCBA) (ElemPlane.angCong_rev A C B))
  -- the part equals the whole: `D` is interior to `∠BCA`  [C.N. 5 for angles]
  exact cn5_ang ⟨D, interiorAngle_of_btw hnc hADB, hkey⟩

/--
**Proposition 1.6 (the converse of Prop. 1.5).**

> "If a triangle has two angles equal to one another then the sides subtending the equal
> angles will also be equal to one another."

For a genuine triangle `ABC` with `∠ABC ≅ ∠ACB`: `AB ≅ AC`.

**Euclid's proof, followed**: if `AB` is unequal to `AC`, one is greater; cut off `DB` equal
to the lesser from the greater [Prop. 1.3] and join `DC` [Post. 1]; then `DB ≅ AC`,
`BC` common, `∠DBC ≅ ∠ACB`, so by Prop. 1.4 the triangles are equal — the lesser to the
greater, which is absurd [C.N. 5].  Hence `AB` is not unequal to `AC`; thus equal.
(Fitzpatrick's own footnote flags the last inference as an unstated common notion: "if two
quantities are not unequal then they must be equal".  Here it is Lean's classical
`by_contra`, which is why the proof is by contradiction rather than by trichotomy.)

**What the formal proof adds** (each step disclosed):
* the absurdity is reached through **angles, not areas** — see `prop_I_6_cut_absurd`;
* Euclid's "one of them is greater" is *not* a trichotomy appeal here.  Instead both cuts
  are made at once — `D` on the ray `B→A` with `BD ≅ AC`, and `E` on the ray `C→A` with
  `CE ≅ AB` [`segment_transfer`] — and the position of each is settled by ray trichotomy.
  The four surviving combinations are: the cut lands on the opposite vertex (giving the
  conclusion outright), it falls inside (Euclid's case, twice, by the `B ↔ C` mirror), or
  **both** fall outside — which says `AB < AC` and `AC < AB` at once and is killed by
  `seg_asymm` [Block B].  This replaces Euclid's unargued "let `AB` be the greater";
* `arm` (arm-invariance of `AngCong`, already isolated at `prop_I_5_under_base`) and
  `cn5_ang` (C.N. 5 for angles: no angle is less than itself — the diagonal of the reserved
  angle-comparison-exclusivity candidate in `Elements/Axioms.lean`, whose first consumer
  the gap ledger predicted to be exactly I.6/I.7, and the prediction held at proposition
  level).  These were isolated as **named hypotheses** at stages E1a/E1b2 per the lesson-L5
  protocol, and this bullet used to say they were "**not** added as fields".  They were:
  both became fields at stage E2 (`ElemAngleArm.arm`, `ElemAngleCN5`), which is why the
  signature below carries `[ElemAngleArm P] [ElemAngleCN5 P]` — as this file's own status
  table already records.
-/
theorem prop_I_6 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P]
    {A B C : P} (hnc : ¬ Collinear A B C) (hang : AngCong A B C A C B) :
    SegCong A B A C := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hncACB : ¬ Collinear A C B := fun hc => hnc hc.perm₂₃
  by_contra hne
  -- cut `BD ≅ AC` off `BA`, and `CE ≅ AB` off `CA`  [Prop. 1.3, as `segment_transfer`]
  obtain ⟨D, hDray, hDB, hDcong⟩ := segment_transfer (P := P) (Ne.symm' hAB) hAC
  obtain ⟨E, hEray, hEC, hEcong⟩ := segment_transfer (P := P) (Ne.symm' hAC) hAB
  rcases hDray with h | h | h | h
  · exact hDB h
  · -- `D = A`: then `BA ≅ AC`, the conclusion
    subst h; exact hne (segCong_flip_left hDcong)
  · -- Euclid's case: `D` falls inside `BA`
    exact prop_I_6_cut_absurd hnc hang h hDcong
  · rcases hEray with h' | h' | h' | h'
    · exact hEC h'
    · subst h'; exact hne (segCong_flip_right (segCong_symm hEcong))
    · -- Euclid's case again, mirrored in `B ↔ C`
      exact prop_I_6_cut_absurd hncACB (angCong_symm hang) h' hEcong
    · -- both cuts fall outside: `AB < AC` and `AC < AB`  [seg_asymm, BLOCK B]
      exact segLt_asymm ⟨A, h', segCong_flip_right hDcong⟩ ⟨A, h, segCong_flip_right hEcong⟩

/-! ## Audit

Every headline theorem depends on at most Lean's own three axioms.  **Guard scope, per
lesson L4**: this guards against `axiom` and `sorry` reaching these theorems, **not**
against class inconsistency — `#print axioms` cannot detect an inconsistent class (the
sibling track's historical `False` proof reported "does not depend on any axioms").  The
semantic guard is the model file. -/

/-- info: 'Elements.prop_I_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_1

/-- info: 'Elements.prop_I_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_2

/-- info: 'Elements.prop_I_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_3

/-- info: 'Elements.segment_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segment_transfer

/-- info: 'Elements.segment_transfer_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segment_transfer_unique

/-- info: 'Elements.prop_I_4' does not depend on any axioms -/
#guard_msgs in
#print axioms prop_I_4

/-- info: 'Elements.prop_I_5' does not depend on any axioms -/
#guard_msgs in
#print axioms prop_I_5

/-- info: 'Elements.prop_I_5_under_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_5_under_base

/-- info: 'Elements.prop_I_5_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_5_full

/-- info: 'Elements.prop_I_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_6

end Elements
