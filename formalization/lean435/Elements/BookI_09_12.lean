module

public import Elements.BookI
public import Elements.BookI_Equidist
public import Elements.BookI_08_sss

@[expose] public section


/-!
# Book I, Propositions 9–12: the four constructions

Stage E5.  Euclid's bisection and perpendicular constructions:

* `prop_I_9`  — to cut a given rectilinear angle in half (the selected primary, with Euclid's
  interiority clause; `prop_I_9_apex` is the family variant carrying his own witness without
  it — added at stage V4, see the interiority note below);
* `prop_I_10` — to cut a given finite straight-line in half;
* `prop_I_11` — to erect a straight-line at right-angles to a given straight-line, from a
  given point **on** it;
* `prop_I_12` — **not in this file.**  It was proved one stage later, at E9
  (`Elements/BookI_12_22_23.lean`), by a construction other than Euclid's.  The stage-E5
  diagnosis of what blocked *Euclid's* route is in "What is not in this file" below; it was
  correct and is not retracted.

All three propositions that are here are constructions, so all three consume the two
continuity classes `[ElemCircleRay P]` and `[ElemCircleCircle P]` — visibly, in their
signatures.  Nothing here carries `[ElemParallel P]` (the Post.-5 neutrality invariant), and
nothing here carries `[ElemAngles P]`: **crossbar is not consumed** — see the liveness
finding below.  I.9 and I.10 carry `[ElemAngleCN5 P]` from stage V4 onwards; see the note on
the named hypotheses immediately below for what it bought.

## The named hypotheses (lesson-L5 protocol: NOT fields, NOT axioms)

Euclid proves all four of I.9–I.12 by **I.8 (SSS)**, which this development does not yet
have.  It is therefore taken as the explicit hypothesis `SSSHyp` below and threaded through
every proposition that needs it; a later stage discharges it once I.8 is proved.  No
`axiom` command is used anywhere, and no field is added to `Elements/Axioms.lean`.

A **second** named hypothesis, `EquidistOffLineHyp`, was forced by I.9 and I.10 and was a
finding of this stage.  **It is gone as of stage V4** (work stream WS-E2): the two
declarations that applied it now call the unconditional `equidist_off_line`
(`Elements/BookI_Equidist.lean`, which this file imports), and its declaration has moved
there.  `[ElemAngleCN5 P]` on I.9 and I.10 is what it cost.  `prop_I_11` needed neither it
nor any plane-separation reasoning then, and needs no `[ElemAngleCN5 P]` now; it consumes
only `SSSHyp`.

## What is not in this file, and why (no `sorry`, no weakening in silence)

**Scope.**  Every item below is a statement about *this file at stage E5*, not about the
repository.  Where the repository has since moved, the move is stated first and the stage-E5
diagnosis is kept underneath it, marked as such.

**Prop. 1.12 — not in this file; PROVED at stage E9.**  `prop_I_12`
(`Elements/BookI_12_22_23.lean`) states and proves Euclid's proposition.  It does not
take Euclid's route, and it does not use the continuity assumption the diagnosis below
refuses: it uses the **reflection** construction — the circles centred at two points of `l`
and passing through `C` cut one another [(CC), certified by `two_circles_cut`,
`two_circles_cut`, `Elements/BookI_12_22_23.lean`] in two points on opposite sides of `l`, so `CD` crosses
`l` at `H`, and `equidist_along_line` with `right_at_foot` finish (both in that file).  The
price is the triangle inequality, threaded as `TriIneqHyp` — machinery that did not
exist at stage E5 and could not have been used here.

*The stage-E5 diagnosis, kept, and NOT retracted — `prop_I_12`'s own doc-comment says the
refusal it records still stands.*  Euclid drops the perpendicular from `C` to the given infinite
straight-line by drawing the circle with centre `C` through a point `D` taken on the far
side of the line, and taking the two points where **that circle cuts the line**.  The line
does not pass through the circle's centre, so this is *general line–circle continuity* —
which this base deliberately does not have (`DESIGN.md` §5.6 defers it to Book III, "do not
add before III.1 demands it"), and which neither (CR) nor (CC) supplies: (CR) is the ray
*from the circle's own centre*, and (CC) is circle-against-circle.  I.12 additionally
consumes I.10.  Stating it here would have meant either a new continuity assumption with a
single consumer or a hypothesis so large it would be the proposition itself; both are
refused.  Recorded for the stage that brings Book III's continuity field.

*One clause of that diagnosis did not hold up: the closing prediction.*  The proposition did
not wait for Book III's continuity field, and does not need it.  What the diagnosis got right
is what it argued — that **Euclid's** construction is unavailable on this base, and that a
single-consumer continuity assumption was not worth adding.  What it got wrong is only the
inference that the proposition was therefore out of reach.  Nothing in the argument above is
withdrawn.

**Prop. 1.9's interiority clause — the stage-E5 narrowing, REPAIRED at stage V4.**

*The stage-E5 position, kept and not retracted, because its diagnosis was correct about the
route it was diagnosing.*  Euclid's `AF` *bisects* `∠BAC`, i.e. his `F` lies **inside** the
angle; `prop_I_9_apex` below concludes only `∠BAF ≅ ∠FAC` (with `F ≠ A`).  The missing clause
is `InteriorAngle B A C F`, and it is missing from *that* theorem for a structural reason:
`prop_I_1` returns *some* apex of the equilateral triangle with no control over which side of
the base it falls on, and side-controlled construction is the open question `DESIGN.md` §8.4
leaves to the I.22 stage.  Without it the *external* bisector satisfies the conclusion too.

*What stage V4 changed* (audit finding **V3-CUR-002** / action item **V4-P0-02**).  The
inference from that diagnosis — that the proposition's interiority was therefore out of reach
here — does not hold, and `prop_I_9` below now carries the clause.  The apex is not the only
witness of Euclid's bisecting ray: the point in which his `AF` crosses `BE` is one too, and
(CC) hands *that* point back directly (`exists_equidist_between`), strictly between `B` and
`E`, whence `interiorAngle_of_btw` gives the interiority outright.  The apex-side-control
question of §8.4 is untouched by this and remains open; what is withdrawn is only the
conclusion that Prop. 1.9 had to wait for it.  `prop_I_9_apex` is retained as the family
variant, because it produces **Euclid's own witness**, the apex of the equilateral triangle.
*(Until WS-E2 it also had a strictly narrower class footprint — no `[ElemSAS P]`.  It does
not any more: discharging `EquidistOffLineHyp` through `equidist_off_line` gives it
`[ElemSAS P]` and `[ElemAngleCN5 P]`, so the two now have the same footprint and the witness
is the whole of the reason to keep it.)*
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## The named hypotheses

**[V6, WS-B1.]**  `SSSHyp` and its discharge witness `sssHyp_neutral` moved to
`Elements/BookI_08_sss.lean` (imported above) so that every proposition below can apply the
witness directly instead of taking `sss` as a parameter; see that file's header for why the
move was necessary (not merely tidying) and `docs/PLAN-V6.md` WS-B1. -/

/-! ### `EquidistOffLineHyp` — declared at stage E5 here, MOVED and DISCHARGED at stage V4

The second named hypothesis of this file, `EquidistOffLineHyp`, is **no longer a hypothesis
of anything in this file**.  Its declaration now lives in `Elements/BookI_Equidist.lean`
(§0), which this file imports, and which proves the geometric content outright as
`equidist_off_line`.  The two declarations below that ever *applied* the hypothesis —
`exists_equidist_between` and `prop_I_9_aux` — call that theorem directly, discharging its
four non-degeneracy side conditions from the local configuration (the equilateral triangle's
two apexes are off the line that carries the two base points, so all four `≠` facts are
one-liners).

The stage-E5 diagnosis in the moved doc-comment is kept there and is not retracted: what it
got right is that no route to the hypothesis was available *at stage E5*; what does not hold
is the inference that the two propositions therefore had to carry it.  Nothing here consumes
`SegNondegHyp` either.  See `docs/WS-E2-REPORT.md`. -/

/-! ## An auxiliary: Prop. 1.1 with **both** apexes -/

/--
AUXILIARY — **Prop. 1.1, keeping both intersection points.**

`prop_I_1` returns one apex of the equilateral triangle on `AB`; (CC) in fact produces two,
on opposite sides of the line of centres, together with the point `M` in which their join
crosses that line.  Both are needed below: I.9 needs *a choice* of apex distinct from a
given point (Euclid's "on the opposite side to `A`", which `prop_I_1` cannot express), and
I.10 needs the crossing point `M` itself.

The proof is `prop_I_1`'s, verbatim except that nothing is discarded: the inside point is
the centre `A` of the other circle, the outside point is a point of the second circle beyond
`B` on the production of `AB` [Post. 2 + (CR)].
-/
theorem exists_apex_pair [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B : P} (hAB : A ≠ B) {l : Line P} (hAl : On A l) (hBl : On B l) :
    ∃ C D M : P, C ≠ D ∧ ¬ On C l ∧ ¬ On D l ∧ On M l ∧ Btw C M D ∧
      SegCong A C A B ∧ SegCong B C B A ∧ SegCong A D A B ∧ SegCong B D B A := by
  let K : Circle P := ⟨A, B, Ne.symm' hAB⟩       -- centre A, radius AB
  let K' : Circle P := ⟨B, A, hAB⟩               -- centre B, radius BA
  have hin : ∃ X : P, K'.Mem X ∧ K.Inside X :=
    ⟨A, segCong_refl B A, Or.inl rfl⟩
  obtain ⟨F, hF⟩ := ElemPlane.btw_extend hAB
  obtain ⟨G, hGray, hGB, hGmem⟩ :=
    ElemCircleRay.circle_ray (P := P) K' (Ne.symm' (ne₂₃_of_btw hF))
  have hABG : Btw A B G := btw_of_onRay_extend hF hGray hGB
  have hout : ∃ Y : P, K'.Mem Y ∧ K.Outside Y :=
    ⟨G, hGmem, B, hABG, segCong_refl A B⟩
  obtain ⟨C, D, M, hCK, hCK', hDK, hDK', hCl, hDl, hMl, hCMD⟩ :=
    ElemCircleCircle.circle_circle (P := P) K K' hAB hAl hBl hin hout
  exact ⟨C, D, M, ne₁₃_of_btw hCMD, hCl, hDl, hMl, hCMD, hCK, hCK', hDK, hDK'⟩

/--
**`EquidistOffLineHyp` and `SegNondegHyp` are EQUIVALENT.**

`Elements/BookI_Equidist.lean` proves one direction (`equidistOffLineHyp`: the degeneracy
convention implies the hypothesis).  This is the converse, and it settles what the *residue*
of `EquidistOffLineHyp` is after `equidist_off_line` has taken away its geometric content:
**exactly `SegNondegHyp`, and nothing else.**

Proof.  Let `SegCong O O O T` with `O ≠ T`.  The equilateral triangle on `OT` has an apex
`C` off the straight-line `OT` [(CC), `exists_apex_pair`], and `C` is equally distant from
`O` and from `T` [Def. 1.15 at the two circles, C.N. 1].  So `O` and `C` are two distinct
points each equally distant from `O` and `T` — the hypothesis's own premises, the first pair
being the degenerate one — and it concludes `¬ Collinear O C O`, which Post. 1 refutes.

**Consequence, and it is a disclosure matter**: `EquidistOffLineHyp` is derivable on this
base **if and only if** `SegNondegHyp` is.  The development no longer depends on either
question — nothing applies the hypothesis any more — but the "not derivable as stated"
claim in `docs/REPORT-E18.md` §3.2 stands or falls exactly with the corresponding claim
about `SegNondegHyp`, and that argument is disputed (`docs/WS-E3-FEASIBILITY.md` §1.5:
`Circle.Mem` is defined *from* `SegCong`, so the proposed countermodel does not satisfy
`ElemCircleCircle`).  See `docs/WS-E2-REPORT.md` §5.
-/
theorem segNondegHyp_of_equidistOffLineHyp [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    (bis : EquidistOffLineHyp P) : SegNondegHyp P := by
  intro O T hOT
  by_contra hne
  obtain ⟨l, hOl, hTl⟩ := ElemPlane.post_1 hne
  obtain ⟨C, D, M, hCD, hCl, hDl, hMl, hCMD, hOC, hTC, hOD, hTD⟩ :=
    exists_apex_pair hne hOl hTl
  -- the apex is equally distant from `O` and from `T`  [C.N. 1 chains through Def. 1.15]
  have hCOCT : SegCong C O C T :=
    segCong_trans' (ElemPlane.segCong_rev C O)
      (segCong_trans' hOC
        (segCong_trans' (ElemPlane.segCong_rev O T)
          (segCong_trans' (segCong_symm hTC) (ElemPlane.segCong_rev T C))))
  have hOCne : O ≠ C := fun h => hCl (h ▸ hOl)
  obtain ⟨m, hOm, hCm⟩ := ElemPlane.post_1 hOCne
  exact bis hOCne hne hOT hCOCT ⟨m, hOm, hCm, hOm⟩

/-! ## An auxiliary: the equidistant point strictly inside a given straight-line

This is the whole substance of Prop. 1.10, factored out of it so that Prop. 1.9 can use it
too.  **No proposition edge is created by the factoring**: `prop_I_9` and `prop_I_10` below
each call this theorem, and neither calls the other.  The argument is the one stage E5 wrote
inside `prop_I_10`, moved verbatim; `prop_I_10` is now its one-line corollary. -/

/--
AUXILIARY.  **A point strictly inside `AB`, equally distant from `A` and from `B`.**

For `A ≠ B` there is `M` with `Btw A M B` and `MA ≅ MB`.

The construction is (CC)'s, not Euclid's: the two apexes `C`, `D` of the equilateral triangle
on `AB` lie on opposite sides of the line `AB`, and `exists_apex_pair` hands back the point
`M` of that line with `Btw C M D`.  The rest is Euclid's own argument at Prop. 1.10:

* `CA ≅ CB` and `DA ≅ DB` [Def. 1.15 at the two circles, C.N. 1];
* `∠ACD ≅ ∠BCD` [Prop. 1.8 — the named hypothesis `sss`], hence `∠ACM ≅ ∠BCM`
  [arm-invariance: `M` is on the ray `C→D`];
* `AM ≅ BM` [Prop. 1.4, SAS: `CA ≅ CB`, `CM` common, and the equal included angles];
* `M` is strictly inside `AB`: it is neither `A` nor `B` (`equidist_off_line` — `A` and `B`
  are off the straight-line `CD`), and of the three positions left by order-trichotomy the
  two outside ones make `MA ≅ MB` contradict C.N. 5.

*Stage V4 (WS-E2)*: this step used to be the named hypothesis `bis : EquidistOffLineHyp P`.
It is now `equidist_off_line` (`Elements/BookI_Equidist.lean`), whose four non-degeneracy
side conditions `C ≠ A`, `C ≠ B`, `D ≠ A`, `D ≠ B` are immediate here — `C` and `D` are the
two apexes, off `l`, and `A`, `B` are on `l`.  At stage V4 the price was a declaration-level
dependence on Props. 1.13/1.14, disclosed in the V4-P1-06 forward-edge ledger as the
canonical forward pairs I.9 → I.14 and I.10 → I.14.

**REPAIRED at V6/WS-C** (`docs/PLAN-V6.md` §Phase O2, item C.1): `equidist_off_line`'s one
site that used to call `Elements.prop_I_14` (`equidist_between_absurd`,
`Elements/BookI_Equidist.lean` §1) is rebased onto the public
`EuclidOrderI8.equidist_between_absurd`, an independent reproof carrying no numbered
dependency ≥ I.9.  This auxiliary, and both `prop_I_9` and `prop_I_10` below, therefore no
longer reach I.14; `tools/forward-edges.ledger` no longer carries either pair.
-/
theorem exists_equidist_between [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B : P} (hAB : A ≠ B) :
    ∃ M : P, Btw A M B ∧ SegCong M A M B := by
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
  -- SSS on `CAD ↔ CBD`  [Prop. 1.8, pending]
  have hCAD : ¬ Collinear C A D := fun h => hCDA h.perm₂₃
  have hCBD : ¬ Collinear C B D := fun h => hCDB h.perm₂₃
  have hADBD : SegCong A D B D := segCong_flip_right (segCong_flip_left hDADB)
  have hsss : AngCong A C D B C D :=
    sssHyp_neutral hCAD hCBD hCACB (segCong_refl C D) hADBD
  -- `M` names the same angles at `C` as `D` does  [arm-invariance]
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
  -- SAS on `CAM ↔ CBM`  [Prop. 1.4]
  have hAMC : ¬ Collinear A M C := not_collinear_of_off_line hAM hAl hMl hCl
  have hBMC : ¬ Collinear B M C := not_collinear_of_off_line (Ne.symm' hMB) hBl hMl hCl
  have hCAM : ¬ Collinear C A M := fun ⟨n, h₁, h₂, h₃⟩ => hAMC ⟨n, h₂, h₃, h₁⟩
  have hCBM : ¬ Collinear C B M := fun ⟨n, h₁, h₂, h₃⟩ => hBMC ⟨n, h₂, h₃, h₁⟩
  have hAMBM : SegCong A M B M :=
    (ElemSAS.sas hCAM hCBM hCACB (segCong_refl C M) hkey).1
  have hMAMB : SegCong M A M B := segCong_flip_right (segCong_flip_left hAMBM)
  -- `M` falls strictly inside `AB`: the two outside positions contradict C.N. 5
  rcases ElemPlane.btw_total hAl hMl hBl hAM hMB hAB with h | h | h
  · exact ⟨M, h, hMAMB⟩
  · exact absurd ⟨A, h, segCong_refl M A⟩ (not_segLt_of_segCong hMAMB)
  · exact absurd ⟨B, ElemPlane.btw_symm h, segCong_refl M B⟩
      (not_segLt_of_segCong (segCong_symm hMAMB))

/-! ## Proposition 1.9 -/

/--
AUXILIARY for Prop. 1.9 — the congruence argument, with the apex `F` already chosen.

Separated out only so that the main theorem can choose *which* of the two apexes of
`exists_apex_pair` to use (Euclid's "on the opposite side to `A`" becomes "the one that is
not `A`").

*Stage V4 (WS-E2)*: the `bis : EquidistOffLineHyp P` binder is gone, replaced by a direct
call to `equidist_off_line`.  Its four non-degeneracy side conditions become the three extra
`≠` parameters `hAB`, `hFB`, `hFE` (the fourth, `A ≠ E`, is `hEA` reversed); both call sites
in `prop_I_9_apex` supply them from `exists_apex_pair`'s off-line components, which that
proof previously discarded.
-/
theorem prop_I_9_aux [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C E F : P} (hEray : OnRay A C E) (hEA : E ≠ A) (hAE : SegCong A E A B)
    (hBE : B ≠ E) (hFA : F ≠ A) (hAB : A ≠ B) (hFB : F ≠ B) (hFE : F ≠ E)
    (hBF : SegCong B F B E) (hEF : SegCong E F E B) :
    AngCong B A F F A C := by
  -- `AB ≅ AE` and `FB ≅ FE`: `A` and `F` are both equidistant from `B` and `E`
  have hABAE : SegCong A B A E := segCong_symm hAE
  have hFBFE : SegCong F B F E :=
    segCong_trans' (ElemPlane.segCong_rev F B)
      (segCong_trans' hBF
        (segCong_trans' (ElemPlane.segCong_rev B E)
          (segCong_trans' (segCong_symm hEF) (ElemPlane.segCong_rev E F))))
  have hAF : A ≠ F := Ne.symm' hFA
  have hAEne : A ≠ E := Ne.symm' hEA
  -- neither `B` nor `E` lies on the straight-line `AF`  [`equidist_off_line`, UNCONDITIONAL]
  have hAFB : ¬ Collinear A F B :=
    equidist_off_line hAF hBE hAB hAEne hFB hFE hABAE hFBFE
  have hAFE : ¬ Collinear A F E :=
    equidist_off_line hAF (Ne.symm' hBE) hAEne hAB hFE hFB hAE (segCong_symm hFBFE)
  have hABF : ¬ Collinear A B F := fun h => hAFB h.perm₂₃
  have hAEF : ¬ Collinear A E F := fun h => hAFE h.perm₂₃
  -- SSS on `ABF ↔ AEF`:  `AB ≅ AE`, `AF` common, `BF ≅ EF`  [Prop. 1.8, pending]
  have hBFEF : SegCong B F E F := segCong_flip_right (segCong_flip_left hFBFE)
  have hsss : AngCong B A F E A F :=
    sssHyp_neutral hABF hAEF hABAE (segCong_refl A F) hBFEF
  -- `E` names the same angle at `A` as `C` does  [arm-invariance]
  have harm : AngCong C A F E A F := ElemAngleArm.arm hEray hEA
  exact angCong_trans' (angCong_trans' hsss (angCong_symm harm))
    (ElemPlane.angCong_rev C A F)

/--
**Proposition 1.9, the apex form — a FAMILY VARIANT.**

> "To cut a given rectilinear angle in half."

Given a genuine angle `∠BAC` (Def. 1.8's "not lying in a straight-line", carried by
`¬ Collinear B A C`), there is a point `F ≠ A` with `∠BAF ≅ ∠FAC`.

**Euclid's construction, followed**: take `D` on `AB` (here `D := B` itself); cut off
`AE ≅ AD` from `AC` [Prop. 1.3 — here `segment_transfer`, which is I.2 + (CR)]; join `DE`;
construct the equilateral triangle `DEF` on `DE` [Prop. 1.1]; join `AF`.  Then `AD ≅ AE`,
`AF` common, `DF ≅ EF`, so `∠DAF ≅ ∠EAF` [Prop. 1.8 — here the named hypothesis `sss`], and
`∠DAF` is `∠BAF`, `∠EAF` is `∠CAF` [arm-invariance].

**What the formal proof adds** (each step disclosed):
* Euclid's "on the opposite side to `A`" is not expressible through `prop_I_1`, which
  returns one apex with no side control.  It is replaced by the weaker but sufficient
  "**an** apex distinct from `A`", available because (CC) produces two distinct apexes
  (`exists_apex_pair`);
* that `A`, `D`, `F` are not in a straight-line — Euclid's diagram — was the named
  hypothesis `bis` at stage E5, a finding of that stage; since stage V4 it is
  `equidist_off_line` (`Elements/BookI_Equidist.lean`), proved outright, its four
  non-degeneracy side conditions supplied from the two apexes being off the line `BE`.

**DISCLOSED NARROWING, and the reason this is the FAMILY VARIANT and not the primary**: the
conclusion omits Euclid's interiority.  His `AF` *bisects* `∠BAC`, i.e. his `F` lies inside
the angle, and without that clause the *external* bisector satisfies the conclusion too.
The selected primary for Prop. 1.9 is `prop_I_9` below, which carries the interiority; this
declaration is retained because it is the one that produces **Euclid's own witness**, the
apex of the equilateral triangle.

*Stage V4 (WS-E2) narrowed the second reason away.*  This variant used to sit at a strictly
narrower class footprint — no `[ElemSAS P]` — and that was recorded here as part of the
reason to keep it.  Discharging `EquidistOffLineHyp` costs `[ElemSAS P]` and
`[ElemAngleCN5 P]` here, so the footprints of the two forms are now identical.  Euclid's own
witness is the whole of the reason this declaration is retained.
-/
theorem prop_I_9_apex [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C : P} (hnc : ¬ Collinear B A C) :
    ∃ F : P, F ≠ A ∧ AngCong B A F F A C := by
  have hBA : B ≠ A := ne₁₂_of_not_collinear hnc
  have hAB : A ≠ B := Ne.symm' hBA
  have hAC : A ≠ C := by
    intro h
    obtain ⟨g, hBg, hAg⟩ := ElemPlane.post_1 hBA
    exact hnc ⟨g, hBg, hAg, by rw [← h]; exact hAg⟩
  obtain ⟨g, hAg, hCg⟩ := ElemPlane.post_1 hAC
  -- cut off `AE ≅ AB` from the arm `AC`  [Prop. 1.3 / segment transfer]
  obtain ⟨E, hEray, hEA, hAE⟩ := segment_transfer (P := P) hAC hAB
  have hEg : On E g := on_of_onRay hEray hAC hAg hCg
  have hBE : B ≠ E := by
    intro h
    exact hnc ⟨g, by rw [h]; exact hEg, hAg, hCg⟩
  -- the equilateral triangle on `BE`, keeping BOTH apexes  [Prop. 1.1 via (CC)]
  obtain ⟨l, hBl, hEl⟩ := ElemPlane.post_1 hBE
  obtain ⟨F, F', M, hFF', hFl, hF'l, -, -, hBF, hEF, hBF', hEF'⟩ :=
    exists_apex_pair hBE hBl hEl
  -- the two apexes are off `l`, while `B` and `E` are on it: the non-degeneracy
  -- side conditions of `equidist_off_line`, read off the configuration
  have hFB : F ≠ B := fun h => hFl (h ▸ hBl)
  have hFE : F ≠ E := fun h => hFl (h ▸ hEl)
  have hF'B : F' ≠ B := fun h => hF'l (h ▸ hBl)
  have hF'E : F' ≠ E := fun h => hF'l (h ▸ hEl)
  by_cases hFA : F = A
  · -- Euclid's "opposite side to `A`": the other apex, which cannot also be `A`
    have hF'A : F' ≠ A := fun h => hFF' (hFA.trans h.symm)
    exact ⟨F', hF'A,
      prop_I_9_aux hEray hEA hAE hBE hF'A hAB hF'B hF'E hBF' hEF'⟩
  · exact ⟨F, hFA, prop_I_9_aux hEray hEA hAE hBE hFA hAB hFB hFE hBF hEF⟩

/--
**Proposition 1.9 — the SELECTED PRIMARY.**

> "To cut a given rectilinear angle in half."

Given a genuine angle `∠BAC` (Def. 1.8's "not lying in a straight-line", carried by
`¬ Collinear B A C`), there is a point `F ≠ A` **interior to the angle** with
`∠BAF ≅ ∠FAC`.

**The interiority is the proposition's construction content**, and it is what this
declaration adds to `prop_I_9_apex`.  Euclid says the constructed straight-line *cuts the
angle in half*: his `AF` runs into the angle, so that `∠BAF` and `∠FAC` are the two parts
into which `∠BAC` is divided.  A statement with the angle equality alone is satisfied by the
*external* bisector as well, and is therefore not Euclid's proposition.  `InteriorAngle B A C F`
is his clause, in this base's own vocabulary: `F` is on the same side of `AB` as `C` and on
the same side of `AC` as `B`.

**Euclid's construction, and the one deviation** (disclosed).  Euclid takes `D` on `AB`
(here `D := B` itself), cuts off `AE ≅ AD` from `AC` [Prop. 1.3 — here `segment_transfer`],
joins `DE`, constructs the equilateral triangle `DEF` on `DE` *on the far side from `A`*
[Prop. 1.1], and joins `AF`.  The far-side clause is what makes his `F` interior, and it is
exactly what `prop_I_1` cannot express — the obstruction `prop_I_9_apex` records and the file
header states.  **The witness taken here is a different point of the same straight-line
`AF`**: the point `M` in which Euclid's `AF` crosses `BE`, which `exists_equidist_between`
delivers with `Btw B M E` — the equilateral triangle's two apexes lie on opposite sides of
`BE`, and (CC) returns the crossing point of their join with `BE`.  Interiority is then
Euclid's own diagram-reading, `interiorAngle_of_btw`: a point of the base of a triangle is
interior to the opposite angle.

That `AM` and Euclid's `AF` are the same straight-line is *not* proved here and is not needed:
what the proposition asserts is the existence of a half-cutting ray, and `M` inhabits it.
Proving the identification would need the uniqueness of the perpendicular bisector, which on
this base arrives with Prop. 1.12's block — later than this file, hence out of bounds.

**The price, stated**: this declaration carries `[ElemSAS P]`, which `prop_I_9_apex` does not.
It enters through `exists_equidist_between` (Euclid's own Prop. 1.4 step in the Prop. 1.10
argument, used here to place `M` strictly between `B` and `E`).  No new named hypothesis, no
new class beyond that one, and **no edge to any later proposition**: `exists_equidist_between`
is stated above, `prop_I_10` below is its corollary, and neither calls the other.

**Repairs audit finding V3-CUR-002 / action item V4-P0-02** ("interior-ray/same-side
construction content absent").
-/
theorem prop_I_9 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C : P} (hnc : ¬ Collinear B A C) :
    ∃ F : P, F ≠ A ∧ InteriorAngle B A C F ∧ AngCong B A F F A C := by
  have hBA : B ≠ A := ne₁₂_of_not_collinear hnc
  have hAB : A ≠ B := Ne.symm' hBA
  have hAC : A ≠ C := by
    intro h
    obtain ⟨g, hBg, hAg⟩ := ElemPlane.post_1 hBA
    exact hnc ⟨g, hBg, hAg, by rw [← h]; exact hAg⟩
  obtain ⟨g, hAg, hCg⟩ := ElemPlane.post_1 hAC
  -- cut off `AE ≅ AB` from the arm `AC`  [Prop. 1.3 / segment transfer]
  obtain ⟨E, hEray, hEA, hAE⟩ := segment_transfer (P := P) hAC hAB
  have hEg : On E g := on_of_onRay hEray hAC hAg hCg
  have hBE : B ≠ E := by
    intro h
    exact hnc ⟨g, by rw [h]; exact hEg, hAg, hCg⟩
  -- the point in which Euclid's `AF` crosses `BE`, strictly inside it
  obtain ⟨M, hBME, hMBME⟩ := exists_equidist_between hBE
  obtain ⟨n, hBn, hEn⟩ := ElemPlane.post_1 hBE
  have hMn : On M n := onMid_of_btw hBME hBn hEn
  -- `A` is off the straight-line `BE`, so `M ≠ A` and both auxiliary triangles are genuine
  have hAn : ¬ On A n := by
    intro hAn
    exact hnc ⟨g, ElemPlane.line_unique hEA hEn hAn hEg hAg ▸ hBn, hAg, hCg⟩
  have hBM : B ≠ M := Ne.symm' (Ne.symm' (ne₁₂_of_btw hBME))
  have hEM : E ≠ M := Ne.symm' (ne₂₃_of_btw hBME)
  have hMA : M ≠ A := fun h => hAn (h ▸ hMn)
  have hncABM : ¬ Collinear A B M := fun ⟨p, hAp, hBp, hMp⟩ =>
    hAn (ElemPlane.line_unique hBM hBp hMp hBn hMn ▸ hAp)
  have hncAEM : ¬ Collinear A E M := fun ⟨p, hAp, hEp, hMp⟩ =>
    hAn (ElemPlane.line_unique hEM hEp hMp hEn hMn ▸ hAp)
  -- SSS on `ABM ↔ AEM`:  `AB ≅ AE`, `AM` common, `BM ≅ EM`  [Prop. 1.8, pending]
  have hsss : AngCong B A M E A M :=
    sssHyp_neutral hncABM hncAEM (segCong_symm hAE) (segCong_refl A M)
      (segCong_flip_right (segCong_flip_left hMBME))
  -- `E` names the same angle at `A` as `C` does  [arm-invariance]
  have harm : AngCong C A M E A M := ElemAngleArm.arm hEray hEA
  have hbis : AngCong B A M M A C :=
    angCong_trans' (angCong_trans' hsss (angCong_symm harm)) (ElemPlane.angCong_rev C A M)
  -- interiority: `M` is a point of the base `BE` of the triangle `BEA`  [plane separation]
  have hncBEA : ¬ Collinear B E A := fun ⟨p, hBp, hEp, hAp⟩ =>
    hAn (ElemPlane.line_unique hBE hBp hEp hBn hEn ▸ hAp)
  have hintE : InteriorAngle B A E M :=
    let h := interiorAngle_of_btw hncBEA hBME
    ⟨h.2, h.1⟩
  -- and `C` names the same arm as `E` does
  refine ⟨M, hMA, ⟨fun l hAl hBl => ?_, fun m hAm hCm => ?_⟩, hbis⟩
  · have hCl : ¬ On C l := fun hCl => hnc ⟨l, hBl, hAl, hCl⟩
    have hEl : ¬ On E l := fun hEl =>
      hnc ⟨g, ElemPlane.line_unique hEA hEl hAl hEg hAg ▸ hBl, hAg, hCg⟩
    exact sameSide_trans (hintE.1 l hAl hBl) (sameSide_of_onRay hAl hEray hEA hCl hEl)
  · exact hintE.2 m hAm (on_of_onRay hEray hAC hAm hCm)

/-! ## Proposition 1.10 -/

/--
**Proposition 1.10.**

> "To cut a given finite straight-line in half."

Given `A ≠ B`, there is a point `D` **strictly inside** `AB` (`Btw A D B`) with
`AD ≅ DB`.

**Euclid's route, and the deviation taken** (disclosed).  Euclid constructs the equilateral
triangle `ABC` on `AB` [Prop. 1.1], bisects `∠ACB` [Prop. 1.9], and takes the point where
the bisector meets `AB` — which is *crossbar* applied to a ray whose interiority
`prop_I_9_apex` cannot supply (file header).  The proof therefore takes the crossing point
**from (CC) itself**, and that argument is `exists_equidist_between` above, of which this
proposition is now the immediate corollary (`MA ≅ MB` re-lettered to Euclid's `AD ≅ DB`).

*Note on the factoring.*  The argument used to sit inside this declaration; stage V4 moved it
above `prop_I_9`, unchanged, so that `prop_I_9` can obtain its interior point from it.  **That
creates no edge between the two propositions**: each calls the shared auxiliary, neither calls
the other, and the order I.9-before-I.10 is preserved.

**Liveness finding (DESIGN.md §7), UPDATED at V6/WS-B1.**  `ElemAngles.crossbar`'s designated
first consumer was "the I.9/I.10 bisection block".  Through V5 this stage did I.9 and I.10
without it — no theorem in this file carried `[ElemAngles P]`.  **That changed at V6**: every
theorem here that applies `sssHyp_neutral` (`Elements/BookI_08_sss.lean`) now carries
`[ElemAngles P]` too, because discharging `SSSHyp` via the canonical `Elements.prop_I_8`
costs exactly `prop_I_8`'s own eight-class footprint, `[ElemAngles P]` included — see
`docs/PLAN-V6.md` WS-B1.  `ElemAngles.crossbar`'s liveness question is therefore closed: this
file is its first consumer after all, incidentally rather than by the route §7 imagined.
-/
theorem prop_I_10 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B : P} (hAB : A ≠ B) :
    ∃ D : P, Btw A D B ∧ SegCong A D D B :=
  let ⟨M, hAMB, hMAMB⟩ := exists_equidist_between hAB
  ⟨M, hAMB, segCong_flip_left hMAMB⟩

/-! ## Proposition 1.11 -/

/--
**Proposition 1.11.**

> "To draw a straight-line at right-angles to a given straight-line, from a given point on
> it."

Given a straight-line `l` and two distinct points `A`, `C` on it, there is a point `F` with
`∠ACF` a right-angle (Def. 1.10, the predicate `IsRight`).

**Euclid's construction, followed**: take `D` on `AC` (here `D := A` itself); cut off
`CE ≅ CD` on the other side of `C` [Post. 2 to produce `AC` beyond `C`, then Prop. 1.3 /
`segment_transfer`, so that `Btw A C E`]; construct the equilateral triangle `FDE` on `DE`
[Prop. 1.1]; join `FC`.  Then `DC ≅ CE`, `CF` common, `DF ≅ FE`, so `∠DCF ≅ ∠ECF`
[Prop. 1.8 — the named hypothesis `sss`]; and these are the two adjacent angles made by `FC`
standing on `AE`, so each is right [Def. 1.10].

**Why this one needed no plane separation and no second hypothesis.**  Every point of the
construction except the apex `F` lies on `l` itself (`A`, `C`, `E` are collinear by
`Btw A C E`), and `prop_I_1` delivers `F` off the line of its own base — which is `l`.  So
both triangles' non-degeneracy is immediate, and the perpendicular-bisector step that I.9 and
I.10 need — `EquidistOffLineHyp` at stage E5, `equidist_off_line` since stage V4 — was not
needed here at all.  Through V5 this proposition alone in the file carried neither
`[ElemSAS P]` nor `[ElemAngleCN5 P]`; at V6 it gained both, plus `[ElemAngleArm P]` and
`[ElemAngles P]`, purely from applying `sssHyp_neutral` — see the `prop_I_10` liveness note
above and `docs/PLAN-V6.md` WS-B1. No plane-separation reasoning was added.

`IsRight` is this base's `∃`-form of Def. 1.10 (see its doc-comment and the stage-E1 audit
finding F-4); the witness produced here is `E`, the point that makes `Btw A C E`, so the
statement proved is Def. 1.10 for the *actual* adjacent pair of Euclid's own diagram.
-/
theorem prop_I_11 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {l : Line P} {A C : P} (hAC : A ≠ C) (hAl : On A l) (hCl : On C l) :
    ∃ F : P, IsRight A C F := by
  -- produce `AC` beyond `C` [Post. 2] and cut off `CE ≅ CA` there [Prop. 1.3]
  obtain ⟨E₀, hE₀⟩ := ElemPlane.btw_extend hAC
  obtain ⟨E, hEray, hEC, hCECA⟩ :=
    segment_transfer (P := P) (ne₂₃_of_btw hE₀) (Ne.symm' hAC)
  have hACE : Btw A C E := btw_of_onRay_extend hE₀ hEray hEC
  have hAE : A ≠ E := ne₁₃_of_btw hACE
  have hCE : C ≠ E := ne₂₃_of_btw hACE
  have hEl : On E l := on₃_of_btw hACE hAl hCl
  -- the equilateral triangle on `AE`  [Prop. 1.1]
  obtain ⟨F, hncAEF, hEq₁, hEq₂⟩ := prop_I_1 (P := P) hAE
  have hFl : ¬ On F l := fun h => hncAEF ⟨l, hAl, hEl, h⟩
  -- both auxiliary triangles are genuine: `A`, `C`, `E` are on `l` and `F` is not
  have hCAF : ¬ Collinear C A F := not_collinear_of_off_line (Ne.symm' hAC) hCl hAl hFl
  have hCEF : ¬ Collinear C E F := not_collinear_of_off_line hCE hCl hEl hFl
  have hACF : ¬ Collinear A C F := not_collinear_of_off_line hAC hAl hCl hFl
  -- SSS on `CAF ↔ CEF`:  `CA ≅ CE`, `CF` common, `AF ≅ EF`  [Prop. 1.8, pending]
  have hAFEF : SegCong A F E F :=
    segCong_flip_right (segCong_flip_left (segCong_symm (segCong_flip_left hEq₂)))
  have hsss : AngCong A C F E C F :=
    sssHyp_neutral hCAF hCEF (segCong_symm hCECA) (segCong_refl C F) hAFEF
  exact ⟨F, hACF, E, hACE, hsss⟩

/-! ## Audit

`#print axioms`, per the file-level discipline of `Elements/BookI.lean`: **guard scope is
`axiom` and `sorry` only** — it cannot detect an inconsistent class, and it says nothing
about the two named hypotheses, which are ordinary parameters and therefore visible in the
signatures above. -/

/-- info: 'Elements.exists_apex_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_apex_pair

/-- info: 'Elements.exists_equidist_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_equidist_between

/-- info: 'Elements.prop_I_9_apex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_9_apex

/-- info: 'Elements.prop_I_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_9

/-- info: 'Elements.prop_I_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_10

/-- info: 'Elements.prop_I_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_11

/--
info: 'Elements.segNondegHyp_of_equidistOffLineHyp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms segNondegHyp_of_equidistOffLineHyp

/-! ### Elaborated-signature guards — `EquidistOffLineHyp` and (as of V6) `SSSHyp` are gone

These are the WS-E2 discharge guards, extended at V6 by WS-B1: they fail the build the
moment an `EquidistOffLineHyp` or `SSSHyp` binder reappears in any of the four declarations
that used to carry one, and they pin the class footprint each of them pays instead
(`[ElemAngleCN5 P]` throughout; `[ElemSAS P]` additionally at `prop_I_9_apex`). -/

/--
info: @exists_equidist_between : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B : P}, A ≠ B → ∃ M, Btw A M B ∧ SegCong M A M B
-/
#guard_msgs in
#check @exists_equidist_between

/--
info: @prop_I_9_apex : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C : P}, ¬Collinear B A C → ∃ F, F ≠ A ∧ AngCong B A F F A C
-/
#guard_msgs in
#check @prop_I_9_apex

/--
info: @prop_I_9 : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C : P},
  ¬Collinear B A C → ∃ F, F ≠ A ∧ InteriorAngle B A C F ∧ AngCong B A F F A C
-/
#guard_msgs in
#check @prop_I_9

/--
info: @prop_I_10 : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B : P}, A ≠ B → ∃ D, Btw A D B ∧ SegCong A D D B
-/
#guard_msgs in
#check @prop_I_10

/--
info: @segNondegHyp_of_equidistOffLineHyp : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P]
  [ElemCircleCircle P], EquidistOffLineHyp P → SegNondegHyp P
-/
#guard_msgs in
#check @segNondegHyp_of_equidistOffLineHyp

end Elements
