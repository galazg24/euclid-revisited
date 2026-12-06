module

public import Elements.BookI_42_45

@[expose] public section


/-!
# Book I, Propositions 1.43–1.45 — the complements, and the application of areas

Stage E26.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

## Summary

> **SUPERSEDED AS TO I.43 AND I.44 — read this first.**  The two bullets immediately below
> describe the state of the development **at stage E26, which is what this file is**.  They
> were true then and are **no longer true of the repository**: stage **E28**
> (`Elements/BookI_43_44.lean`, which imports this file) proves both propositions outright —
> `prop_I_44`, in `Elements/BookI_43_44.lean`, and (stage E28's own I.43, renamed at WS-B4)
> `prop_I_43_of_medians`, also in `Elements/BookI_43_44.lean`.  WS-B4 (`docs/PLAN-V6.md`) then
> moved the canonical `Elements.prop_I_43` itself to `Elements/BookI_38_median.lean`, proved
> from source inputs only; see `docs/STAGE-DESIGNATION.md` §7.  Nothing in this file's
> §1 analysis is retracted by any of that; E28 says so itself.  E28 does not transcribe Euclid's
> subtraction either — it subtracts one step earlier, along the *other* diagonal, where
> every chord it needs is a cevian.  So the obstruction below stands as stated; what is
> false is only the conclusion that the propositions are therefore unavailable.

* **Prop. 1.43** — *(stage-E26 status; superseded — see above)* **not in this file**,
  neither stated nor assumed here.  The obstruction is
  `no_edge_to_edge_chord_of_triangle` of `Elements/BookI_42_45.lean` (stage E22), and this
  stage re-examined it and *confirms* it: Euclid's subtraction cannot be transcribed against
  the present `Cut`.  §1 below records the further analysis, including four independent routes
  that were tried and closed.  Stage E28 later obtained the proposition by a route that
  sidesteps rather than defeats that obstruction.
* **Prop. 1.44** — *(stage-E26 status; superseded — see above)* `prop_I_44_of_I43`,
  **PARTIAL at this stage**: proved from Prop. 1.43's conclusion *threaded as a hypothesis*,
  with the diagram given.  Everything except the appeal to Prop. 1.43 is discharged — in
  particular the angle claim, which is Prop. 1.15 here.  Stage E28's `prop_I_44` is exactly
  this theorem with `hI43` discharged by `prop_I_43`.
* **Prop. 1.45** — `prop_I_45`, **PROVED** for a convex quadrilateral figure, with the
  diagram given and the two constituent equalities (Props. 1.42 and 1.44) threaded, exactly as
  `prop_I_42` threads Prop. 1.38.  Its own content — that the two applied parallelograms
  *add up* to one parallelogram equal to the whole figure — is proved from the base, on the
  strength of two **new dissection producers** proved here.  *(Stage V4: the statement now
  also carries Euclid's **given angle**, both as a datum and as a conclusion — the stage-E26
  statement omitted it entirely.  The diagram remains given; see the two Prop. 1.45 entries
  of "What is NOT here".)*

## New producers (both are theorems, nothing is assumed)

* `dissect_quad_diagonal` — a diagonal of **any** convex quadrilateral divides it into two
  triangles.  This generalises `Area.dissect_parallelogram_diagonal`, which needed the
  parallelism to get the convexity of the pieces; here the convexity of the whole figure
  already delivers the two non-collinearity facts.  It is what turns "a rectilinear figure"
  into "two triangles" at Prop. 1.45.
* `dissect_parallelogram_transversal` — a parallelogram cut by a straight-line joining
  interior points of two **opposite** sides, and parallel to the other two, divides into two
  parallelograms.  This is the cut Euclid draws at Prop. 1.45 (the two applied parallelograms
  standing side by side) and, in duplicate, at Prop. 1.43.

Note the contrast with §1: at the level of a **quadrilateral** the interior-to-interior chord
*is* expressible — `CutChain`'s fourth case wants a boundary listing of length at least four
and a quadrilateral has exactly four.  It is only the **triangle** that is out of reach.  So
the narrowing recorded at `Cut` bites in exactly one place, and this file locates it.

## §1 — why Prop. 1.43 is not in this file, after a second look

Euclid's proof is: the diagonal halves the parallelogram, the diagonal of each parallelogram
*about* the diagonal halves it, and the two complements are what is left when equals are taken
from equals [C.N. 3].  Rendered here, C.N. 3 is `cn3_fig`, which needs the complement to be a
**single piece** of a dissection of the half-triangle.  Every dissection is built by
successive chords, so the complement must survive as one piece from the first chord onward,
and the first chord of the half-triangle has to be the one separating the complement (plus at
most one of the two parallelograms) from the rest.  Both candidates join an interior point of
one side of the triangle to an interior point of an adjacent side, and
`no_edge_to_edge_chord_of_triangle` says no such chord is a `Cut`.

Four further routes were tried at this stage and all close:

1. **Subtract inside the whole parallelogram instead of the half-triangle.**  Every dissection
   of the whole parallelogram that has both complements as pieces has them as *two* pieces, so
   `cn3_fig` returns "complement one equals complement two" only if that is already among its
   hypotheses.  Circular.
2. **Subtract inside a strip.**  The two strips through the point on the diagonal do have each
   complement as a single piece — that is `dissect_parallelogram_transversal`, proved below —
   but the two strips are not equal figures (they are equal only *because* Prop. 1.43 is
   true), so there is no equality to subtract from.
3. **Cut everything into triangles.**  The half-triangle does dissect into four triangles by
   two cevians, and the corresponding four on the other side of the diagonal are equal in
   pairs for two of the four pairs.  `cn3_fig` needs *all but one* pair equal; here two pairs
   are unknown, and each is equivalent to the goal.
4. **Halve instead of subtract.**  Each complement is halved by its own diagonal
   [Prop. 1.34], so the goal is equivalent to one equality of small triangles, and the
   available "halves of equal things are equal" (`ElemAreaHalves.fig_halves`) runs from the
   wholes to the halves — the wrong way — while its converse `cn2_fig` needs the halves
   equal, which is the goal again.

So Prop. 1.43 is not merely unproved on this base: **Euclid's route to it is not expressible
against the present `Cut`, and no substitute route was found.**  What would fix it is stated
at `Cut`'s own DISCLOSED NARROWING in `Elements/Axioms.lean` and at `PLAN-AREA` §6.1 item L1
— the general theorem that a chord of a convex figure leaves two convex pieces, replacing the
four hand-written `CutChain` cases.  That is a change to `Elements/Axioms.lean`, which this
stage does not own.  **Nothing here assumes Prop. 1.43**; where it is needed it is a named,
visible hypothesis of a suffixed, explicitly partial theorem.

## Post. 5

`prop_I_44_of_I43` and `prop_I_45` do **not** carry `[ElemParallel P]`.  That is not a claim to
have improved on Euclid, who cites Post. 5 at Prop. 1.44 to produce the meet of two produced
straight-lines: it is the visible consequence of the diagram being **given** rather than
constructed at both propositions.  The meet Euclid manufactures with Post. 5 is precisely one
of the things this stage assumes into its hypotheses, so the Post.-5 debt is real and is
declared here rather than discharged.  Fitzpatrick's ledger cites Post. 5 in Book I only at
Props. 1.29 and 1.44, and this file's honest position is that it has *paid* for Prop. 1.44's
citation with a given diagram, not avoided it.

## DISCLOSED NARROWINGS

1. **Prop. 1.44 is conditional on Prop. 1.43** (hypothesis `hI43`) and on Prop. 1.42
   (hypothesis `hI42`), and its diagram is given.  Name suffixed accordingly.
2. **Prop. 1.45 speaks of a convex quadrilateral**, not of an arbitrary rectilinear figure.
   Euclid proves the quadrilateral case and remarks that more sides go the same way.
   **Superseded at V6 (WS-A4)**: the arbitrary-figure form is `prop_I_45_exists`
   (`Elements/BookI_45_simple.lean`), for the class `SimpleRectilinearFig`, and the induction
   over the triangulation is `applied_parallelogram_list`.  This narrowing describes
   `prop_I_45` in *this* file, which is retained as a family variant.
3. **Prop. 1.45's diagram is given**, and the two equalities that Props. 1.42 and 1.44 supply
   are threaded, exactly as `prop_I_42` threads Prop. 1.38.  What is *proved* is the addition:
   two parallelograms side by side make one parallelogram, and it is equal to the figure.
   Stage V4 added the **given angle**, which the statement had omitted altogether
   (audit finding V3-CUR-003); what the diagram being given still costs is set out in
   "What is NOT here" below, under "Prop. 1.45 as an existential construction".
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## Two new dissection producers -/

/--
**The diagonal of a convex quadrilateral** — a producer.

A diagonal divides any convex quadrilateral into two triangles.  `Area.lean` proves this for a
*parallelogram*, where the parallelism is what supplies the convexity of the pieces; here the
convexity of the quadrilateral itself supplies it, since `ConvexFig` already puts each
remaining vertex strictly off the line of each edge, which is exactly the non-collinearity the
two triangles need.

Euclid draws this at Prop. 1.45 ("let the rectilinear figure be divided into triangles") and
never argues for it.
-/
theorem dissect_quad_diagonal [ElemDim P] {A B C D : P}
    (hF : ConvexFig ([A, B, C, D] : Fig P)) :
    Dissect ([A, B, C, D] : Fig P) [[B, C, D], [D, A, B]] := by
  obtain ⟨hlen, hdist, hedge⟩ := hF
  have hAB : A ≠ B := hdist.1 B (by simp)
  have hAD : A ≠ D := hdist.1 D (by simp)
  have hBC : B ≠ C := hdist.2.1 C (by simp)
  have hBD : B ≠ D := hdist.2.1 D (by simp)
  have hCD : C ≠ D := hdist.2.2.1 D (by simp)
  -- the two triangles the diagonal makes are genuine triangles
  have nBCD : ¬ Collinear B C D := by
    obtain ⟨l, hBl, hCl, hside⟩ := hedge (B, C) (by rw [figEdges_quad]; simp)
    rintro ⟨n, hBn, hCn, hDn⟩
    have hDl : ¬ On D l :=
      (hside D (by simp) D (by simp) hBD.symm hCD.symm hBD.symm hCD.symm).1
    exact hDl (ElemPlane.line_unique hBC hBn hCn hBl hCl ▸ hDn)
  have nDAB : ¬ Collinear D A B := by
    obtain ⟨l, hDl, hAl, hside⟩ := hedge (D, A) (by rw [figEdges_quad]; simp)
    rintro ⟨n, hDn, hAn, hBn⟩
    have hBl : ¬ On B l :=
      (hside B (by simp) B (by simp) hBD hAB.symm hBD hAB.symm).1
    exact hBl (ElemPlane.line_unique hAD.symm hDn hAn hDl hAl ▸ hBn)
  have hwhole : ConvexFig ([A, B, C, D] : Fig P) := ⟨hlen, hdist, hedge⟩
  have hcut : Cut ([A, B, C, D] : Fig P) B D [B, C, D] [D, A, B] :=
    ⟨Or.inl hwhole, convexFig_triangle nBCD, convexFig_triangle nDAB, hBD,
      [C], [A], rfl, rfl, Or.inl ⟨[A], [B, C, D], rfl, rfl⟩⟩
  exact Dissect.cut (pre := []) (post := []) (Dissect.refl hwhole) hcut

/--
**The transversal of a parallelogram** — a producer.

The parallelogram is given as at Prop. 1.34: `A`, `B` on `g` and `C`, `D` on the parallel `h`;
`A`, `C` on `k` and `B`, `D` on the parallel `l`; so its boundary order is `A`, `B`, `D`, `C`.
The transversal is the straight-line `XY` of the line `m`, with `X` between `A` and `B` and
`Y` between `D` and `C`, and `m` parallel to both `k` and `l`.  It divides the parallelogram
into the two parallelograms `XBDY` and `YCAX`.

This is the chord Euclid draws at Prop. 1.45, where the second applied parallelogram is set
against the first along a common side, and twice over at Prop. 1.43.  **Contrast the triangle**
(`no_edge_to_edge_chord_of_triangle`): the very same shape of chord — interior of one edge to
interior of another — *is* available here, because a quadrilateral has the four boundary
vertices that `CutChain`'s fourth case demands.

Both `Parallel m k` and `Parallel m l` are asked for, rather than one of them plus transitivity
of parallelism; Prop. 1.30 would supply the other, and asking for both keeps this producer free
of `[ElemParallel P]` and of Prop. 1.30's hypotheses.
-/
theorem dissect_parallelogram_transversal [ElemDim P] {g h k l m : Line P} {A B C D X Y : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hparₘₖ : Parallel m k) (hparₘₗ : Parallel m l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hCk : On C k) (hBl : On B l) (hDl : On D l)
    (hXg : On X g) (hYh : On Y h) (hXm : On X m) (hYm : On Y m)
    (hAXB : Btw A X B) (hDYC : Btw D Y C) :
    Dissect ([A, B, D, C] : Fig P) [[X, B, D, Y], [Y, C, A, X]] := by
  have hwhole : ConvexFig ([A, B, D, C] : Fig P) :=
    convexFig_parallelogram hpar₁ hpar₂ hAg hBg hCh hDh hAk hCk hBl hDl
  have h₁ : ConvexFig ([X, B, D, Y] : Fig P) :=
    convexFig_parallelogram hpar₁ hparₘₗ hXg hBg hYh hDh hXm hYm hBl hDl
  have h₂ : ConvexFig ([Y, C, A, X] : Fig P) :=
    convexFig_parallelogram (parallel_symm hpar₁) hparₘₖ hYh hCh hXg hAg hYm hXm hCk hAk
  have hXY : X ≠ Y := fun he => hpar₁.2 ⟨X, hXg, he ▸ hYh⟩
  have hcut : Cut ([A, B, D, C] : Fig P) X Y [X, B, D, Y] [Y, C, A, X] :=
    ⟨Or.inl hwhole, h₁, h₂, hXY, [B, D], [C, A], rfl, rfl,
      Or.inr (Or.inr (Or.inr ⟨A, B, [], D, C, [], rot_refl _, rfl, rfl, hAXB, hDYC⟩))⟩
  exact Dissect.cut (pre := []) (post := []) (Dissect.refl hwhole) hcut

/-! ## Proposition 1.44 — PARTIAL -/

/--
**Proposition 1.44** — *conditional on Prop. 1.43, and with the diagram given.*

> To apply to a given straight-line, in a given rectilinear angle, a parallelogram equal to a
> given triangle.

Euclid's diagram: the parallelogram `Q₂` (his `BEFG`) is equal to the given triangle `T` and
stands in the given angle `∠GBE` [Prop. 1.42]; `BE` is set in a straight-line with the given
`AB`, so `Btw A B E`; the completion is carried out — this is where Euclid cites Post. 5 for
the meet of the produced sides — and `Q₁` (his `LABM`) and `Q₂` are the two complements about
the diagonal of the completed parallelogram, hence equal [Prop. 1.43].

What is **proved** here: the equality of `T` with `Q₁`, by C.N. 1; and the angle claim, that
the applied parallelogram stands on `AB` in the given angle, which is Prop. 1.15 — the angle
`∠ABM` is vertically opposite `∠GBE`, since `A`, `B`, `E` and `M`, `B`, `G` are two
straight-lines crossing at `B`.

What is **assumed**, visibly and by name:

* `hI42` — Prop. 1.42's conclusion for the diagram.  Prop. 1.42 *is* proved in this repository
  (`prop_I_42`), so this is threading, not a gap; it is a hypothesis only because applying
  `prop_I_42` here would mean carrying its whole given diagram through as well.
* `hI43` — Prop. 1.43's conclusion for the diagram.  **This is a genuine gap**: Prop. 1.43 is
  not proved on this base, and the file header explains at length why Euclid's route to it is
  not expressible against the present `Cut`.  It is a hypothesis, not an axiom, and the name of
  this theorem carries the `_of_I43` suffix so that the debt is visible at every use site.

The Post.-5 debt is likewise discharged by hypothesis rather than by proof: the completed
parallelogram is given.

**V6 note.**  This theorem is unchanged, and it is the *engine* of the existential form:
`prop_I_44_exists` (`Elements/BookI_44_exists.lean`, work stream WS-A3) calls it with `hI42`
supplied by Prop. 1.42's construction, `hI43` by the canonical `prop_I_43`, and `hABE`,
`hMBG`, `hnc` proved from plane separation.  The Post.-5 debt is discharged there, not by
Post. 5 but by Def. 1.23 through Prop. 1.30.
-/
theorem prop_I_44_of_I43 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemArea P]
    {T Q₁ Q₂ : Fig P} {A B E G M d₁ d₂ d₃ : P}
    -- Prop. 1.42: a parallelogram equal to the triangle, in the given angle
    (hI42 : FigEq T Q₂) (hang : AngCong G B E d₁ d₂ d₃)
    -- Prop. 1.43: the two complements about the diagonal of the completed parallelogram
    (hI43 : FigEq Q₁ Q₂)
    -- the diagram: `AB` produced to `E`, and the side `MG` crossing it at `B`
    (hABE : Btw A B E) (hMBG : Btw M B G) (hnc : ¬ Collinear A B M) :
    FigEq T Q₁ ∧ AngCong A B M d₁ d₂ d₃ := by
  refine ⟨figEq_trans hI42 (figEq_symm hI43), ?_⟩
  -- the applied angle is vertically opposite the constructed one  [Prop. 1.15]
  have hvert : AngCong A B M G B E := prop_I_15 hABE hMBG hnc
  exact angCong_trans' hvert hang

/-! ## Proposition 1.45 -/

/--
**Proposition 1.45.**

> To construct, in a given rectilinear angle, a parallelogram equal to a given rectilinear
> figure.

**"IN A GIVEN RECTILINEAR ANGLE" IS PART OF THE PROPOSITION**, and this statement carries it.
Euclid's enunciation names two data — the figure *and* the angle — and two conclusions: that
the constructed parallelogram is equal to the figure, and that it stands *in the given angle*.
The angle was absent from this theorem until stage V4 (audit finding **V3-CUR-003** / action
item **V4-P0-03**, "given-angle requirement omitted"), even though the header paragraph
already claimed it was "carried through unchanged from the first parallelogram".  It now is,
in fact: `hang` is exactly the angle conclusion `prop_I_42` hands back with `hI42`, stated at
`X B' D'` (the first applied parallelogram's angle at `B'`), and the conclusion transports it
to `A' B' D'`, the whole parallelogram's angle at the same vertex — Euclid's `∠FKM`, and his
own step, since `X` lies on `B'A'` produced.  A caller who wants the bare figure equality
takes the given angle to be the parallelogram's own (`angCong_refl`).

**DISCLOSED NARROWING, three times** — see the file header:

1. the rectilinear figure is a **convex quadrilateral** `ABCD`, the case Euclid actually
   proves before remarking that more sides go the same way;
2. the diagram is **given**, not constructed — see "What is NOT here" below, which states
   precisely what stands between this theorem and the existential construction;
3. the two equalities that Props. 1.42 and 1.44 supply are **threaded** (`hI42`, `hI44`),
   exactly as `prop_I_42` threads Prop. 1.38.

What is proved is Prop. 1.45's own content, and it is proved from the base: the figure divides
into the two triangles `BCD` and `DAB` [`dissect_quad_diagonal`, a theorem]; the applied
parallelogram divides into the two parallelograms `XBDY` and `YCAX` standing side by side along
the transversal `XY` [`dissect_parallelogram_transversal`, a theorem]; the parts are equal in
pairs by hypothesis; therefore the wholes are equal [C.N. 2, `cn2_fig`].  The angle claim is
carried through from the first parallelogram, which is where Euclid puts the given angle, by
arm-invariance along `B'A'` — which is why this theorem carries `[ElemAngleArm P]`.

Both `Dissect` obligations are discharged by producers proved in this file — nothing about the
decomposition of either figure is assumed.
-/
theorem prop_I_45 [ElemDim P] [ElemAngleArm P] [ElemArea P]
    {g h k l m : Line P} {A B C D A' B' C' D' X Y : P} {d₁ d₂ d₃ : P}
    -- the given rectilinear figure, a convex quadrilateral
    (hfig : ConvexFig ([A, B, C, D] : Fig P))
    -- the applied parallelogram `A'B'D'C'`, and the transversal `XY` splitting it in two
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hparₘₖ : Parallel m k) (hparₘₗ : Parallel m l)
    (hA'g : On A' g) (hB'g : On B' g) (hC'h : On C' h) (hD'h : On D' h)
    (hA'k : On A' k) (hC'k : On C' k) (hB'l : On B' l) (hD'l : On D' l)
    (hXg : On X g) (hYh : On Y h) (hXm : On X m) (hYm : On Y m)
    (hAXB : Btw A' X B') (hDYC : Btw D' Y C')
    -- Prop. 1.42 for the first triangle, and Prop. 1.44 for the second
    (hI42 : FigEq ([B, C, D] : Fig P) [X, B', D', Y])
    (hI44 : FigEq ([D, A, B] : Fig P) [Y, C', A', X])
    -- the given rectilinear angle, in which Prop. 1.42 has set up the first parallelogram
    (hang : AngCong X B' D' d₁ d₂ d₃) :
    FigEq ([A, B, C, D] : Fig P) [A', B', D', C'] ∧ AngCong A' B' D' d₁ d₂ d₃ :=
  ⟨ElemArea.cn2_fig (dissect_quad_diagonal hfig)
    (dissect_parallelogram_transversal hpar₁ hpar₂ hparₘₖ hparₘₗ hA'g hB'g hC'h hD'h
      hA'k hC'k hB'l hD'l hXg hYh hXm hYm hAXB hDYC)
    ⟨hI42, hI44, trivial⟩,
   angCong_trans'
     (ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hAXB)) (ne₂₃_of_btw hAXB))
     hang⟩

/-! ## What is NOT here

**Scope of this list: this file, at stage E26.**  It is not a statement about the
repository.  For I.43 and I.44 the repository has since moved — see the boxed note at the
top of the header.

* **Prop. 1.43** — **stated and proved elsewhere**: the canonical `Elements.prop_I_43`
  (`Elements/BookI_38_median.lean`, WS-B4), with `prop_I_43_of_medians`
  (`Elements/BookI_43_44.lean`, stage E28, pre-WS-B4 `prop_I_43` renamed) as its inner step.
  It does not appear *in this file*, and no hypothesis standing in for it occurs here except
  as the named, suffixed `hI43` of `prop_I_44_of_I43`.  The obstruction and the four closed
  routes are in the file header.
* **Prop. 1.44 unconditionally** — **stated and proved elsewhere**: `prop_I_44`,
  `prop_I_44` (`Elements/BookI_43_44.lean`, stage E28), which is `prop_I_44_of_I43` with `hI43`
  discharged.  The declaration *in this file* consumes Prop. 1.43 as a hypothesis instead.
  Both still take the diagram, and the Post.-5 meet, as given.
* **Prop. 1.45 for an arbitrary rectilinear figure** — **no longer open here**: the V6
  work stream WS-A4 proves `prop_I_45_exists` (`Elements/BookI_45_simple.lean`) for any
  figure of the class `SimpleRectilinearFig` carrying a triangulation, of any arity, convex
  or concave. `prop_I_45` above remains the convex **quadrilateral** case with the diagram
  given, and is retained as a family variant (`docs/STAGE-DESIGNATION.md` §9). What WS-A4
  did *not* prove is the ear theorem — that every simple figure has a triangulation — and
  the chord producer of `PLAN-AREA` §6.1 item L1 beyond five sides; both are stated as open
  in `Elements/BookI_45_simple.lean` under "What is NOT here".
* **Prop. 1.45 as an existential construction** — **closed at V6 by WS-A4.**  The paragraph
  below is the stage-E26 record of *why* it was open, and its diagnosis was exact: the chain
  it names is the chain that was built. `prop_I_42_exists` (WS-A2) and `prop_I_44_exists`
  (WS-A3) construct what `hI42`/`hI44` assumed, and the step it calls "the one part of the
  chain that is genuinely new mathematics here" — that the two applied parallelograms placed
  side by side are one parallelogram, received here as `hparₘₖ`/`hparₘₗ` and the two `Btw`
  clauses — is `applied_parallelogram_step` (`Elements/BookI_45_exists.lean`), proved by
  Props. 1.29, 1.14 and 1.30 exactly as predicted.  The stage-E26 text follows, unedited.
  Audit item **V4-P0-03** has two halves; the given-angle half is repaired above, the
  construction half is not, and the reason is not effort but arithmetic of the chain.  To turn
  `prop_I_45` into `∃ A' B' C' D' …, FigEq … ∧ AngCong …` the two parallelograms it adds
  together must be *produced*, and they are produced by Props. 1.42 and 1.44 — **both of which
  are themselves supplied-configuration theorems in this repository** (`prop_I_42`,
  `Elements/BookI_42_45.lean`; `prop_I_44`, `Elements/BookI_43_44.lean`; both listed by the
  audit under the same construction finding).  There is therefore nothing to construct *from*:
  an existential `prop_I_45` whose parallelogram still arrived through `hI42`/`hI44` would be
  the present theorem with its data hidden behind `∃`, which is a worse statement, not a
  better one.  Making it genuine needs, in order: Prop. 1.31 (the parallel through a point) as
  a producer, then `prop_I_42` existential (which also wants its threaded `hI38` discharged by
  a median form of Prop. 1.38), then `prop_I_44` existential (which additionally wants the
  Post.-5 meet produced rather than assumed, and `prop_I_43`'s two threaded Prop. 1.38
  instances), and finally the step Euclid takes with Props. 1.29, 1.14 and 1.30 to show that
  the two applied parallelograms placed side by side are *one* parallelogram — the one part of
  the chain that is genuinely new mathematics here, since the present theorem receives that
  fact as `hparₘₖ`/`hparₘₗ` and the two `Btw` clauses.  That is the structural programme
  (`docs/PLAN-V4.md`, WS-E / item V4-P1-05), not a local repair, and it is deliberately not
  attempted here.

## Audit -/

/-- info: 'Elements.dissect_quad_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dissect_quad_diagonal

/-- info: 'Elements.dissect_parallelogram_transversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dissect_parallelogram_transversal

/-- info: 'Elements.prop_I_44_of_I43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_44_of_I43

/-- info: 'Elements.prop_I_45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45

end Elements
