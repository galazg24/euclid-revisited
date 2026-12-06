module

public import Elements.BookI_39_41
public import Elements.NeutralAngleCN

@[expose] public section


/-!
# Book I, Propositions 1.46–1.48 — the square, and Pythagoras

Stage E20.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

## What is here

* **Def. 1.22**, `Square` — "a square is that which is right-angled and equilateral".
* **Prop. 1.47, Pythagoras** — `prop_I_47`, proved.
* A third **dissection producer**, `dissect_parallelogram_chord`, proved — a parallelogram
  divided by a chord joining interior points of two opposite sides.  It inhabits `CutChain`'s
  fourth case, which no earlier stage had inhabited, and it closes one of the two guards
  `Elements/Area.lean` left open (`length_figEq_refutes_cn5`, conditionally).
* **Prop. 1.46** (construct a square on a given segment) and **Prop. 1.48** (the converse of
  Pythagoras) — both **PROVED shortly after this stage**: `prop_I_46`
  (`Elements/BookI_43_46.lean`, stage E23) as a genuine existence theorem, and `prop_I_48`
  (`Elements/BookI_48.lean`, stage E22), unconditional since WS-A6 discharged its one-time
  named hypothesis `SquareLtHyp` (`squareLtHyp_neutral`, `Elements/BookI_SquareLt.lean`).
  Neither is in *this* file, which is stage E20.  The closing section surveys what was then
  missing; it is rescoped and annotated there, and the two cases are **not** alike — see it
  for exactly where each stands.

## How Pythagoras is stated without arithmetic

There is no numeric area on this track, no addition of figures, and no magnitude of any kind.
So "the square on the hypotenuse is equal to the **sum** of the squares on the other two
sides" cannot be an equation.  It is rendered exactly as Euclid himself renders it — as a
**dissection**:

> the square on the hypotenuse is divided into two parts, of which the one is equal to the
> square on the one side and the other is equal to the square on the other side.

In the language of `Elements/Axioms.lean` this is the conjunction

```
Dissect (square on BC) [part₁, part₂] ∧ FigEq part₁ (square on AC) ∧ FigEq part₂ (square on AB)
```

with `Dissect` the (definitional, non-primitive) division-by-chords relation and `FigEq` the
Common-Notion-governed equality of figures.  No `+` occurs, no number occurs, and the two
named parts are the two rectangles `BL` and `CL` Euclid's own diagram exhibits.  This is
*closer* to Euclid than the algebraic `a² + b² = c²` would be: his I.47 is a dissection
argument throughout, and the two halves of his proof are two applications of Prop. 1.41
("a parallelogram is double a triangle on the same base and between the same parallels"),
glued by "doubles of equal things are equal" (`double_congr`, derived from C.N. 2 in
`Elements/Area.lean`).

## DISCLOSED NARROWING — the diagram is given, not constructed

`prop_I_47` takes **the whole of Euclid's figure as hypothesis**: the three squares, the
perpendicular `AL` with its two feet, the lines carrying every side, and the betweenness and
interior-angle facts Euclid reads off the diagram.  It then proves the area conclusion.

This is the same discipline `prop_I_41` and `prop_I_37` already follow one level down — they
too take their parallelograms as given, because the Post.-5 *meets* that would construct them
are not discharged in this repository.  Nothing about the conclusion is weakened by it; what
is not supplied is an existence theorem saying the figure can always be drawn, and the
missing half of that is precisely Prop. 1.46 — not in this file, and proved at stage E23
(`prop_I_46`, `Elements/BookI_43_46.lean`).  The narrowing is
loud, it is in the signature, and it is not hidden in a definition.

**Scope of that narrowing today.**  It is a statement about `prop_I_47`, not about the
repository: `prop_I_47_full` (`Elements/BookI_47_assembly.lean`, stage E27) *does* say
the figure can always be drawn, from `¬ Collinear A B C` and `IsRight B A C` alone.  Which of
the two is the public primary is audit item **A-P1-05** and is not settled here.

## No named hypothesis — `AngSumCongrHyp` is discharged, not threaded (WS-B3, V6)

Euclid uses **Common Notion 2 for angles** verbatim at I.47 ("let the angle `ABC` have been
added to both; thus the whole `DBA` is equal to the whole `FBC` [C.N. 2]"): if equal angles
are added to equal angles, the wholes are equal.  This base states C.N. 2 for straight-lines
(`ElemPlane.cn2_seg`) and for figures (`ElemArea.cn2_fig`) as fields, but not for angles.

It used to be threaded through `prop_I_47`/`prop_I_47_full` as the named hypothesis
`AngSumCongrHyp` (formerly defined in *this* file).  It no longer is.  The abbreviation now
lives at `Elements/BookI_30_34.lean`, next to `AngSum`, and the unconditional witness
`NeutralAngleCN.angSumCongr_neutral` (`Elements/NeutralAngleCN.lean`, imported above) proves
it from the copied-crossbar construction — no `SSSHyp`, no `AngleTransferHyp`, no
`[ElemParallel]`.  `prop_I_47` calls that witness directly at both C.N.-2 steps; it carries
no `cn2ang` binder.

**Why this file can import `NeutralAngleCN` without a cycle.**  `NeutralAngleCN.lean` and its
dependency `CopiedCrossbar.lean` used to import *this* file (`BookI_46_48.lean`), purely to
reach `AngSum`/`AngSumCongrHyp` — so this file could not, in turn, import them without a
cycle.  Now that `AngSum`/`AngSumCongrHyp` live at `BookI_30_34.lean`, both of those files
import `BookI_30_34` directly instead, no longer touch `BookI_46_48` at all, and this file is
free to import `NeutralAngleCN`.  The proof itself was **not** moved into this file — moving
it here would still be circular, since `NeutralAngleCN`/`CopiedCrossbar` need `prop_I_26_asa`
and other content that sits below `BookI_46_48`, not above it.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## Definition 1.22 -/

/--
**Def. 1.22**, the square clause:

> "a square is that which is both right-angled and equilateral."

`Square A B C D` says the quadrilateral with boundary `A → B → C → D` has its four sides
equal and its four angles right.  There is no length and no measure of angle: `SegCong` and
`IsRight` are Euclid's own primitives (Defs. 1.10, and the congruence of straight-lines).
Equilaterality is stated as the three links of the chain `AB ≅ BC ≅ CD ≅ DA`; the fourth
follows by C.N. 1 and is not repeated.
-/
def Square (A B C D : P) : Prop :=
  SegCong A B B C ∧ SegCong B C C D ∧ SegCong C D D A ∧
    IsRight D A B ∧ IsRight A B C ∧ IsRight B C D ∧ IsRight C D A

/--
**The square on the lesser straight-line is less than the square on the greater.**

`FigLt F G` is `Elements/Axioms.lean`'s rendering of Euclid's "the lesser is equal to a part
of the greater": `G` is divided into at least two parts, one of which is equal to `F`.

This lives here, next to `Square`, rather than in `Elements/BookI_48.lean` where Prop. 1.48
itself is proved: `Elements/BookI_SquareLt.lean` needs it to state `squareLtHyp_neutral`, and
that file sits *below* the canonical `prop_I_48` in the import DAG, so the `abbrev` has to sit
somewhere both files can reach without a cycle — this file already carries `Square`, which is
already a dependency of `Elements.BookI_SquareLt` (transitively, through
`Elements.BookI_47_assembly`), so it costs no new import edge anywhere.

**Discharged generically at stage V6, WS-A6.**  `squareLtHyp_neutral`
(`Elements/BookI_SquareLt.lean`) proves this `abbrev` outright over the base — cut off on the
greater a part equal to the lesser, draw the two parallels through the cut point, and the
square on the greater falls into a corner square and (there, gnomon-free) two remaining
parts.  `Elements.prop_I_48` and `Elements.segCong_of_figEq_square`
(`Elements/BookI_48.lean`) call it directly; neither carries `SquareLtHyp` as a premise.
-/
abbrev SquareLtHyp (P : Type u) [ElemPlane P] [ElemArea P] : Prop :=
  ∀ {A B C D E F G H : P}, Square A B C D → Square E F G H → SegLt A B E F →
    FigLt ([A, B, C, D] : Fig P) [E, F, G, H]

/-! ## C.N. 4 for quadrilaterals

Moved here from `Elements/BookI_48.lean` (where Prop. 1.48 is proved) for the same reason
`SquareLtHyp` moved: `Elements/BookI_SquareLt.lean`'s `squareLtHyp_neutral` needs
`figEq_square` for its own closing step, and that file sits below the canonical `prop_I_48`
in the import DAG. Nothing about the statements or proofs changed in the move. -/

/--
AUXILIARY.  **Two quadrilaterals with equal sides and equal diagonals are congruent
figures**, hence equal figures by C.N. 4.  The four sides are the pairs `(0,1)`, `(1,2)`,
`(2,3)`, `(0,3)`; the two diagonals are `(0,2)` and `(1,3)`.  `SegCongAt` quantifies over
*ordered* pairs of distinct indices, so each of the six is used twice, once each way round.
The index bookkeeping is that of `figCong_triangle`, one dimension up.
-/
theorem figCong_quad {A B C D A' B' C' D' : P}
    (h01 : SegCong A B A' B') (h02 : SegCong A C A' C') (h03 : SegCong A D A' D')
    (h12 : SegCong B C B' C') (h13 : SegCong B D B' D') (h23 : SegCong C D C' D') :
    FigCong ([A, B, C, D] : Fig P) [A', B', C', D'] := by
  refine ⟨[A, B, C, D], Or.inl (rot_refl _), rfl, ?_⟩
  intro a b ha hb _ _ hab
  match a, b, ha, hb, hab with
  | 0, 0, _, _, hab => exact absurd rfl hab
  | 1, 1, _, _, hab => exact absurd rfl hab
  | 2, 2, _, _, hab => exact absurd rfl hab
  | 3, 3, _, _, hab => exact absurd rfl hab
  | 0, 1, _, _, _ => exact h01
  | 1, 0, _, _, _ => exact segCong_flip_left (segCong_flip_right h01)
  | 0, 2, _, _, _ => exact h02
  | 2, 0, _, _, _ => exact segCong_flip_left (segCong_flip_right h02)
  | 0, 3, _, _, _ => exact h03
  | 3, 0, _, _, _ => exact segCong_flip_left (segCong_flip_right h03)
  | 1, 2, _, _, _ => exact h12
  | 2, 1, _, _, _ => exact segCong_flip_left (segCong_flip_right h12)
  | 1, 3, _, _, _ => exact h13
  | 3, 1, _, _, _ => exact segCong_flip_left (segCong_flip_right h13)
  | 2, 3, _, _, _ => exact h23
  | 3, 2, _, _, _ => exact segCong_flip_left (segCong_flip_right h23)
  | _ + 4, _, ha, _, _ => exact absurd ha (by simp)
  | _, _ + 4, _, hb, _ => exact absurd hb (by simp)

/-- AUXILIARY.  Quadrilaterals with equal sides and equal diagonals are equal figures.
C.N. 4. -/
theorem figEq_quad [ElemArea P] {A B C D A' B' C' D' : P}
    (h01 : SegCong A B A' B') (h02 : SegCong A C A' C') (h03 : SegCong A D A' D')
    (h12 : SegCong B C B' C') (h13 : SegCong B D B' D') (h23 : SegCong C D C' D') :
    FigEq ([A, B, C, D] : Fig P) [A', B', C', D'] :=
  ElemArea.cn4_fig (figCong_quad h01 h02 h03 h12 h13 h23)

/-! ## Squares on equal straight-lines -/

/--
**Squares on equal straight-lines are equal figures.**

Euclid says this in one breath at Prop. 1.48 ("`DA` is equal to `AB`, so the square on `DA`
is equal to the square on `AB`").  Here it is a theorem.  The four sides are equal by the
equilaterality of each square chained through C.N. 1; the two diagonals are equal by
Prop. 1.4 applied at the two vertices they subtend, the included angles being right and
therefore equal [Post. 4]; and the whole is C.N. 4 for figures.

No area principle is used — only congruence.  In particular this does **not** consume
C.N. 5.
-/
theorem figEq_square [ElemDim P] [ElemSAS P] [ElemAngles P] [ElemArea P]
    {A B C D A' B' C' D' : P}
    (h : Square A B C D) (h' : Square A' B' C' D') (hside : SegCong A B A' B') :
    FigEq ([A, B, C, D] : Fig P) [A', B', C', D'] := by
  obtain ⟨s₁, s₂, s₃, r₀, r₁, -, -⟩ := h
  obtain ⟨s₁', s₂', s₃', r₀', r₁', -, -⟩ := h'
  -- the four sides, by C.N. 1 along each square's equilateral chain
  have hBC : SegCong B C B' C' :=
    segCong_trans' (segCong_trans' (segCong_symm s₁) hside) s₁'
  have hCD : SegCong C D C' D' :=
    segCong_trans' (segCong_trans' (segCong_symm s₂) hBC) s₂'
  have hDA : SegCong D A D' A' :=
    segCong_trans' (segCong_trans' (segCong_symm s₃) hCD) s₃'
  have hAD : SegCong A D A' D' := segCong_flip_left (segCong_flip_right hDA)
  -- the two diagonals, by Prop. 1.4 at the vertices they subtend
  have hncBAC : ¬ Collinear B A C := fun ⟨l, hB, hA, hC⟩ => r₁.1 ⟨l, hA, hB, hC⟩
  have hncBAC' : ¬ Collinear B' A' C' := fun ⟨l, hB, hA, hC⟩ => r₁'.1 ⟨l, hA, hB, hC⟩
  have hncABD : ¬ Collinear A B D := fun ⟨l, hA, hB, hD⟩ => r₀.1 ⟨l, hD, hA, hB⟩
  have hncABD' : ¬ Collinear A' B' D' := fun ⟨l, hA, hB, hD⟩ => r₀'.1 ⟨l, hD, hA, hB⟩
  have hAC : SegCong A C A' C' :=
    (prop_I_4 hncBAC hncBAC' (segCong_flip_left (segCong_flip_right hside)) hBC
      (ElemAngles.post_4 r₁ r₁')).1
  have hangD : AngCong B A D B' A' D' :=
    angCong_trans' (angCong_trans' (ElemPlane.angCong_rev B A D)
      (ElemAngles.post_4 r₀ r₀')) (ElemPlane.angCong_rev D' A' B')
  have hBD : SegCong B D B' D' := (prop_I_4 hncABD hncABD' hside hAD hangD).1
  exact figEq_quad hside hAC hAD hBC hBD hCD

/-! ## Small helpers -/

/-- AUXILIARY.  A point of one of two parallels is off the other. -/
theorem off_of_parallel {g h : Line P} (hpar : Parallel g h) {X : P} (hX : On X g) :
    ¬ On X h := fun hx => hpar.2 ⟨X, hX, hx⟩

/-- AUXILIARY.  A point of one of two parallels is distinct from a point of the other. -/
theorem ne_of_parallel {g h : Line P} (hpar : Parallel g h) {X Y : P}
    (hX : On X g) (hY : On Y h) : X ≠ Y := fun he => hpar.2 ⟨X, hX, he ▸ hY⟩

/-! ### `figCong_triangle` and `figEq_triangle` have moved

Both were proved here at stage E30 and are now in `Elements/Area.lean` (§ "L3b"), which this
file imports transitively, so every use below is unchanged.  They moved because the
whole-figure clause of Prop. 1.4 — `prop_I_4_figure`, the repair of audit finding
**V3-CUR-001** — is stated at the first point above the area layer at which it is
expressible, and `figEq_triangle` is the bridge it needs.  Nothing about either proof
changed in the move. -/

/-! ## The third producer: a parallelogram cut by a chord across two opposite sides

`Elements/Area.lean` proves two producers — the cevian cut of a triangle and the diagonal cut
of a parallelogram.  Prop. 1.47 needs a third, and it is **proved here, not assumed**: the
square on the hypotenuse is divided by the straight-line `LM` into the two rectangles `BL`
and `CL`, and `LM` joins an interior point of one side to an interior point of the opposite
side.  This is `CutChain`'s fourth case (edge-interior point to edge-interior point), the only
one no earlier stage has inhabited. -/

/--
**The transversal chord** — a parallelogram `BDEC` (with `BD ∥ CE` and `BC ∥ DE`) is divided
by the straight-line joining a point `M` interior to the side `DE` to a point `L` interior to
the opposite side `CB` into the two figures `MECL` and `LBDM`, provided the chord itself lies
on a line parallel to `BD`, so that both pieces are again parallelograms.

Both pieces are convex by `convexFig_parallelogram`; the whole is convex the same way; the
chord data is `CutChain`'s fourth disjunct.  Euclid draws exactly this at Prop. 1.47 and
argues for none of it.
-/
theorem dissect_parallelogram_chord [ElemDim P] {bd ce bc de al : Line P}
    {B C D E L M : P}
    (hpar₁ : Parallel bd ce) (hpar₂ : Parallel bc de)
    (hpar₃ : Parallel al bd) (hpar₄ : Parallel al ce)
    (hBbd : On B bd) (hDbd : On D bd) (hCce : On C ce) (hEce : On E ce)
    (hBbc : On B bc) (hCbc : On C bc) (hLbc : On L bc)
    (hDde : On D de) (hEde : On E de) (hMde : On M de)
    (hLal : On L al) (hMal : On M al)
    (hL : Btw C L B) (hM : Btw D M E) :
    Dissect ([B, D, E, C] : Fig P) [[M, E, C, L], [L, B, D, M]] := by
  have hML : M ≠ L := ne_of_parallel (parallel_symm hpar₂) hMde hLbc
  -- the whole square, and the two pieces, are convex figures
  have hwhole : ConvexFig ([B, D, E, C] : Fig P) :=
    convexFig_parallelogram hpar₁ hpar₂ hBbd hDbd hCce hEce hBbc hCbc hDde hEde
  have hpiece₁ : ConvexFig ([M, E, C, L] : Fig P) :=
    convexFig_parallelogram (parallel_symm hpar₂) hpar₄ hMde hEde hLbc hCbc hMal hLal
      hEce hCce
  have hpiece₂ : ConvexFig ([L, B, D, M] : Fig P) :=
    convexFig_parallelogram hpar₂ hpar₃ hLbc hBbc hMde hDde hLal hMal hBbd hDbd
  have hcut : Cut ([B, D, E, C] : Fig P) M L [M, E, C, L] [L, B, D, M] :=
    ⟨Or.inl hwhole, hpiece₁, hpiece₂, hML, [E, C], [B, D], rfl, rfl,
      Or.inr (Or.inr (Or.inr ⟨D, E, [], C, B, [], ⟨[B], [D, E, C], rfl, rfl⟩, rfl, rfl,
        hM, hL⟩))⟩
  exact Dissect.cut (pre := []) (post := []) (Dissect.refl hwhole) hcut

/--
**A guard `Elements/Area.lean` left open — `PLAN-AREA` §5.6.3, now refuted (conditionally).**

That file records the reading `FigEq F G := F.length = G.length` as *not* refuted, and says
exactly what refuting it would need: "a convex **quadrilateral** producer with an edge-interior
cut point, which this stage does not build".  `dissect_parallelogram_chord` is that producer,
so the refutation is available here: the chord divides a four-vertex figure into two
four-vertex figures, and under the length reading the whole would be equal to a part, against
C.N. 5.

**Conditional, and stated so**: the hypothesis is that one such configuration exists — the
whole parallelogram and its chord are taken as data, not built.  Contrast
`figEq_all_true_refutes_cn5`, which is unconditional because `ElemDim` plus Prop. 1.10 build
its configuration outright.

*Two reasons this paragraph used to give for the conditionality have lapsed, and are
corrected here rather than left standing.*  It said the construction "needs the Post.-5 meets
this repository has not discharged": the meet is **not** a Post.-5 obligation and has been
discharged since stage E25 — `lines_meet_of_not_parallel` and `exists_parallel_completion`
(`lines_meet_of_not_parallel` and `exists_parallel_completion`,
now `Elements/Meet.lean`), with the order fact in
`parallelogram_completion_order` (`Elements/BookI_diagram.lean`).  And it called that "the same boundary Prop. 1.46 runs
into below": `prop_I_46` (`Elements/BookI_43_46.lean`, stage E23) is an unconditional
existence theorem and runs into no such boundary.  **What remains true is the conditionality
itself** — nothing in the repository yet builds a parallelogram-with-transversal in every
model of the base.  Whether that is now within reach, and whether this guard should therefore
be restated unconditionally, is `PLAN-AREA` §5.6.3's call and is not decided here.
-/
theorem length_figEq_refutes_cn5 [ElemDim P] [ElemArea P] [ElemAreaCN5 P]
    {bd ce bc de al : Line P} {B C D E L M : P}
    (hpar₁ : Parallel bd ce) (hpar₂ : Parallel bc de)
    (hpar₃ : Parallel al bd) (hpar₄ : Parallel al ce)
    (hBbd : On B bd) (hDbd : On D bd) (hCce : On C ce) (hEce : On E ce)
    (hBbc : On B bc) (hCbc : On C bc) (hLbc : On L bc)
    (hDde : On D de) (hEde : On E de) (hMde : On M de)
    (hLal : On L al) (hMal : On M al)
    (hL : Btw C L B) (hM : Btw D M E)
    (hlen : ∀ F G : Fig P, F.length = G.length → FigEq F G) : False := by
  have hdis := dissect_parallelogram_chord hpar₁ hpar₂ hpar₃ hpar₄
    hBbd hDbd hCce hEce hBbc hCbc hLbc hDde hEde hMde hLal hMal hL hM
  exact ElemAreaCN5.cn5_fig (Q := [M, E, C, L]) hdis (by simp) (by simp)
    (hlen _ _ rfl)

/-! ## Proposition 1.47 -/

/--
**Proposition 1.47 — PYTHAGORAS.**

> In a right-angled triangle, the square on the side subtending the right angle is equal to
> the squares on the sides containing the right angle.

Stated as a **dissection**, which is how Euclid states and proves it and the only way it can
be stated on a base with no arithmetic (file header):

> `Dissect [B,D,E,C] [[M,E,C,L], [L,B,D,M]]` — the square on the hypotenuse `BC` is divided
> into two figures — together with `FigEq [M,E,C,L] [A,C,K,H]` and
> `FigEq [L,B,D,M] [A,B,F,G]` — the one part is equal to the square on `AC`, the other to the
> square on `AB`.

Euclid's letters throughout.  `ABC` is the triangle, right-angled at `A`; `BDEC` is the square
on `BC`, `ABFG` the square on `AB`, `ACKH` the square on `AC`; `AL` is drawn through `A`
parallel to `BD` and `CE`, meeting `BC` at `L` and `DE` at `M`.  `P₁ … P₄` are the four
parallelogram-completions that `prop_I_41` inherits from `prop_I_37`, and `G`, `A`, `C` and
`H`, `A`, `B` lying in straight-lines is Euclid's appeal to Prop. 1.14, supplied here as the
betweenness hypotheses `Btw G A C` and `Btw H A B`.

The proof is Euclid's, unchanged:

* `∠DBC` and `∠FBA` are right, hence equal [Post. 4]; adding `∠ABC` to each, `∠ABD = ∠FBC`
  [C.N. 2 for angles, discharged unconditionally by `NeutralAngleCN.angSumCongr_neutral`].
* `BD = BC` and `BA = BF`, the sides of squares; so the triangles `ABD` and `FBC` are equal
  [Prop. 1.4, SAS], hence equal figures [C.N. 4].
* The rectangle `BL` is double the triangle `ABD`, on the same base `BD` and between the same
  parallels `BD`, `AL` [Prop. 1.41]; the square `ABFG` is double the triangle `FBC`, on the
  same base `FB` and between the same parallels `FB`, `GC` [Prop. 1.41].
* Doubles of equal things are equal [C.N. 2, in the derived form `double_congr`], so the
  rectangle `BL` is equal to the square `ABFG`.
* The same argument on the other side gives the rectangle `CL` equal to the square `ACKH`.
* And `LM` divides the square `BDEC` into `BL` and `CL` — proved above, not assumed.

**DISCLOSED NARROWING**: the figure is given, not constructed; see the file header.  What is
proved is the whole area content of the proposition, from Props. 1.4, 1.41, C.N. 2 and C.N. 4.
-/
theorem prop_I_47 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    {bc bd de ce al hab gac bf fg ck hk : Line P}
    {A B C D E F G H K L M : P}
    -- the three squares
    (hsqBC : Square B D E C) (hsqAB : Square A B F G) (hsqAC : Square A C K H)
    -- the parallels of the three squares, and of the straight-line `AL`
    (hp_bd_ce : Parallel bd ce) (hp_bc_de : Parallel bc de)
    (hp_al_bd : Parallel al bd) (hp_al_ce : Parallel al ce)
    (hp_hab_fg : Parallel hab fg) (hp_gac_bf : Parallel gac bf)
    (hp_gac_hk : Parallel gac hk) (hp_hab_ck : Parallel hab ck)
    -- incidences
    (hBbc : On B bc) (hCbc : On C bc) (hLbc : On L bc)
    (hBbd : On B bd) (hDbd : On D bd)
    (hDde : On D de) (hEde : On E de) (hMde : On M de)
    (hCce : On C ce) (hEce : On E ce)
    (hAal : On A al) (hLal : On L al) (hMal : On M al)
    (hHhab : On H hab) (hAhab : On A hab) (hBhab : On B hab)
    (hGgac : On G gac) (hAgac : On A gac) (hCgac : On C gac)
    (hBbf : On B bf) (hFbf : On F bf) (hFfg : On F fg) (hGfg : On G fg)
    (hCck : On C ck) (hKck : On K ck) (hHhk : On H hk) (hKhk : On K hk)
    -- the betweennesses Euclid reads off the diagram
    (hL : Btw C L B) (hM : Btw D M E)
    -- the two angle decompositions of Euclid's C.N.-2 step, on each side
    (hiABD : InteriorAngle A B D C) (hiCBF : InteriorAngle C B F A)
    (hiACE : InteriorAngle A C E B) (hiBCK : InteriorAngle B C K A) :
    Dissect ([B, D, E, C] : Fig P) [[M, E, C, L], [L, B, D, M]] ∧
      FigEq ([M, E, C, L] : Fig P) [A, C, K, H] ∧
      FigEq ([L, B, D, M] : Fig P) [A, B, F, G] := by
  obtain ⟨hs₁, hs₂, hs₃, hrCBD, -, -, hrECB⟩ := hsqBC
  obtain ⟨ht₁, -, -, -, hrABF, -, -⟩ := hsqAB
  obtain ⟨hu₁, -, -, -, hrACK, -, -⟩ := hsqAC
  -- ---------------------------------------------------------------- sides of the squares
  have hBDBC : SegCong B D B C :=
    segCong_flip_right (segCong_trans' (segCong_trans' hs₁ hs₂) hs₃)
  have hCECB : SegCong C E C B := segCong_flip_left hs₃
  have hBABF : SegCong B A B F := segCong_flip_left ht₁
  have hCACK : SegCong C A C K := segCong_flip_left hu₁
  -- ---------------------------------------------------------------- the two dissections
  have hdis : Dissect ([B, D, E, C] : Fig P) [[M, E, C, L], [L, B, D, M]] :=
    dissect_parallelogram_chord hp_bd_ce hp_bc_de hp_al_bd hp_al_ce
      hBbd hDbd hCce hEce hBbc hCbc hLbc hDde hEde hMde hLal hMal hL hM
  -- ---------------------------------------------------------------- non-degeneracies
  have hAbd : ¬ On A bd := off_of_parallel hp_al_bd hAal
  have hAce : ¬ On A ce := off_of_parallel hp_al_ce hAal
  have hCbf : ¬ On C bf := off_of_parallel hp_gac_bf hCgac
  have hBck : ¬ On B ck := off_of_parallel hp_hab_ck hBhab
  have hBD : B ≠ D := ne_of_parallel hp_bc_de hBbc hDde
  have hCE : C ≠ E := ne_of_parallel hp_bc_de hCbc hEde
  have hBF : B ≠ F := ne_of_parallel hp_hab_fg hBhab hFfg
  have hCK : C ≠ K := ne_of_parallel hp_gac_hk hCgac hKhk
  have hncBAD : ¬ Collinear B A D := fun hc =>
    not_collinear_of_off_line hBD hBbd hDbd hAbd hc.perm₂₃
  have hncBFC : ¬ Collinear B F C := not_collinear_of_off_line hBF hBbf hFbf hCbf
  have hncCAE : ¬ Collinear C A E := fun hc =>
    not_collinear_of_off_line hCE hCce hEce hAce hc.perm₂₃
  have hncCKB : ¬ Collinear C K B := not_collinear_of_off_line hCK hCck hKck hBck
  -- ---------------------------------------------------- the C.N.-2 angle step at `B`
  have hangB : AngCong A B D F B C := by
    have h₁ : AngSum A B C C B D A B D :=
      ⟨C, hiABD, angCong_refl A B C, angCong_refl C B D⟩
    have h₂ : AngSum C B A A B F C B F :=
      ⟨A, hiCBF, angCong_refl C B A, angCong_refl A B F⟩
    have key : AngCong A B D C B F :=
      NeutralAngleCN.angSumCongr_neutral h₁ h₂ (ElemPlane.angCong_rev A B C)
        (ElemAngles.post_4 hrCBD hrABF)
    exact angCong_trans' key (ElemPlane.angCong_rev C B F)
  -- ---------------------------------------------------- the C.N.-2 angle step at `C`
  have hangC : AngCong A C E K C B := by
    have h₁ : AngSum A C B B C E A C E :=
      ⟨B, hiACE, angCong_refl A C B, angCong_refl B C E⟩
    have h₂ : AngSum B C A A C K B C K :=
      ⟨A, hiBCK, angCong_refl B C A, angCong_refl A C K⟩
    have hright : AngCong B C E A C K :=
      angCong_trans' (ElemPlane.angCong_rev B C E) (ElemAngles.post_4 hrECB hrACK)
    have key : AngCong A C E B C K :=
      NeutralAngleCN.angSumCongr_neutral h₁ h₂ (ElemPlane.angCong_rev A C B) hright
    exact angCong_trans' key (ElemPlane.angCong_rev B C K)
  -- ---------------------------------------------------- the two SAS congruences [Prop. 1.4]
  have hADFC : SegCong A D F C :=
    (prop_I_4 hncBAD hncBFC hBABF hBDBC hangB).1
  have hAEKB : SegCong A E K B :=
    (prop_I_4 hncCAE hncCKB hCACK hCECB hangC).1
  have hfeq₁ : FigEq ([A, D, B] : Fig P) [F, C, B] :=
    figEq_triangle hADFC
      (segCong_flip_right (segCong_flip_left hBDBC))
      (segCong_flip_right (segCong_flip_left hBABF))
  have hfeq₂ : FigEq ([A, E, C] : Fig P) [K, B, C] :=
    figEq_triangle hAEKB
      (segCong_flip_right (segCong_flip_left hCECB))
      (segCong_flip_right (segCong_flip_left hCACK))
  -- ---------------------------------------------------- four applications of Prop. 1.41
  have hd₁ : Double ([M, D, B, L] : Fig P) [A, D, B] :=
    prop_I_41 hp_al_bd (parallel_symm hp_bc_de)
      hLal hAal hMal hDbd hBbd hMde hDde hLbc hBbc
  have hd₂ : Double ([G, F, B, A] : Fig P) [C, F, B] :=
    prop_I_41 hp_gac_bf (parallel_symm hp_hab_fg)
      hAgac hCgac hGgac hFbf hBbf hGfg hFfg hAhab hBhab
  have hd₃ : Double ([M, E, C, L] : Fig P) [A, E, C] :=
    prop_I_41 hp_al_ce (parallel_symm hp_bc_de)
      hLal hAal hMal hEce hCce hMde hEde hLbc hCbc
  have hd₄ : Double ([H, K, C, A] : Fig P) [B, K, C] :=
    prop_I_41 hp_hab_ck (parallel_symm hp_gac_hk)
      hAhab hBhab hHhab hKck hCck hHhk hKhk hAgac hCgac
  -- ---------------------------------------------------- doubles of equal things are equal
  have hd₂' : Double ([G, F, B, A] : Fig P) [F, C, B] :=
    double_congr_right hd₂
      (figEq_trans (figEq_reverse [C, F, B]) (figEq_rot ⟨[B], [F, C], rfl, rfl⟩))
  have hd₄' : Double ([H, K, C, A] : Fig P) [K, B, C] :=
    double_congr_right hd₄
      (figEq_trans (figEq_reverse [B, K, C]) (figEq_rot ⟨[C], [K, B], rfl, rfl⟩))
  have hhalf₁ : FigEq ([M, D, B, L] : Fig P) [G, F, B, A] := double_congr hd₁ hd₂' hfeq₁
  have hhalf₂ : FigEq ([M, E, C, L] : Fig P) [H, K, C, A] := double_congr hd₃ hd₄' hfeq₂
  refine ⟨hdis, ?_, ?_⟩
  · exact figEq_trans hhalf₂ (figEq_reverse [H, K, C, A])
  · exact figEq_trans (figEq_reverse [L, B, D, M])
      (figEq_trans hhalf₁ (figEq_reverse [G, F, B, A]))

/-! ## What is NOT in this file

**Scope.**  Both items below are about *this file at stage E20*.  Both propositions have
since been proved, and the two cases are different in kind: for Prop. 1.46 the survey below
was **right that nothing was blocked**, and the stated reason for leaving it out was budget,
not obstruction; for Prop. 1.48 the diagnosis was right too, and the proposition was reached
by *moving* the obligation it names into the signature rather than by discharging it.  Each
item says so in place.

* **Prop. 1.46** (to construct a square on a given straight-line) — **PROVED at stage E23**,
  `prop_I_46` (`Elements/BookI_43_46.lean`), and as a genuine existence theorem: nothing
  about the figure is assumed.  Not in this file, where the
  route it would take was surveyed rather than walked.  Nothing in it looks blocked; it is
  long.  Erect the perpendicular at `A` [Prop. 1.11], cut off on it `AD ≅ AB`
  [`segment_transfer`, with `ElemAngleArm` carrying the right angle along the arm to `D`],
  draw the parallel to `AB` through `D` and the parallel to `AD` through `B` [Prop. 1.31], and
  obtain their meet `E` from Prop. 1.30 — a line through `B` cannot be parallel to a parallel
  of `AB`, so it is not parallel to `DE`, so by Def. 1.23 the two either coincide or meet, and
  coincidence is excluded the same way.  Prop. 1.34 on `ABED`, applied twice (once to each
  naming of the parallelogram), then gives the four equal sides and both pairs of opposite
  angles equal, so `∠ABE` right and `∠ADE` right would follow from each other.

  **The two remaining steps, and why they were not taken here.**  (i) `∠DAB` and `∠ABE` are
  the co-interior angles of the transversal `AB` across the parallels `AD`, `BE`, so
  Prop. 1.29 gives `SumTwoRight D A B A B E` — but Prop. 1.29 is stated against a
  `TransConfig`, a fifteen-field incidence-and-order record that has to be built by hand for
  this figure.  (ii) That yields `∠ABE` *congruent to a right angle*, which is **not the same
  as** `IsRight A B E`: `IsRight` is an existential over **one** production of the first arm,
  deliberately weaker than Def. 1.10 (see its doc-comment in `Elements/Axioms.lean`), so the
  congruence has to be pushed through Prop. 1.13's "supplements of equal angles are equal" at
  the vertex `B` to produce the required witness.  Both steps are available in this
  repository; neither is short, and the stage budget was spent on Prop. 1.47.  This is a
  survey, not a proof, and it is recorded as such.

  Consequence, stated plainly: this stage proves Pythagoras **of** squares, and does not prove
  that a square exists on every straight-line.

  *How stage E23 actually did it, and where this survey was wrong in detail.*  The survey's
  verdict — not blocked, merely long — held.  Its **route** did not, in two places.  (i) It
  proposes to get the fourth vertex `E` as a *meet*, "from Prop. 1.30"; at stage E20 there was
  no `prop_I_30` in the repository at all (`Elements/BookI_30.lean` is later), so that step
  was not available as written.  E23 needs no meet: it cuts `E` off *along* the parallel by
  segment transfer and gets the parallelogram from **Prop. 1.33**.  (ii) The survey's step
  (ii) — pushing "congruent to a right angle" through Prop. 1.13 at the vertex — was replaced
  by a general auxiliary, `isRight_congr` (`Elements/BookI_43_46.lean`), which is the
  unrestricted form of this file's own `isRight_of_angCong` and is what the square needs,
  since its right angles sit at *different* vertices.

* **Prop. 1.48** (the converse) — **PROVED at stage E22**, `prop_I_48`
  (`prop_I_48`, `Elements/BookI_48.lean`), and **since WS-A5 (V6) with every auxiliary
  constructed**: the point `D`, its perpendicular equal segment, the two auxiliary squares
  and Prop. 1.47's dissection are built there from Props. 1.11, 1.3 and `prop_I_47_full`.
  Not in this file.  **The diagnosis below is not retracted and was not circumvented: it was
  *relocated*, and has since been discharged.**  Of the "two missing pieces" it names, the
  first was threaded exactly as predicted (`SSSHyp`) until WS-B1 (V6) removed it repository-
  wide; the second — the existence of the square on `AD` — is now supplied by
  `prop_I_47_full`, itself resting on `prop_I_46`.  The paragraph's obligations for an
  *unconditional* I.48 are therefore met, save one it did not foresee: `SquareLtHyp`, the
  sole named hypothesis `prop_I_48` carried until WS-A6 discharged it
  (`squareLtHyp_neutral`, `Elements/BookI_SquareLt.lean`) — `prop_I_48` is now unconditional.

  Note for the record that the
  predecessor track's failure mode is not available here: there, the converse came out *false*
  on the base because the all-areas-zero reading satisfied every area axiom, and here the
  analogous all-figures-equal reading is refuted outright by
  `Elements/Area.lean`'s `figEq_all_true_refutes_cn5`, a theorem about every model.  What
  blocks I.48 is not that; it is that Euclid's proof erects a perpendicular `AD` equal to `AB`
  and then argues from Prop. 1.47 applied to the *constructed* triangle back to the given one
  by Prop. 1.8 (SSS) — and I.8 is genuinely underivable in this base (`docs/PLAN-I7-I8.md`
  §6), so it would have to be threaded as `SSSHyp`, on top of an existence obligation for the
  square on `AD` that Prop. 1.46 above does not supply.  Two missing pieces, not one.

## Audit -/

/-- info: 'Elements.dissect_parallelogram_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dissect_parallelogram_chord

/-- info: 'Elements.length_figEq_refutes_cn5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms length_figEq_refutes_cn5

/-- info: 'Elements.prop_I_47' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_47

end Elements
