module

public import Elements.Area
public import Elements.BookI_35_order

@[expose] public section


/-!
# Book I, the area block — what this stage reached

The area layer is `Elements/Axioms.lean` (its three classes) and `Elements/Area.lean` (its
calculus, its producers and its guards).  This file holds the propositions stated *in* figure
equality.

**What is here** (stage E19 added §2 and §3 to stage E16's §1):

* the **diagonal clause of Prop. 1.34**, the one clause of that proposition the base could
  not previously express, and the standing prerequisite of Props. 1.35–1.47;
* **Prop. 1.35** — parallelograms on the same base and between the same parallels are equal;
* **Prop. 1.37** — triangles on the same base and between the same parallels are equal.

**Props. 1.36 and 1.38**, the equal-base forms, **are proved one file later**, at stage E21:
`prop_I_36` and `prop_I_38` (`Elements/BookI_36_40.lean`).  They are neither
proved, nor stated, nor assumed *in this file*; nothing here or in `Elements/Area.lean`
presumes them.  The scope of that sentence is this file, not the repository.

**Prop. 1.35 is not proved by Euclid's dissection, and could not be.**  His chord cuts a
triangle between interior points of two *adjacent* edges, which `CutChain`
(`Elements/Axioms.lean`) cannot express — see `prop_I_35`'s doc-comment and
`docs/REPORT-E19.md` §3.  The substitute uses the same subtraction on a different pair of
wholes, and needs neither the meet point `G` nor any trapezium.

Euclid is cited by number against `vendor/fitzpatrick/Book01`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.34, the diagonal clause** — "and a diagonal cuts them in half".

The parallelogram is given exactly as at `prop_I_34`: `A`, `B` on `g` and `C`, `D` on the
parallel `h`; `A`, `C` on `k` and `B`, `D` on the parallel `l`; `i` the diagonal `BC`.  Its
boundary order is `A`, `B`, `D`, `C`.

`prop_I_34` itself could only deliver the *congruence* of the two triangles, because "the
triangle is equal to the triangle" is figure equality and its own file stands below the area
layer — the same limitation the development records at `prop_I_26`, and the one `prop_I_4`
records and `prop_I_4_figure` (`Elements/Area.lean`) repairs.  With the area layer the clause
can be
stated as Euclid states it, and it is here proved: **the parallelogram is double the triangle
the diagonal makes.**  No number two occurs; `Double` is an existential over the dissection
that realises it.

The proof is the one Euclid gives, with his superposition step replaced by this track's
Block C surrogate for C.N. 4: the diagonal dissects the parallelogram (`dissect_parallelogram_diagonal`,
a **theorem** — the predecessor track had to assume it), the two triangles have equal
corresponding sides and equal diagonals by Prop. 1.34, hence are `FigCong`, hence equal by
`cn4_fig`.

Carries `[ElemParallel P]` through Prop. 1.29 only, as `prop_I_34` does; Post. 5 is used
nowhere in the area layer itself.
-/
theorem prop_I_34_diagonal_halves [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P]
    {g h k l i : Line P} {A B C D : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hCk : On C k) (hBl : On B l) (hDl : On D l)
    (hBi : On B i) (hCi : On C i) :
    Double ([A, B, D, C] : Fig P) [B, D, C] := by
  obtain ⟨hABCD, hACBD, -⟩ :=
    prop_I_34 hpar₁ hpar₂ hAg hBg hCh hDh hAk hCk hBl hDl hBi hCi
  -- the two triangles are congruent figures: three pairs of corresponding straight-lines
  have hcong : FigCong ([B, D, C] : Fig P) [C, A, B] := by
    refine ⟨[B, D, C], Or.inl (rot_refl _), rfl, ?_⟩
    intro a b ha hb _ _ hab
    match a, b, ha, hb, hab with
    | 0, 0, _, _, hab => exact absurd rfl hab
    | 1, 1, _, _, hab => exact absurd rfl hab
    | 2, 2, _, _, hab => exact absurd rfl hab
    | 0, 1, _, _, _ => exact segCong_flip_right (segCong_symm hACBD)
    | 1, 0, _, _, _ => exact segCong_flip_left (segCong_symm hACBD)
    | 0, 2, _, _, _ => exact ElemPlane.segCong_rev B C
    | 2, 0, _, _, _ => exact ElemPlane.segCong_rev C B
    | 1, 2, _, _, _ => exact segCong_flip_left (segCong_symm hABCD)
    | 2, 1, _, _, _ => exact segCong_flip_right (segCong_symm hABCD)
    | _ + 3, _, ha, _, _ => exact absurd ha (by simp)
    | _, _ + 3, _, hb, _ => exact absurd hb (by simp)
  exact ⟨[B, D, C], [C, A, B],
    dissect_parallelogram_diagonal hpar₁ hpar₂ hAg hBg hCh hDh hAk hCk hBl hDl,
    figEq_refl _, figEq_symm (ElemArea.cn4_fig hcong)⟩

/--
**Proposition 1.34, complete** — the canonical I.34 of this development.

> "For parallelogrammic figures the opposite sides and angles are equal to one another,
> and a diagonal cuts them in half."

Every clause of Euclid's proposition in one statement, on the parallelogram given exactly as
at `prop_I_34`: `A`, `B` on `g` and `C`, `D` on the parallel `h`; `A`, `C` on `k` and `B`,
`D` on the parallel `l`; `i` the diagonal `BC`, and the boundary order `A`, `B`, `D`, `C`.
The first seven conjuncts are `prop_I_34`'s — the two opposite-side congruences, the two
opposite-angle congruences at the diagonal's ends, the diagonal's alternate angles, and the
two whole-angle sums that dissect the *opposite* angles `∠ABD` and `∠ACD`.  The eighth is
Euclid's own conclusion from those two sums, "the whole (angle) `ABD` is thus equal to the
whole (angle) `ACD`", here **performed**: `AngCong A B D A C D`.  The last is Euclid's fourth
clause, "and a diagonal cuts them in half": the parallelogram is `Double` the triangle `BDC`.

**Composed, not reproved.**  The two components are `prop_I_34` and
`prop_I_34_diagonal_halves`, paired; neither is touched.  The one step performed here is
Euclid's addition, and it is performed with machinery this development already has:
`EuclidOrderI8.angSum_congr` — C.N. 2 for angles, discharged unconditionally and consumed
directly by canonical I.47.  Its instance context is a *strict subset* of this
declaration's, so no class, hypothesis, axiom or interface is added: the eighth conjunct
follows from `prop_I_34`'s own sixth and seventh together with its fourth and fifth, by
reversing the whole angle `∠ACD` and exchanging its two parts so that the summands match
crosswise.  No new geometry.

**Why the halving clause is not in `prop_I_34`, and must not be put there.**  "The triangle
is equal to the triangle" is *figure equality*, so the clause costs `[ElemArea P]` — and
`prop_I_34` lives below the area layer (`Elements/BookI_30_34.lean`), where the whole of
Props. 1.30–1.34 is proved and from which the area layer itself is reached.  Adding the class
to `prop_I_34` would push the area interface down onto every consumer of the congruence
clauses.  So the wide statement is assembled *here*, above the area layer, and the narrow
theorem keeps its pre-area signature: the same arrangement `prop_I_4_figure`
(`Elements/Area.lean`) makes for Prop. 1.4, recorded in `docs/STAGE-DESIGNATION.md` §5.1.
This declaration's instance context is exactly the union of its two components' —
`prop_I_34`'s eight classes plus `[ElemArea P]`.
-/
theorem prop_I_34_full [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    {g h k l i : Line P} {A B C D : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hCk : On C k) (hBl : On B l) (hDl : On D l)
    (hBi : On B i) (hCi : On C i) :
    (SegCong A B C D ∧ SegCong A C B D ∧ AngCong B A C C D B ∧
        AngCong A B C D C B ∧ AngCong B C A C B D ∧
        AngSum A B C C B D A B D ∧ AngSum A C B B C D A C D ∧
        AngCong A B D A C D) ∧
      Double ([A, B, D, C] : Fig P) [B, D, C] := by
  obtain ⟨hAB, hAC, hA, eB, eC, s₁, s₂⟩ :=
    prop_I_34 hpar₁ hpar₂ hAg hBg hCh hDh hAk hCk hBl hDl hBi hCi
  refine ⟨⟨hAB, hAC, hA, eB, eC, s₁, s₂, ?_⟩,
    prop_I_34_diagonal_halves hpar₁ hpar₂ hAg hBg hCh hDh hAk hCk hBl hDl hBi hCi⟩
  -- Euclid's addition step: "the whole `ABD` is equal to the whole `ACD`"  [C.N. 2, angles]
  -- `s₂` with its two summands exchanged and the whole angle reversed, so that the parts
  -- of `s₁` and of `s₂` correspond crosswise, as Euclid pairs them.
  obtain ⟨X, hint, hp₁, hp₂⟩ := s₂
  have s₂' : AngSum B C D A C B D C A :=
    ⟨X, hint.symm, angCong_flip_right hp₂, angCong_flip_right hp₁⟩
  exact angCong_flip_right
    (EuclidOrderI8.angSum_congr s₁ s₂' (angCong_flip_right eB)
      (angCong_flip_right (angCong_symm eC)))

/-! ############################################################################
    # §2  Proposition 1.35
    ############################################################################ -/

section ThirtyFive

/--
AUXILIARY.  **The quadrilateral that carries Prop. 1.35.**

Two parallelograms `ABCD` and `EBCF` stand on the base `BC` of the line `m`, their remaining
vertices `A`, `D`, `E`, `F` on the parallel `g`, in the order `A`, `D`, `E`, `F`.  Then
`A`, `B`, `C`, `F` — the *outer* four of the six points — bound a convex quadrilateral.

The four side conditions are the four ways the figure can be read off the diagram:

* over the edge `AB`, the vertices `C` and `F` are on one side, because `C` is on `DC`,
  which is parallel to `AB`, and `F` is beyond `D` on `g` from `A`;
* over the edge `BC`, `A` and `F` are on one side because both are on `g`, parallel to `m`;
* over the edge `CF`, `A` and `B` are on one side, because `B` is on `EB`, parallel to `CF`,
  and `A` is beyond `E` on `g` from `F`;
* over the edge `FA`, `B` and `C` are on one side because both are on `m`.

**Neutral in itself** — only `sameSide_of_parallel`, `sameSide_of_btw_end` and transitivity
of `SameSide` are used; Post. 5 enters `prop_I_35` through Prop. 1.34 alone.
-/
theorem convexFig_I35_quad {g m k₁ l₁ k₂ l₂ : Line P} {A B C D E F : P}
    (hpar : Parallel g m) (hpar₁ : Parallel k₁ l₁) (hpar₂ : Parallel k₂ l₂)
    (hAg : On A g) (hFg : On F g)
    (hBm : On B m) (hCm : On C m)
    (hDk₁ : On D k₁) (hCk₁ : On C k₁) (hAl₁ : On A l₁) (hBl₁ : On B l₁)
    (hBk₂ : On B k₂) (hEk₂ : On E k₂) (hCl₂ : On C l₂) (hFl₂ : On F l₂)
    (hADF : Btw A D F) (hAEF : Btw A E F) :
    ConvexFig ([A, B, C, F] : Fig P) := by
  have hAB : A ≠ B := fun he => hpar.2 ⟨A, hAg, he ▸ hBm⟩
  have hAC : A ≠ C := fun he => hpar.2 ⟨A, hAg, he ▸ hCm⟩
  have hAF : A ≠ F := ne₁₃_of_btw hADF
  have hBC : B ≠ C := fun he => hpar₁.2 ⟨C, hCk₁, he ▸ hBl₁⟩
  have hBF : B ≠ F := fun he => hpar.2 ⟨F, hFg, he ▸ hBm⟩
  have hCF : C ≠ F := fun he => hpar.2 ⟨F, hFg, he ▸ hCm⟩
  -- the four "off the line" facts
  have hCl₁ : ¬ On C l₁ := fun h => hpar₁.2 ⟨C, hCk₁, h⟩
  have hFl₁ : ¬ On F l₁ := fun h =>
    hpar.2 ⟨B, ElemPlane.line_unique hAF hAl₁ h hAg hFg ▸ hBl₁, hBm⟩
  have hBl₂ : ¬ On B l₂ := fun h => hpar₂.2 ⟨B, hBk₂, h⟩
  have hAl₂ : ¬ On A l₂ := fun h =>
    hpar.2 ⟨C, ElemPlane.line_unique hAF h hFl₂ hAg hFg ▸ hCl₂, hCm⟩
  -- the four side facts, one per edge
  have hsAB : SameSide l₁ C F :=
    sameSide_trans (sameSide_of_parallel (parallel_symm hpar₁) hCk₁ hDk₁)
      (sameSide_of_btw_end (ElemPlane.btw_symm hADF) hAl₁ hFl₁)
  have hsBC : SameSide m A F := sameSide_of_parallel (parallel_symm hpar) hAg hFg
  have hsCF : SameSide l₂ A B :=
    sameSide_trans (sameSide_symm (sameSide_of_btw_end hAEF hFl₂ hAl₂))
      (sameSide_of_parallel (parallel_symm hpar₂) hEk₂ hBk₂)
  have hsFA : SameSide g B C := sameSide_of_parallel hpar hBm hCm
  refine ⟨by simp, ⟨?_, ?_, ?_, by simp, trivial⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact hCF
  · intro e he
    rw [figEdges_quad] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · refine ⟨l₁, hAl₁, hBl₁, ?_⟩
      intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1 | exact absurd rfl h2
          | exact absurd rfl h3 | exact absurd rfl h4
          | exact sameSide_refl hCl₁ | exact sameSide_refl hFl₁
          | exact hsAB | exact sameSide_symm hsAB
    · refine ⟨m, hBm, hCm, ?_⟩
      intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1 | exact absurd rfl h2
          | exact absurd rfl h3 | exact absurd rfl h4
          | exact sameSide_refl hsBC.1 | exact sameSide_refl hsBC.2.1
          | exact hsBC | exact sameSide_symm hsBC
    · refine ⟨l₂, hCl₂, hFl₂, ?_⟩
      intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1 | exact absurd rfl h2
          | exact absurd rfl h3 | exact absurd rfl h4
          | exact sameSide_refl hAl₂ | exact sameSide_refl hBl₂
          | exact hsCF | exact sameSide_symm hsCF
    · refine ⟨g, hFg, hAg, ?_⟩
      intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1 | exact absurd rfl h2
          | exact absurd rfl h3 | exact absurd rfl h4
          | exact sameSide_refl hsFA.1 | exact sameSide_refl hsFA.2.1
          | exact hsFA | exact sameSide_symm hsFA

/--
AUXILIARY — **the general core of Prop. 1.35**, and the only place the subtraction argument
is written down.

The two parallelograms are `ABCD` and `EBCF`, both standing on `BC` of the line `m`, with
`A`, `D`, `E`, `F` on the parallel `g`; `k₁ = DC` is parallel to `l₁ = AB`, and `k₂ = EB` is
parallel to `l₂ = CF`.  The two diagonals Prop. 1.34 needs are joined here [Post. 1] and are
not hypotheses.

The two order facts `Btw A D F` and `Btw A E F` say exactly that **`A` is the first and `F`
the last** of the four upper points: `A` is the foot of the first parallelogram and `F` the
far vertex of the second.  They say nothing about how `D` and `E` fall against each other,
and so this one core covers, in a single argument, all three of

* the **disjoint** case `A D E F` — Euclid's own picture, the only one the transmitted text
  argues;
* the **abutting** case `D = E`;
* the **overlapping** case `A E D F` — Heath's second case.

The mirror images of the three are the same statement with the two parallelograms
interchanged, and `A = E` is the coincident case; `prop_I_35` below dispatches all of them
through `parallelogram_pair_order` (`Elements/BookI_35_order.lean`), which is where the
positional content is *proved*.  **No order is assumed at Prop. 1.35 itself.**

The only step that had to change to reach this generality is the one that produces
`AE ≅ FD`: the pictured case adds `DE` to the equal `AD`, `FE` [C.N. 2], while in general
the two are taken away from the one whole `AF` [C.N. 3, `cn3_seg`].  C.N. 3 covers the
pictured case too, so the case analysis disappears rather than doubling.

**The proof is not Euclid's, and the reason is a limitation of the layer, not a choice.**
Euclid cuts the triangle `EAB` by the straight-line `DG`, where `G` is the meet of `DC` and
`EB` — a chord between interior points of two *adjacent* edges.  `CutChain`
(`Elements/Axioms.lean`) cannot express such a chord: its edge-to-edge case needs the two
edges to occupy four distinct slots of a rotation of the vertex list, which a triangle does
not have.  So Euclid's own dissection is **not available in this layer** (see
`docs/REPORT-E19.md` §3), and with it goes the meet point `G` and the two trapezia.

What is used instead is the same subtraction with a different pair of wholes.  Let `W` be
the quadrilateral `ABCF`.  Then:

* the straight-line `CD`, drawn from the vertex `C` to the point `D` of the edge `FA`, cuts
  `W` into the parallelogram `ABCD` and the triangle `CFD`;
* the straight-line `BE`, drawn from the vertex `B` to the point `E` of the edge `FA`, cuts
  `W` into the parallelogram `EBCF` and the triangle `EAB`;
* the triangles `CFD` and `EAB` are equal, because their corresponding sides are equal:
  `DC ≅ AB` and `EB ≅ FC` are the opposite sides of the two parallelograms [Prop. 1.34], and
  `DF ≅ AE` because `AD ≅ BC ≅ EF` [Prop. 1.34, twice] with `DE` common [C.N. 2];
* so, equal figures being taken from the same figure, the remainders are equal [C.N. 3].

Both cuts are vertex-to-edge chords, which the layer does express, and both convexity
obligations are discharged: the parallelograms by `convexFig_parallelogram`, `W` by
`convexFig_I35_quad`, the triangles by `convexFig_triangle`.  **No dissection is assumed and
no producer is added**: the two `Cut`s are built here from the existing definitions.

Note that Prop. 1.4 is *not* used — the three side-congruences come from Prop. 1.34 and
C.N. 3 for segments alone, so the superposition surrogate `cn4_fig` is reached without SAS.
Carries `[ElemParallel P]` through Prop. 1.29, as `prop_I_34` does.
-/
theorem prop_I_35_core [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P]
    {g m k₁ l₁ k₂ l₂ : Line P} {A B C D E F : P}
    (hpar : Parallel g m) (hpar₁ : Parallel k₁ l₁) (hpar₂ : Parallel k₂ l₂)
    (hAg : On A g) (hDg : On D g) (hEg : On E g) (hFg : On F g)
    (hBm : On B m) (hCm : On C m)
    (hDk₁ : On D k₁) (hCk₁ : On C k₁) (hAl₁ : On A l₁) (hBl₁ : On B l₁)
    (hBk₂ : On B k₂) (hEk₂ : On E k₂) (hCl₂ : On C l₂) (hFl₂ : On F l₂)
    (hADF : Btw A D F) (hAEF : Btw A E F) :
    FigEq ([A, B, C, D] : Fig P) [E, B, C, F] := by
  have hDC : D ≠ C := fun he => hpar.2 ⟨D, hDg, he ▸ hCm⟩
  have hBE : B ≠ E := fun he => hpar.2 ⟨E, hEg, he ▸ hBm⟩
  have hCg : ¬ On C g := fun h => hpar.2 ⟨C, h, hCm⟩
  have hBg : ¬ On B g := fun h => hpar.2 ⟨B, h, hBm⟩
  -- the two diagonals Prop. 1.34 needs  [Post. 1]
  have hAC : A ≠ C := fun he => hCg (he ▸ hAg)
  have hFB : F ≠ B := fun he => hBg (he ▸ hFg)
  obtain ⟨i₁, hAi₁, hCi₁⟩ := ElemPlane.post_1 hAC
  obtain ⟨i₂, hFi₂, hBi₂⟩ := ElemPlane.post_1 hFB
  -- Prop. 1.34 on each parallelogram
  obtain ⟨hDACB, hDCAB, -⟩ :=
    prop_I_34 hpar hpar₁ hDg hAg hCm hBm hDk₁ hCk₁ hAl₁ hBl₁ hAi₁ hCi₁
  obtain ⟨hEFBC, hEBFC, -⟩ :=
    prop_I_34 hpar hpar₂ hEg hFg hBm hCm hEk₂ hBk₂ hFl₂ hCl₂ hFi₂ hBi₂
  -- `AD ≅ BC ≅ EF`, hence `AE ≅ FD`  [C.N. 3 for segments, on the common whole `AF`]
  have hADFE : SegCong A D F E :=
    segCong_trans' (segCong_flip_right (segCong_flip_left hDACB))
      (segCong_symm (segCong_flip_left hEFBC))
  have hAEFD : SegCong A E F D :=
    segCong_flip_right (segCong_flip_left
      (ElemPlane.cn3_seg (ElemPlane.btw_symm hAEF) hADF (segCong_symm hADFE)
        (ElemPlane.segCong_rev F A)))
  -- the three side-congruences of the two triangles
  have hFDEA : SegCong F D E A := segCong_flip_right (segCong_symm hAEFD)
  have hFCEB : SegCong F C E B := segCong_symm hEBFC
  have hDCAB' : SegCong D C A B := hDCAB
  -- convexity of everything in sight
  have hW : ConvexFig ([A, B, C, F] : Fig P) :=
    convexFig_I35_quad hpar hpar₁ hpar₂ hAg hFg hBm hCm hDk₁ hCk₁ hAl₁ hBl₁
      hBk₂ hEk₂ hCl₂ hFl₂ hADF hAEF
  have hP₁ : ConvexFig ([D, A, B, C] : Fig P) :=
    convexFig_parallelogram hpar hpar₁ hDg hAg hCm hBm hDk₁ hCk₁ hAl₁ hBl₁
  have hP₂ : ConvexFig ([B, C, F, E] : Fig P) :=
    convexFig_parallelogram (parallel_symm hpar) hpar₂ hBm hCm hEg hFg hBk₂ hEk₂ hCl₂ hFl₂
  have hT₁ : ConvexFig ([C, F, D] : Fig P) :=
    convexFig_triangle (fun ⟨n, hCn, hFn, hDn⟩ =>
      hCg (ElemPlane.line_unique (Ne.symm' (ne₂₃_of_btw hADF)) hFn hDn hFg hDg ▸ hCn))
  have hT₂ : ConvexFig ([E, A, B] : Fig P) :=
    convexFig_triangle (fun ⟨n, hEn, hAn, hBn⟩ =>
      hBg (ElemPlane.line_unique (Ne.symm' (ne₁₂_of_btw hAEF)) hEn hAn hEg hAg ▸ hBn))
  -- the two chords of `W`
  have hcut₁ : Cut ([A, B, C, F] : Fig P) D C [D, A, B, C] [C, F, D] :=
    ⟨Or.inl hW, hP₁, hT₁, hDC, [A, B], [F], rfl, rfl,
      Or.inr (Or.inr (Or.inl ⟨F, A, [B], [], ⟨[A, B, C], [F], rfl, rfl⟩, rfl, rfl,
        ElemPlane.btw_symm hADF⟩))⟩
  have hcut₂ : Cut ([A, B, C, F] : Fig P) B E [B, C, F, E] [E, A, B] :=
    ⟨Or.inl hW, hP₂, hT₂, hBE, [C, F], [A], rfl, rfl,
      Or.inr (Or.inl ⟨[C], F, A, [], ⟨[A], [B, C, F], rfl, rfl⟩, rfl, rfl,
        ElemPlane.btw_symm hAEF⟩)⟩
  have hd₁ : Dissect ([A, B, C, F] : Fig P) [[D, A, B, C], [C, F, D]] :=
    Dissect.cut (pre := []) (post := []) (Dissect.refl hW) hcut₁
  have hd₂ : Dissect ([A, B, C, F] : Fig P) [[B, C, F, E], [E, A, B]] :=
    Dissect.cut (pre := []) (post := []) (Dissect.refl hW) hcut₂
  -- the two triangles are congruent figures
  have hcong : FigCong ([C, F, D] : Fig P) [E, A, B] := by
    refine ⟨[F, D, C], Or.inl ⟨[C], [F, D], rfl, rfl⟩, rfl, ?_⟩
    intro a b ha hb _ _ hab
    match a, b, ha, hb, hab with
    | 0, 0, _, _, hab => exact absurd rfl hab
    | 1, 1, _, _, hab => exact absurd rfl hab
    | 2, 2, _, _, hab => exact absurd rfl hab
    | 0, 1, _, _, _ => exact hFDEA
    | 1, 0, _, _, _ => exact segCong_flip_right (segCong_flip_left hFDEA)
    | 0, 2, _, _, _ => exact hFCEB
    | 2, 0, _, _, _ => exact segCong_flip_right (segCong_flip_left hFCEB)
    | 1, 2, _, _, _ => exact hDCAB'
    | 2, 1, _, _, _ => exact segCong_flip_right (segCong_flip_left hDCAB')
    | _ + 3, _, ha, _, _ => exact absurd ha (by simp)
    | _, _ + 3, _, hb, _ => exact absurd hb (by simp)
  -- "let the equal triangles be taken from the same figure"  [C.N. 3]
  have hmain : FigEq ([D, A, B, C] : Fig P) [B, C, F, E] :=
    ElemArea.cn3_fig hd₁ hd₂ (figEq_refl _) ⟨ElemArea.cn4_fig hcong, trivial⟩
  exact figEq_trans (figEq_rot ⟨[A, B, C], [D], rfl, rfl⟩)
    (figEq_trans hmain (figEq_symm (figEq_rot ⟨[E], [B, C, F], rfl, rfl⟩)))

/--
**Proposition 1.35.**

> Parallelograms on the same base and between the same parallels are equal.

The two parallelograms are `ABCD` and `EBCF`, both standing on the base `BC` of the line
`m`, with `A`, `D`, `E`, `F` on the parallel `g`; `k₁ = DC` is parallel to `l₁ = AB`, and
`k₂ = EB` is parallel to `l₂ = CF`.  **That is the whole hypothesis.**

**No positional premise, and no supplied diagonal.**  Until V6 this theorem carried
`Btw A D E` and `Btw A E F` — Euclid's pictured order `A`, `D`, `E`, `F` — and two given
diagonals.  Both are now gone: the diagonals are joined inside `prop_I_35_core` [Post. 1],
and the position is *proved*, by `parallelogram_pair_order`
(`Elements/BookI_35_order.lean`).  The four source-permitted configurations are covered as
follows.

* **Disjoint** (`A D E F`), **abutting** (`D = E`) and **overlapping** (`A E D F`):
  `parallelogram_pair_order`'s first disjunct, `Btw A E F ∧ Btw A D F`, and one application
  of `prop_I_35_core`.
* Their **mirror images** (`E F A D`, `F = A`, `E A F D`): the second disjunct,
  `Btw E A D ∧ Btw E F D`, which is the first read from the other parallelogram; the core is
  applied with the two interchanged and the equality reversed.
* **Coincident** (`A = E`): the completion of a foot is unique
  [`parallelogram_completion_unique`, Prop. 1.30], so `D = F` and the two parallelograms are
  one figure.

The mathematics of the equality itself is unchanged and lives in `prop_I_35_core`; see its
doc-comment for why Euclid's own dissection is not available in this layer and what replaces
it.  Carries `[ElemParallel P]` through Prop. 1.29 (via Props. 1.30 and 1.34), as
`prop_I_34` does.
-/
theorem prop_I_35 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P]
    {g m k₁ l₁ k₂ l₂ : Line P} {A B C D E F : P}
    (hpar : Parallel g m) (hpar₁ : Parallel k₁ l₁) (hpar₂ : Parallel k₂ l₂)
    (hAg : On A g) (hDg : On D g) (hEg : On E g) (hFg : On F g)
    (hBm : On B m) (hCm : On C m)
    (hDk₁ : On D k₁) (hCk₁ : On C k₁) (hAl₁ : On A l₁) (hBl₁ : On B l₁)
    (hBk₂ : On B k₂) (hEk₂ : On E k₂) (hCl₂ : On C l₂) (hFl₂ : On F l₂) :
    FigEq ([A, B, C, D] : Fig P) [E, B, C, F] := by
  have hCg : ¬ On C g := fun h => hpar.2 ⟨C, h, hCm⟩
  have hBg : ¬ On B g := fun h => hpar.2 ⟨B, h, hBm⟩
  by_cases hAE : A = E
  · -- the coincident case: one foot, hence one completion  [Prop. 1.30]
    subst hAE
    have hAB : A ≠ B := fun he => hBg (he ▸ hAg)
    have hl₁k₂ : l₁ = k₂ := ElemPlane.line_unique hAB hAl₁ hBl₁ hEk₂ hBk₂
    have hpar₂' : Parallel l₂ l₁ := by rw [hl₁k₂]; exact parallel_symm hpar₂
    have hDF : D = F :=
      parallelogram_completion_unique hCg hpar₁ hpar₂' hDg hFg hDk₁ hCk₁ hCl₂ hFl₂
    rw [hDF]
    exact figEq_refl _
  · rcases parallelogram_pair_order hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
      hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂ hAE with ⟨hAEF, hADF⟩ | ⟨hEAD, hEFD⟩
    · exact prop_I_35_core hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
        hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂ hADF hAEF
    · exact figEq_symm
        (prop_I_35_core hpar (parallel_symm hpar₂) (parallel_symm hpar₁)
          hEg hFg hAg hDg hBm hCm hFl₂ hCl₂ hEk₂ hBk₂ hBl₁ hAl₁ hCk₁ hDk₁ hEFD hEAD)

/-! ### Regression — the five source-permitted configurations

`prop_I_35` has no positional hypothesis, so every configuration is covered by the one
statement; what the five corollaries below add is a *check* that the case analysis inside
`parallelogram_pair_order` really resolves each of them, and to what.  Each takes the
configuration as a hypothesis and returns, besides the equality, the derived order — which
is the thing that used to be assumed.  Work stream WS-A1 of `docs/PLAN-V6.md` lists exactly
these as the regression targets, with coincident and reversed called out. -/

section Regression

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
variable [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
variable {g m k₁ l₁ k₂ l₂ : Line P} {A B C D E F : P}
variable (hpar : Parallel g m) (hpar₁ : Parallel k₁ l₁) (hpar₂ : Parallel k₂ l₂)
variable (hAg : On A g) (hDg : On D g) (hEg : On E g) (hFg : On F g)
variable (hBm : On B m) (hCm : On C m)
variable (hDk₁ : On D k₁) (hCk₁ : On C k₁) (hAl₁ : On A l₁) (hBl₁ : On B l₁)
variable (hBk₂ : On B k₂) (hEk₂ : On E k₂) (hCl₂ : On C l₂) (hFl₂ : On F l₂)

include hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂

/-- REGRESSION.  **The disjoint case** — Euclid's own picture, `A`, `D`, `E`, `F`.  The order
that used to be the hypothesis `Btw A D E` now *implies* the two the proof consumes. -/
theorem prop_I_35_disjoint (hADE : Btw A D E) :
    FigEq ([A, B, C, D] : Fig P) [E, B, C, F] ∧ Btw A E F ∧ Btw A D F := by
  rcases parallelogram_pair_order hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
    hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂ (ne₁₃_of_btw hADE) with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · exact ⟨prop_I_35_core hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
      hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂ h₂ h₁, h₁, h₂⟩
  · exact absurd (ElemPlane.btw_symm h₁) (ElemPlane.btw_asymm hADE)

/-- REGRESSION.  **The abutting case**, `D = E`: the two parallelograms meet along one
straight-line of the upper parallel.  Not a case of the transmitted text at all. -/
theorem prop_I_35_abutting (hDE : D = E) :
    FigEq ([A, B, C, D] : Fig P) [E, B, C, F] ∧ Btw A E F ∧ Btw A D F := by
  have hAD : A ≠ D := fun he => hpar₁.2 ⟨D, hDk₁, he ▸ hAl₁⟩
  rcases parallelogram_pair_order hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
    hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂ (hDE ▸ hAD) with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · exact ⟨prop_I_35_core hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
      hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂ h₂ h₁, h₁, h₂⟩
  · exact absurd (hDE ▸ h₁ : Btw D A D) (fun hb => ne₁₃_of_btw hb rfl)

/-- REGRESSION.  **The overlapping case**, `A`, `E`, `D`, `F` — Heath's second case, which
the transmitted text does not argue.  It is where the pictured proof's C.N. 2 step fails and
`prop_I_35_core`'s C.N. 3 step does not. -/
theorem prop_I_35_overlapping (hAED : Btw A E D) :
    FigEq ([A, B, C, D] : Fig P) [E, B, C, F] ∧ Btw A E F ∧ Btw A D F := by
  rcases parallelogram_pair_order hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
    hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂ (ne₁₂_of_btw hAED) with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · exact ⟨prop_I_35_core hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
      hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂ h₂ h₁, h₁, h₂⟩
  · exact absurd h₁ (ElemPlane.btw_asymm hAED)

/-- REGRESSION.  **The reversed cases**, all of them at once: `E` before `A`, which covers
`E F A D`, `F = A` and `E A F D`.  The derived order is the mirror of the disjoint case's. -/
theorem prop_I_35_reversed (hEAD : Btw E A D) :
    FigEq ([A, B, C, D] : Fig P) [E, B, C, F] ∧ Btw E A D ∧ Btw E F D := by
  rcases parallelogram_pair_order hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
    hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂ (Ne.symm' (ne₁₂_of_btw hEAD))
    with ⟨hAEF, hADF⟩ | ⟨h₁, h₂⟩
  · exact absurd
      (btw_inner (btw_of_onRay_extend (ElemPlane.btw_symm hAEF) (onRay_of_btw hEAD)
          (Ne.symm' (ne₁₃_of_btw hEAD))) (ElemPlane.btw_symm hADF))
      (not_btw_acb hEAD)
  · exact ⟨figEq_symm (prop_I_35_core hpar (parallel_symm hpar₂) (parallel_symm hpar₁)
      hEg hFg hAg hDg hBm hCm hFl₂ hCl₂ hEk₂ hBk₂ hBl₁ hAl₁ hCk₁ hDk₁ h₂ h₁), h₁, h₂⟩

/-- REGRESSION.  **The coincident case**, `A = E`: the second parallelogram *is* the first,
and the theorem says so — its far vertex is `D` as well. -/
theorem prop_I_35_coincident (hAE : A = E) :
    FigEq ([A, B, C, D] : Fig P) [E, B, C, F] ∧ D = F := by
  refine ⟨prop_I_35 hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
    hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂, ?_⟩
  subst hAE
  have hBg : ¬ On B g := fun h => hpar.2 ⟨B, h, hBm⟩
  have hCg : ¬ On C g := fun h => hpar.2 ⟨C, h, hCm⟩
  have hAB : A ≠ B := fun he => hBg (he ▸ hAg)
  have hpar₂' : Parallel l₂ l₁ := by
    rw [ElemPlane.line_unique hAB hAl₁ hBl₁ hEk₂ hBk₂]; exact parallel_symm hpar₂
  exact parallelogram_completion_unique hCg hpar₁ hpar₂' hDg hFg hDk₁ hCk₁ hCl₂ hFl₂

end Regression

end ThirtyFive


/-! ############################################################################
    # §3  Proposition 1.37
    ############################################################################ -/

section ThirtySeven

/--
**Proposition 1.37.**

> Triangles on the same base and between the same parallels are equal.

The triangles are `ABC` and `DBC`, on the base `BC` of the line `m`, with `A` and `D` on the
parallel `g`.  **That is the whole hypothesis**, apart from `B ≠ C`, without which there is
no base.

**THE COMPLETIONS ARE CONSTRUCTED, NOT ASSUMED (V6, work stream WS-A1).**  Euclid completes
each triangle to a parallelogram: "through `B` let `BE` be drawn parallel to `CA`, and
through `C` let `CF` be drawn parallel to `BD`" [Prop. 1.31], *and let each meet the line
`AD` produced*.  Until V6 both completions, their four parallelisms and their order on `g`
(`Btw E A D`, `Btw E D F`) were hypotheses of this theorem, on the ground that Prop. 1.31
supplies the parallel but not the meet.

That ground had already lapsed twice over, and the theorem now says so in its type.  The
meet is **not** a Post.-5 obligation: Def. 1.23 defines parallels as *distinct
straight-lines that do not meet*, so a distinct non-parallel pair meets by the definition
alone (`lines_meet_of_not_parallel`, `Elements/Meet.lean`), and `exists_parallel_completion`
(same file) builds exactly the completion point — twice, here.  The **order** of the four
points, the residue this proposition used to carry, is likewise a theorem and no longer
needed at all: `prop_I_35` is now proved in every configuration
(`parallelogram_pair_order`, `Elements/BookI_35_order.lean`), so the two completions may be
dropped in wherever they fall.

Given them, the proof is Euclid's, unchanged: the two completions are parallelograms on the
same base `BC` between the same parallels, hence equal [Prop. 1.35]; each is double its own
triangle, the diagonal cutting it in half [Prop. 1.34]; and halves of equal things are equal
— the common notion the transmitted text prints **in brackets** at this very proposition, and
this layer's `fig_halves`, whose first consumer this is.
-/
theorem prop_I_37 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    {g m : Line P} {A B C D : P}
    (hpar : Parallel g m)
    (hAg : On A g) (hDg : On D g) (hBm : On B m) (hCm : On C m) (hBC : B ≠ C) :
    FigEq ([A, B, C] : Fig P) [D, B, C] := by
  have hAC : A ≠ C := fun he => hpar.2 ⟨A, hAg, he ▸ hCm⟩
  have hDB : D ≠ B := fun he => hpar.2 ⟨D, hDg, he ▸ hBm⟩
  have hBA : B ≠ A := fun he => hpar.2 ⟨A, hAg, he ▸ hBm⟩
  have hDC : D ≠ C := fun he => hpar.2 ⟨D, hDg, he ▸ hCm⟩
  -- "through `B` let `BE` be drawn parallel to `CA`, and let it meet `AD` produced"
  obtain ⟨q₁, hAq₁, hCq₁⟩ := ElemPlane.post_1 hAC
  obtain ⟨p₁, E, hBp₁, hEp₁, hEg, hpar₁⟩ :=
    exists_parallel_completion (Ne.symm' hBC) hpar hAg hCm hBm hAq₁ hCq₁
  -- "through `C` let `CF` be drawn parallel to `BD`, and let it meet `AD` produced"
  obtain ⟨p₂, hDp₂, hBp₂⟩ := ElemPlane.post_1 hDB
  obtain ⟨q₂, F, hCq₂, hFq₂, hFg, hpar₂⟩ :=
    exists_parallel_completion hBC hpar hDg hBm hCm hDp₂ hBp₂
  have hFB : F ≠ B := fun he => hpar.2 ⟨F, hFg, he ▸ hBm⟩
  obtain ⟨j₁, hBj₁, hAj₁⟩ := ElemPlane.post_1 hBA
  obtain ⟨j₂, hDj₂, hCj₂⟩ := ElemPlane.post_1 hDC
  -- the two completions are parallelograms on `BC` between the same parallels  [Prop. 1.35]
  have h35 : FigEq ([E, B, C, A] : Fig P) [D, B, C, F] :=
    prop_I_35 hpar hpar₁ hpar₂
      hEg hAg hDg hFg hBm hCm hAq₁ hCq₁ hEp₁ hBp₁ hBp₂ hDp₂ hCq₂ hFq₂
  -- each is double its triangle  [Prop. 1.34, the diagonal clause]
  obtain ⟨X₁, X₂, hdX, hX₁, hX₂⟩ :=
    prop_I_34_diagonal_halves (parallel_symm hpar₁) hpar hEp₁ hBp₁ hAq₁ hCq₁ hEg hAg hBm hCm
      hBj₁ hAj₁
  obtain ⟨Y₁, Y₂, hdY, hY₁, hY₂⟩ :=
    prop_I_34_diagonal_halves hpar (parallel_symm hpar₂) hFg hDg hCm hBm
      hFq₂ hCq₂ hDp₂ hBp₂ hDj₂ hCj₂
  -- "and the halves of equal things are equal to one another"
  have hhalf := ElemAreaHalves.fig_halves hdX hdY
    (figEq_trans hX₁ (figEq_symm hX₂)) (figEq_trans hY₁ (figEq_symm hY₂))
    (figEq_trans h35 (figEq_rot ⟨[D, B, C], [F], rfl, rfl⟩))
  exact figEq_trans (figEq_rot ⟨[A], [B, C], rfl, rfl⟩)
    (figEq_trans (figEq_symm hX₁) (figEq_trans hhalf hY₁))

end ThirtySeven

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching this theorem, and nothing
else.  The **Post.-5 boundary**: the dependence is through Prop. 1.29 alone, exactly as for
`prop_I_34`; Fitzpatrick's ledger has Post. 5 cited in Book I only at I.29 and I.44, and I.44
is not reached by this stage. -/

/-- info: 'Elements.prop_I_34_diagonal_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_34_diagonal_halves

/-- info: 'Elements.prop_I_34_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_34_full

/-- info: 'Elements.prop_I_35_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_35_core

/-- info: 'Elements.prop_I_35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_35

/--
info: 'Elements.prop_I_35_overlapping' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_I_35_overlapping

/--
info: 'Elements.prop_I_35_reversed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_I_35_reversed

/--
info: 'Elements.prop_I_35_coincident' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_I_35_coincident

/-- info: 'Elements.prop_I_37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_37

end Elements
