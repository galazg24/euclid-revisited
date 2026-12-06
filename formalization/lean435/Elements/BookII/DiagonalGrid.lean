module

public import Elements.BookII.Vocabulary
public import Elements.BookI_35_order
public import Elements.BookI_38_median

@[expose] public section


/-!
# Book II — the diagonal grid: Def. II.2's geometry, proved  (`B2-RR05`)

> "And in any parallelogrammic figure, let any one whatsoever of the parallelograms about its
> diagonal, (taken) with its two complements, be called a gnomon."  (Def. II.2,
> `vendor/fitzpatrick/Book02/Book2.tex:46-48`)

## The defect this file closes

Finding `B2-REC-F022` (BLOCKING, `handoff/book-ii-repair-v2/audit/RECONCILED_FINDINGS.md`):
"diagonal and gnomon geometry is missing from the source-family content".  Before this file
`AboutDiagonal Pa C₁ C₂ W` was `∃ Pa', Dissect W [Pa, C₁, C₂, Pa']` and `Gnomon` was its
alias — an **arbitrary four-piece dissection**.  Nothing in it said *diagonal*, *parallel*,
*about*, or *complement*: any four convex pieces of any convex figure qualified, which is
precisely the "arbitrary three-piece area sum" requirement `B2-RR05` forbids, and the
"vocabulary names alone" it lists as a forbidden shortcut.

## What Def. II.2 now says, and what is proved about it

`DiagonalGrid g h k l p q i A B C D E F G H K` (`Elements/BookII/Vocabulary.lean`, V17) is
Euclid's figure at Prop. 1.43 — and its fields are **verbatim the antecedent of
`prop_I_43`** (`Elements/BookI_38_median.lean:353`), so that "the so-called complements" of
I.43 and the complements of Def. II.2 are one notion:

* `A, B` on `g` and `D, C` on the parallel `h`; `A, D` on `k` and `B, C` on the parallel `l`
  — the parallelogram, boundary `A → B → C → D`;
* `K` on the diagonal `AC` (line `i`), strictly between `A` and `C`;
* `p ∥ g, h` and `q ∥ k, l`, both through `K`; `p` meets the sides at `H` (on `AD`) and `G`
  (on `BC`), `q` at `E` (on `AB`) and `F` (on `DC`) — the four side points strictly inside
  their sides.

The parallelograms **about the diagonal** are `[H, A, E, K]` (at `A`) and `[G, C, F, K]`
(at `C`); the **complements** are `[K, F, D, H]` and `[K, E, B, G]`.  `AboutDiagonal` says a
grid stands on `W = [A, B, C, D]`, `Pa` is one of the two about-diagonal cells and `C₁`, `C₂`
are the complements; `Gnomon` is Def. II.2's name for it.

Proved here — each kernel-checked, no `sorryAx`, no new class, no new field:

| theorem | content | base |
|---|---|---|
| `DiagonalGrid.btwEKF`, `.btwHKG` | `K` lies between the side points on each parallel — read off the diagram by Euclid, *derived* here from plane separation | `[ElemPlane]` |
| `DiagonalGrid.dissect_cells`, `.dissect_cells'` | the four cells **dissect** the whole, by three chords (the two parallels through `K`) — what the old definition *assumed* | `[ElemPlane]` |
| `DiagonalGrid.complements_figEq` | the two complements are equal — Prop. 1.43 | `prop_I_43`'s base |
| `DiagonalGrid.parallelogram`, `.cell_*` | the whole and every cell are `Parallelogram`s (V16) | `[ElemPlane]` |
| `aboutDiagonal_dissect`, `gnomon_dissect` | **new ⇒ old**: a gnomon's cells do dissect the whole, so nothing provable before is lost | `[ElemPlane]` |
| `gnomon_complements_figEq` | Def. II.2's two complements are equal | `prop_I_43`'s base |

The **converse** of `gnomon_dissect` is not derivable and must not be: an arbitrary four-piece
dissection of a convex figure carries no diagonal and no parallels, so it does not certify a
gnomon.  That asymmetry is the whole content of the repair (`B2-RR05`, regression test
"demonstrate why arbitrary unrelated three-piece sums do not certify the gnomon").

## Why the gnomon is still not a `Fig`  (decision D2 = option A, unchanged)

`Cut` (`Elements/Axioms.lean:1100`) requires **both pieces `ConvexFig`**.  The gnomon —
`[K, F, D, H]`, `[K, E, B, G]` and one about-diagonal cell together — is an L-shaped hexagon:
a `SimpleRectilinearFig` (`Axioms.lean:1037`) but not a `ConvexFig` (`Axioms.lean:998`).  So
`Dissect gnomon [r₁, r₂, r₃]` is derivable (`CutWhole`'s second disjunct admits a concave
*whole*), while `Dissect (whole square) [gnomon, LG]` is **not derivable, ever**, because there
the gnomon would be a *part*.  That second shape is exactly the step II.5, II.6, II.7 and II.8
each write verbatim — *"let LG, which is equal to the square on CD, be added to both"*
(`Book2.tex:359-362`, `:428-434`) — and under option A every such step is an explicit 4-cell
`Dissect` of the whole with the gnomon never named as a part; `dissect_cells` is that
dissection.  The numeral "two complements" is literal and checkable: three figure arguments,
not a list.  **DISCLOSED NARROWING**: Euclid *treats* the triple as one magnitude and this
rendering does not (`JUSTIFIED_REFORMULATION` with a `NOT_REPRESENTABLE(...)` signature,
`method/METHOD-VERSION.md` §3).  "gnomon" occurs 17 times in `Book2.tex` — once in Def. II.2
and 16 times inside proof bodies, in **no enunciation** — so this governs Def. II.2 and the
proof idiom only.

## Orientation conventions

Every cell is written starting at the cut point the chord that produced it starts from,
because `Cut`'s pieces are `X :: α ++ [Y]` and `Y :: β ++ [X]` (`Axioms.lean:1100`) and
`Dissect` is a relation on literal vertex lists.  `prop_I_43` names the complements
`[E, B, G, K]` and `[H, K, F, D]`; these are rotations of `[K, E, B, G]` and `[K, F, D, H]`,
and `figEq_rot` (`Elements/Area.lean:84`) bridges them.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]
variable {g h k l p q i : Line P} {A B C D E F G H K : P}

/-! ## §1  A chord of a convex quadrilateral from one edge to the opposite edge -/

/--
**Edge-to-edge chord of a quadrilateral.**  `F` is a convex figure whose boundary, read from
some vertex, is `U, V, U', V'`; `X` lies inside the edge `UV` and `Y` inside the edge `U'V'`;
both pieces are convex.  Then `XY` cuts `F` into `[X, V, U', Y]` and `[Y, V', U, X]`.  This is
`CutChain`'s fourth disjunct (`Axioms.lean:1051`) with empty arcs, packaged once so that the
three chords of the grid below read alike.
-/
theorem cut_quad_edges {F : Fig P} {U V U' V' X Y : P}
    (hF : ConvexFig F) (hrot : Rot F [U, V, U', V'])
    (h₁ : ConvexFig ([X, V, U', Y] : Fig P)) (h₂ : ConvexFig ([Y, V', U, X] : Fig P))
    (hXY : X ≠ Y) (hX : Btw U X V) (hY : Btw U' Y V') :
    Cut F X Y [X, V, U', Y] [Y, V', U, X] :=
  ⟨Or.inl hF, h₁, h₂, hXY, [V, U'], [V', U], rfl, rfl,
    Or.inr (Or.inr (Or.inr ⟨U, V, [], U', V', [], hrot, rfl, rfl, hX, hY⟩))⟩

namespace DiagonalGrid

variable (c : DiagonalGrid g h k l p q i A B C D E F G H K)
include c

/-! ## §2  Incidences read off the diagram -/

theorem onEg : On E g := onMid_of_btw c.btwAEB c.onAg c.onBg
theorem onHk : On H k := onMid_of_btw c.btwAHD c.onAk c.onDk
theorem onGl : On G l := onMid_of_btw c.btwBGC c.onBl c.onCl
theorem onFh : On F h := onMid_of_btw c.btwDFC c.onDh c.onCh

theorem parPG : Parallel p g := parallel_symm c.parGP
theorem parHP : Parallel h p := parallel_symm c.parPH
theorem parQK : Parallel q k := parallel_symm c.parKQ
theorem parLQ : Parallel l q := parallel_symm c.parQL
theorem parHG : Parallel h g := parallel_symm c.parGH
theorem parLK : Parallel l k := parallel_symm c.parKL

theorem notOnAp : ¬ On A p := fun hx => c.parGP.2 ⟨A, c.onAg, hx⟩
theorem notOnCp : ¬ On C p := fun hx => c.parPH.2 ⟨C, hx, c.onCh⟩
theorem notOnAq : ¬ On A q := fun hx => c.parKQ.2 ⟨A, c.onAk, hx⟩
theorem notOnCq : ¬ On C q := fun hx => c.parQL.2 ⟨C, hx, c.onCl⟩

/-- The two parallels through `K` are two lines: `E` is on `q` and on `g`, and `p ∥ g`. -/
theorem pq_ne : p ≠ q := fun he => c.parGP.2 ⟨E, c.onEg, by rw [he]; exact c.onEq⟩

/-- The diagonal crosses `p` at `K`, so `p` separates `A` from `C`. -/
theorem sepP_AC : Sep p A C := sep_of_btw c.onKp c.notOnAp c.notOnCp c.btwAKC

/-- Likewise `q` separates `A` from `C`. -/
theorem sepQ_AC : Sep q A C := sep_of_btw c.onKq c.notOnAq c.notOnCq c.btwAKC

/-! ## §3  `K` lies between the side points — Euclid reads it off, here it is derived

`E` is on `g` with `A`, and `p ∥ g`, so `E` and `A` are on one side of `p`; `F` is on `h`
with `C`, so `F` and `C` are on one side; `A` and `C` are separated by `p` (§2).  Hence `p`
separates `E` from `F`, and the crossing point of `EF` (on `q`) with `p` is the meet `K`. -/

theorem btwEKF : Btw E K F := by
  have hEA : SameSide p E A := sameSide_of_parallel c.parPG c.onEg c.onAg
  have hCF : SameSide p C F := sameSide_of_parallel c.parPH c.onCh c.onFh
  have h₁ : Sep p A F := sep_of_sep_of_sameSide c.sepP_AC hCF
  have h₂ : Sep p F E := sep_of_sep_of_sameSide (sep_symm h₁) (sameSide_symm hEA)
  exact btw_of_sep_of_meet c.pq_ne c.onKp c.onKq c.onEq c.onFq (sep_symm h₂)

theorem btwHKG : Btw H K G := by
  have hHA : SameSide q H A := sameSide_of_parallel c.parQK c.onHk c.onAk
  have hCG : SameSide q C G := sameSide_of_parallel c.parQL c.onCl c.onGl
  have h₁ : Sep q A G := sep_of_sep_of_sameSide c.sepQ_AC hCG
  have h₂ : Sep q G H := sep_of_sep_of_sameSide (sep_symm h₁) (sameSide_symm hHA)
  exact btw_of_sep_of_meet (Ne.symm c.pq_ne) c.onKq c.onKp c.onHp c.onGp (sep_symm h₂)

/-! ## §4  The whole and the cells are parallelograms, hence convex

`convexFig_parallelogram` (`Elements/Area.lean:326`) reads a parallelogram as `[A, B, D, C]`
with `A, B` on the first line, `C, D` on its parallel, `A, C` on the third and `B, D` on its
parallel; each cell below is fed in that order.  V16's `Parallelogram X Y Z W` reads the
boundary `X → Y → W → Z`. -/

theorem parallelogram : Parallelogram A B D C :=
  ⟨g, h, l, k, c.onAg, c.onBg, c.onCh, c.onDh, c.parGH, c.onBl, c.onCl, c.onAk, c.onDk, c.parLK⟩

theorem cell_HAEK : Parallelogram H A K E :=
  ⟨k, q, g, p, c.onHk, c.onAk, c.onEq, c.onKq, c.parKQ, c.onAg, c.onEg, c.onHp, c.onKp, c.parGP⟩

theorem cell_GCFK : Parallelogram G C K F :=
  ⟨l, q, h, p, c.onGl, c.onCl, c.onFq, c.onKq, c.parLQ, c.onCh, c.onFh, c.onGp, c.onKp, c.parHP⟩

theorem cell_KFDH : Parallelogram K F H D :=
  ⟨q, k, h, p, c.onKq, c.onFq, c.onDk, c.onHk, c.parQK, c.onFh, c.onDh, c.onKp, c.onHp, c.parHP⟩

theorem cell_KEBG : Parallelogram K E G B :=
  ⟨q, l, g, p, c.onKq, c.onEq, c.onBl, c.onGl, c.parQL, c.onEg, c.onBg, c.onKp, c.onGp, c.parGP⟩

theorem convex_whole : ConvexFig ([A, B, C, D] : Fig P) :=
  convexFig_parallelogram c.parGH c.parKL c.onAg c.onBg c.onDh c.onCh c.onAk c.onDk c.onBl c.onCl

theorem convex_HAEK : ConvexFig ([H, A, E, K] : Fig P) :=
  convexFig_parallelogram c.parKQ c.parPG c.onHk c.onAk c.onKq c.onEq c.onHp c.onKp c.onAg c.onEg

theorem convex_KFDH : ConvexFig ([K, F, D, H] : Fig P) :=
  convexFig_parallelogram c.parQK c.parPH c.onKq c.onFq c.onHk c.onDk c.onKp c.onHp c.onFh c.onDh

theorem convex_KEBG : ConvexFig ([K, E, B, G] : Fig P) :=
  convexFig_parallelogram c.parQL c.parPG c.onKq c.onEq c.onGl c.onBl c.onKp c.onGp c.onEg c.onBg

theorem convex_GCFK : ConvexFig ([G, C, F, K] : Fig P) :=
  convexFig_parallelogram c.parLQ c.parPH c.onGl c.onCl c.onKq c.onFq c.onGp c.onKp c.onCh c.onFh

/-- The half of the whole on `A`'s side of `q` (after the first chord `FE`). -/
theorem convex_FDAE : ConvexFig ([F, D, A, E] : Fig P) :=
  convexFig_parallelogram c.parHG c.parQK c.onFh c.onDh c.onEg c.onAg c.onFq c.onEq c.onDk c.onAk

/-- The half of the whole on `C`'s side of `q`. -/
theorem convex_EBCF : ConvexFig ([E, B, C, F] : Fig P) :=
  convexFig_parallelogram c.parGH c.parQL c.onEg c.onBg c.onFh c.onCh c.onEq c.onFq c.onBl c.onCl

theorem ne_EF : E ≠ F := ne_of_parallel c.parGH c.onEg c.onFh
theorem ne_HK : H ≠ K := ne_of_parallel c.parKQ c.onHk c.onKq
theorem ne_KG : K ≠ G := ne_of_parallel c.parQL c.onKq c.onGl

/-! ## §5  The four cells dissect the whole

Three chords: `FE` (the parallel `q`) across the whole, then `HK` and `KG` (the two halves of
the parallel `p`) across the two halves.  Euclid draws the two parallels and says nothing
more; every obligation of `Cut` is discharged from the grid. -/

/-- **The dissection, `Pa` at `A` first:** `[A,B,C,D]` into `[H,A,E,K]` (about the diagonal, at
`A`), `[K,F,D,H]`, `[K,E,B,G]` (the complements), `[G,C,F,K]` (about the diagonal, at `C`). -/
theorem dissect_cells :
    Dissect ([A, B, C, D] : Fig P) [[H, A, E, K], [K, F, D, H], [K, E, B, G], [G, C, F, K]] := by
  -- chord `FE`: the whole into `[F,D,A,E]` and `[E,B,C,F]`
  have cut₁ : Cut ([A, B, C, D] : Fig P) F E [F, D, A, E] [E, B, C, F] :=
    cut_quad_edges c.convex_whole ⟨[A, B], [C, D], rfl, rfl⟩ c.convex_FDAE c.convex_EBCF
      (Ne.symm c.ne_EF) (ElemPlane.btw_symm c.btwDFC) c.btwAEB
  have d₁ : Dissect ([A, B, C, D] : Fig P) [[F, D, A, E], [E, B, C, F]] :=
    Dissect.cut (pre := []) (post := []) (Dissect.refl c.convex_whole) cut₁
  -- chord `HK`: `[F,D,A,E]` into `[H,A,E,K]` and `[K,F,D,H]`
  have cut₂ : Cut ([F, D, A, E] : Fig P) H K [H, A, E, K] [K, F, D, H] :=
    cut_quad_edges c.convex_FDAE ⟨[F], [D, A, E], rfl, rfl⟩ c.convex_HAEK c.convex_KFDH
      c.ne_HK (ElemPlane.btw_symm c.btwAHD) c.btwEKF
  have d₂ : Dissect ([A, B, C, D] : Fig P) [[H, A, E, K], [K, F, D, H], [E, B, C, F]] :=
    Dissect.cut (pre := []) (post := [[E, B, C, F]]) d₁ cut₂
  -- chord `KG`: `[E,B,C,F]` into `[K,E,B,G]` and `[G,C,F,K]`
  have cut₃ : Cut ([E, B, C, F] : Fig P) K G [K, E, B, G] [G, C, F, K] :=
    cut_quad_edges c.convex_EBCF ⟨[E, B, C], [F], rfl, rfl⟩ c.convex_KEBG c.convex_GCFK
      c.ne_KG (ElemPlane.btw_symm c.btwEKF) c.btwBGC
  exact Dissect.cut (pre := [[H, A, E, K], [K, F, D, H]]) (post := []) d₂ cut₃

/-- **The dissection, `Pa` at `C` first:** the same three chords drawn from the other ends. -/
theorem dissect_cells' :
    Dissect ([A, B, C, D] : Fig P) [[G, C, F, K], [K, E, B, G], [K, F, D, H], [H, A, E, K]] := by
  have cut₁ : Cut ([A, B, C, D] : Fig P) E F [E, B, C, F] [F, D, A, E] :=
    cut_quad_edges c.convex_whole ⟨[], [A, B, C, D], rfl, rfl⟩ c.convex_EBCF c.convex_FDAE
      c.ne_EF c.btwAEB (ElemPlane.btw_symm c.btwDFC)
  have d₁ : Dissect ([A, B, C, D] : Fig P) [[E, B, C, F], [F, D, A, E]] :=
    Dissect.cut (pre := []) (post := []) (Dissect.refl c.convex_whole) cut₁
  have cut₂ : Cut ([E, B, C, F] : Fig P) G K [G, C, F, K] [K, E, B, G] :=
    cut_quad_edges c.convex_EBCF ⟨[E], [B, C, F], rfl, rfl⟩ c.convex_GCFK c.convex_KEBG
      (Ne.symm c.ne_KG) c.btwBGC (ElemPlane.btw_symm c.btwEKF)
  have d₂ : Dissect ([A, B, C, D] : Fig P) [[G, C, F, K], [K, E, B, G], [F, D, A, E]] :=
    Dissect.cut (pre := []) (post := [[F, D, A, E]]) d₁ cut₂
  have cut₃ : Cut ([F, D, A, E] : Fig P) K H [K, F, D, H] [H, A, E, K] :=
    cut_quad_edges c.convex_FDAE ⟨[F, D, A], [E], rfl, rfl⟩ c.convex_KFDH c.convex_HAEK
      (Ne.symm c.ne_HK) c.btwEKF (ElemPlane.btw_symm c.btwAHD)
  exact Dissect.cut (pre := [[G, C, F, K], [K, E, B, G]]) (post := []) d₂ cut₃

/-! ## §6  The complements are equal — Prop. 1.43 -/

/-- **Prop. 1.43 on the grid.**  The two complements are equal to one another.  The grid's
fields are `prop_I_43`'s antecedent verbatim, so this is one application plus the two
rotations that bring I.43's `[E,B,G,K]`, `[H,K,F,D]` to the cells' own orientation. -/
theorem complements_figEq [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P] :
    FigEq ([K, F, D, H] : Fig P) [K, E, B, G] := by
  have h43 : FigEq ([E, B, G, K] : Fig P) [H, K, F, D] :=
    prop_I_43 c.parGH c.parKL c.onAg c.onBg c.onCh c.onDh c.onAk c.onDk c.onBl c.onCl
      c.onAi c.onCi c.btwAKC c.parGP c.parPH c.parKQ c.parQL c.onHp c.onKp c.onGp
      c.onEq c.onKq c.onFq c.btwAEB c.btwAHD c.btwBGC c.btwDFC
  have r₁ : FigEq ([K, F, D, H] : Fig P) [H, K, F, D] := figEq_rot ⟨[K, F, D], [H], rfl, rfl⟩
  have r₂ : FigEq ([E, B, G, K] : Fig P) [K, E, B, G] := figEq_rot ⟨[E, B, G], [K], rfl, rfl⟩
  exact figEq_trans r₁ (figEq_trans (figEq_symm h43) r₂)

/-! ## §7  Def. II.2 on the grid -/

/-- The gnomon at `A`: the about-diagonal cell at `A` with the two complements. -/
theorem gnomon : Gnomon ([H, A, E, K] : Fig P) [K, F, D, H] [K, E, B, G] [A, B, C, D] :=
  ⟨g, h, k, l, p, q, i, A, B, C, D, E, F, G, H, K, c, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- The gnomon at `C`. -/
theorem gnomon' : Gnomon ([G, C, F, K] : Fig P) [K, E, B, G] [K, F, D, H] [A, B, C, D] :=
  ⟨g, h, k, l, p, q, i, A, B, C, D, E, F, G, H, K, c, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩

end DiagonalGrid

/-! ## §8  New ⇒ old: a gnomon's cells do dissect the whole

The converse — that a four-piece dissection is a gnomon — is **not** derivable, and that is
the point: `Dissect W [Pa, C₁, C₂, Pa']` says nothing about a diagonal or a parallel. -/

/-- The earlier body of `AboutDiagonal`, now a theorem. -/
theorem aboutDiagonal_dissect {Pa C₁ C₂ W : Fig P} (hPa : AboutDiagonal Pa C₁ C₂ W) :
    ∃ Pa' : Fig P, Dissect W [Pa, C₁, C₂, Pa'] := by
  obtain ⟨g, h, k, l, p, q, i, A, B, C, D, E, F, G, H, K, c, rfl, hcase⟩ := hPa
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨_, c.dissect_cells⟩
  · exact ⟨_, c.dissect_cells'⟩

/-- Def. II.2: the gnomon's three cells, with the fourth cell, dissect the whole. -/
theorem gnomon_dissect {Pa C₁ C₂ W : Fig P} (hg : Gnomon Pa C₁ C₂ W) :
    ∃ Pa' : Fig P, Dissect W [Pa, C₁, C₂, Pa'] :=
  aboutDiagonal_dissect hg

/-- Def. II.2 with Prop. 1.43: a gnomon's two complements are equal. -/
theorem gnomon_complements_figEq [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P] {Pa C₁ C₂ W : Fig P} (hg : Gnomon Pa C₁ C₂ W) :
    FigEq C₁ C₂ := by
  obtain ⟨g, h, k, l, p, q, i, A, B, C, D, E, F, G, H, K, c, rfl, hcase⟩ := hg
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact c.complements_figEq
  · exact figEq_symm c.complements_figEq

/-- The whole of a gnomon is a parallelogram (V16), read `A → B → C → D`. -/
theorem gnomon_parallelogram {Pa C₁ C₂ W : Fig P} (hg : Gnomon Pa C₁ C₂ W) :
    ∃ A B C D : P, W = [A, B, C, D] ∧ Parallelogram A B D C := by
  obtain ⟨g, h, k, l, p, q, i, A, B, C, D, E, F, G, H, K, c, rfl, -⟩ := hg
  exact ⟨A, B, C, D, rfl, c.parallelogram⟩

/-! ## §9  Audit — every theorem above closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.DiagonalGrid.btwEKF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DiagonalGrid.btwEKF

/-- info: 'Elements.DiagonalGrid.dissect_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DiagonalGrid.dissect_cells

/-- info: 'Elements.DiagonalGrid.dissect_cells'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DiagonalGrid.dissect_cells'

/-- info: 'Elements.DiagonalGrid.complements_figEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DiagonalGrid.complements_figEq

/-- info: 'Elements.gnomon_dissect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gnomon_dissect

/-- info: 'Elements.gnomon_complements_figEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gnomon_complements_figEq

end Elements
