module

public import Elements.BookII.RectGrid
public import Elements.BookII.HalfSquareGrid

@[expose] public section


/-!
# Book II — Prop. II.8's figure "drawn double", constructed  (`B2-V2-PR01`, finding `F001`)

> "For let `BD` be produced in a straight-line [with the straight-line `AB`], and let `BD` be
> made equal to `CB` [Prop. 1.3], and let the square `AEFD` be described on `AD` [Prop. 1.46],
> and let the (rest of the) figure be drawn double."
> (II.8, `vendor/fitzpatrick/Book02/Book2.tex:574-577`)

## The defect this file closes

Finding `B2-V2-PRIMARY-F001` (MAJOR, `MATHEMATICAL_SOURCE`, signed clause C5): the II.8 family
proved a true nine-cell dissection of the square on `AD` — `prop_II_8_construction`
(`Elements/BookII/RectGrid.lean`) — by laying off Prop.-1.3 cuts *independently* on three
columns.  The column at `D` is traversed from the base upward and the other two from the top
downward (`RectGrid.lean`, `exists_rect_cut_three` / `exists_rect_cut_three_second`), so
whenever `AC ≠ CB` the horizontal cuts of the `BD` column sit at heights `AC, AC + CB` while
those of the other two sit at `CB, 2·CB`: nine correct cells, no common horizontal line, no
sub-parallelogram `CP`, no diagonal, no complement, no gnomon.  The equalities Euclid derives by
Prop. 1.43 — *"complements in the parallelogram `CP`"*, *"complements in the parallelogram
`ML`"* (`Book2.tex:586-587`, `:595`) — and the gnomon `STU` of `Book2.tex:601-611` had no formal
counterpart anywhere in the family.  That is what this file supplies; `prop_II_8_construction`
is left standing (it is true, kernel-checked, and `ComposedSums.lean` consumes it) and the
canonical `prop_II_8` now takes its nine-cell conjunct from `ii8_cells_of_sqOn` below.

## What "drawn double" is

Reading Euclid's letters back from his proof (`Book2.tex:582-613`) fixes the figure exactly.
Put `A = (0,0)`, `C = (α,0)`, `B = (α+β,0)`, `D = (α+2β,0)`, `E = (0,s)`, `F = (s,s)` with
`s = α + 2β`.  *"`CK` is equal to `RN`, for (they are) complements in the parallelogram `CP`"*
forces the diagonal of `CP = [C,D,P,Q]` through `K` to be `DQ`; *"`MQ` is equal to `QL`, for
(they are) complements in the parallelogram `ML`"* forces the diagonal of `ML = [M,K,L,E]`
through `Q` to be `EK`; and `D, K, Q, E` all satisfy `x + y = s`.  So **"drawn double" is the
II.4 construction — a diagonal, and the two parallels through a point of it — performed on the
single diagonal `ED` of `AEFD` at both side points `C` and `B`**: the parallels to `AE`
through `C` and `B` meet `ED` at `Q` and `K`, and the parallels to `AD` through `Q` and `K`
complete a three-by-three grid whose every interior boundary is one straight-line.

    row 3 (height α):   OH  sq(AC)     |  QL  rect     |  RF  rect
    row 2 (height β):   MQ  rect       |  GR  sq(CB)   |  RN  sq(BD)
    row 1 (height β):   AG  rect       |  CK  sq(CB)   |  KD  sq(BD)
                          AC          C     CB        B     BD        D

## What is proved

* `DoubledGrid` — Euclid's figure as a `Prop`-structure: **three `DiagonalGrid`s on one
  diagonal** (`Vocabulary.lean` V17; each is verbatim the antecedent of `prop_I_43`), sharing
  their lines — the outer grid on `AEFD` at `Q`, the inner grid on the square `CP` at `K`, and
  the grid on the square `ML` at `Q` — together with the two crossing points `M ∈ AE` and
  `L ∈ EF` that make the inner grid's parallels run the whole width and height.  Alignment is
  therefore *structural*: one line `p₁` carries `M, G, K, N`, one line `p₂` carries
  `O, Q, R, P`, and the verticals `qC ∋ C, G, Q, H` and `qB ∋ B, K, R, L` run from `AD` to `EF`.
  `DoubledGrid.aligned` states the sixteen incidences outright.
* `exists_doubledGrid` — the figure **constructed** from the square on `AD` and the two points
  `C`, `B` of its side: two calls of `exists_diagonalGrid_of_square` (`GridOnSquare.lean`), the
  identification of the inner square's diagonal with a segment of `ED` by uniqueness of the
  straight-line through two points, and the two crossing points as plane-separation facts.
  Nothing is read off a diagram.
* `DoubledGrid.gnomon_STU` — Def. II.2 on `AEFD`: `CP` with the complements `HP`, `AQ`
  (`Book2.tex:601-611`).
* `DoubledGrid.complements_CP`, `.complements_ML` — Euclid's two applications of **Prop. 1.43**
  (`Book2.tex:586-587`, `:595`): `RN = CK` and `QL = MQ`.
* `DoubledGrid.cells`, `.rect_AG`, `.rect_MQ`, `.rect_QL`, `.rect_RF`, `.sides` — the nine cells
  are the shapes Euclid names, on the enunciation's own straight-lines: four squares on `CB`,
  four rectangles contained by `AC` and `CB`, and the square `OH` on `AC` (`Book2.tex:582-600`,
  `:607`).  The cell equalities are here by congruence (Prop. 1.4 / C.N. 4, `figEq_rect`,
  `figEq_square`) where Euclid cites Prop. 1.36; the two Prop.-1.43 equalities are stated as he
  states them.
* `DoubledGrid.rect_AK` — *"`AK` is the (rectangle contained) by `AB` and `BD`, for `BK` (is)
  equal to `BD`"* (`Book2.tex:602-603`), with `AK` divided into `AG` and `CK`.
* `DoubledGrid.gnomon_cells` — *"the eight (figures taken together), which comprise the gnomon
  `STU`"* (`:601-602`): each of the gnomon's three constituents divided into its cells.
* `exists_doubledGrid_of_sqOn` — the figure drawn on the ∀-supplied square of the canonical,
  the cut laid off on its side by Prop. 1.3.
* `ii8_cells_of_sqOn` — `prop_II_8`'s nine-cell conjunct `SumOf S [X, Y, Y, X, Y, Y, Q, X, X]`,
  in the **stated** list order, realized by Euclid's own figure: the two full-height parallels
  through `B` and `C` first, then the two horizontal chords of each column read from the top.
  The list is byte-identical to the author-ruled one (`RR02_BOUND_BASES.tsv`, row II.8); no
  list is permuted.

## What it consumes

Props. 1.3, 1.29, 1.30, 1.31, 1.34, 1.43 and 1.46 — `prop_I_46`'s base, which is exactly
`exists_diagonalGrid_of_square`'s; `[ElemArea]` for `FigEq`/`SumOf`; `[ElemAreaHalves]` for the
two Prop.-1.43 equalities (`DiagonalGrid.complements_figEq`).  Every class named is already
bound by `prop_II_8` (`PII_08.lean`); **no binder is widened, no class, no field and no axiom is
added, and nothing under `elements/Elements/BookI*` or any protected path is touched.**

## Orientation

`exists_diagonalGrid_of_square` reads its square `A → B → C → D` with the diagonal `AC`, so the
outer grid reads `AEFD` **from `D`** (`Square D A E F`) and the inner grid reads `CP` from `D`
(`Square D C Q P`).  Their cells therefore come out clockwise where the ∀-supplied square
`[a, b, c, d]` and its `Cut` pieces run counter-clockwise; `Rect.rev` and `figEq_rot` bridge
the two, exactly as `figEq_rot` does in `RectGrid.lean`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  `Rect` read the other way round -/

/-- A rectangle is a rectangle read round the other way (Def. II.1 is symmetric under
reversal: the two opposite-side equalities are swapped and each right angle is flipped). -/
theorem Rect.rev [ElemDim P] [ElemSAS P] [ElemAngleArm P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D : P} (h : Rect A B C D) : Rect D C B A := by
  obtain ⟨s₁, s₂, r₀, r₁, r₂, r₃⟩ := h
  exact ⟨segCong_symm s₁, segCong_flip_right (segCong_flip_left s₂),
    isRight_flip r₃, isRight_flip r₂, isRight_flip r₁, isRight_flip r₀⟩

/-! ## §2  The figure -/

/--
**Euclid's II.8 figure: the square `AEFD` on `AD` with "the (rest of the) figure drawn
double"** (`Book2.tex:574-577`).  Lines: `g = AD`, `h = EF`, `k = AE`, `r = DF`; `qC ∥ AE`
through `C`, `qB ∥ AE` through `B`; `p₁ ∥ AD` through `K`, `p₂ ∥ AD` through `Q`; `i` the
diagonal `ED`.  Points in Euclid's letters: `G, K, N` on `p₁` (with `M` on `AE`), `O, Q, R, P'`
on `p₂`, `H, L` on `EF`.

The three fields `outer`, `inner`, `ml` are `DiagonalGrid`s (`Vocabulary.lean` V17) whose
argument order is `g h k l p q i A B C D E F G H K`: `A, B ∈ g`; `D, C ∈ h ∥ g`; `A, D ∈ k`;
`B, C ∈ l ∥ k`; the diagonal `i ∋ A, C` with `K` between; `p ∥ g` through `K` meeting `AD` at
`H` and `BC` at `G`; `q ∥ k` through `K` meeting `AB` at `E` and `DC` at `F`.
-/
structure DoubledGrid (g h k r qC qB p₁ p₂ i : Line P)
    (A C B D E F G K N M Q R P' O H L : P) : Prop where
  /-- The outer grid: `AEFD` read from `D`, diagonal `ED`, side point `C`, meet `Q`.  Its cells
  about the diagonal are `CP = [P', D, C, Q]` and `OH = [O, E, H, Q]`; its complements are
  `HP = [Q, H, F, P']` and `AQ = [Q, C, A, O]`. -/
  outer : DiagonalGrid g h r k p₂ qC i D A E F C H O P' Q
  /-- The inner grid on the square `CP`, read from `D`, diagonal `DQ ⊂ ED`, side point `B`,
  meet `K`.  Its cells about the diagonal are `KD = [N, D, B, K]` and `GR = [G, Q, R, K]`; its
  complements are `RN = [K, R, P', N]` and `CK = [K, B, C, G]`. -/
  inner : DiagonalGrid g p₂ r qC p₁ qB i D C Q P' B R G N K
  /-- The grid on the square `ML = [K, M, E, L]`, read from `K`, diagonal `EK ⊂ ED`, side point
  `G`, meet `Q`.  Its cells about the diagonal are `GR` and `OH`; its complements are
  `QL = [Q, H, L, R]` and `MQ = [Q, G, M, O]`. -/
  ml : DiagonalGrid p₁ h qB k p₂ qC i K M E L G H O R Q
  /-- `M`: where the horizontal through `K` crosses the side `AE`. -/
  onMk : On M k
  onMp₁ : On M p₁
  btwAMO : Btw A M O
  /-- `L`: where the vertical through `B` crosses the side `EF`. -/
  onLh : On L h
  onLqB : On L qB
  btwHLF : Btw H L F

section Construction

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/-! ## §3  The construction

Two calls of `exists_diagonalGrid_of_square`: on `AEFD` read from `D` at the side point `C`,
and on the square `CP` that the first call delivers (`DiagonalGrid.cell_square_A`), read from
`D` at the side point `B`.  The second call's straight-lines are identified with the first's by
`ElemPlane.line_unique` — this is where *"`DQ` is a segment of the diagonal `ED`"* is proved
rather than read off — and the two crossing points `M`, `L` are `Sep` facts.  The third grid,
on `ML`, is assembled from incidences already in hand. -/

/--
**"Let the (rest of the) figure be drawn double"** (`Book2.tex:576-577`): from the square on
`AD` read from `D` (`Square D A E F`), the cut `C` and the produced `B` — `Btw A C B`,
`Btw A B D` — every point and straight-line of Euclid's figure.
-/
theorem exists_doubledGrid {A C B D E F : P}
    (hsq : Square D A E F) (hACB : Btw A C B) (hABD : Btw A B D) :
    ∃ (G K N M Q R P' O H L : P) (g h k r qC qB p₁ p₂ i : Line P),
      DoubledGrid g h k r qC qB p₁ p₂ i A C B D E F G K N M Q R P' O H L := by
  have hACD : Btw A C D := btw_outer hACB hABD
  have hCBD : Btw C B D := btw_inner hACB hABD
  have hDCA : Btw D C A := ElemPlane.btw_symm hACD
  have hDBC : Btw D B C := ElemPlane.btw_symm hCBD
  -- the outer grid: `AEFD` read from `D`, the parallel through `C`  [Props. 1.31, 1.30]
  obtain ⟨H, O, P', Q, g, h, r, k, p₂, qC, i, outer⟩ := exists_diagonalGrid_of_square hsq hDCA
  -- `CP` is a square  (II.4's argument, `DiagonalGrid.cell_square_A`)
  have sqCP : Square D C Q P' := (outer.cell_square_A hsq).rot.rot.rot
  -- the inner grid: `CP` read from `D`, the parallel through `B`
  obtain ⟨R, G, N, K, g', h', k', l', p₁, qB, i', inner⟩ :=
    exists_diagonalGrid_of_square sqCP hDBC
  -- the inner grid's straight-lines are the outer grid's  [two points determine a line]
  have hCg : On C g := onMid_of_btw hDCA outer.onAg outer.onBg
  have hP'r : On P' r := onMid_of_btw outer.btwAHD outer.onAk outer.onDk
  have hQi : On Q i := onMid_of_btw outer.btwAKC outer.onAi outer.onCi
  have hDC : D ≠ C := ne₁₂_of_btw hDCA
  have hQP' : Q ≠ P' := ne_of_parallel (parallel_symm outer.parKQ) outer.onKq hP'r
  have hDP' : D ≠ P' := ne₁₂_of_btw outer.btwAHD
  have hCQ : C ≠ Q := ne_of_parallel outer.parGP hCg outer.onKp
  have hDQ : D ≠ Q := ne₁₂_of_btw outer.btwAKC
  have e₁ : g = g' := ElemPlane.line_unique hDC outer.onAg hCg inner.onAg inner.onBg
  have e₂ : p₂ = h' := ElemPlane.line_unique hQP' outer.onKp outer.onHp inner.onCh inner.onDh
  have e₃ : r = k' := ElemPlane.line_unique hDP' outer.onAk hP'r inner.onAk inner.onDk
  have e₄ : qC = l' := ElemPlane.line_unique hCQ outer.onEq outer.onKq inner.onBl inner.onCl
  have e₅ : i = i' := ElemPlane.line_unique hDQ outer.onAi hQi inner.onAi inner.onCi
  subst g' h' k' l' i'
  -- `M`: the horizontal `p₁` through `K` separates `A` from `O`, so it crosses `AO ⊂ AE`
  have hCA' : SameSide p₁ C A := sameSide_of_parallel (parallel_symm inner.parGP) hCg outer.onBg
  have hQO : SameSide p₁ Q O := sameSide_of_parallel inner.parPH outer.onKp outer.onGp
  have hCp₁ : ¬ On C p₁ := fun hx => inner.parGP.2 ⟨C, hCg, hx⟩
  have hQp₁ : ¬ On Q p₁ := fun hx => inner.parPH.2 ⟨Q, hx, outer.onKp⟩
  have sepCQ : Sep p₁ C Q := sep_of_btw inner.onGp hCp₁ hQp₁ inner.btwBGC
  have sepAO : Sep p₁ A O :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm (sep_of_sep_of_sameSide sepCQ hQO)) hCA')
  obtain ⟨M, hMp₁, hAMO⟩ := sepAO.2.2
  have hOk : On O k := onMid_of_btw outer.btwBGC outer.onBl outer.onCl
  have hMk : On M k := onMid_of_btw hAMO outer.onBl hOk
  -- `L`: the vertical `qB` through `B` separates `H` from `F`, so it crosses `HF ⊂ EF`
  have hCqB : ¬ On C qB := fun hx => inner.parQL.2 ⟨C, hx, outer.onEq⟩
  have hDqB : ¬ On D qB := fun hx => inner.parKQ.2 ⟨D, outer.onAk, hx⟩
  have sepCD : Sep qB C D := sep_of_btw inner.onEq hCqB hDqB hCBD
  have hDF : SameSide qB D F := sameSide_of_parallel (parallel_symm inner.parKQ) outer.onAk outer.onDk
  have hCH : SameSide qB C H := sameSide_of_parallel inner.parQL outer.onEq outer.onFq
  have sepHF : Sep qB H F :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm (sep_of_sep_of_sameSide sepCD hDF)) hCH)
  obtain ⟨L, hLqB, hHLF⟩ := sepHF.2.2
  have hHh : On H h := onMid_of_btw outer.btwDFC outer.onDh outer.onCh
  have hLh : On L h := onMid_of_btw hHLF hHh outer.onDh
  -- the grid on `ML`: its diagonal is `EK ⊂ ED`
  have hKi : On K i := onMid_of_btw inner.btwAKC inner.onAi inner.onCi
  have hKQE : Btw K Q E := btw_inner inner.btwAKC outer.btwAKC
  have hKE : K ≠ E := ne₁₃_of_btw hKQE
  -- `p₁ ∥ EF`  [Prop. 1.30], via `K ∉ EF`
  have hFi : ¬ On F i := by
    intro hx
    have e : i = r := ElemPlane.line_unique (ne_of_parallel outer.parGH outer.onAg outer.onDh)
      outer.onAi hx outer.onAk outer.onDk
    exact outer.parKL.2 ⟨E, e ▸ outer.onCi, outer.onCl⟩
  have hKh : ¬ On K h := not_on_of_other_line outer.onCi outer.onCh outer.onDh hFi hKi hKE
  have hp₁h : p₁ ≠ h := fun he => hKh (he ▸ inner.onKp)
  have parP₁H : Parallel p₁ h := prop_I_30' (parallel_symm inner.parGP) (parallel_symm outer.parGH) hp₁h
  -- `qB ∥ AE`  [Prop. 1.30], via `B ∉ AE`
  have hEg : ¬ On E g := fun hx => outer.parGH.2 ⟨E, hx, outer.onCh⟩
  have hBg : On B g := onMid_of_btw hDBC outer.onAg hCg
  have hBA : B ≠ A := Ne.symm (ne₁₃_of_btw hACB)
  have hBk : ¬ On B k := not_on_of_other_line outer.onBg outer.onBl outer.onCl hEg hBg hBA
  have hqBk : qB ≠ k := fun he => hBk (he ▸ inner.onEq)
  have parQBK : Parallel qB k := prop_I_30' (parallel_symm inner.parKQ) (parallel_symm outer.parKL) hqBk
  -- `G` lies between `K` and `M` on `p₁`: `qC` separates `K` (with `B`) from `M` (with `A`)
  have hKqC : ¬ On K qC := fun hx => inner.parQL.2 ⟨K, inner.onKq, hx⟩
  have hqCp₁ : qC ≠ p₁ := fun he => hKqC (he ▸ inner.onKp)
  have hAqC : ¬ On A qC := fun hx => outer.parQL.2 ⟨A, hx, outer.onBl⟩
  have hBqC : ¬ On B qC := fun hx => inner.parQL.2 ⟨B, inner.onEq, hx⟩
  have sepAB : Sep qC A B := sep_of_btw outer.onEq hAqC hBqC hACB
  have hBK : SameSide qC B K := sameSide_of_parallel (parallel_symm inner.parQL) inner.onEq inner.onKq
  have hAM : SameSide qC A M := sameSide_of_parallel outer.parQL outer.onBl hMk
  have sepKM : Sep qC K M :=
    sep_of_sep_of_sameSide (sep_symm (sep_of_sep_of_sameSide sepAB hBK)) hAM
  have hKGM : Btw K G M := btw_of_sep_of_meet hqCp₁ inner.onGl inner.onGp inner.onKp hMp₁ sepKM
  -- `R` lies between `K` and `L` on `qB`: `p₂` separates `K` (with `N`) from `L` (with `F`)
  have hKp₂ : ¬ On K p₂ := fun hx => inner.parPH.2 ⟨K, inner.onKp, hx⟩
  have hp₂qB : p₂ ≠ qB := fun he => hKp₂ (he ▸ inner.onKq)
  have hNP'F : Btw N P' F := btw_inner inner.btwAHD outer.btwAHD
  have hNp₂ : ¬ On N p₂ := fun hx => inner.parPH.2 ⟨N, inner.onHp, hx⟩
  have hFp₂ : ¬ On F p₂ := fun hx => outer.parPH.2 ⟨F, hx, outer.onDh⟩
  have sepNF : Sep p₂ N F := sep_of_btw outer.onHp hNp₂ hFp₂ hNP'F
  have hNK : SameSide p₂ N K := sameSide_of_parallel (parallel_symm inner.parPH) inner.onHp inner.onKp
  have hFL : SameSide p₂ F L := sameSide_of_parallel outer.parPH outer.onDh hLh
  have sepKL : Sep p₂ K L :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm (sep_of_sep_of_sameSide sepNF hFL)) hNK)
  have hKRL : Btw K R L := btw_of_sep_of_meet hp₂qB inner.onFh inner.onFq inner.onKq hLqB sepKL
  have hMOE : Btw M O E := btw_inner hAMO outer.btwBGC
  have hLHE : Btw L H E := btw_inner (ElemPlane.btw_symm hHLF) outer.btwDFC
  refine ⟨G, K, N, M, Q, R, P', O, H, L, g, h, k, r, qC, qB, p₁, p₂, i, ?_⟩
  exact { outer := outer, inner := inner,
          onMk := hMk, onMp₁ := hMp₁, btwAMO := hAMO,
          onLh := hLh, onLqB := hLqB, btwHLF := hHLF,
          ml := { parGH := parP₁H, parKL := parQBK,
                  onAg := inner.onKp, onBg := hMp₁, onCh := outer.onCh, onDh := hLh,
                  onAk := inner.onKq, onDk := hLqB, onBl := hMk, onCl := outer.onCl,
                  onAi := hKi, onCi := outer.onCi, btwAKC := hKQE,
                  parGP := inner.parPH, parPH := outer.parPH,
                  parKQ := inner.parQL, parQL := outer.parQL,
                  onHp := inner.onFh, onKp := outer.onKp, onGp := outer.onGp,
                  onEq := inner.onGl, onKq := outer.onKq, onFq := outer.onFq,
                  btwAEB := hKGM, btwAHD := hKRL, btwBGC := hMOE, btwDFC := hLHE } }

end Construction

/-! ## §4  What the figure says -/

namespace DoubledGrid

variable {g h k r qC qB p₁ p₂ i : Line P} {A C B D E F G K N M Q R P' O H L : P}
variable (c : DoubledGrid g h k r qC qB p₁ p₂ i A C B D E F G K N M Q R P' O H L)
include c

/-! ### Incidences and order read from the record -/

theorem onCg : On C g := onMid_of_btw c.outer.btwAEB c.outer.onAg c.outer.onBg
theorem onBg : On B g := onMid_of_btw c.inner.btwAEB c.outer.onAg c.onCg
theorem onP'r : On P' r := onMid_of_btw c.outer.btwAHD c.outer.onAk c.outer.onDk
theorem onOk : On O k := onMid_of_btw c.outer.btwBGC c.outer.onBl c.outer.onCl
theorem onHh : On H h := onMid_of_btw c.outer.btwDFC c.outer.onDh c.outer.onCh
theorem btwACD : Btw A C D := ElemPlane.btw_symm c.outer.btwAEB
theorem btwCBD : Btw C B D := ElemPlane.btw_symm c.inner.btwAEB

/-- **Global alignment.**  The two horizontals and the two verticals of the doubled figure are
each one straight-line carrying all four of its grid points — the property the independent
strip cuts of `prop_II_8_construction` do not have (file header). -/
theorem aligned :
    (On M p₁ ∧ On G p₁ ∧ On K p₁ ∧ On N p₁) ∧ (On O p₂ ∧ On Q p₂ ∧ On R p₂ ∧ On P' p₂) ∧
    (On C qC ∧ On G qC ∧ On Q qC ∧ On H qC) ∧ (On B qB ∧ On K qB ∧ On R qB ∧ On L qB) :=
  ⟨⟨c.onMp₁, c.inner.onGp, c.inner.onKp, c.inner.onHp⟩,
   ⟨c.outer.onGp, c.outer.onKp, c.inner.onFh, c.outer.onHp⟩,
   ⟨c.outer.onEq, c.inner.onGl, c.outer.onKq, c.outer.onFq⟩,
   ⟨c.inner.onEq, c.inner.onKq, c.inner.onFq, c.onLqB⟩⟩

/-- `R` lies between `B` and `L` on the vertical through `B`: `p₂` separates `B` (with `D`)
from `L` (with `F`). -/
theorem btwBRL : Btw B R L := by
  have hDp₂ : ¬ On D p₂ := fun hx => c.outer.parGP.2 ⟨D, c.outer.onAg, hx⟩
  have hFp₂ : ¬ On F p₂ := fun hx => c.outer.parPH.2 ⟨F, hx, c.outer.onDh⟩
  have sepDF : Sep p₂ D F := sep_of_btw c.outer.onHp hDp₂ hFp₂ c.outer.btwAHD
  have hDB : SameSide p₂ D B :=
    sameSide_of_parallel (parallel_symm c.outer.parGP) c.outer.onAg c.onBg
  have hFL : SameSide p₂ F L := sameSide_of_parallel c.outer.parPH c.outer.onDh c.onLh
  have sepBL : Sep p₂ B L :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm (sep_of_sep_of_sameSide sepDF hFL)) hDB)
  have hKp₂ : ¬ On K p₂ := fun hx => c.inner.parPH.2 ⟨K, c.inner.onKp, hx⟩
  have hp₂qB : p₂ ≠ qB := fun he => hKp₂ (he ▸ c.inner.onKq)
  exact btw_of_sep_of_meet hp₂qB c.inner.onFh c.inner.onFq c.inner.onEq c.onLqB sepBL

/-! ### Def. II.2 and Prop. 1.43 -/

/-- **The gnomon `STU`** (`Book2.tex:601-611`): Def. II.2 on `AEFD` — the cell `CP` about the
diagonal `ED`, with its two complements `HP` and `AQ`.  *"the gnomon `STU` and the (square)
`OH` is (equivalent to) the whole square `AEFD`."* -/
theorem gnomon_STU : Gnomon ([P', D, C, Q] : Fig P) [Q, H, F, P'] [Q, C, A, O] [D, A, E, F] :=
  c.outer.gnomon

section Cells

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

omit [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P]
  [ElemAngles P] [ElemParallel P] in
theorem btwACB : Btw A C B := ElemPlane.btw_symm (btw_inner c.inner.btwAEB c.outer.btwAEB)

omit [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P]
  [ElemAngles P] [ElemParallel P] in
theorem btwAME : Btw A M E := btw_outer c.btwAMO c.outer.btwBGC

/-- *"`CK` is equal to `RN`.  For (they are) complements in the parallelogram `CP`
[Prop. 1.43]"* (`Book2.tex:586-587`). -/
theorem complements_CP [ElemArea P] [ElemAreaHalves P] :
    FigEq ([K, R, P', N] : Fig P) [K, B, C, G] :=
  c.inner.complements_figEq

/-- *"`MQ` is equal to `QL`.  For (they are) complements in the parallelogram `ML`
[Prop. 1.43]"* (`Book2.tex:595`). -/
theorem complements_ML [ElemArea P] [ElemAreaHalves P] :
    FigEq ([Q, H, L, R] : Fig P) [Q, G, M, O] :=
  c.ml.complements_figEq

/-! ### The nine cells are what Euclid says they are -/

/-- The cell `CP` about the diagonal at `D` is a square (II.4's argument on the outer grid),
read from `D` as the inner grid reads it. -/
theorem sq_CP (hsq : Square D A E F) : Square D C Q P' :=
  (c.outer.cell_square_A hsq).rot.rot.rot

/-- The eight cells of the two grids: `CP`, `OH` squares and `AQ`, `HP` rectangles (outer
grid); `KD`, `GR` squares and `CK`, `RN` rectangles (inner grid). -/
theorem cells (hsq : Square D A E F) :
    Square P' D C Q ∧ Square O E H Q ∧ Rect Q C A O ∧ Rect Q H F P' ∧
    Square N D B K ∧ Square G Q R K ∧ Rect K B C G ∧ Rect K R P' N := by
  obtain ⟨o₁, o₂, o₃, o₄⟩ := c.outer.square_cells hsq
  obtain ⟨i₁, i₂, i₃, i₄⟩ := c.inner.square_cells (c.sq_CP hsq)
  exact ⟨o₁, o₂, o₃, o₄, i₁, i₂, i₃, i₄⟩

omit [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] in
/-- The square's right angle at `A`, on the arms `AC` and `AM`. -/
theorem isRight_MAC (hsq : Square D A E F) : IsRight M A C := by
  obtain ⟨-, -, -, -, rDAE, -, -⟩ := id hsq
  have hCA : C ≠ A := Ne.symm (ne₁₂_of_btw c.btwACB)
  have hMA : M ≠ A := Ne.symm (ne₁₂_of_btw c.btwAMO)
  have hEg : ¬ On E g := fun hx => c.outer.parGH.2 ⟨E, hx, c.outer.onCh⟩
  have hCk : ¬ On C k :=
    not_on_of_other_line c.outer.onBg c.outer.onBl c.outer.onCl hEg c.onCg hCA
  have hnc : ¬ Collinear M A C := not_collinear_of_off_line hMA c.onMk c.outer.onBl hCk
  have a₁ : AngCong D A E C A E := ElemAngleArm.arm (onRay_of_btw_mid c.btwACD) hCA
  have a₂ : AngCong E A C M A C := ElemAngleArm.arm (onRay_of_btw_mid c.btwAME) hMA
  exact isRight_congr rDAE hnc
    (angCong_symm (angCong_trans' a₁ (angCong_trans' (ElemPlane.angCong_rev C A E) a₂)))

/-- `AG = [A, C, G, M]`: *"(rectangle) `AG` … contained by `AC` and `CG`"*, `CG = CB`
(`Book2.tex:590-593`). -/
theorem rect_AG (hsq : Square D A E F) : Rect A C G M :=
  rect_of_parallelogram_right c.inner.parGP (parallel_symm c.outer.parQL)
    c.outer.onBg c.onCg c.onMp₁ c.inner.onGp c.outer.onBl c.onMk c.outer.onEq c.inner.onGl
    (c.isRight_MAC hsq)

/-- `MQ = [M, G, Q, O]`. -/
theorem rect_MQ (hsq : Square D A E F) : Rect M G Q O := by
  have rGMA : IsRight G M A := (c.rect_AG hsq).2.2.2.2.2
  exact rect_of_parallelogram_right c.inner.parPH (parallel_symm c.outer.parQL)
    c.onMp₁ c.inner.onGp c.outer.onGp c.outer.onKp c.onMk c.onOk c.inner.onGl c.outer.onKq
    (isRight_supp (isRight_flip rGMA) c.btwAMO)

/-- `QL = [H, Q, R, L]`, read from `H` so that its first side is `HQ = AC`. -/
theorem rect_QL (hsq : Square D A E F) : Rect H Q R L := by
  obtain ⟨-, sqOH, -, -, -, -, -, -⟩ := c.cells hsq
  have rEHQ : IsRight E H Q := sqOH.2.2.2.2.2.1
  exact rect_of_parallelogram_right (parallel_symm c.inner.parQL) (parallel_symm c.outer.parPH)
    c.outer.onFq c.outer.onKq c.onLqB c.inner.onFq c.onHh c.onLh c.outer.onKp c.inner.onFh
    (isRight_supp rEHQ (ElemPlane.btw_symm c.ml.btwDFC))

/-- `RF = [L, R, P', F]`, read from `L` so that its first side is `LR = AC`. -/
theorem rect_RF (hsq : Square D A E F) : Rect L R P' F := by
  have rRLH : IsRight R L H := (c.rect_QL hsq).2.2.2.2.2
  exact rect_of_parallelogram_right (parallel_symm c.inner.parKQ) (parallel_symm c.outer.parPH)
    c.onLqB c.inner.onFq c.outer.onDk c.onP'r c.onLh c.outer.onDh c.inner.onFh c.outer.onHp
    (isRight_supp (isRight_flip rRLH) c.btwHLF)

/-- *"`AK` is the (rectangle contained) by `AB` and `BD`"* (`Book2.tex:602-603`):
`AK = [A, B, K, M]` is a rectangle. -/
theorem rect_AK (hsq : Square D A E F) : Rect A B K M := by
  have hCA : C ≠ A := Ne.symm (ne₁₂_of_btw c.btwACB)
  have hMA : M ≠ A := Ne.symm (ne₁₂_of_btw c.btwAMO)
  have hBA : B ≠ A := Ne.symm (ne₁₃_of_btw c.btwACB)
  have hEg : ¬ On E g := fun hx => c.outer.parGH.2 ⟨E, hx, c.outer.onCh⟩
  have hBk : ¬ On B k :=
    not_on_of_other_line c.outer.onBg c.outer.onBl c.outer.onCl hEg c.onBg hBA
  have hnc : ¬ Collinear M A B := not_collinear_of_off_line hMA c.onMk c.outer.onBl hBk
  have a : AngCong B A M C A M := ElemAngleArm.arm (onRay_of_btw_mid c.btwACB) hCA
  have hr : IsRight M A B := isRight_congr (c.isRight_MAC hsq) hnc
    (angCong_trans' (ElemPlane.angCong_rev M A B)
      (angCong_trans' a (ElemPlane.angCong_rev C A M)))
  exact rect_of_parallelogram_right c.inner.parGP (parallel_symm c.ml.parKL)
    c.outer.onBg c.onBg c.onMp₁ c.inner.onKp c.outer.onBl c.onMk c.inner.onEq c.inner.onKq hr

/--
**The sides of the nine cells, on the enunciation's straight-lines** (`Book2.tex:582-600`,
`:607`): with `BD = CB` supplied, every grid segment of the two short rows is equal to `CB`
and every grid segment of the long row and the long column is equal to `AC`.  Euclid's own
chain: *"`CB` is equal to `GK`, and `BD` to `KN`"*, *"`BD` (is) equal to `BK`, that is to say
`CG`, and `CB` is equal to `GK`, that is to say `GQ`"*, and `OE = AC` by C.N. 3 on
`AE = AD` with `AO = CD`.
-/
theorem sides (hsq : Square D A E F) (hBD : SegCong B D C B) :
    SegCong N D C B ∧ SegCong D B C B ∧ SegCong K R C B ∧ SegCong R P' C B ∧
    SegCong K B C B ∧ SegCong G Q C B ∧ SegCong Q R C B ∧ SegCong N P' C B ∧
    SegCong C G C B ∧ SegCong O E A C ∧ SegCong E H A C ∧ SegCong H Q A C ∧
    SegCong M G A C ∧ SegCong L R A C := by
  obtain ⟨sqCP, sqOH, rcAQ, -, sqKD, sqGR, rcCK, rcRN⟩ := c.cells hsq
  obtain ⟨t₁, t₂, t₃, -, -, -, -⟩ := id sqKD
  obtain ⟨u₁, u₂, -, -, -, -⟩ := id rcCK
  obtain ⟨v₁, v₂, v₃, -, -, -, -⟩ := id sqGR
  obtain ⟨w₁, w₂, -, -, -, -⟩ := id rcRN
  obtain ⟨-, x₂, -, -, -, -, -⟩ := id sqCP
  obtain ⟨y₁, -, -, -, -, -⟩ := id rcAQ
  obtain ⟨z₁, z₂, -, -, -, -, -⟩ := id sqOH
  -- the short segments, all equal to `CB`
  have hDB : SegCong D B C B := segCong_flip_left hBD
  have hND : SegCong N D C B := segCong_trans' t₁ hDB
  have hBK : SegCong B K C B := segCong_trans' (segCong_symm t₂) hDB
  have hKB : SegCong K B C B := segCong_flip_left hBK
  have hKN : SegCong K N C B := segCong_trans' (segCong_symm t₃) hBK
  have hKG : SegCong K G C B := segCong_flip_right (segCong_symm u₂)
  have hCG : SegCong C G C B := segCong_flip_left (segCong_trans' (segCong_symm u₁) hKB)
  have hRK : SegCong R K C B := segCong_trans' v₃ hKG
  have hKR : SegCong K R C B := segCong_flip_left hRK
  have hQR : SegCong Q R C B := segCong_trans' v₂ hRK
  have hGQ : SegCong G Q C B := segCong_trans' v₁ hQR
  have hRP' : SegCong R P' C B := segCong_trans' w₂ hKN
  have hNP' : SegCong N P' C B := segCong_trans' (segCong_symm w₁) hKR
  -- the long segments, all equal to `AC`: `AO = CQ = CD`, so `OE = CA`  [C.N. 3]
  have hAO : SegCong A O D C :=
    segCong_trans' (segCong_flip_left (segCong_symm y₁)) (segCong_flip_left (segCong_symm x₂))
  have hAE : SegCong A E D A := segCong_symm hsq.1
  have hOE : SegCong O E A C :=
    segCong_flip_right (ElemPlane.cn3_seg c.outer.btwBGC c.outer.btwAEB hAO hAE)
  have hEH : SegCong E H A C := segCong_trans' (segCong_symm z₁) hOE
  have hHQ : SegCong H Q A C := segCong_trans' (segCong_symm z₂) hEH
  have hMG : SegCong M G A C := segCong_symm (c.rect_AG hsq).1
  have hLR : SegCong L R A C := segCong_trans' (segCong_symm (c.rect_QL hsq).1) hHQ
  exact ⟨hND, hDB, hKR, hRP', hKB, hGQ, hQR, hNP', hCG, hOE, hEH, hHQ, hMG, hLR⟩

/-- *"`AK` is the (rectangle contained) by `AB` and `BD`, for `BK` (is) equal to `BD`"*
(`Book2.tex:602-603`), and `AK` is `AG` with `CK`. -/
theorem rectOn_AK (hsq : Square D A E F) (hBD : SegCong B D C B) :
    RectOn ([A, B, K, M] : Fig P) A B B D ∧
    Dissect ([A, B, K, M] : Fig P) [[C, B, K, G], [G, M, A, C]] := by
  obtain ⟨-, -, -, -, -, -, rcCK, -⟩ := c.cells hsq
  obtain ⟨-, -, -, -, hKB, -, -, -, -, -, -, -, -, -⟩ := c.sides hsq hBD
  have hCG : C ≠ G := ne_of_parallel c.inner.parGP c.onCg c.inner.onGp
  have cut : Cut ([A, B, K, M] : Fig P) C G [C, B, K, G] [G, M, A, C] :=
    cut_quad_edges (rect_convexFig (c.rect_AK hsq)) ⟨[], [A, B, K, M], rfl, rfl⟩
      (rect_convexFig rcCK.rev.rot) (rect_convexFig (c.rect_AG hsq).rot.rot) hCG c.btwACB
      c.ml.btwAEB
  refine ⟨⟨A, B, K, M, rfl, c.rect_AK hsq, segCong_refl A B, ?_⟩,
    Dissect.cut (pre := []) (post := []) (Dissect.refl (rect_convexFig (c.rect_AK hsq))) cut⟩
  exact segCong_trans' (segCong_flip_left hKB) (segCong_symm hBD)

/-- *"the eight (figures taken together), which comprise the gnomon `STU`"*
(`Book2.tex:601-602`): each of the gnomon's three constituents divided into its cells —
`CP` into the four squares `KD, RN, CK, GR` (the inner grid's own dissection), `AQ` into the
rectangles `MQ, AG` by the horizontal through `K`, and `HP` into `QL, RF` by the vertical
through `B`. -/
theorem gnomon_cells (hsq : Square D A E F) :
    Dissect ([D, C, Q, P'] : Fig P) [[N, D, B, K], [K, R, P', N], [K, B, C, G], [G, Q, R, K]] ∧
    Dissect ([Q, C, A, O] : Fig P) [[M, O, Q, G], [G, C, A, M]] ∧
    Dissect ([Q, H, F, P'] : Fig P) [[R, Q, H, L], [L, F, P', R]] := by
  obtain ⟨-, -, rcAQ, rcHP, -, -, -, -⟩ := c.cells hsq
  have rcAG := c.rect_AG hsq
  have rcMQ := c.rect_MQ hsq
  have rcQL := c.rect_QL hsq
  have rcRF := c.rect_RF hsq
  have hMG : M ≠ G := Ne.symm (ne_of_parallel c.outer.parQL c.inner.onGl c.onMk)
  have hRL : R ≠ L := ne_of_parallel c.outer.parPH c.inner.onFh c.onLh
  refine ⟨c.inner.dissect_cells, ?_, ?_⟩
  · have cut : Cut ([Q, C, A, O] : Fig P) M G [M, O, Q, G] [G, C, A, M] :=
      cut_quad_edges (rect_convexFig rcAQ) ⟨[Q, C], [A, O], rfl, rfl⟩
        (rect_convexFig rcMQ.rev.rot.rot.rot) (rect_convexFig rcAG.rev.rot) hMG c.btwAMO
        (ElemPlane.btw_symm c.inner.btwBGC)
    exact Dissect.cut (pre := []) (post := []) (Dissect.refl (rect_convexFig rcAQ)) cut
  · have cut : Cut ([Q, H, F, P'] : Fig P) R L [R, Q, H, L] [L, F, P', R] :=
      cut_quad_edges (rect_convexFig rcHP) ⟨[Q, H, F], [P'], rfl, rfl⟩
        (rect_convexFig rcQL.rev.rot) (rect_convexFig rcRF.rev.rot.rot.rot) hRL
        c.inner.btwDFC c.btwHLF
    exact Dissect.cut (pre := []) (post := []) (Dissect.refl (rect_convexFig rcHP)) cut

end Cells

end DoubledGrid

/-! ## §5  The figure on the ∀-supplied square, and II.8's nine cells in the stated order -/

section OnSupplied

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/--
**Euclid's figure drawn on the square the statement supplies.**  `S` is *any* square on `AD`;
the two points `C`, `B` are laid off on its side by Prop. 1.3 (`exists_cut_on_sqOn`'s pattern,
`RectGrid.lean`), and the figure is drawn double on it.  In the record's letters the square is
`b a d c` (read from `D = b`), the cut point is `C'` and the produced point `B'`.
-/
theorem exists_doubledGrid_of_sqOn {A B C D : P} (hACB : Btw A C B) (hABD : Btw A B D)
    {S : Fig P} (hS : SqOn S A D) :
    ∃ a b c d C' B' : P, S = [a, b, c, d] ∧ Square b a d c ∧
      Btw a C' B' ∧ Btw a B' b ∧ SegCong a C' A C ∧ SegCong C' B' C B ∧ SegCong B' b B D ∧
      ∃ (G K N M Q R P' O H L : P) (g h k r qC qB p₁ p₂ i : Line P),
        DoubledGrid g h k r qC qB p₁ p₂ i a C' B' b d c G K N M Q R P' O H L := by
  obtain ⟨a, b, c, d, rfl, hsq, hab⟩ := hS
  have hab' : a ≠ b := ne₂₃_of_not_collinear (rect_of_square hsq).2.2.1.1
  have hAB : A ≠ B := ne₁₃_of_btw hACB
  have hAC : A ≠ C := ne₁₂_of_btw hACB
  -- `B'` on `ab` with `aB' = AB`, then `C'` on `aB'` with `aC' = AC`  [Prop. 1.3, twice]
  have hltB : SegLt A B a b :=
    segLt_congr_right hab' ⟨B, hABD, segCong_refl A B⟩ (segCong_symm hab)
  obtain ⟨B', haB'b, haB'⟩ := prop_I_3 hAB hltB
  have haB'' : a ≠ B' := ne₁₂_of_btw haB'b
  have hltC : SegLt A C a B' :=
    segLt_congr_right haB'' ⟨C, hACB, segCong_refl A C⟩ (segCong_symm haB')
  obtain ⟨C', haC'B', haC'⟩ := prop_I_3 hAC hltC
  have hC'B' : SegCong C' B' C B := ElemPlane.cn3_seg haC'B' hACB haC' haB'
  have hB'b : SegCong B' b B D := ElemPlane.cn3_seg haB'b hABD haB' hab
  obtain ⟨G, K, N, M, Q, R, P', O, H, L, g, h, k, r, qC, qB, p₁, p₂, i, dg⟩ :=
    exists_doubledGrid hsq.rev.rot.rot haC'B' haB'b
  exact ⟨a, b, c, d, C', B', rfl, hsq.rev.rot.rot, haC'B', haB'b, haC', hC'B', hB'b,
    G, K, N, M, Q, R, P', O, H, L, g, h, k, r, qC, qB, p₁, p₂, i, dg⟩

/--
**II.8's nine cells, in the stated order, on Euclid's own figure.**  The conclusion is
`prop_II_8`'s second conjunct character for character.  The dissection is a chord tree on the
supplied square: the full-height parallel through `B` first, then the one through `C`, and
then in each column the two horizontal chords, the upper one first — so the list reads the
`BD` column `RF, KD, RN`, the `CB` column `QL, CK, GR`, the `AC` column `OH, AG, MQ`, which is
`[X, Y, Y, X, Y, Y, Q, X, X]`.  Every chord is a line of the doubled grid; no cut is laid off
strip by strip.
-/
theorem ii8_cells_of_sqOn [ElemArea P] (A B C D : P) (hACB : Btw A C B) (hABD : Btw A B D)
    (hBD : SegCong B D B C)
    (Q : Fig P) (hQ : SqOn Q A C) (S : Fig P) (hS : SqOn S A D)
    (X : Fig P) (hX : RectOn X A C C B) (Y : Fig P) (hY : SqOn Y C B) :
    SumOf S [X, Y, Y, X, Y, Y, Q, X, X] := by
  obtain ⟨a, b, c, d, C', B', rfl, hsq', haC'B', haB'b, haC', hC'B', hB'b,
    G, K, N, M, Qg, Rg, P', O, H, L, g, h, k, r, qC, qB, p₁, p₂, i, dg⟩ :=
    exists_doubledGrid_of_sqOn hACB hABD hS
  -- the designated figures
  obtain ⟨x₁, x₂, x₃, x₄, rfl, rcX, hx₁, hx₂⟩ := hX
  obtain ⟨y₁, y₂, y₃, y₄, rfl, sqY, hy₁⟩ := hY
  obtain ⟨q₁, q₂, q₃, q₄, rfl, sqQ, hq₁⟩ := hQ
  have rcY : Rect y₁ y₂ y₃ y₄ := rect_of_square sqY
  have rcQ : Rect q₁ q₂ q₃ q₄ := rect_of_square sqQ
  have hy₂ : SegCong y₂ y₃ C B := segCong_trans' (segCong_symm sqY.1) hy₁
  have hq₂ : SegCong q₂ q₃ A C := segCong_trans' (segCong_symm sqQ.1) hq₁
  -- the figure's cells and sides, in the record's letters
  have hBD' : SegCong B' b C' B' :=
    segCong_trans' hB'b (segCong_trans' hBD (segCong_flip_left (segCong_symm hC'B')))
  obtain ⟨-, hDB, hKR, hRP', hKB, hGQ, hQR, hNP', hCG, -, hEH, hHQ, hMG, hLR⟩ :=
    dg.sides hsq' hBD'
  obtain ⟨-, sqOH, -, -, sqKD, sqGR, rcCK, rcRN⟩ := dg.cells hsq'
  have rcAG := dg.rect_AG hsq'
  have rcMQ := dg.rect_MQ hsq'
  have rcQL := dg.rect_QL hsq'
  have rcRF := dg.rect_RF hsq'
  have toAC : ∀ {u v : P}, SegCong u v a C' → SegCong u v A C :=
    fun hh => segCong_trans' hh haC'
  have toCB : ∀ {u v : P}, SegCong u v C' B' → SegCong u v C B :=
    fun hh => segCong_trans' hh hC'B'
  -- incidences
  have hC'g : On C' g := dg.onCg
  have hB'g : On B' g := dg.onBg
  have hOk : On O k := dg.onOk
  have hHh : On H h := dg.onHh
  have hP'r : On P' r := dg.onP'r
  have hNr : On N r := onMid_of_btw dg.inner.btwAHD dg.outer.onAk hP'r
  -- the chord endpoints are distinct: each pair lies on two parallels
  have hB'L : B' ≠ L := ne_of_parallel dg.outer.parGH hB'g dg.onLh
  have hC'H : C' ≠ H := ne_of_parallel dg.outer.parGH hC'g hHh
  have hP'R : P' ≠ Rg := ne_of_parallel dg.inner.parKQ hP'r dg.inner.onFq
  have hNK : N ≠ K := ne_of_parallel dg.inner.parKQ hNr dg.inner.onKq
  have hRQ : Rg ≠ Qg := ne_of_parallel dg.inner.parQL dg.inner.onFq dg.outer.onKq
  have hGK : G ≠ K := ne_of_parallel (parallel_symm dg.inner.parQL) dg.inner.onGl dg.inner.onKq
  have hQO : Qg ≠ O := ne_of_parallel dg.outer.parQL dg.outer.onKq hOk
  have hMG' : M ≠ G := Ne.symm (ne_of_parallel dg.outer.parQL dg.inner.onGl dg.onMk)
  -- order along the chords' edges
  have hcLd : Btw c L d :=
    btw_outer (ElemPlane.btw_symm dg.btwHLF) dg.outer.btwDFC
  have hB'RL : Btw B' Rg L := dg.btwBRL
  -- convexity of the whole and of the intermediate pieces  [every piece is a parallelogram]
  have cvx : ConvexFig ([a, b, c, d] : Fig P) := rect_convexFig (rect_of_square hsq'.rev.rot.rot)
  have cv₁ : ConvexFig ([B', b, c, L] : Fig P) :=
    convexFig_parallelogram dg.outer.parGH (parallel_symm dg.inner.parKQ)
      hB'g dg.outer.onAg dg.onLh dg.outer.onDh dg.inner.onEq dg.onLqB dg.outer.onAk dg.outer.onDk
  have cv₂ : ConvexFig ([L, d, a, B'] : Fig P) :=
    convexFig_parallelogram (parallel_symm dg.outer.parGH) dg.ml.parKL
      dg.onLh dg.outer.onCh hB'g dg.outer.onBg dg.onLqB dg.inner.onEq dg.outer.onCl dg.outer.onBl
  have cv₃ : ConvexFig ([C', B', L, H] : Fig P) :=
    convexFig_parallelogram dg.outer.parGH (parallel_symm dg.inner.parQL)
      hC'g hB'g hHh dg.onLh dg.outer.onEq dg.outer.onFq dg.inner.onEq dg.onLqB
  have cv₄ : ConvexFig ([H, d, a, C'] : Fig P) :=
    convexFig_parallelogram (parallel_symm dg.outer.parGH) dg.outer.parQL
      hHh dg.outer.onCh hC'g dg.outer.onBg dg.outer.onFq dg.outer.onEq dg.outer.onCl dg.outer.onBl
  have cv₅ : ConvexFig ([Rg, B', b, P'] : Fig P) :=
    convexFig_parallelogram (parallel_symm dg.inner.parKQ) (parallel_symm dg.outer.parGP)
      dg.inner.onFq dg.inner.onEq hP'r dg.outer.onAk dg.inner.onFh dg.outer.onHp hB'g dg.outer.onAg
  have cv₆ : ConvexFig ([Qg, C', B', Rg] : Fig P) :=
    convexFig_parallelogram (parallel_symm dg.inner.parQL) (parallel_symm dg.outer.parGP)
      dg.outer.onKq dg.outer.onEq dg.inner.onFq dg.inner.onEq dg.outer.onKp dg.inner.onFh hC'g hB'g
  have cv₇ : ConvexFig ([O, a, C', Qg] : Fig P) :=
    convexFig_parallelogram (parallel_symm dg.outer.parQL) (parallel_symm dg.outer.parGP)
      hOk dg.outer.onBl dg.outer.onKq dg.outer.onEq dg.outer.onGp dg.outer.onKp dg.outer.onBg hC'g
  -- the eight chords
  have cut₁ : Cut ([a, b, c, d] : Fig P) B' L [B', b, c, L] [L, d, a, B'] :=
    cut_quad_edges cvx ⟨[], [a, b, c, d], rfl, rfl⟩ cv₁ cv₂ hB'L haB'b hcLd
  have cut₂ : Cut ([L, d, a, B'] : Fig P) C' H [C', B', L, H] [H, d, a, C'] :=
    cut_quad_edges cv₂ ⟨[L, d], [a, B'], rfl, rfl⟩ cv₃ cv₄ hC'H haC'B' dg.ml.btwDFC
  have cut₃ : Cut ([B', b, c, L] : Fig P) P' Rg [P', c, L, Rg] [Rg, B', b, P'] :=
    cut_quad_edges cv₁ ⟨[B'], [b, c, L], rfl, rfl⟩ (rect_convexFig rcRF.rot.rot) cv₅ hP'R
      dg.outer.btwAHD (ElemPlane.btw_symm hB'RL)
  have cut₄ : Cut ([Rg, B', b, P'] : Fig P) N K [N, P', Rg, K] [K, B', b, N] :=
    cut_quad_edges cv₅ ⟨[Rg, B'], [b, P'], rfl, rfl⟩ (rect_convexFig rcRN.rev)
      (rect_convexFig (rect_of_square sqKD).rev) hNK dg.inner.btwAHD
      (ElemPlane.btw_symm dg.inner.btwEKF)
  have cut₅ : Cut ([C', B', L, H] : Fig P) Rg Qg [Rg, L, H, Qg] [Qg, C', B', Rg] :=
    cut_quad_edges cv₃ ⟨[C'], [B', L, H], rfl, rfl⟩ (rect_convexFig rcQL.rot.rot) cv₆ hRQ
      hB'RL (ElemPlane.btw_symm dg.outer.btwEKF)
  have cut₆ : Cut ([Qg, C', B', Rg] : Fig P) G K [G, C', B', K] [K, Rg, Qg, G] :=
    cut_quad_edges cv₆ ⟨[], [Qg, C', B', Rg], rfl, rfl⟩ (rect_convexFig rcCK.rev)
      (rect_convexFig (rect_of_square sqGR).rev) hGK (ElemPlane.btw_symm dg.inner.btwBGC)
      dg.inner.btwEKF
  have cut₇ : Cut ([H, d, a, C'] : Fig P) Qg O [Qg, H, d, O] [O, a, C', Qg] :=
    cut_quad_edges cv₄ ⟨[H, d, a], [C'], rfl, rfl⟩ (rect_convexFig (rect_of_square sqOH).rev)
      cv₇ hQO dg.outer.btwEKF (ElemPlane.btw_symm dg.outer.btwBGC)
  have cut₈ : Cut ([O, a, C', Qg] : Fig P) M G [M, a, C', G] [G, Qg, O, M] :=
    cut_quad_edges cv₇ ⟨[], [O, a, C', Qg], rfl, rfl⟩ (rect_convexFig rcAG.rot.rot.rot)
      (rect_convexFig rcMQ.rot) hMG' (ElemPlane.btw_symm dg.btwAMO) dg.inner.btwBGC
  -- the chord tree, in place
  have d₁ : Dissect ([a, b, c, d] : Fig P) [[B', b, c, L], [L, d, a, B']] :=
    Dissect.cut (pre := []) (post := []) (Dissect.refl cvx) cut₁
  have d₂ : Dissect ([a, b, c, d] : Fig P) [[B', b, c, L], [C', B', L, H], [H, d, a, C']] :=
    Dissect.cut (pre := [[B', b, c, L]]) (post := []) d₁ cut₂
  have d₃ : Dissect ([a, b, c, d] : Fig P)
      [[P', c, L, Rg], [Rg, B', b, P'], [C', B', L, H], [H, d, a, C']] :=
    Dissect.cut (pre := []) (post := [[C', B', L, H], [H, d, a, C']]) d₂ cut₃
  have d₄ : Dissect ([a, b, c, d] : Fig P)
      [[P', c, L, Rg], [N, P', Rg, K], [K, B', b, N], [C', B', L, H], [H, d, a, C']] :=
    Dissect.cut (pre := [[P', c, L, Rg]]) (post := [[C', B', L, H], [H, d, a, C']]) d₃ cut₄
  have d₅ : Dissect ([a, b, c, d] : Fig P)
      [[P', c, L, Rg], [N, P', Rg, K], [K, B', b, N], [Rg, L, H, Qg], [Qg, C', B', Rg],
       [H, d, a, C']] :=
    Dissect.cut (pre := [[P', c, L, Rg], [N, P', Rg, K], [K, B', b, N]])
      (post := [[H, d, a, C']]) d₄ cut₅
  have d₆ : Dissect ([a, b, c, d] : Fig P)
      [[P', c, L, Rg], [N, P', Rg, K], [K, B', b, N], [Rg, L, H, Qg], [G, C', B', K],
       [K, Rg, Qg, G], [H, d, a, C']] :=
    Dissect.cut (pre := [[P', c, L, Rg], [N, P', Rg, K], [K, B', b, N], [Rg, L, H, Qg]])
      (post := [[H, d, a, C']]) d₅ cut₆
  have d₇ : Dissect ([a, b, c, d] : Fig P)
      [[P', c, L, Rg], [N, P', Rg, K], [K, B', b, N], [Rg, L, H, Qg], [G, C', B', K],
       [K, Rg, Qg, G], [Qg, H, d, O], [O, a, C', Qg]] :=
    Dissect.cut (pre := [[P', c, L, Rg], [N, P', Rg, K], [K, B', b, N], [Rg, L, H, Qg],
      [G, C', B', K], [K, Rg, Qg, G]]) (post := []) d₆ cut₇
  have d₈ : Dissect ([a, b, c, d] : Fig P)
      [[P', c, L, Rg], [N, P', Rg, K], [K, B', b, N], [Rg, L, H, Qg], [G, C', B', K],
       [K, Rg, Qg, G], [Qg, H, d, O], [M, a, C', G], [G, Qg, O, M]] :=
    Dissect.cut (pre := [[P', c, L, Rg], [N, P', Rg, K], [K, B', b, N], [Rg, L, H, Qg],
      [G, C', B', K], [K, Rg, Qg, G], [Qg, H, d, O]]) (post := []) d₇ cut₈
  refine ⟨_, d₈, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- `RF ≡ X`, read from `L`
    exact figEq_trans (figEq_rot ⟨[P', c], [L, Rg], rfl, rfl⟩)
      (figEq_rect rcRF rcX (segCong_trans' (toAC hLR) (segCong_symm hx₁))
        (segCong_trans' (toCB hRP') (segCong_symm hx₂)))
  · -- `RN ≡ Y`
    exact figEq_rect rcRN.rev rcY (segCong_trans' (toCB hNP') (segCong_symm hy₁))
      (segCong_trans' (toCB (segCong_flip_left hRP')) (segCong_symm hy₂))
  · -- `KD ≡ Y`
    exact figEq_rect (rect_of_square sqKD).rev rcY (segCong_trans' (toCB hKB) (segCong_symm hy₁))
      (segCong_trans' (toCB (segCong_flip_left hDB)) (segCong_symm hy₂))
  · -- `QL ≡ X`, read from `H`
    exact figEq_trans (figEq_rot ⟨[Rg, L], [H, Qg], rfl, rfl⟩)
      (figEq_rect rcQL rcX (segCong_trans' (toAC hHQ) (segCong_symm hx₁))
        (segCong_trans' (toCB hQR) (segCong_symm hx₂)))
  · -- `CK ≡ Y`
    exact figEq_rect rcCK.rev rcY
      (segCong_trans' (toCB (segCong_flip_left hCG)) (segCong_symm hy₁))
      (segCong_trans' hC'B' (segCong_symm hy₂))
  · -- `GR ≡ Y`
    exact figEq_rect (rect_of_square sqGR).rev rcY (segCong_trans' (toCB hKR) (segCong_symm hy₁))
      (segCong_trans' (toCB (segCong_flip_left hQR)) (segCong_symm hy₂))
  · -- `OH ≡ Q`
    exact figEq_rect (rect_of_square sqOH).rev rcQ
      (segCong_trans' (toAC (segCong_flip_left hHQ)) (segCong_symm hq₁))
      (segCong_trans' (toAC (segCong_flip_left hEH)) (segCong_symm hq₂))
  · -- `AG ≡ X`, read from `A`
    exact figEq_trans (figEq_rot ⟨[M], [a, C', G], rfl, rfl⟩)
      (figEq_rect rcAG rcX (segCong_trans' haC' (segCong_symm hx₁))
        (segCong_trans' (toCB hCG) (segCong_symm hx₂)))
  · -- `MQ ≡ X`, read from `M`
    exact figEq_trans (figEq_rot ⟨[G, Qg, O], [M], rfl, rfl⟩)
      (figEq_rect rcMQ rcX (segCong_trans' (toAC hMG) (segCong_symm hx₁))
        (segCong_trans' (toCB hGQ) (segCong_symm hx₂)))

end OnSupplied

/-! ## §6  Audit — every theorem above closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.exists_doubledGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_doubledGrid

/-- info: 'Elements.DoubledGrid.gnomon_STU' does not depend on any axioms -/
#guard_msgs in
#print axioms DoubledGrid.gnomon_STU

/-- info: 'Elements.DoubledGrid.complements_CP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubledGrid.complements_CP

/-- info: 'Elements.DoubledGrid.complements_ML' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubledGrid.complements_ML

/-- info: 'Elements.DoubledGrid.sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubledGrid.sides

/-- info: 'Elements.DoubledGrid.rectOn_AK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubledGrid.rectOn_AK

/-- info: 'Elements.DoubledGrid.gnomon_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DoubledGrid.gnomon_cells

/-- info: 'Elements.exists_doubledGrid_of_sqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_doubledGrid_of_sqOn

/-- info: 'Elements.ii8_cells_of_sqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ii8_cells_of_sqOn

end Elements
