module

public import Elements.BookII.GridOnSquare

@[expose] public section


/-!
# Book II — the cell-granular conclusions, realized by the drawn cells  (`B2-RR05`)

Author ruling of 2026-09-12 (`books/book-ii/repair-v2/AUTHOR_DECISIONS.md`, "RR05 conclusion
shapes"): II.4–II.8 conclude with **Euclid's literal cell lists** on the exhibited square, not
with a carrier that a double or a quadruple of the rectangle would have to equal.  This file is
the kernel-checked half of the reason the change is sound at the class base: the stated list,
*in the stated order*, is realized by Euclid's own drawn chords on Euclid's own drawn square —
no dissection is carried across `FigEq`, no strip is applied to a side.

## What is proved

* `ii4_cells_realize` — for `AB` cut at `C` and the square `ADEB` on `AB` (`Square A B E D`, as
  Prop. 1.46 describes it), and for *any* designated square `S₁` on `AC`, rectangle `R`
  contained by `AC` and `CB`, and square `S₂` on `CB`:
  `SumOf [B, A, D, E] [S₁, R, R, S₂]`.  The dissection is `DiagonalGrid.dissect_cells'`
  (`Elements/BookII/DiagonalGrid.lean`), which in II.4's letters is `[HF, AG, GE, CK]`; the four
  identifications are Props. 1.4/C.N. 4 through `figEq_square` and `figEq_rect` on the sides
  `exists_ii4_diagram` (`GridOnSquare.lean`) delivers.  This is `prop_II_4`'s conclusion with the
  ∀-quantified square `S` instantiated to the drawn square, and the first conjunct of
  `prop_II_7` likewise (same figure, `S₃, X, X, S₂` for `S₁, R, R, S₂`).

## What is deliberately not proved here

`prop_II_4` itself: its `S` is *any* square on `AB`, so the grid has to be drawn on `S` with
the cut transferred to its side (Prop. 1.3) — that is `B2-RR08`'s, and this file is not a proof
of any proposition.  Nothing here touches a `PII_*.lean` file's `sorry`.

## The order, and why it is this one

`Dissect` (`Axioms.lean:1276`) is order-rigid: `cut` and `refine` place a chord's two pieces
side by side, in place, so a part list is the in-order leaf sequence of a chord tree, and every
piece must be convex (`Cut`, `Axioms.lean:1100`).  Euclid names the four figures "HF, CK, AG,
and GE" (`Book2.tex:288`) — both squares first.  No chord tree on `ADEB` whose parts are these
cells has that leaf order: its first chord would have to cut off `HF` alone, or `HF` with `CK`,
as one *convex* piece, and neither the L-shaped remainder nor two squares meeting at `G` is
one.  `[HF, AG, GE, CK]` is a drawn leaf order — `dissect_cells'` draws the chord `CF` across the
whole square first, then the two halves of `HK` across the two strips — so it is the one the
statement carries.  `[inference: the leaf-order characterisation is by induction on
`Dissect` and is not formalized; the exhaustive check over four-leaf trees on these cells is
`books/book-ii/repair-v2/rr05_shape_recheck.py`, § "order".]`

No class, no field, no axiom is added; nothing under `elements/Elements/BookI*` is touched.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

section CellForms

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]

/--
**II.4's conclusion holds of Euclid's drawn square, in the stated order, by the drawn chords.**
`[B, A, D, E]` is the square `ADEB` as `exists_ii4_diagram` writes it; the parts are
`HF = [H,D,F,G]`, `AG = [G,C,A,H]`, `GE = [G,F,E,K]`, `CK = [K,B,C,G]`.
-/
theorem ii4_cells_realize {A B C D E : P} (hACB : Btw A C B) (hsq : Square A B E D)
    {S₁ R S₂ : Fig P} (hS₁ : SqOn S₁ A C) (hR : RectOn R A C C B) (hS₂ : SqOn S₂ C B) :
    SumOf ([B, A, D, E] : Fig P) [S₁, R, R, S₂] := by
  obtain ⟨F, G, H, K, ⟨g, h, k, l, p, q, i, c⟩, sqK, sqH, hHDAC, rcG, hGCCB, rcF, hGFAC,
    hFECB, -, -⟩ := exists_ii4_diagram hACB hsq
  obtain ⟨A₁, B₁, C₁, D₁, rfl, sq₁, hs₁⟩ := hS₁
  obtain ⟨A₂, B₂, C₂, D₂, rfl, rc₂, hAB₂, hBC₂⟩ := hR
  obtain ⟨A₃, B₃, C₃, D₃, rfl, sq₃, hs₃⟩ := hS₂
  -- `dissect_cells'` in II.4's letters: `[[H,D,F,G], [G,C,A,H], [G,F,E,K], [K,B,C,G]]`
  refine ⟨_, c.dissect_cells', ?_, ?_, ?_, ?_, trivial⟩
  · -- `HF ≡ S₁`: squares on `HD = AC` and on `A₁B₁ = AC`  [Prop. 1.34; `figEq_square`]
    exact figEq_square sqH sq₁ (segCong_trans' hHDAC (segCong_symm hs₁))
  · -- `AG ≡ R`: read from `C` so that its first side is `AC`; `AH = GC = CB`
    have hCA : SegCong C A A₂ B₂ :=
      segCong_trans' (segCong_flip_left (segCong_refl A C)) (segCong_symm hAB₂)
    have hAH : SegCong A H B₂ C₂ :=
      segCong_trans' (segCong_trans' (segCong_flip_left (segCong_symm rcG.1)) hGCCB)
        (segCong_symm hBC₂)
    exact figEq_trans (figEq_rot ⟨[G], [C, A, H], rfl, rfl⟩) (figEq_rect rcG.rot rc₂ hCA hAH)
  · -- `GE ≡ R`: `GF = AC`, `FE = CB`
    exact figEq_rect rcF rc₂ (segCong_trans' hGFAC (segCong_symm hAB₂))
      (segCong_trans' hFECB (segCong_symm hBC₂))
  · -- `CK ≡ S₂`: squares on `KB = BC` and on `A₃B₃ = CB`
    exact figEq_square sqK sq₃ (segCong_trans' (segCong_flip_right sqK.1) (segCong_symm hs₃))

end CellForms

/-! ## Audit — closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.ii4_cells_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ii4_cells_realize

end Elements
