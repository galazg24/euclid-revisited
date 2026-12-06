module

public import Elements.BookII.GoldenArea
public import Elements.BookII.SemicircleMeet
public import Elements.BookI_45_final

@[expose] public section


/-!
# II.14 — a square equal to a given rectilinear figure

> To construct a square equal to a given rectilinear figure.
> (`vendor/fitzpatrick/Book02/Book2.tex:1144`)

Euclid's construction (`Book2.tex:1146-1179`) and where each step lands:

| Euclid | here |
|---|---|
| "let the right-angled parallelogram `BD` equal to the rectilinear figure `A` have been constructed [Prop. 1.45]" | `prop_I_45_unconditional`, at a right angle read off a square of Prop. 1.46, then `rect_of_parallelogram_right` |
| "if `BE` is equal to `ED` then that which was prescribed has taken place.  For the square `BD` … has been constructed" | the branch `X = G₀` below — the rectangle is *proved* equilateral, not assumed |
| "let `BE` have been produced to `F`, and let `EF` be made equal to `ED`, and let `BF` have been cut in half at `G`" | `exists_extend_cong` (`SemicircleMeet.lean`), `prop_I_10` |
| "with center `G`, and radius one of `GB`, `GF`, let the semi-circle `BHF` have been drawn.  And let `DE` have been produced to `H`" | `semicircle_meets_perp_at_noncentral` (`SemicircleMeet.lean`, author ruling **D-8**: the noncentral meet is *derived*, no new class) |
| "since the straight-line `BF` has been cut into equal (pieces) at `G`, and into unequal (pieces) at `E`, the rectangle contained by `BE` and `EF`, plus the square on `EG`, is equal to the square on `GF` [Prop. 2.5]" | `prop_II_5_construction` (`RectGrid.lean`) |
| "But `GF` is equal to `GH`.  Thus the (rectangle contained) by `BE` and `EF`, plus the (square) on `GE`, is equal to the (square) on `GH`.  But the (sum of the squares) on `HE` and `EG` is equal to the (square) on `GH` [Prop. 1.47]" | `exists_sqOn_dissect_of_isRight` at `IsRight G E H` |
| "**Let the (square) on `GE` have been taken from both.**  Thus the remaining rectangle contained by `BE` and `EF` is equal to the square on `EH`" | `figEq_head_of_stack` (`StackedCarrier.lean`) |

## Why this is the same theorem as II.11's, structurally

The last line is the subtraction whose remainder is Euclid's gnomon: the square on `GH` does
not divide into the rectangle and the square on `GE` — the rectangle is realized only as the
three cells of Prop. 2.5's grid, and three parts cannot be cancelled against the one part
Prop. 1.47 leaves.  `StackedCarrier.lean` §0 records why, and the same theorem
`figEq_head_of_stack` closes it here and at II.11.  That II.14 needs it is a measurement, not a
prediction: `books/book-ii/repair-v2/DISSECT_TRANSPORT.md` §4.3 raised the apparatus only for
II.12 and II.13.

## Where the foot falls, and why there is no third case

`E` lies strictly between `B` and `F` and `G` bisects `BF`; the two are either equal or
distinct, and if distinct then `E` is on one side of `G` or the other.  Both sides are Euclid's
figure read from the two ends of one straight-line, so both are handled by *one* lemma,
`exists_square_figEq_of_bisected`, applied to `(B, F)` in the one case and `(F, B)` in the
other — the rectangle contained by `BE` and `EF` is the rectangle contained by `FE` and `EB`,
Def. II.1 being symmetric in its two containing straight-lines.  Nothing is assumed about which
of `BE`, `ED` is the greater, so the disjunction is exhaustive and no case is dropped.

The case `E = G` is Euclid's own first branch, and it is discharged the way he discharges it:
`BE ≅ EF ≅ ED`, so the rectangle is equilateral and is itself the square required.

## Class base

`prop_I_47_full`'s, verbatim, which is `prop_II_14`'s own binder list — so this module moves no
binder.  `prop_I_45_unconditional` and `applied_parallelogram_list` are stated at exactly that
list (`BookI_45_exists.lean:72-74`); `semicircle_meets_perp_at_noncentral` at a subset of it.
No class, no field, no axiom is added, and in particular `ElemCircleChord` is **not** bound —
ruling D-8 stands.
-/

namespace Elements

namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

section Quad

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/-! ## §1  Euclid's second branch, from either end of the bisected straight-line -/

/--
**The square on `EH`, from Prop. 2.5 and Prop. 1.47.**

`UV` is bisected at `G₀` and cut at `X`, which lies strictly on the `V` side of `G₀`; `H` is a
point with `G₀H ≅ G₀V` at right angles to `UV` at `X` — Euclid's semicircle meet.  Then the
square on `XH` is equal to the rectangle contained by `UX` and `XV`.

Both of II.14's non-degenerate cases are this lemma: the second is the first with `U` and `V`
exchanged, the rectangle being the same figure under Def. II.1's symmetric designation.
-/
theorem exists_square_figEq_of_bisected {U V G₀ X H : P} {R : Fig P}
    (hbis : Bisects G₀ U V) (hGXV : Btw G₀ X V)
    (hGH : SegCong G₀ H G₀ V) (hrt : IsRight G₀ X H)
    (hR : RectOn R U X X V) :
    ∃ A' B' C' D' : P, Square A' B' C' D' ∧ FigEq ([A', B', C', D'] : Fig P) R := by
  have hXV : X ≠ V := ne₂₃_of_btw hGXV
  have hG₀X : G₀ ≠ X := ne₁₂_of_btw hGXV
  have hXG₀ : X ≠ G₀ := Ne.symm' hG₀X
  have hncG₀XH : ¬ Collinear G₀ X H := hrt.1
  have hXH : X ≠ H := ne₂₃_of_not_collinear hncG₀XH
  -- "let the square be described on `EH`"  [Prop. 1.46]
  obtain ⟨C', D', hsqXH⟩ := prop_I_46 hXH
  -- the two squares Prop. 1.47 is stated over
  obtain ⟨Sb, hSb⟩ := exists_sqOn hXG₀
  have hncXG₀H : ¬ Collinear X G₀ H := fun ⟨l, h₁, h₂, h₃⟩ => hncG₀XH ⟨l, h₂, h₁, h₃⟩
  obtain ⟨Zf, z₁, z₂, hZf, hZd, hz₁, hz₂⟩ :=
    exists_sqOn_dissect_of_isRight hncXG₀H hrt hSb (sqOn_of_square hsqXH)
  -- "But `GF` is equal to `GH`": the square on `GH` is the square on `G₀V`
  have hZfV : SqOn Zf G₀ V := by
    obtain ⟨a, b, c, d, rfl, hsqZ, hside⟩ := hZf
    exact ⟨a, b, c, d, rfl, hsqZ, segCong_trans' hside hGH⟩
  -- Prop. 2.5 on `UV`, bisected at `G₀` and cut at `X`
  obtain ⟨X_, hX_⟩ := exists_rectOn hG₀X hXV
  obtain ⟨Y_, hY_⟩ := exists_sqOn hXV
  obtain ⟨hQsum, hRsum⟩ :=
    prop_II_5_construction U V G₀ X hbis hGXV R hR Sb (sqOn_flip hSb) Zf hZfV X_ hX_ Y_ hY_
  -- "let the square on `GE` have been taken from both"  [C.N. 3, through the carrier]
  obtain ⟨p, q, r, s, rfl, hRrect, -, -⟩ := id hR
  have hG : ∃ X' Y' Z' : P, ¬ Collinear X' Y' Z' ∧ FigEq Sb ([X', Y', Z'] : Fig P) := by
    obtain ⟨a, b, c, d, rfl, hsqSb, -⟩ := id hSb
    exact exists_tri_figEq_rect (rect_of_square hsqSb)
  have key : FigEq ([p, q, r, s] : Fig P) z₁ :=
    figEq_head_of_stack hRrect hG hRsum (by simpa using hQsum) hZd hz₂
  exact ⟨X, H, C', D', hsqXH, figEq_trans (figEq_symm hz₁) (figEq_symm key)⟩

/-! ## §2  A square equal to a given rectangle -/

/--
**A square equal to a given rectangle** — Euclid's II.14 with the reduction of Prop. 1.45
already performed.

The straight-line `WX` is produced to `F₀` with `XF₀ ≅ XY` [Post. 2, Prop. 1.3] and `WF₀`
bisected at `G₀` [Prop. 1.10].  If `X` *is* `G₀` the rectangle is equilateral and is itself the
square; otherwise `X` lies on one side of `G₀` or the other, and §1 closes both.
-/
theorem exists_square_figEq_rect {W X Y Z : P} (hR : Rect W X Y Z) :
    ∃ A' B' C' D' : P, Square A' B' C' D' ∧
      FigEq ([A', B', C', D'] : Fig P) ([W, X, Y, Z] : Fig P) := by
  obtain ⟨s₁, s₂, r₀, r₁, r₂, r₃⟩ := id hR
  have hWX : W ≠ X := ne₂₃_of_not_collinear r₀.1
  have hXY : X ≠ Y := ne₂₃_of_not_collinear r₁.1
  -- "let `BE` have been produced to `F`, and let `EF` be made equal to `ED`"
  obtain ⟨F₀, hWXF₀, hXF₀⟩ := exists_extend_cong hWX hXY
  have hWF₀ : W ≠ F₀ := ne₁₃_of_btw hWXF₀
  have hXF₀ne : X ≠ F₀ := ne₂₃_of_btw hWXF₀
  -- "and let `BF` have been cut in half at `G`"  [Prop. 1.10]
  obtain ⟨G₀, hWG₀F₀, hmid⟩ := prop_I_10 hWF₀
  by_cases hXG : X = G₀
  · -- Euclid's first branch: `BE ≅ ED`, and the rectangle is already the square
    have hmid' : SegCong W X X F₀ := by rw [hXG]; exact hmid
    have hsqWX : SegCong W X X Y := segCong_trans' hmid' hXF₀
    refine ⟨W, X, Y, Z, ⟨hsqWX, ?_, ?_, r₀, r₁, r₂, r₃⟩, figEq_refl _⟩
    · -- `XY ≅ YZ`
      exact segCong_trans' (segCong_symm hsqWX) (segCong_flip_right s₁)
    · -- `YZ ≅ ZW`
      exact segCong_trans'
        (segCong_trans' (segCong_symm (segCong_flip_right s₁)) hsqWX)
        (segCong_symm (segCong_flip_left (segCong_symm s₂)))
  · -- the semicircle meets the perpendicular at `X`
    obtain ⟨l, hWl, hF₀l⟩ := ElemPlane.post_1 hWF₀
    obtain ⟨H, -, -, hGH, -, hrt, -⟩ :=
      semicircle_meets_perp_at_noncentral hWl hF₀l hWG₀F₀ hmid hWXF₀ hXG
    -- `X` is on one side of `G₀` or the other
    have hGW : G₀ ≠ W := Ne.symm' (ne₁₂_of_btw hWG₀F₀)
    have hXW : X ≠ W := Ne.symm' (ne₁₂_of_btw hWXF₀)
    have hGX : G₀ ≠ X := fun he => hXG he.symm
    rcases btw_or_btw_of_onRay hWF₀ (onRay_of_btw_mid hWG₀F₀) (onRay_of_btw_mid hWXF₀)
      hGW hXW hGX with hWGX | hWXG
    · -- `G₀-X-F₀`: Prop. 2.5 on `W F₀`, cut at `X`
      obtain ⟨R, hRon⟩ := exists_rectOn hWX hXF₀ne
      obtain ⟨A', B', C', D', hsq, hfig⟩ :=
        exists_square_figEq_of_bisected (U := W) (V := F₀) ⟨hWG₀F₀, hmid⟩
          (btw_inner hWGX hWXF₀)
          (segCong_trans' hGH (segCong_flip_left hmid)) hrt hRon
      exact ⟨A', B', C', D', hsq, figEq_trans hfig
        (figEq_rectOn hRon ⟨W, X, Y, Z, rfl, hR, segCong_refl W X, segCong_refl X Y⟩
          (segCong_refl W X) hXF₀)⟩
    · -- `G₀-X-W`: the same, read from the other end of `W F₀`
      obtain ⟨R, hRon⟩ := exists_rectOn (Ne.symm' hXF₀ne) (Ne.symm' hWX)
      obtain ⟨A', B', C', D', hsq, hfig⟩ :=
        exists_square_figEq_of_bisected (U := F₀) (V := W)
          ⟨ElemPlane.btw_symm hWG₀F₀,
            segCong_flip_right (segCong_flip_left (segCong_symm hmid))⟩
          (ElemPlane.btw_symm hWXG) hGH hrt hRon
      exact ⟨A', B', C', D', hsq, figEq_trans hfig (figEq_trans
        (figEq_rectOn hRon
          ⟨X, Y, Z, W, rfl, hR.rot, segCong_refl X Y, segCong_refl Y Z⟩
          (segCong_flip_left hXF₀) (segCong_flip_right (segCong_flip_left s₁)))
        (figEq_symm (figEq_rot ⟨[W], [X, Y, Z], rfl, rfl⟩)))⟩

/-! ## §3  Prop. II.14 -/

/--
**Prop. II.14**, proved — the statement of `prop_II_14` verbatim, with the instance-binder list
and nothing else removed.

> To construct a square equal to a given rectilinear figure.

The reduction is Prop. 1.45's, at a right angle: `prop_I_45_unconditional` returns a
parallelogram equal to the given figure with a prescribed angle, and the prescribed angle is
taken from a square of Prop. 1.46, so the parallelogram is right-angled and
`rect_of_parallelogram_right` makes it a `Rect`.  §2 then squares it.
-/
theorem prop_II_14_construction (F : Fig P) (hF : SimpleRectilinearFig F) :
    ∃ A B C D : P, Square A B C D ∧ FigEq ([A, B, C, D] : Fig P) F := by
  -- a right angle to prescribe: any corner of any square  [Prop. 1.46]
  obtain ⟨P₀, P₁, -, hP₀P₁, -, -, -⟩ := ElemDim.three_noncollinear (P := P)
  obtain ⟨Q₀, Q₁, hsq₀⟩ := prop_I_46 hP₀P₁
  obtain ⟨-, -, -, hrt₀, -, -, -⟩ := id hsq₀
  -- "let the right-angled parallelogram `BD` equal to `A` have been constructed"  [Prop. 1.45]
  obtain ⟨g, h, k, l, A, B, C, D, hgh, hkl, hAg, hBg, hCh, hDh, hAk, hCk, hBl, hDl,
    hfig, hang⟩ := prop_I_45_unconditional hF hrt₀.1
  have hBD : B ≠ D := ne_of_parallel hgh hBg hDh
  have hncBDC : ¬ Collinear B D C := by
    rintro ⟨m, hBm, hDm, hCm⟩
    exact hkl.2 ⟨C, hCk, ElemPlane.line_unique hBD hBm hDm hBl hDl ▸ hCm⟩
  have hrtBDC : IsRight B D C := isRight_congr hrt₀ hncBDC hang
  -- the parallelogram, read from `D`, is a rectangle
  have hrect : Rect D C A B :=
    rect_of_parallelogram_right (parallel_symm hgh) (parallel_symm hkl)
      hDh hCh hBg hAg hDl hBl hCk hAk hrtBDC
  obtain ⟨A', B', C', D', hsq, hfig'⟩ := exists_square_figEq_rect hrect
  exact ⟨A', B', C', D', hsq, figEq_trans hfig'
    (figEq_trans (figEq_symm (figEq_rot ⟨[A, B], [D, C], rfl, rfl⟩)) (figEq_symm hfig))⟩

end Quad

/-! ## §4  Audit -/

section Audit

variable {P : Type u} [ElemPlane P]

/-- info: 'Elements.BookII.exists_square_figEq_of_bisected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_square_figEq_of_bisected

/-- info: 'Elements.BookII.exists_square_figEq_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_square_figEq_rect

/-- info: 'Elements.BookII.prop_II_14_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_14_construction

end Audit

end BookII

end Elements
