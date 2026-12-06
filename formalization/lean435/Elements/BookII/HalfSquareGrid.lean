module

public import Elements.BookII.GridOnSquare
public import Elements.BookI_36_40
public import Elements.BookI_43_45
public import Elements.BookI_18_21
public import Elements.Meet

@[expose] public section


/-!
# Book II — the grid on the half-square, with the rectangle applied outside: II.5's and II.6's
figure, constructed  (`B2-RR05`)

> "For let the square `CEFB` be described on `CB` [Prop. 1.46], and let `BE` be joined, and
> let `DG` be drawn through `D`, parallel to either of `CE` or `BF` [Prop. 1.31], and again
> let `KM` be drawn through `H`, parallel to either of `AB` or `EF` [Prop. 1.31], and again
> let `AK` be drawn through `A`, parallel to either of `CL` or `BM` [Prop. 1.31]."
> (II.5, `vendor/fitzpatrick/Book02/Book2.tex:347-352`; II.6 draws the same figure on `CD`,
> `Book2.tex:421-425`)

`B2-RR05`: "II.5–8 recover their relevant source gnomon/grid content".  II.5 and II.6 have
**one** figure: a square on a straight-line, the diagonal grid at a point of one side
(`DiagonalGrid`, `Elements/BookII/GridOnSquare.lean`), and — outside the square — the
parallel through the far endpoint `A`, cutting off the rectangle `AL` against the square's
side, so that `AH` (resp. `AM`) is the rectangle contained by `AD` and `DB`.  What differs
is only which base the equal-base step [Prop. 1.36] compares `AL` with: the whole side `CB`
(II.5, `AC = CB`) or the piece `CB` (II.6, `AC = CB` with `B` the side point).

## What is proved

* `rect_of_parallelogram_right` — a parallelogram with one right angle is a `Rect`
  (Def. II.1): the adjacent angle is the alternate angle of the supplement [Prop. 1.29], the
  two opposite angles are equal to them [Prop. 1.34].  The lemma every rectangle
  identification in II.4–II.8 reduces to.
* `exists_half_square_diagram` — in I.43's letters, on `Square A B C D` with side point `E`
  (`Btw A E B`) and the external point `X` beyond `B` (`Btw X B A`; Euclid's `A`):
  the grid; the parallel `a` through `X` to `BC` and its meet `Y` with the grid's `p`
  (Euclid's `K`); the rectangles `AL = [G,Y,X,B]`, `AH = [X,E,K,Y]` — contained by `XE` and
  `EK = AE` (Euclid: "`AH` is the rectangle contained by `AD` and `DB`, for `DH` is equal to
  `DB`") — and `AM = [X,A,H,Y]` — contained by `XA` and `AH = AE` (II.6's "for `DM` is equal
  to `DB`"); the three dissections `AH = AL + CH`, `AM = AL + CM`, `CM = CH + DM`; and the two
  Prop.-1.36 equalities, each under exactly the bisection hypothesis its proposition supplies:
  `AC = CB` gives `AL = CM` (II.5, `Book2.tex:355-357`) and `AC = CB` with `B` the side point
  gives `AL = CH` (II.6, `Book2.tex:427`).

The gnomon of both propositions — `DM` with the complements `CH`, `HF` — is
`DiagonalGrid.gnomon` on the grid delivered here; the complements' equality
(`Book2.tex:354`, `:427`, "[Prop. 1.43]") is `DiagonalGrid.complements_figEq`; the square
cells are `DiagonalGrid.square_cells`.  Nothing below is a diagram reading: every meet is a
`Sep` fact and the order of the points on `p` (`H, K, G, Y`) is derived.

## Letters

Euclid's II.5 letters map onto I.43's as `A B C D E F G H K X Y ↦ B C E F D G L M H A K`;
II.6's as `A B C D E F G H K X Y ↦ D C E F B G L M H A K`.  Orientation: every list is
written as the producer that certifies it writes it (`Cut`, `prop_I_36`), and
`figEq_rot`/`figEq_reverse` (`Elements/Area.lean`) bridge orientations.

## What it consumes

I.31, I.30, I.29, I.34, I.36 and the meet of two non-parallel lines (Def. 1.23): Post. 5
through I.29/I.30/I.34/I.36, so `[ElemParallel P]`; `[ElemArea P]` for the two Prop.-1.36
equalities.  The base is `prop_I_36`'s.  No class, no field, no axiom is added.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

section HalfSquare

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/-! ## §1  A parallelogram with a right angle is a rectangle -/

/--
**A parallelogram with one right angle is a rectangle** (Def. II.1).  Boundary `A → B → C → D`:
`A, B` on `g`, `D, C` on the parallel `h`, `A, D` on `k`, `B, C` on the parallel `l`; the angle
at `A` is right.  The angle at `B` is the alternate angle of the supplement of the angle at `A`
across the parallels `k ∥ l` cut by `g` [Prop. 1.29]; the angles at `C` and `D` are the
opposite angles [Prop. 1.34]; the sides are the opposite sides [Prop. 1.34].
-/
theorem rect_of_parallelogram_right {g h k l : Line P} {A B C D : P}
    (hgh : Parallel g h) (hkl : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hDh : On D h) (hCh : On C h)
    (hAk : On A k) (hDk : On D k) (hBl : On B l) (hCl : On C l)
    (hr : IsRight D A B) : Rect A B C D := by
  have hAB : A ≠ B := ne_of_parallel hkl hAk hBl
  have hBC : B ≠ C := ne_of_parallel hgh hBg hCh
  have hCD : C ≠ D := ne_of_parallel (parallel_symm hkl) hCl hDk
  have hDA : D ≠ A := Ne.symm (ne_of_parallel hgh hAg hDh)
  have hCg : ¬ On C g := fun hx => hgh.2 ⟨C, hx, hCh⟩
  have hAh : ¬ On A h := fun hx => hgh.2 ⟨A, hAg, hx⟩
  have hBk : ¬ On B k := fun hx => hkl.2 ⟨B, hx, hBl⟩
  have hAl : ¬ On A l := fun hx => hkl.2 ⟨A, hAk, hx⟩
  have hDl : ¬ On D l := fun hx => hkl.2 ⟨D, hDk, hx⟩
  have hncABC : ¬ Collinear A B C := not_collinear_of_off_line hAB hAg hBg hCg
  have hncBCD : ¬ Collinear B C D := not_collinear_of_off_line hBC hBl hCl hDl
  have hncCDA : ¬ Collinear C D A := not_collinear_of_off_line hCD hCh hDh hAh
  -- the angle at `B`: alternate to the supplement of the angle at `A`  [Prop. 1.29]
  obtain ⟨D₂, hDAD₂⟩ := ElemPlane.btw_extend hDA
  obtain ⟨C₂, hCBC₂⟩ := ElemPlane.btw_extend (Ne.symm hBC)
  obtain ⟨A₀, hBAA₀⟩ := ElemPlane.btw_extend (Ne.symm hAB)
  have cfg : TransConfig k l g D₂ A D C₂ B C :=
    { gne := hkl.1
      Gg := hAk, Gi := hAg, Hh := hBl, Hi := hBg, Hg := hBk, Gh := hAl
      Ag := on₃_of_btw hDAD₂ hDk hAk, Bg := hDk, AGB := ElemPlane.btw_symm hDAD₂
      Ch := on₃_of_btw hCBC₂ hCl hBl, Dh := hCl, CHD := ElemPlane.btw_symm hCBC₂
      BD := sameSide_of_parallel hgh hDh hCh }
  obtain ⟨halt, -, -⟩ := prop_I_29 cfg hkl (ElemPlane.btw_symm hBAA₀)
  have hrABC : IsRight A B C :=
    isRight_congr (isRight_supp hr hDAD₂) hncABC (angCong_symm halt)
  -- sides, and the angles at `C` and `D`  [Prop. 1.34, across each diagonal]
  have hBD : B ≠ D := fun he => hDl (he ▸ hBl)
  obtain ⟨i, hBi, hDi⟩ := ElemPlane.post_1 hBD
  obtain ⟨s₁, s₂, hoppC, -, -, -, -⟩ :=
    prop_I_34 hgh hkl hAg hBg hDh hCh hAk hDk hBl hCl hBi hDi
  have hAC : A ≠ C := fun he => hCg (he ▸ hAg)
  obtain ⟨j, hAj, hCj⟩ := ElemPlane.post_1 hAC
  obtain ⟨-, -, hoppD, -, -, -, -⟩ :=
    prop_I_34 hgh (parallel_symm hkl) hBg hAg hCh hDh hBl hCl hAk hDk hAj hCj
  exact ⟨s₁, segCong_symm s₂, hr, hrABC,
    isRight_congr (isRight_flip hr) hncBCD
      (angCong_trans' (ElemPlane.angCong_rev B C D) (angCong_symm hoppC)),
    isRight_congr hrABC hncCDA (angCong_symm hoppD)⟩

/-! ## §2  II.5's and II.6's figure -/

/--
**The half-square figure of II.5 and II.6**, in I.43's letters (see the file header for the
two letter maps).  On `Square A B C D` with side point `E` (`Btw A E B`) and the external
point `X` with `Btw X B A`:

* the `DiagonalGrid` at `E`, with its cells (`DiagonalGrid.square_cells`), its dissection
  (`DiagonalGrid.dissect_cells`), its gnomon (`DiagonalGrid.gnomon`) and the equality of its
  complements (`DiagonalGrid.complements_figEq`);
* `a` through `X` parallel to `BC` (the grid's `l`), meeting the grid's `p` at `Y`;
* `AL = [G, Y, X, B]`, `AH = [X, E, K, Y]` contained by `XE` and `EK = AE`, and
  `AM = [X, A, H, Y]` contained by `XA` and `AH = AE`, all rectangles;
* `AH = AL + CH`, `AM = AL + CM`, `CM = CH + DM` as dissections;
* `AL = CM` if `XB = BA` [Prop. 1.36; II.5], and `AL = CH` if `XB = BE` [Prop. 1.36; II.6].
-/
theorem exists_half_square_diagram [ElemArea P] {A B C D E X : P}
    (hsq : Square A B C D) (hE : Btw A E B) (hX : Btw X B A) :
    ∃ (F G H K Y : P) (g h k l p q i a : Line P),
      DiagonalGrid g h k l p q i A B C D E F G H K ∧
      On X g ∧ On X a ∧ On Y a ∧ On Y p ∧ Parallel a l ∧
      Rect G Y X B ∧
      Rect X E K Y ∧ SegCong E K A E ∧
      Rect X A H Y ∧ SegCong A H A E ∧
      Dissect ([X, E, K, Y] : Fig P) [[B, E, K, G], [G, Y, X, B]] ∧
      Dissect ([X, A, H, Y] : Fig P) [[B, A, H, G], [G, Y, X, B]] ∧
      Dissect ([B, A, H, G] : Fig P) [[E, A, H, K], [K, G, B, E]] ∧
      (SegCong X B B A → FigEq ([Y, X, B, G] : Fig P) [G, B, A, H]) ∧
      (SegCong X B B E → FigEq ([Y, X, B, G] : Fig P) [G, B, E, K]) := by
  obtain ⟨F, G, H, K, g, h, k, l, p, q, i, c⟩ := exists_diagonalGrid_of_square hsq hE
  obtain ⟨sqA, -, -, -⟩ := c.square_cells hsq
  obtain ⟨-, -, -, r₀, r₁, -, -⟩ := id hsq
  obtain ⟨t₁, t₂, -, -, -, hrAEK, -⟩ := id sqA
  -- the points of the base line, in order `X, B, E, A`
  have hABX : Btw A B X := ElemPlane.btw_symm hX
  have hAEX : Btw A E X := btw_outer hE hABX
  have hXBE : Btw X B E := ElemPlane.btw_symm (btw_inner hE hABX)
  have hAB : A ≠ B := ne₁₃_of_btw hE
  have hEB : E ≠ B := ne₂₃_of_btw hE
  have hXB : X ≠ B := ne₁₂_of_btw hX
  have hXE : X ≠ E := ne₁₃_of_btw hXBE
  have hXA : X ≠ A := ne₁₃_of_btw hX
  have hHA : H ≠ A := Ne.symm (ne₁₂_of_btw c.btwAHD)
  have hGB : G ≠ B := Ne.symm (ne₁₂_of_btw c.btwBGC)
  have hXg : On X g := on₃_of_btw hABX c.onAg c.onBg
  -- off-line facts
  have hCg : ¬ On C g := fun hx => c.parGH.2 ⟨C, hx, c.onCh⟩
  have hDg : ¬ On D g := fun hx => c.parGH.2 ⟨D, hx, c.onDh⟩
  have hKg : ¬ On K g := fun hx => c.parGP.2 ⟨K, hx, c.onKp⟩
  have hGg : ¬ On G g := fun hx => c.parGP.2 ⟨G, hx, c.onGp⟩
  have hAl : ¬ On A l := fun hx => c.parKL.2 ⟨A, c.onAk, hx⟩
  have hKl : ¬ On K l := fun hx => c.parQL.2 ⟨K, c.onKq, hx⟩
  have hEl : ¬ On E l := not_on_of_other_line c.onBg c.onBl c.onCl hCg c.onEg hEB
  have hXl : ¬ On X l := not_on_of_other_line c.onBg c.onBl c.onCl hCg hXg hXB
  have hXp : ¬ On X p := fun hx => c.parGP.2 ⟨X, hXg, hx⟩
  have hXq : ¬ On X q := not_on_of_other_line c.onEg c.onEq c.onKq hKg hXg hXE
  have hXk : ¬ On X k := not_on_of_other_line c.onAg c.onAk c.onDk hDg hXg hXA
  -- `a`: through `X`, parallel to `BC`  [Prop. 1.31], hence to `EK` and to `AD`  [Prop. 1.30]
  obtain ⟨a, hXa, parAL⟩ := prop_I_31 hXl
  have parAQ : Parallel a q := prop_I_30' parAL c.parQL (fun he => hXq (he ▸ hXa))
  have parAK : Parallel a k := prop_I_30' parAL c.parKL (fun he => hXk (he ▸ hXa))
  -- `Y`: `a` meets `p`  [Def. 1.23 — two non-parallel lines meet]
  have hnp : ¬ Parallel a p := fun hpar => by
    rcases prop_I_30 (parallel_symm hpar) (parallel_symm parAL) with he | hpl
    · exact hKl (he ▸ c.onKp)
    · exact hpl.2 ⟨G, c.onGp, c.onGl⟩
  have hap : a ≠ p := fun he => hXp (he ▸ hXa)
  obtain ⟨Y, hYa, hYp⟩ := lines_meet_of_not_parallel hap hnp
  -- the order of the points on `p`: `Y` lies beyond `G`, since `a` lies beyond `l`
  have hlp : l ≠ p := fun he => hKl (he ▸ c.onKp)
  have hXY : SameSide l X Y := sameSide_of_parallel (parallel_symm parAL) hXa hYa
  have hKGY : Btw K G Y := by
    have sepEX : Sep l E X := sep_of_btw c.onBl hEl hXl (ElemPlane.btw_symm hXBE)
    have sepEY : Sep l E Y := sep_of_sep_of_sameSide sepEX hXY
    have sepYK : Sep l Y K :=
      sep_of_sep_of_sameSide (sep_symm sepEY) (sameSide_of_parallel c.parLQ c.onEq c.onKq)
    exact btw_of_sep_of_meet hlp c.onGl c.onGp c.onKp hYp (sep_symm sepYK)
  have hHGY : Btw H G Y := by
    have sepAX : Sep l A X := sep_of_btw c.onBl hAl hXl hABX
    have sepAY : Sep l A Y := sep_of_sep_of_sameSide sepAX hXY
    have sepYH : Sep l Y H :=
      sep_of_sep_of_sameSide (sep_symm sepAY) (sameSide_of_parallel c.parLK c.onAk c.onHk)
    exact btw_of_sep_of_meet hlp c.onGl c.onGp c.onHp hYp (sep_symm sepYH)
  -- the three right angles the three rectangles hang on
  have hncABG : ¬ Collinear A B G := not_collinear_of_off_line hAB c.onAg c.onBg hGg
  have hrABG : IsRight A B G := by
    have arm : AngCong C B A G B A := ElemAngleArm.arm (onRay_of_btw_mid c.btwBGC) hGB
    exact isRight_congr r₁ hncABG (angCong_symm (angCong_trans' (ElemPlane.angCong_rev A B C)
      (angCong_trans' arm (ElemPlane.angCong_rev G B A))))
  have hrXBG : IsRight X B G := isRight_supp hrABG hABX
  have hrXEK : IsRight X E K := isRight_supp hrAEK hAEX
  have hncHAX : ¬ Collinear H A X := not_collinear_of_off_line hHA c.onHk c.onAk hXk
  have hrXAH : IsRight X A H := by
    have a₁ : AngCong D A B H A B := ElemAngleArm.arm (onRay_of_btw_mid c.btwAHD) hHA
    have a₂ : AngCong B A H X A H := ElemAngleArm.arm (onRay_of_btw hABX) hXA
    exact isRight_flip (isRight_congr r₀ hncHAX (angCong_symm (angCong_trans' a₁
      (angCong_trans' (ElemPlane.angCong_rev H A B)
        (angCong_trans' a₂ (ElemPlane.angCong_rev X A H))))))
  -- the rectangles  [a parallelogram with a right angle]
  have rcAL : Rect G Y X B :=
    (rect_of_parallelogram_right (parallel_symm parAL) c.parGP c.onBl c.onGl hXa hYa
      c.onBg hXg c.onGp hYp hrXBG).rot
  have rcAH : Rect X E K Y :=
    (rect_of_parallelogram_right (parallel_symm parAQ) c.parGP c.onEq c.onKq hXa hYa
      c.onEg hXg c.onKp hYp hrXEK).rot.rot.rot
  have rcAM : Rect X A H Y :=
    (rect_of_parallelogram_right (parallel_symm parAK) c.parGP c.onAk c.onHk hXa hYa
      c.onAg hXg c.onHp hYp hrXAH).rot.rot.rot
  -- the dissections  [the transversal of a parallelogram]
  have dAH : Dissect ([X, E, K, Y] : Fig P) [[B, E, K, G], [G, Y, X, B]] :=
    dissect_parallelogram_transversal c.parGP parAQ (parallel_symm parAL) c.parLQ
      hXg c.onEg hYp c.onKp hXa hYa c.onEq c.onKq c.onBg c.onGp c.onBl c.onGl hXBE hKGY
  have dAM : Dissect ([X, A, H, Y] : Fig P) [[B, A, H, G], [G, Y, X, B]] :=
    dissect_parallelogram_transversal c.parGP parAK (parallel_symm parAL) c.parLK
      hXg c.onAg hYp c.onHp hXa hYa c.onAk c.onHk c.onBg c.onGp c.onBl c.onGl hX hHGY
  have dCM : Dissect ([B, A, H, G] : Fig P) [[E, A, H, K], [K, G, B, E]] :=
    dissect_parallelogram_transversal c.parGP c.parLK c.parQL c.parQK
      c.onBg c.onAg c.onGp c.onHp c.onBl c.onGl c.onAk c.onHk c.onEg c.onKp c.onEq c.onKq
      (ElemPlane.btw_symm hE) c.btwHKG
  -- Prop. 1.36, under each proposition's own bisection hypothesis
  have h36₅ : SegCong X B B A → FigEq ([Y, X, B, G] : Fig P) [G, B, A, H] := fun hb =>
    prop_I_36 c.parPG (parallel_symm parAL) c.parLK hYp c.onGp c.onGp c.onHp
      hXg c.onBg c.onBg c.onAg c.onGl c.onBl hYa hXa c.onGl c.onBl c.onHk c.onAk hb
  have h36₆ : SegCong X B B E → FigEq ([Y, X, B, G] : Fig P) [G, B, E, K] := fun hb =>
    prop_I_36 c.parPG (parallel_symm parAL) c.parLQ hYp c.onGp c.onGp c.onKp
      hXg c.onBg c.onBg c.onEg c.onGl c.onBl hYa hXa c.onGl c.onBl c.onKq c.onEq hb
  exact ⟨F, G, H, K, Y, g, h, k, l, p, q, i, a, c, hXg, hXa, hYa, hYp, parAL,
    rcAL, rcAH, segCong_symm t₂, rcAM, segCong_flip_left t₁, dAH, dAM, dCM, h36₅, h36₆⟩

end HalfSquare

/-! ## §3  Audit -/

/-- info: 'Elements.rect_of_parallelogram_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rect_of_parallelogram_right

/-- info: 'Elements.exists_half_square_diagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_half_square_diagram

end Elements
