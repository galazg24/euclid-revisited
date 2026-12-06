module

public import Elements.BookII.DiagonalGrid
public import Elements.BookI_square
public import Elements.BookI_30

@[expose] public section


/-!
# Book II — the diagonal grid on a square: II.4's and II.7's figure, constructed  (`B2-RR05`)

> "For let the square `ADEB` be described on `AB` [Prop. 1.46], and let `BD` be joined, and
> let `CF` be drawn through `C`, parallel to either of `AD` or `EB` [Prop. 1.31], and let `HK`
> be drawn through `G`, parallel to either of `AB` or `DE` [Prop. 1.31]."
> (II.4, `vendor/fitzpatrick/Book02/Book2.tex:267-268`)

`B2-RR05`: "II.4 supplies its four-cell diagonal diagram".  This file **constructs** it — every
point, every parallel, every meet — from a square and a point of one of its sides, and then
**identifies the cells** as Euclid does: the two parallelograms about the diagonal are the
squares on the two pieces, the two complements are rectangles contained by the two pieces.
The same figure is II.7's ("let the square `ADEB` be described on `AB`, and let the (rest of)
the figure be drawn", `Book2.tex:495-496`).

## What is proved

* `exists_diagonalGrid_of_square` — from `Square A B C D` and `E` strictly inside `AB`, a
  `DiagonalGrid` on the square with side point `E`: the parallel `q` through `E` to `AD`, its
  meet `K` with the diagonal `AC`, its meet `F` with `DC`, the parallel `p` through `K` to
  `AB`, its meets `H`, `G` with `AD`, `BC`.  Each meet is a plane-separation fact, not a
  diagram reading: `q` separates `A` from `B` because `E` lies between them, hence `A` from
  `C`, and a segment whose ends are separated by a line crosses it (`Sep`, `Axioms.lean:348`).
* `DiagonalGrid.cell_square_A` — on a square, the cell about the diagonal at `A` is a
  **square**.  This is Euclid's argument verbatim: the corresponding angle `∠AKE = ∠KCB`
  [Prop. 1.29], the base angles of the isosceles `BAC` are equal [Prop. 1.5], so
  `∠EKA = ∠EAK` and `EK = EA` [Prop. 1.6]; the remaining sides and angles by Props. 1.34 and
  1.29.
* `DiagonalGrid.complement_rect_B` — on a square, the complement at `B` is a `Rect`
  (Def. II.1): a parallelogram carrying the square's right angle at `B`, the rest by Props.
  1.29 and 1.34.
* `DiagonalGrid.square_cells` — both about-diagonal cells are squares and both complements are
  rectangles; the cells at `C` and `D` come from the same two lemmas on the grid read from the
  opposite corner (`DiagonalGrid.flip`) — Euclid's "so, for the same (reasons), `HF` is also a
  square" (`Book2.tex:279`).
* `exists_ii4_diagram` — II.4's (and II.7's) figure in Euclid's letters: on `Square A B E D`
  cut at `C`, the square `CK = [K,B,C,G]` on `CB`, the square `HF = [H,D,F,G]` on `AC`
  ("on `HG`, that is `AC`"), the complements `AG = [G,C,A,H]` and `GE = [G,F,E,K]`, each a
  rectangle contained by `AC` and `CB`, the four-cell dissection of `ADEB`, and the gnomon
  relation of Def. II.2 — with `exists_ii4_designations` reading the cells in Book II's
  `SqOn`/`RectOn` designations.

## What it consumes — the `[ElemParallel P]` finding

Euclid's II.4 cites I.46, I.31, I.29, I.5, I.6, I.34, I.43
(`handoff/book-ii-repair-v2/evidence/construction/book_ii_source_spec.md`, II.4).  Props. 1.29,
1.30 and 1.34 are Post.-5 consumers, so the construction and identification below bind
`[ElemParallel P]`; the class base is exactly `prop_I_46`'s
(`Elements/BookI_43_46.lean:354`), the base at which the square itself is described.  This is
what Euclid's argument consumes and is recorded as such.  The canonical `prop_II_4` …
`prop_II_8` signatures are governed by `B2-RR02` and ruling `S5` and are not changed by this
file.

No class, no field, no axiom is added; nothing under `elements/Elements/BookI*` is touched.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  `Rect` read from the next vertex -/

/-- A rectangle is a rectangle from whichever corner one starts reading. -/
theorem Rect.rot {A B C D : P} (h : Rect A B C D) : Rect B C D A := by
  obtain ⟨h₁, h₂, r₀, r₁, r₂, r₃⟩ := h
  exact ⟨h₂, segCong_flip_left (segCong_flip_right (segCong_symm h₁)), r₁, r₂, r₃, r₀⟩

/-! ## §2  The grid read from the opposite corner -/

namespace DiagonalGrid

variable {g h k l p q i : Line P} {A B C D E F G H K : P}

/-- The same grid, read from `C`: the diagonal is still `AC`, the parallelogram is now
`C → D → A → B`, and the roles of the two about-diagonal cells (and of the two complements)
are exchanged. -/
theorem flip (c : DiagonalGrid g h k l p q i A B C D E F G H K) :
    DiagonalGrid h g l k p q i C D A B F E H G K where
  parGH := c.parHG
  parKL := c.parLK
  onAg := c.onCh
  onBg := c.onDh
  onCh := c.onAg
  onDh := c.onBg
  onAk := c.onCl
  onDk := c.onBl
  onBl := c.onDk
  onCl := c.onAk
  onAi := c.onCi
  onCi := c.onAi
  btwAKC := ElemPlane.btw_symm c.btwAKC
  parGP := c.parHP
  parPH := c.parPG
  parKQ := c.parLQ
  parQL := c.parQK
  onHp := c.onGp
  onKp := c.onKp
  onGp := c.onHp
  onEq := c.onFq
  onKq := c.onKq
  onFq := c.onEq
  btwAEB := ElemPlane.btw_symm c.btwDFC
  btwAHD := ElemPlane.btw_symm c.btwBGC
  btwBGC := ElemPlane.btw_symm c.btwAHD
  btwDFC := ElemPlane.btw_symm c.btwAEB

end DiagonalGrid

section Construction

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/-! ## §3  The construction: two parallels through a point of a side of a square -/

/--
**Euclid's two parallels, and their four meets.**  Given the square `A B C D` (boundary
`A → B → C → D`) and a point `E` strictly inside `AB`:

* `q` is the parallel through `E` to `AD` [Prop. 1.31]; it meets the diagonal `AC` at `K`
  and the opposite side `DC` at `F`;
* `p` is the parallel through `K` to `AB` [Prop. 1.31]; it meets `AD` at `H` and `BC` at `G`.

Every meet is a `Sep` fact: `q` separates `A` from `B` (it passes between them at `E`), `B`
and `C` are on one side of `q` (they lie on `BC ∥ q`), so `q` separates `A` from `C` and the
diagonal crosses it; likewise for the other three.  The four side points are therefore
*strictly inside* their sides, which is what `DiagonalGrid` demands and what Euclid reads off.
That `q ∥ BC` and `p ∥ DC` as well is Prop. 1.30.
-/
theorem exists_diagonalGrid_of_square {A B C D E : P} (hsq : Square A B C D) (hE : Btw A E B) :
    ∃ (F G H K : P) (g h k l p q i : Line P), DiagonalGrid g h k l p q i A B C D E F G H K := by
  obtain ⟨-, -, -, r₀, r₁, r₂, r₃⟩ := id hsq
  have hncABC : ¬ Collinear A B C := r₁.1
  have hncDAB : ¬ Collinear D A B := r₀.1
  have hncBCD : ¬ Collinear B C D := r₂.1
  have hncCDA : ¬ Collinear C D A := r₃.1
  have hAB : A ≠ B := ne₁₂_of_not_collinear hncABC
  have hAC : A ≠ C := ne₁₃_of_not_collinear hncABC
  have hBC : B ≠ C := ne₁₂_of_not_collinear hncBCD
  have hDA : D ≠ A := ne₁₂_of_not_collinear hncDAB
  have hCD : C ≠ D := ne₁₂_of_not_collinear hncCDA
  -- the sides and the diagonal  [Post. 1]
  obtain ⟨g, hAg, hBg⟩ := ElemPlane.post_1 hAB
  obtain ⟨h, hDh, hCh⟩ := ElemPlane.post_1 (Ne.symm hCD)
  obtain ⟨k, hAk, hDk⟩ := ElemPlane.post_1 (Ne.symm hDA)
  obtain ⟨l, hBl, hCl⟩ := ElemPlane.post_1 hBC
  obtain ⟨i, hAi, hCi⟩ := ElemPlane.post_1 hAC
  -- opposite sides of the square are parallel
  obtain ⟨parKL, parHG⟩ := square_parallels_of_square hsq hAg hBg hAk hDk hBl hCl hCh hDh
  have parGH : Parallel g h := parallel_symm parHG
  have hCg : ¬ On C g := fun hx => parHG.2 ⟨C, hCh, hx⟩
  have hDg : ¬ On D g := fun hx => parHG.2 ⟨D, hDh, hx⟩
  have hBi : ¬ On B i := fun hx => hncABC ⟨i, hAi, hx, hCi⟩
  have hDi : ¬ On D i := fun hx => hncCDA ⟨i, hCi, hx, hAi⟩
  -- the given point of the side
  have hEg : On E g := onMid_of_btw hE hAg hBg
  have hEA : E ≠ A := Ne.symm (ne₁₂_of_btw hE)
  have hEB : E ≠ B := ne₂₃_of_btw hE
  have hEk : ¬ On E k := not_on_of_other_line hAg hAk hDk hDg hEg hEA
  have hEl : ¬ On E l := not_on_of_other_line hBg hBl hCl hCg hEg hEB
  -- `q`: through `E`, parallel to `AD`  [Prop. 1.31], hence to `BC`  [Prop. 1.30]
  obtain ⟨q, hEq, parQK⟩ := prop_I_31 hEk
  have parKQ : Parallel k q := parallel_symm parQK
  have parQL : Parallel q l := prop_I_30' parQK (parallel_symm parKL) (fun he => hEl (he ▸ hEq))
  have hAq : ¬ On A q := fun hx => parQK.2 ⟨A, hx, hAk⟩
  have hBq : ¬ On B q := fun hx => parQL.2 ⟨B, hx, hBl⟩
  have hCq : ¬ On C q := fun hx => parQL.2 ⟨C, hx, hCl⟩
  -- `K`: the diagonal `AC` crosses `q`
  have sepAB : Sep q A B := sep_of_btw hEq hAq hBq hE
  have sepAC : Sep q A C := sep_of_sep_of_sameSide sepAB (sameSide_of_parallel parQL hBl hCl)
  obtain ⟨K, hKq, hAKC⟩ := sepAC.2.2
  have hKi : On K i := onMid_of_btw hAKC hAi hCi
  have hKA : K ≠ A := Ne.symm (ne₁₂_of_btw hAKC)
  have hKC : K ≠ C := ne₂₃_of_btw hAKC
  -- `F`: the side `DC` crosses `q`
  have sepDC : Sep q D C :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm sepAC) (sameSide_of_parallel parQK hAk hDk))
  obtain ⟨F, hFq, hDFC⟩ := sepDC.2.2
  -- `p`: through `K`, parallel to `AB`  [Prop. 1.31], hence to `DC`  [Prop. 1.30]
  have hKg : ¬ On K g := not_on_of_other_line hAi hAg hBg hBi hKi hKA
  have hKh : ¬ On K h := not_on_of_other_line hCi hCh hDh hDi hKi hKC
  obtain ⟨p, hKp, parPG⟩ := prop_I_31 hKg
  have parGP : Parallel g p := parallel_symm parPG
  have parPH : Parallel p h := prop_I_30' parPG parHG (fun he => hKh (he ▸ hKp))
  have hAp : ¬ On A p := fun hx => parPG.2 ⟨A, hx, hAg⟩
  have hCp : ¬ On C p := fun hx => parPH.2 ⟨C, hx, hCh⟩
  have sepAC' : Sep p A C := sep_of_btw hKp hAp hCp hAKC
  -- `H`: the side `AD` crosses `p`
  have sepAD : Sep p A D := sep_of_sep_of_sameSide sepAC' (sameSide_of_parallel parPH hCh hDh)
  obtain ⟨H, hHp, hAHD⟩ := sepAD.2.2
  -- `G`: the side `BC` crosses `p`
  have sepBC : Sep p B C :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm sepAC') (sameSide_of_parallel parPG hAg hBg))
  obtain ⟨G, hGp, hBGC⟩ := sepBC.2.2
  exact ⟨F, G, H, K, g, h, k, l, p, q, i,
    { parGH := parGH, parKL := parKL, onAg := hAg, onBg := hBg, onCh := hCh, onDh := hDh,
      onAk := hAk, onDk := hDk, onBl := hBl, onCl := hCl, onAi := hAi, onCi := hCi,
      btwAKC := hAKC, parGP := parGP, parPH := parPH, parKQ := parKQ, parQL := parQL,
      onHp := hHp, onKp := hKp, onGp := hGp, onEq := hEq, onKq := hKq, onFq := hFq,
      btwAEB := hE, btwAHD := hAHD, btwBGC := hBGC, btwDFC := hDFC }⟩

/-! ## §4  On a square, the cells are what Euclid says they are -/

namespace DiagonalGrid

variable {g h k l p q i : Line P} {A B C D E F G H K : P}
variable (c : DiagonalGrid g h k l p q i A B C D E F G H K)
include c

/--
**The cell about the diagonal at `A` is a square** (II.4, `Book2.tex:269-278`, in I.43's
letters).  `∠AKE` is equal to `∠KCB`, the corresponding angle across the parallels `EK ∥ BC`
cut by the diagonal `AC` [Prop. 1.29]; `∠BCA = ∠BAC`, the base angles of the isosceles
triangle `BAC` [Prop. 1.5]; so `∠EKA = ∠EAK` and `EK = EA` [Prop. 1.6].  The opposite sides
are equal [Prop. 1.34], so the cell is equilateral; it carries the square's right angle at
`A`, the angle at `E` is right as the alternate angle of its supplement [Prop. 1.29], and the
angles at `H` and `K` are the opposite angles [Prop. 1.34].
-/
theorem cell_square_A (hsq : Square A B C D) : Square H A E K := by
  obtain ⟨s₁, -, -, r₀, r₁, -, -⟩ := id hsq
  have hncABC : ¬ Collinear A B C := r₁.1
  have hCg : ¬ On C g := fun hx => c.parGH.2 ⟨C, hx, c.onCh⟩
  have hBC : B ≠ C := fun he => hCg (he ▸ c.onBg)
  have hEA : E ≠ A := Ne.symm (ne₁₂_of_btw c.btwAEB)
  have hKA : K ≠ A := Ne.symm (ne₁₂_of_btw c.btwAKC)
  have hKC : K ≠ C := ne₂₃_of_btw c.btwAKC
  have hHA : H ≠ A := Ne.symm (ne₁₂_of_btw c.btwAHD)
  have hKE : K ≠ E := Ne.symm (ne₁₂_of_btw c.btwEKF)
  have hKi : On K i := onMid_of_btw c.btwAKC c.onAi c.onCi
  have hKg : ¬ On K g := fun hx => c.parGP.2 ⟨K, hx, c.onKp⟩
  have hKk : ¬ On K k := fun hx => c.parKQ.2 ⟨K, hx, c.onKq⟩
  have hKl : ¬ On K l := fun hx => c.parQL.2 ⟨K, c.onKq, hx⟩
  have hHq : ¬ On H q := fun hx => c.parKQ.2 ⟨H, c.onHk, hx⟩
  have hEk : ¬ On E k := fun hx => c.parKQ.2 ⟨E, hx, c.onEq⟩
  have hBi : ¬ On B i := fun hx => hncABC ⟨i, c.onAi, hx, c.onCi⟩
  have hEi : ¬ On E i := not_on_of_other_line c.onAg c.onAi c.onCi hCg c.onEg hEA
  have hncHAE : ¬ Collinear H A E := not_collinear_of_off_line hHA c.onHk c.onAk hEk
  have hncAEK : ¬ Collinear A E K := not_collinear_of_off_line (Ne.symm hEA) c.onAg c.onEg hKg
  have hncEKH : ¬ Collinear E K H := not_collinear_of_off_line (Ne.symm hKE) c.onEq c.onKq hHq
  have hncAHK : ¬ Collinear A H K := not_collinear_of_off_line (Ne.symm hHA) c.onAk c.onHk hKk
  have hncEKA : ¬ Collinear E K A := fun ⟨n, hEn, hKn, hAn⟩ =>
    hEi (ElemPlane.line_unique hKA hKn hAn hKi c.onAi ▸ hEn)
  -- the square's right angle at `A`, on the arms `AH`, `AE`
  have hrHAE : IsRight H A E := by
    have a₁ : AngCong D A B H A B := ElemAngleArm.arm (onRay_of_btw_mid c.btwAHD) hHA
    have a₂ : AngCong B A H E A H := ElemAngleArm.arm (onRay_of_btw_mid c.btwAEB) hEA
    exact isRight_congr r₀ hncHAE (angCong_symm (angCong_trans' a₁ (angCong_trans'
      (ElemPlane.angCong_rev H A B) (angCong_trans' a₂ (ElemPlane.angCong_rev E A H)))))
  -- `∠AKE = ∠KCB`: corresponding angles, `EK ∥ BC`, transversal the diagonal  [Prop. 1.29]
  obtain ⟨C₂, hBCC₂⟩ := ElemPlane.btw_extend hBC
  have cfg : TransConfig q l i F K E C₂ C B :=
    { gne := fun he => hKl (he ▸ c.onKq)
      Gg := c.onKq, Gi := hKi, Hh := c.onCl, Hi := c.onCi
      Hg := c.notOnCq, Gh := hKl
      Ag := c.onFq, Bg := c.onEq, AGB := ElemPlane.btw_symm c.btwEKF
      Ch := on₃_of_btw hBCC₂ c.onBl c.onCl, Dh := c.onBl, CHD := ElemPlane.btw_symm hBCC₂
      BD := sameSide_of_btw_end (ElemPlane.btw_symm c.btwAEB) c.onAi hBi }
  obtain ⟨-, h29, -⟩ := prop_I_29 cfg c.parQL c.btwAKC
  -- `∠BAC = ∠BCA`: the base angles of the isosceles triangle `BAC`  [Prop. 1.5]
  have hncBAC : ¬ Collinear B A C := fun ⟨n, hBn, hAn, hCn⟩ => hncABC ⟨n, hAn, hBn, hCn⟩
  have h5 : AngCong B A C B C A := prop_I_5 hncBAC (segCong_flip_left s₁)
  -- the arms: `K` on `CA`; `E` on `AB` and `K` on `AC`
  have armC : AngCong A C B K C B :=
    ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm c.btwAKC)) hKC
  have armA₁ : AngCong B A C E A C := ElemAngleArm.arm (onRay_of_btw_mid c.btwAEB) hEA
  have armA₂ : AngCong C A E K A E := ElemAngleArm.arm (onRay_of_btw_mid c.btwAKC) hKA
  have hang : AngCong E K A E A K :=
    angCong_trans' (ElemPlane.angCong_rev E K A) (angCong_trans' h29
      (angCong_trans' (angCong_symm armC) (angCong_trans' (ElemPlane.angCong_rev A C B)
        (angCong_trans' (angCong_symm h5) (angCong_trans' armA₁
          (angCong_trans' (ElemPlane.angCong_rev E A C)
            (angCong_trans' armA₂ (ElemPlane.angCong_rev K A E))))))))
  -- `EK = EA`  [Prop. 1.6]
  have hEKEA : SegCong E K E A := prop_I_6 hncEKA hang
  -- the cell is a parallelogram: opposite sides and opposite angles  [Prop. 1.34, twice]
  obtain ⟨hHAKE, hHKAE, hoppH, -, -, -, -⟩ :=
    prop_I_34 c.parKQ c.parPG c.onHk c.onAk c.onKq c.onEq c.onHp c.onKp c.onAg c.onEg
      c.onAi hKi
  have hEH : E ≠ H := fun he => hHq (he ▸ c.onEq)
  obtain ⟨j, hEj, hHj⟩ := ElemPlane.post_1 hEH
  obtain ⟨-, -, hoppA, -, -, -, -⟩ :=
    prop_I_34 c.parGP c.parKQ c.onAg c.onEg c.onHp c.onKp c.onAk c.onHk c.onEq c.onKq hEj hHj
  -- the angle at `E`: alternate to the supplement of the right angle at `A`  [Prop. 1.29]
  obtain ⟨H₂, hHAH₂⟩ := ElemPlane.btw_extend hHA
  obtain ⟨K₂, hKEK₂⟩ := ElemPlane.btw_extend hKE
  obtain ⟨A₀, hEAA₀⟩ := ElemPlane.btw_extend hEA
  have cfg₂ : TransConfig k q g H₂ A H K₂ E K :=
    { gne := fun he => hEk (he ▸ c.onEq)
      Gg := c.onAk, Gi := c.onAg, Hh := c.onEq, Hi := c.onEg
      Hg := hEk, Gh := c.notOnAq
      Ag := on₃_of_btw hHAH₂ c.onHk c.onAk, Bg := c.onHk, AGB := ElemPlane.btw_symm hHAH₂
      Ch := on₃_of_btw hKEK₂ c.onKq c.onEq, Dh := c.onKq, CHD := ElemPlane.btw_symm hKEK₂
      BD := sameSide_of_parallel c.parGP c.onHp c.onKp }
  obtain ⟨halt, -, -⟩ := prop_I_29 cfg₂ c.parKQ (ElemPlane.btw_symm hEAA₀)
  have hrAEK : IsRight A E K :=
    isRight_congr (isRight_supp hrHAE hHAH₂) hncAEK (angCong_symm halt)
  exact ⟨segCong_flip_right (segCong_trans' hHAKE (segCong_flip_left hEKEA)),
    segCong_flip_left (segCong_symm hEKEA),
    segCong_trans' hEKEA (segCong_flip_right (segCong_flip_left (segCong_symm hHKAE))),
    isRight_flip (isRight_congr (isRight_flip hrAEK) hncAHK hoppH),
    hrHAE, hrAEK,
    isRight_congr (isRight_flip hrHAE) hncEKH
      (angCong_trans' (ElemPlane.angCong_rev E K H) (angCong_symm hoppA))⟩

/--
**The complement at `B` is a rectangle** (Def. II.1): it is a parallelogram [the grid], it
carries the square's right angle at `B` on the arms `BE`, `BG`, the angle at `E` is the
supplement of the cell square's right angle at `E`, and the angles at `K` and `G` are the
opposite angles [Prop. 1.34].
-/
theorem complement_rect_B (hsq : Square A B C D) : Rect K E B G := by
  obtain ⟨-, -, -, -, r₁, -, -⟩ := id hsq
  obtain ⟨-, -, -, -, -, hrAEK, -⟩ := c.cell_square_A hsq
  have hEB : E ≠ B := ne₂₃_of_btw c.btwAEB
  have hGB : G ≠ B := Ne.symm (ne₁₂_of_btw c.btwBGC)
  have hKE : K ≠ E := Ne.symm (ne₁₂_of_btw c.btwEKF)
  have hKG : K ≠ G := ne₂₃_of_btw c.btwHKG
  have hGq : ¬ On G q := fun hx => c.parQL.2 ⟨G, hx, c.onGl⟩
  have hKg : ¬ On K g := fun hx => c.parGP.2 ⟨K, hx, c.onKp⟩
  have hGg : ¬ On G g := fun hx => c.parGP.2 ⟨G, hx, c.onGp⟩
  have hBp : ¬ On B p := fun hx => c.parGP.2 ⟨B, c.onBg, hx⟩
  have hncEBG : ¬ Collinear E B G := not_collinear_of_off_line hEB c.onEg c.onBg hGg
  have hncEKG : ¬ Collinear E K G := not_collinear_of_off_line (Ne.symm hKE) c.onEq c.onKq hGq
  have hncKGB : ¬ Collinear K G B := not_collinear_of_off_line hKG c.onKp c.onGp hBp
  -- the square's right angle at `B`, on the arms `BE`, `BG`
  have hrEBG : IsRight E B G := by
    have a₁ : AngCong A B C E B C :=
      ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm c.btwAEB)) hEB
    have a₂ : AngCong C B E G B E := ElemAngleArm.arm (onRay_of_btw_mid c.btwBGC) hGB
    exact isRight_congr r₁ hncEBG (angCong_symm (angCong_trans' a₁ (angCong_trans'
      (ElemPlane.angCong_rev E B C) (angCong_trans' a₂ (ElemPlane.angCong_rev G B E)))))
  -- opposite sides and opposite angles  [Prop. 1.34, twice]
  have hEG : E ≠ G := fun he => hGq (he ▸ c.onEq)
  obtain ⟨j, hEj, hGj⟩ := ElemPlane.post_1 hEG
  obtain ⟨hKEGB, hKGEB, hoppK, -, -, -, -⟩ :=
    prop_I_34 c.parQL c.parPG c.onKq c.onEq c.onGl c.onBl c.onKp c.onGp c.onEg c.onBg hEj hGj
  have hBK : B ≠ K := fun he => hKg (he ▸ c.onBg)
  obtain ⟨j', hBj', hKj'⟩ := ElemPlane.post_1 hBK
  obtain ⟨-, -, hoppE, -, -, -, -⟩ :=
    prop_I_34 c.parGP c.parQL c.onEg c.onBg c.onKp c.onGp c.onEq c.onKq c.onBl c.onGl hBj' hKj'
  have hrBEK : IsRight B E K := isRight_supp hrAEK c.btwAEB
  exact ⟨hKEGB, segCong_symm hKGEB,
    isRight_flip (isRight_congr (isRight_flip hrEBG) hncEKG hoppK),
    isRight_flip hrBEK, hrEBG,
    isRight_flip (isRight_congr hrBEK hncKGB (angCong_symm hoppE))⟩

/-- **The four cells of the grid on a square:** two squares about the diagonal, two
rectangles as complements.  The cells at `C` and `D` are the cells at `A` and `B` of the grid
read from the opposite corner, on the same square read from `C`. -/
theorem square_cells (hsq : Square A B C D) :
    Square H A E K ∧ Square G C F K ∧ Rect K E B G ∧ Rect K F D H :=
  ⟨c.cell_square_A hsq, c.flip.cell_square_A hsq.rot.rot, c.complement_rect_B hsq,
    c.flip.complement_rect_B hsq.rot.rot⟩

end DiagonalGrid

/-! ## §5  II.4's figure, in Euclid's letters -/

/--
**II.4's four-cell diagonal diagram** (`Book2.tex:267-290`), constructed.  Given `AB` cut at
`C` and the square `ADEB` on `AB` (`Square A B E D`, as Prop. 1.46 describes it), there are
`F`, `G`, `H`, `K` with:

* the `DiagonalGrid` on `ADEB` with diagonal `BD`, `CF ∥ AD` through `C` meeting `BD` at `G`,
  `HK ∥ AB` through `G` — in I.43's letters `A B C D E F G H K := B A D E C F H K G`;
* `CGKB` is a square, and it is on `CB` (`Square K B C G`);
* `HF` is a square, and it is on `HG`, that is on `AC` (`Square H D F G`, `SegCong H D A C`);
* `AG = [G,C,A,H]` and `GE = [G,F,E,K]` are rectangles contained by `AC` and `CB`
  (`GC = CB`; `GF = AC`, `FE = CB`);
* the four cells dissect `ADEB`, and `CK` with the two complements is a gnomon of `ADEB`.
-/
theorem exists_ii4_diagram {A B C D E : P} (hACB : Btw A C B) (hsq : Square A B E D) :
    ∃ F G H K : P,
      (∃ g h k l p q i : Line P, DiagonalGrid g h k l p q i B A D E C F H K G) ∧
      Square K B C G ∧ Square H D F G ∧ SegCong H D A C ∧
      Rect G C A H ∧ SegCong G C C B ∧ Rect G F E K ∧ SegCong G F A C ∧ SegCong F E C B ∧
      Dissect ([B, A, D, E] : Fig P) [[K, B, C, G], [G, F, E, K], [G, C, A, H], [H, D, F, G]] ∧
      Gnomon ([K, B, C, G] : Fig P) [G, F, E, K] [G, C, A, H] [B, A, D, E] := by
  have hsq' : Square B A D E := hsq.rev.rot.rot
  obtain ⟨F, H, K, G, g, h, k, l, p, q, i, c⟩ :=
    exists_diagonalGrid_of_square hsq' (ElemPlane.btw_symm hACB)
  obtain ⟨sqK, sqH, rcG, rcF⟩ := c.square_cells hsq'
  obtain ⟨-, t₂, t₃, -, -, -, -⟩ := id sqK
  obtain ⟨u₁, u₂, u₃, -, -, -, -⟩ := id sqH
  -- `GC = CB`  (Euclid: "for `GC` is equal to `CB`")
  have hGCCB : SegCong G C C B := segCong_flip_left (segCong_flip_right (segCong_symm t₂))
  -- `HD = HG = AC`  (Euclid: "on `HG`, that is to say on `AC`" [Prop. 1.34])
  have hHDAC : SegCong H D A C :=
    segCong_flip_right (segCong_trans' (segCong_trans' u₁ (segCong_trans' u₂ u₃))
      (segCong_symm rcG.2.1))
  -- `GF = HD = AC`, `FE = GK = CG = CB`
  have hGFAC : SegCong G F A C :=
    segCong_trans' (segCong_flip_left (segCong_symm (segCong_trans' u₁ u₂))) hHDAC
  have hFECB : SegCong F E C B :=
    segCong_trans' rcF.2.1 (segCong_trans' (segCong_symm t₃) (segCong_flip_left hGCCB))
  exact ⟨F, G, H, K, ⟨g, h, k, l, p, q, i, c⟩, sqK, sqH, hHDAC, rcG, hGCCB, rcF, hGFAC, hFECB,
    c.dissect_cells, c.gnomon⟩

/--
**The cells in Book II's designations.**  The four cells of II.4's figure, read as V3/V4
designations: the square on `CB`, the square on `AC`, and two rectangles contained by `AC`
and `CB` — the complement `AG` read from `C` (`[C, A, H, G]`, a rotation of the cell
`[G, C, A, H]` that `figEq_rot` bridges) so that its first side is `AC`.
-/
theorem exists_ii4_designations [ElemArea P] {A B C D E : P} (hACB : Btw A C B)
    (hsq : Square A B E D) :
    ∃ F G H K : P,
      SqOn ([K, B, C, G] : Fig P) C B ∧ SqOn ([H, D, F, G] : Fig P) A C ∧
      RectOn ([C, A, H, G] : Fig P) A C C B ∧ RectOn ([G, F, E, K] : Fig P) A C C B ∧
      Dissect ([B, A, D, E] : Fig P) [[K, B, C, G], [G, F, E, K], [G, C, A, H], [H, D, F, G]] ∧
      FigEq ([G, C, A, H] : Fig P) [C, A, H, G] := by
  obtain ⟨F, G, H, K, -, sqK, sqH, hHDAC, rcG, hGCCB, rcF, hGFAC, hFECB, hdis, -⟩ :=
    exists_ii4_diagram hACB hsq
  refine ⟨F, G, H, K, ⟨K, B, C, G, rfl, sqK, ?_⟩,
    ⟨H, D, F, G, rfl, sqH, hHDAC⟩,
    ⟨C, A, H, G, rfl, rcG.rot, segCong_flip_left (segCong_refl A C), ?_⟩,
    ⟨G, F, E, K, rfl, rcF, hGFAC, hFECB⟩, hdis, figEq_rot ⟨[G], [C, A, H], rfl, rfl⟩⟩
  · -- `BK = BC`: the first side of the square `KBCG`
    exact segCong_flip_right sqK.1
  · -- `AH = GC = CB`: opposite sides of the complement `AG`, then `GC = CB`
    exact segCong_trans' (segCong_flip_left (segCong_symm rcG.1)) hGCCB

end Construction

/-! ## §6  Audit — every theorem above closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.exists_diagonalGrid_of_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_diagonalGrid_of_square

/-- info: 'Elements.DiagonalGrid.cell_square_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DiagonalGrid.cell_square_A

/-- info: 'Elements.DiagonalGrid.square_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DiagonalGrid.square_cells

/-- info: 'Elements.exists_ii4_diagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_ii4_diagram

/-- info: 'Elements.exists_ii4_designations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_ii4_designations

end Elements
