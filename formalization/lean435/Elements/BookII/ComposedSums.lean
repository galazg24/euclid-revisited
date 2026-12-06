module

public import Elements.BookII.RectTransport
public import Elements.BookII.RectGrid
public import Elements.BookII.ObtuseSums

@[expose] public section


/-!
# Book II — Euclid's composed clauses of II.4–II.8 and II.12, recovered  (`B2-RR25`)

**This module recovers the six required source clauses `RR23_C2C3_DIAGNOSIS.md` §4 (c) calls
the composition class** — register lines 18 (II.4), 21 (II.5), 24 (II.6), 26 (II.7), 28
(II.8) and 42 (II.12) of `books/book-ii/census/REQUIRED_SOURCE_CLAUSES.tsv` — as theorems, at
the base `RectTransport.lean` measures.  The canonicals `prop_II_4 … prop_II_8` and
`prop_II_12` state each as an **additional conjunct** beside the cell-granular conclusion the
author ruled at `ecc14f7` ("RR05 conclusion shapes"); nothing ruled there is removed, no cell
list is permuted, and the cells remain the first conjunct of every statement.

## What each clause says, and what proves it

| line | proposition | Euclid's composed clause | recovered as |
|---|---|---|---|
| 18 | II.4 | `sq(AB) = sq(AC) + sq(CB) + 2·rect(AC,CB)` | `∀ T, NTimes 2 T R → SumOf S [S₁, S₂, T]` |
| 21 | II.5 | `rect(AD,DB) + sq(CD) = sq(CB)` | `SumOf Q [R, S]` |
| 24 | II.6 | `rect(AD,DB) + sq(CB) = sq(CD)` | `SumOf T [R, S]` |
| 26 | II.7 | `sq(AB) + sq(BC) = 2·rect(AB,BC) + sq(CA)` | `∀ T L M, … → FigEq L M` |
| 28 | II.8 | `4·rect(AB,BC) + sq(AC) = sq(AD)` | `∀ K, NTimes 4 K R → SumOf S [K, Q]` |
| 42 | II.12 | `sq(BC) = sq(BA) + sq(AC) + 2·rect(CA,AD)` | `SumOf S [S₁, S₂, T]` |

Each `SumOf` is a dissection **of the exhibited square itself**, into two or three parts
respectively equal to the composed magnitudes, produced by `sumOf_of_rsum`
(`RectTransport.lean`): the cells' measures on the square's own side are added on the ruler
(`CommonBase.lean` §1–§2), rearranged by `rsum_swap` using commutativity (C.N. 3 for segments),
reassociation (C.N. 2), and uniqueness of ruler points and sums, and shown to
sum to the side itself (`meas_unique`, C.N. 5 for figures).  Prop. II.1 on the exhibited square
then cuts it at the partial sums.  II.7's clause is a `FigEq` between two ∀-supplied carriers
and is closed by the measure alone (`meas_figEq`), as II.12's and II.13's comparisons already
are (`ObtuseSums.lean`).

**Where application of areas is used — stated plainly, as `B2-RR05` requires.**  Every measure
below comes from `mr_exists` (`CommonBase.lean`), which is Prop. 1.44 applied in a right angle:
the composed clauses are recovered *through* application of areas.  What the strips position
is a cut of the exhibited square's side; the parts produced are rectangles on that side, and
they are **not** Euclid's cells.  That is why these clauses are additional conjuncts and not
replacements: the cells carry the spatial incidence, the composed clause carries the equation
Euclid enunciates, and both are stated.  A reader who wants only Euclid's figure reads the
first conjunct; a reader who wants Euclid's enunciation reads the second.

## The base, measured

Everything here is stated at `prop_II_12`'s binder list — `prop_I_47_full`'s ten classes plus
`[ElemAreaCN5]`.  For II.4–II.8 that is **two classes wider** than the canonicals bound at
`7f68373`: `[ElemAreaCN5]` and `[ElemAreaHalves]`.  `RectTransport.lean` §6 pins, as two
`#guard_msgs` instance-synthesis controls, that each is needed by the transport principle the
clauses rest on; §3 below pins the same for one composed clause at exactly the canonicals'
former base.  The widening is recorded in `books/book-ii/repair-v2/RR02_BOUND_BASES.tsv`
(rows II.4–II.8) as a design change, not a re-pin.  II.12 already bound both.  No class, no
field and no axiom is added.
-/

namespace Elements

namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  `NTimes n` as a sum of `n` copies -/

section NTimes

variable [ElemArea P]

/-- A list every member of which is equal to `R` is entrywise equal to `R` repeated. -/
theorem forall2_figEq_replicate {R : Fig P} : ∀ (ks : List (Fig P)),
    (∀ Q ∈ ks, FigEq Q R) → Forall2 FigEq ks (List.replicate ks.length R)
  | [], _ => trivial
  | k :: ks, h =>
    ⟨h k (List.mem_cons_self ..),
      forall2_figEq_replicate ks (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))⟩

/-- **`n` times `R` is a sum of `n` copies of `R`** — `sumOf_pair_iff_nTimes_two`'s
forward half (`Vocabulary.lean`) at every multiplier. -/
theorem sumOf_replicate_of_nTimes {K R : Fig P} {n : Nat} (h : NTimes n K R) :
    SumOf K (List.replicate n R) := by
  obtain ⟨ks, hd, hlen, hall⟩ := h
  subst hlen
  exact ⟨ks, hd, forall2_figEq_replicate ks hall⟩

/-- II.8's multiplier: four times `R` is a sum of four copies. -/
theorem sumOf_of_nTimes_four {K R : Fig P} (h : NTimes 4 K R) : SumOf K [R, R, R, R] :=
  sumOf_replicate_of_nTimes h

end NTimes

/-! ## §2  The six clauses -/

section Composed

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaCN5 P] [ElemAreaHalves P]

/--
**Prop. II.4, the composed clause** (register line 18).

> "the square on the whole (straight-line) is equal to the (sum of the) squares on the pieces
> (of the straight-line), and twice the rectangle contained by the pieces"  (`Book2.tex:259-261`)

The cells (`prop_II_4_construction`) measure `s₁ + r + r + s₂` on the side `AB`; the square
measures `AB` itself; so `s₁ + s₂ + (r + r)` is `B`, and the square divides at `s₁` and at
`s₁ + s₂` into parts equal to `S₁`, `S₂` and `T`.
-/
theorem prop_II_4_composed (A B C : P) (hcut : CutInto A B [C])
    (S : Fig P) (hS : SqOn S A B)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A C)
    (S₂ : Fig P) (hS₂ : SqOn S₂ C B)
    (R : Fig P) (hR : RectOn R A C C B) :
    ∀ T : Fig P, NTimes 2 T R → SumOf S [S₁, S₂, T] := by
  intro T hT
  have hcells : SumOf S [S₁, R, R, S₂] :=
    prop_II_4_construction A B C hcut S hS S₁ hS₁ S₂ hS₂ R hR
  have hAB : A ≠ B := ne₁₃_of_btw hcut.1
  -- the ruler: `AB` produced beyond `A`, read from `A` towards `B`
  obtain ⟨Ob, hOb⟩ := ElemPlane.btw_extend (Ne.symm hAB)
  have hray : Btw Ob A B := ElemPlane.btw_symm hOb
  -- the measures of the designated figures on the base `AB`  [Prop. 1.44]
  obtain ⟨s₁, hs₁, hm₁⟩ := mr_exists hray hAB (rectOn_of_sqOn hS₁)
  obtain ⟨s₂, hs₂, hm₂⟩ := mr_exists hray hAB (rectOn_of_sqOn hS₂)
  obtain ⟨r, hr, hmr⟩ := mr_exists hray hAB hR
  obtain ⟨t, ht⟩ := rsum_exists₂ hr hr
  have hmT : Meas A B T A t :=
    meas_of_sumOf₂ hAB ht hmr hmr (sumOf_pair_iff_nTimes_two.2 hT)
  -- the cells measure the side itself  [C.N. 5]
  obtain ⟨Z₄, hZ₄⟩ := rsum_exists₄ hs₁ hr hr hs₂
  have hmS : Meas A B S A Z₄ := meas_of_sumOf₄ hAB hZ₄ hm₁ hmr hmr hm₂ hcells
  have hZ₄B : Z₄ = B :=
    rpt_unique (rsum_rpt hZ₄) hray
      (meas_unique hmS (meas_of_rectOn (rectOn_of_sqOn hS) hAB) (figEq_refl S))
  -- `s₁ + s₂ + t` is the same magnitude, rearranged  [C.N. 3 for straight-lines]
  obtain ⟨Z₃, hZ₃⟩ := rsum_exists₃ hs₁ hs₂ (rsum_rpt ht)
  have e1 : RSum Ob A [s₁, s₂, r, r] Z₃ := by simpa using rsum_expand [s₁, s₂] hZ₃ ht
  have e2 : RSum Ob A [s₁, r, s₂, r] Z₃ := by simpa using rsum_swap [s₁] e1
  have e3 : RSum Ob A [s₁, r, r, s₂] Z₃ := by simpa using rsum_swap [s₁, r] e2
  have hZ₃B : Z₃ = B := (rsum_unique e3 hZ₄).trans hZ₄B
  rw [hZ₃B] at hZ₃
  -- Prop. II.1 on the exhibited square, cut at `s₁` and `s₁ + s₂`
  exact sumOf_of_rsum hAB hZ₃ (rectOn_of_sqOn hS) ⟨hm₁, hm₂, hmT, trivial⟩

/--
**Prop. II.5, the composed clause** (register line 21).

> "the rectangle contained by the unequal pieces of the whole (straight-line), plus the square
> on the (difference) between the (equal and unequal) pieces, is equal to the square on half
> (of the straight-line)"  (`Book2.tex:336-338`)
-/
theorem prop_II_5_composed (A B C D : P)
    (hC : Bisects C A B) (hD : Btw C D B)
    (R : Fig P) (hR : RectOn R A D D B)
    (S : Fig P) (hS : SqOn S C D)
    (Q : Fig P) (hQ : SqOn Q C B)
    (X : Fig P) (hX : RectOn X C D D B)
    (Y : Fig P) (hY : SqOn Y D B) :
    SumOf Q [R, S] := by
  obtain ⟨hQc, hRc⟩ := prop_II_5_construction A B C D hC hD R hR S hS Q hQ X hX Y hY
  have hCB : C ≠ B := ne₁₃_of_btw hD
  obtain ⟨Ob, hOb⟩ := ElemPlane.btw_extend (Ne.symm hCB)
  have hray : Btw Ob C B := ElemPlane.btw_symm hOb
  obtain ⟨y, hy, hmy⟩ := mr_exists hray hCB (rectOn_of_sqOn hY)
  obtain ⟨x, hx, hmx⟩ := mr_exists hray hCB hX
  obtain ⟨s, hs, hms⟩ := mr_exists hray hCB (rectOn_of_sqOn hS)
  -- the rectangle measures `y + x + x`; the square on `CB` measures `y + x + x + s`, i.e. `CB`
  obtain ⟨r, hr⟩ := rsum_exists₃ hy hx hx
  have hmR : Meas C B R C r := meas_of_rsum hCB hr (ps := [Y, X, X]) ⟨hmy, hmx, hmx, trivial⟩ hRc
  obtain ⟨Z₄, hZ₄⟩ := rsum_exists₄ hy hx hx hs
  have hmQ : Meas C B Q C Z₄ := meas_of_sumOf₄ hCB hZ₄ hmy hmx hmx hms hQc
  have hZ₄B : Z₄ = B :=
    rpt_unique (rsum_rpt hZ₄) hray
      (meas_unique hmQ (meas_of_rectOn (rectOn_of_sqOn hQ) hCB) (figEq_refl Q))
  -- `r + s` is that same magnitude
  obtain ⟨Z₂, hZ₂⟩ := rsum_exists₂ (rsum_rpt hr) hs
  have e1 : RSum Ob C [y, x, x, s] Z₂ := by simpa using rsum_expand [] hZ₂ hr
  have hZ₂B : Z₂ = B := (rsum_unique e1 hZ₄).trans hZ₄B
  rw [hZ₂B] at hZ₂
  exact sumOf_of_rsum hCB hZ₂ (rectOn_of_sqOn hQ) ⟨hmR, hms, trivial⟩

/--
**Prop. II.6, the composed clause** (register line 24).

> "the rectangle contained by the whole (straight-line) with the (straight-line) having been
> added, and the (straight-line) having been added, plus the square on half (of the original
> straight-line), is equal to the square on the sum of half (of the original straight-line)
> and the (straight-line) having been added"  (`Book2.tex:409-411`)
-/
theorem prop_II_6_composed (A B C D : P)
    (hC : Bisects C A B) (hD : ComposedOf A D B)
    (R : Fig P) (hR : RectOn R A D D B)
    (S : Fig P) (hS : SqOn S C B)
    (T : Fig P) (hT : SqOn T C D)
    (X : Fig P) (hX : RectOn X C B B D)
    (Y : Fig P) (hY : SqOn Y B D) :
    SumOf T [R, S] := by
  obtain ⟨hTc, hRc⟩ := prop_II_6_construction A B C D hC hD R hR S hS T hT X hX Y hY
  have hCBD : Btw C B D := btw_inner hC.1 hD
  have hCD : C ≠ D := ne₁₃_of_btw hCBD
  obtain ⟨Ob, hOb⟩ := ElemPlane.btw_extend (Ne.symm hCD)
  have hray : Btw Ob C D := ElemPlane.btw_symm hOb
  obtain ⟨y, hy, hmy⟩ := mr_exists hray hCD (rectOn_of_sqOn hY)
  obtain ⟨x, hx, hmx⟩ := mr_exists hray hCD hX
  obtain ⟨s, hs, hms⟩ := mr_exists hray hCD (rectOn_of_sqOn hS)
  obtain ⟨r, hr⟩ := rsum_exists₃ hy hx hx
  have hmR : Meas C D R C r := meas_of_rsum hCD hr (ps := [Y, X, X]) ⟨hmy, hmx, hmx, trivial⟩ hRc
  obtain ⟨Z₄, hZ₄⟩ := rsum_exists₄ hy hx hx hs
  have hmT : Meas C D T C Z₄ := meas_of_sumOf₄ hCD hZ₄ hmy hmx hmx hms hTc
  have hZ₄D : Z₄ = D :=
    rpt_unique (rsum_rpt hZ₄) hray
      (meas_unique hmT (meas_of_rectOn (rectOn_of_sqOn hT) hCD) (figEq_refl T))
  obtain ⟨Z₂, hZ₂⟩ := rsum_exists₂ (rsum_rpt hr) hs
  have e1 : RSum Ob C [y, x, x, s] Z₂ := by simpa using rsum_expand [] hZ₂ hr
  have hZ₂D : Z₂ = D := (rsum_unique e1 hZ₄).trans hZ₄D
  rw [hZ₂D] at hZ₂
  exact sumOf_of_rsum hCD hZ₂ (rectOn_of_sqOn hT) ⟨hmR, hms, trivial⟩

omit [ElemAreaCN5 P] in
/--
**Prop. II.7, the composed clause** (register line 26).

> "the sum of the squares on the whole (straight-line), and one of the pieces (of the
> straight-line), is equal to twice the rectangle contained by the whole, and the said piece,
> and the square on the remaining piece"  (`Book2.tex:483-486`)

Both carriers are ∀-supplied and neither is dissected: the two are compared as magnitudes on
the base `AB`, exactly as II.12's and II.13's comparisons are (`ObtuseSums.lean`).  **No
uniqueness of the measure is needed**, so this clause does not consume `[ElemAreaCN5]`: of the
two classes this module adds, II.7 costs only `[ElemAreaHalves]` (Prop. 1.44), and its
canonical binds only that one — the `omit` below is the measurement.
-/
theorem prop_II_7_composed (A B C : P) (hC : Btw A C B)
    (S₁ S₂ S₃ : Fig P)
    (hS₁ : SqOn S₁ A B) (hS₂ : SqOn S₂ C B) (hS₃ : SqOn S₃ A C)
    (R : Fig P) (hR : RectOn R A B C B)
    (X : Fig P) (hX : RectOn X A C C B) :
    ∀ T : Fig P, NTimes 2 T R →
      ∀ L : Fig P, SumOf L [S₁, S₂] →
      ∀ M : Fig P, SumOf M [T, S₃] → FigEq L M := by
  intro T hT L hL M hM
  obtain ⟨hS₁c, hRc⟩ := prop_II_7_construction A B C hC S₁ S₂ S₃ hS₁ hS₂ hS₃ R hR X hX
  have hAB : A ≠ B := ne₁₃_of_btw hC
  obtain ⟨Ob, hOb⟩ := ElemPlane.btw_extend (Ne.symm hAB)
  have hray : Btw Ob A B := ElemPlane.btw_symm hOb
  obtain ⟨s₂, hs₂, hm₂⟩ := mr_exists hray hAB (rectOn_of_sqOn hS₂)
  obtain ⟨s₃, hs₃, hm₃⟩ := mr_exists hray hAB (rectOn_of_sqOn hS₃)
  obtain ⟨x, hx, hmx⟩ := mr_exists hray hAB hX
  -- `S₁ = s₃ + x + x + s₂`
  obtain ⟨s₁, hs₁⟩ := rsum_exists₄ hs₃ hx hx hs₂
  have hm₁ : Meas A B S₁ A s₁ := meas_of_sumOf₄ hAB hs₁ hm₃ hmx hmx hm₂ hS₁c
  -- `R = x + s₂`;  `T = r + r`
  obtain ⟨r, hr⟩ := rsum_exists₂ hx hs₂
  have hmr : Meas A B R A r := meas_of_sumOf₂ hAB hr hmx hm₂ hRc
  obtain ⟨t, ht⟩ := rsum_exists₂ (rsum_rpt hr) (rsum_rpt hr)
  have hmt : Meas A B T A t :=
    meas_of_sumOf₂ hAB ht hmr hmr (sumOf_pair_iff_nTimes_two.2 hT)
  -- `L = s₁ + s₂`;  `M = t + s₃`
  obtain ⟨l, hl⟩ := rsum_exists₂ (rsum_rpt hs₁) hs₂
  have hmL : Meas A B L A l := meas_of_sumOf₂ hAB hl hm₁ hm₂ hL
  obtain ⟨m, hm⟩ := rsum_exists₂ (rsum_rpt ht) hs₃
  have hmM : Meas A B M A m := meas_of_sumOf₂ hAB hm hmt hm₃ hM
  -- both are `s₃ + x + x + s₂ + s₂`  [C.N. 3 for straight-lines]
  have l1 : RSum Ob A [s₃, x, x, s₂, s₂] l := by simpa using rsum_expand [] hl hs₁
  have m1 : RSum Ob A [r, r, s₃] m := by simpa using rsum_expand [] hm ht
  have m2 : RSum Ob A [x, s₂, r, s₃] m := by simpa using rsum_expand [] m1 hr
  have m3 : RSum Ob A [x, s₂, x, s₂, s₃] m := by simpa using rsum_expand [x, s₂] m2 hr
  have m4 : RSum Ob A [x, s₂, x, s₃, s₂] m := by simpa using rsum_swap [x, s₂, x] m3
  have m5 : RSum Ob A [x, s₂, s₃, x, s₂] m := by simpa using rsum_swap [x, s₂] m4
  have m6 : RSum Ob A [x, s₃, s₂, x, s₂] m := by simpa using rsum_swap [x] m5
  have m7 : RSum Ob A [s₃, x, s₂, x, s₂] m := by simpa using rsum_swap [] m6
  have m8 : RSum Ob A [s₃, x, x, s₂, s₂] m := by simpa using rsum_swap [s₃, x] m7
  have hlm : l = m := rsum_unique l1 m8
  exact meas_figEq hmL hmM (hlm ▸ segCong_refl A l)

/--
**Prop. II.8, the composed clause** (register line 28).

> "four times the rectangle contained by the whole (straight-line), and one of the pieces (of
> the straight-line), plus the square on the remaining piece, is equal to the square described
> on the whole and the former piece, as on one (complete straight-line)"  (`Book2.tex:565-568`)

The nine cells measure `x+y+y+x+y+y+q+x+x` on the side `AD`; `4·R` measures `(x+y)` four
times; the two lists are one rearrangement apart.
-/
theorem prop_II_8_composed (A B C D : P)
    (hcut : CutInto A B [C])
    (hD : Btw A B D) (hBD : SegCong B D B C)
    (R : Fig P) (hR : RectOn R A B B C)
    (Q : Fig P) (hQ : SqOn Q A C)
    (S : Fig P) (hS : SqOn S A D)
    (X : Fig P) (hX : RectOn X A C C B)
    (Y : Fig P) (hY : SqOn Y C B) :
    ∀ K : Fig P, NTimes 4 K R → SumOf S [K, Q] := by
  intro K hK
  obtain ⟨hSc, hRc⟩ := prop_II_8_construction A B C D hcut hD hBD R hR Q hQ S hS X hX Y hY
  have hAD : A ≠ D := ne₁₃_of_btw hD
  obtain ⟨Ob, hOb⟩ := ElemPlane.btw_extend (Ne.symm hAD)
  have hray : Btw Ob A D := ElemPlane.btw_symm hOb
  obtain ⟨x, hx, hmx⟩ := mr_exists hray hAD hX
  obtain ⟨y, hy, hmy⟩ := mr_exists hray hAD (rectOn_of_sqOn hY)
  obtain ⟨q, hq, hmq⟩ := mr_exists hray hAD (rectOn_of_sqOn hQ)
  -- `R = x + y`;  `K = r + r + r + r`
  obtain ⟨r, hr⟩ := rsum_exists₂ hx hy
  have hmr : Meas A D R A r := meas_of_sumOf₂ hAD hr hmx hmy hRc
  obtain ⟨k, hk⟩ := rsum_exists₄ (rsum_rpt hr) (rsum_rpt hr) (rsum_rpt hr) (rsum_rpt hr)
  have hmk : Meas A D K A k := meas_of_sumOf₄ hAD hk hmr hmr hmr hmr (sumOf_of_nTimes_four hK)
  -- the nine cells measure the side `AD` itself  [C.N. 5]
  obtain ⟨Z₉, hZ₉⟩ := rsum_exists (Ob := Ob) (Oo := A) (xs := [x, y, y, x, y, y, q, x, x])
    (by simp) (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  have hmS : Meas A D S A Z₉ :=
    meas_of_rsum hAD hZ₉ (ps := [X, Y, Y, X, Y, Y, Q, X, X])
      ⟨hmx, hmy, hmy, hmx, hmy, hmy, hmq, hmx, hmx, trivial⟩ hSc
  have hZ₉D : Z₉ = D :=
    rpt_unique (rsum_rpt hZ₉) hray
      (meas_unique hmS (meas_of_rectOn (rectOn_of_sqOn hS) hAD) (figEq_refl S))
  -- `k + q`, unfolded into its eight cells and one square, is the same magnitude
  obtain ⟨Z₂, hZ₂⟩ := rsum_exists₂ (rsum_rpt hk) hq
  have e1 : RSum Ob A [r, r, r, r, q] Z₂ := by simpa using rsum_expand [] hZ₂ hk
  have e2 : RSum Ob A [x, y, r, r, r, q] Z₂ := by simpa using rsum_expand [] e1 hr
  have e3 : RSum Ob A [x, y, x, y, r, r, q] Z₂ := by simpa using rsum_expand [x, y] e2 hr
  have e4 : RSum Ob A [x, y, x, y, x, y, r, q] Z₂ := by
    simpa using rsum_expand [x, y, x, y] e3 hr
  have e5 : RSum Ob A [x, y, x, y, x, y, x, y, q] Z₂ := by
    simpa using rsum_expand [x, y, x, y, x, y] e4 hr
  have e6 : RSum Ob A [x, y, y, x, x, y, x, y, q] Z₂ := by simpa using rsum_swap [x, y] e5
  have e7 : RSum Ob A [x, y, y, x, y, x, x, y, q] Z₂ := by
    simpa using rsum_swap [x, y, y, x] e6
  have e8 : RSum Ob A [x, y, y, x, y, x, y, x, q] Z₂ := by
    simpa using rsum_swap [x, y, y, x, y, x] e7
  have e9 : RSum Ob A [x, y, y, x, y, y, x, x, q] Z₂ := by
    simpa using rsum_swap [x, y, y, x, y] e8
  have e10 : RSum Ob A [x, y, y, x, y, y, x, q, x] Z₂ := by
    simpa using rsum_swap [x, y, y, x, y, y, x] e9
  have e11 : RSum Ob A [x, y, y, x, y, y, q, x, x] Z₂ := by
    simpa using rsum_swap [x, y, y, x, y, y] e10
  have hZ₂D : Z₂ = D := (rsum_unique e11 hZ₉).trans hZ₉D
  rw [hZ₂D] at hZ₂
  exact sumOf_of_rsum hAD hZ₂ (rectOn_of_sqOn hS) ⟨hmk, hmq, trivial⟩

/--
**Prop. II.12, the composed clause** (register line 42).

> "Thus, the square on CB is equal to the (sum of the) squares on CA and AB, and twice the
> rectangle contained by CA and AD"  (`Book2.tex:997-998`)

Row 4 of `prop_II_12_construction` supplies Euclid's three citations on whichever squares are
designated; their measures on the base `BC` add up to `BC` itself, and `s₁ + s₂ + t` is the
same magnitude rearranged.
-/
theorem prop_II_12_composed {A B C D : P} (hnc : ¬ Collinear A B C)
    (hpf : PerpFootOutside A C D B)
    {S S₁ S₂ R T Q : Fig P}
    (hS : SqOn S B C) (hS₁ : SqOn S₁ B A) (hS₂ : SqOn S₂ A C)
    (hR : RectOn R C A A D) (hT : NTimes 2 T R) (hQ : SumOf Q [S₁, S₂]) :
    SumOf S [S₁, S₂, T] := by
  obtain ⟨row4, -⟩ := prop_II_12_construction hnc hpf hS hS₁ hS₂ hR hT hQ
  have hBC : B ≠ C := ne₂₃_of_not_collinear hnc
  have hCD : C ≠ D := ne₁₃_of_btw hpf.1
  have hAD : A ≠ D := ne₂₃_of_btw hpf.1
  have hDB : D ≠ B := Ne.symm (ne₁₂_of_not_collinear hpf.2.1)
  obtain ⟨sqCD, hsqCD⟩ := exists_sqOn hCD
  obtain ⟨sqAD, hsqAD⟩ := exists_sqOn hAD
  obtain ⟨sqDB, hsqDB⟩ := exists_sqOn hDB
  obtain ⟨h1, h2, h3⟩ := row4 sqCD hsqCD sqAD hsqAD sqDB hsqDB
  -- the ruler: `BC` produced beyond `B`, read from `B` towards `C`
  obtain ⟨Ob, hOb⟩ := ElemPlane.btw_extend (Ne.symm hBC)
  have hray : Btw Ob B C := ElemPlane.btw_symm hOb
  obtain ⟨s2, hs2, hms2⟩ := mr_exists hray hBC (rectOn_of_sqOn hS₂)
  obtain ⟨r, hr, hmr⟩ := mr_exists hray hBC hR
  obtain ⟨aa, haa, hmaa⟩ := mr_exists hray hBC (rectOn_of_sqOn hsqAD)
  obtain ⟨dd, hdd, hmdd⟩ := mr_exists hray hBC (rectOn_of_sqOn hsqDB)
  -- `sq(CD) = s2 + r + r + aa`;  `sq(BC) = sq(CD) + dd`, and it measures `BC`  [C.N. 5]
  obtain ⟨Kc, hKc⟩ := rsum_exists₄ hs2 hr hr haa
  have hmCD : Meas B C sqCD B Kc := meas_of_sumOf₄ hBC hKc hms2 hmr hmr hmaa h2
  obtain ⟨Ks, hKs⟩ := rsum_exists₂ (rsum_rpt hKc) hdd
  have hmS : Meas B C S B Ks := meas_of_sumOf₂ hBC hKs hmCD hmdd h1
  have hKsC : Ks = C :=
    rpt_unique (rsum_rpt hKs) hray
      (meas_unique hmS (meas_of_rectOn (rectOn_of_sqOn hS) hBC) (figEq_refl S))
  -- `sq(BA) = aa + dd`;  `T = r + r`
  obtain ⟨s1, hs1⟩ := rsum_exists₂ haa hdd
  have hms1 : Meas B C S₁ B s1 := meas_of_sumOf₂ hBC hs1 hmaa hmdd h3
  obtain ⟨t, ht⟩ := rsum_exists₂ hr hr
  have hmt : Meas B C T B t :=
    meas_of_sumOf₂ hBC ht hmr hmr (sumOf_pair_iff_nTimes_two.2 hT)
  -- `s1 + s2 + t` is `s2 + r + r + aa + dd`, rearranged  [C.N. 3 for straight-lines]
  obtain ⟨Z₃, hZ₃⟩ := rsum_exists₃ (rsum_rpt hs1) hs2 (rsum_rpt ht)
  have f1 : RSum Ob B [aa, dd, s2, t] Z₃ := by simpa using rsum_expand [] hZ₃ hs1
  have f2 : RSum Ob B [aa, dd, s2, r, r] Z₃ := by simpa using rsum_expand [aa, dd, s2] f1 ht
  have g1 : RSum Ob B [aa, s2, dd, r, r] Z₃ := by simpa using rsum_swap [aa] f2
  have g2 : RSum Ob B [s2, aa, dd, r, r] Z₃ := by simpa using rsum_swap [] g1
  have g3 : RSum Ob B [s2, aa, r, dd, r] Z₃ := by simpa using rsum_swap [s2, aa] g2
  have g4 : RSum Ob B [s2, aa, r, r, dd] Z₃ := by simpa using rsum_swap [s2, aa, r] g3
  have g5 : RSum Ob B [s2, r, aa, r, dd] Z₃ := by simpa using rsum_swap [s2] g4
  have g6 : RSum Ob B [s2, r, r, aa, dd] Z₃ := by simpa using rsum_swap [s2, r] g5
  have e1 : RSum Ob B [s2, r, r, aa, dd] Ks := by simpa using rsum_expand [] hKs hKc
  have hZ₃C : Z₃ = C := (rsum_unique g6 e1).trans hKsC
  rw [hZ₃C] at hZ₃
  exact sumOf_of_rsum hBC hZ₃ (rectOn_of_sqOn hS) ⟨hms1, hms2, hmt, trivial⟩

end Composed

/-! ## §3  The widening, measured at the canonicals' former base

`prop_II_4 … prop_II_8` bound, at `7f68373`,

    [ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS]
    [ElemAngleArm] [ElemAngleCN5] [ElemAngles] [ElemParallel] [ElemArea]

The two controls below are II.4's composed clause stated at that list plus exactly one of the
two classes this module adds; each fails to synthesize the other, by name.  They fail for
their own stated reason — synthesis, not a broken build — and the module is green with them
in place. -/

section ControlCN5

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaHalves P]

/-- error: failed to synthesize instance of type class
  ElemAreaCN5 P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example (A B C : P) (hcut : CutInto A B [C])
    (S : Fig P) (hS : SqOn S A B)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A C)
    (S₂ : Fig P) (hS₂ : SqOn S₂ C B)
    (R : Fig P) (hR : RectOn R A C C B) :
    ∀ T : Fig P, NTimes 2 T R → SumOf S [S₁, S₂, T] :=
  prop_II_4_composed A B C hcut S hS S₁ hS₁ S₂ hS₂ R hR

end ControlCN5

section ControlHalves

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaCN5 P]

/-- error: failed to synthesize instance of type class
  ElemAreaHalves P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example (A B C : P) (hcut : CutInto A B [C])
    (S : Fig P) (hS : SqOn S A B)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A C)
    (S₂ : Fig P) (hS₂ : SqOn S₂ C B)
    (R : Fig P) (hR : RectOn R A C C B) :
    ∀ T : Fig P, NTimes 2 T R → SumOf S [S₁, S₂, T] :=
  prop_II_4_composed A B C hcut S hS S₁ hS₁ S₂ hS₂ R hR

end ControlHalves

/-! ## §4  Audit — every theorem above closes over the allowed axiom closure, no `sorryAx` -/

section Audit

/-- info: 'Elements.BookII.sumOf_replicate_of_nTimes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumOf_replicate_of_nTimes

/-- info: 'Elements.BookII.prop_II_4_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_4_composed

/-- info: 'Elements.BookII.prop_II_5_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_5_composed

/-- info: 'Elements.BookII.prop_II_6_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_6_composed

/-- info: 'Elements.BookII.prop_II_7_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_7_composed

/-- info: 'Elements.BookII.prop_II_8_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_8_composed

/-- info: 'Elements.BookII.prop_II_12_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_12_composed

end Audit

end BookII

end Elements
