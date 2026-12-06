module

public import Elements.BookII.RectGrid
public import Elements.BookII.GoldenArea
public import Elements.BookII.RectExists
public import Elements.BookII.DoubleSquare
public import Elements.BookII.StackedCarrier
public import Elements.BookI_44_exists

@[expose] public section


/-!
# Book II — magnitudes measured on one common base  (`B2-RR08`)

**This module exists because Euclid's addition of magnitudes is commutative and `Dissect` is
not.**

II.12 and II.13 both conclude by comparing two sums of six magnitudes that are the same six
in two different orders.  `Dissect` (`Axioms.lean:1276`) is order-rigid — a part list is the
in-order leaf sequence of a chord tree — and `figEq_of_sumOf_sumOf` (`Vocabulary.lean`)
compares two sums only *through the same list*.  Nothing in the tree reorders one.  The naive
remedies are both closed: re-dissecting a ∀-supplied carrier into the other order is
dissection transport, refuted at `[ElemArea]` (`DissectTransport.lean`,
`books/book-ii/repair-v2/DISSECT_TRANSPORT.md`); and no single strip order on one rectangle
serves both groupings, because II.13's two groupings are `{c,x,x,d}|{d,a}` and
`{c,a}|{x,d,x,d}` and no linear arrangement of those six makes both blocks contiguous.

**The remedy is Euclid's own and costs no new assumption: measure every magnitude on one
straight-line.**  Prop. 1.44 applies to a given straight-line a parallelogram equal to a given
triangle in a given angle; taken in a right angle it gives, for each figure, a *straight-line*
which the rectangle on the common base measures out.  Prop. II.1 —
`prop_II_1_construction` (`RectCut.lean`), whose rectangle is **supplied**, not built — then
says that cutting that straight-line cuts the rectangle into the rectangles on the pieces.  So
the whole of the area arithmetic descends to segment arithmetic on one ray, where the only
commutativity fact needed is C.N. 3 for straight-lines (`seg_swap`, §1).

Nothing here is carried across `FigEq`: every `Dissect` below is of a figure cut by a chord of
its own, and every comparison is `cn2_fig`/`cn3_fig` through parts.

## What is proved

| declaration | content |
|---|---|
| `seg_swap` | **two pieces of a cut straight-line may be exchanged** [C.N. 3] — the one commutativity fact |
| `RLen`, `RAdd` | lengths and their sum, as points of one ray; both *functional* by `onRay_cong_unique` (C.N. 5) |
| `radd_comm`, `radd_assoc`, `radd_swap` | the magnitude arithmetic, equationally |
| `RSum`, `rsum_expand`, `rsum_swap`, `rsum_unique` | sums of several magnitudes, and their rearrangement |
| `Meas` | "`F` measures `XY` on the base `UV`" — the rectangle contained by `UV` and `XY` is equal to `F` |
| `meas_exists_rectOn` | **it exists** [Prop. 1.44, application of areas, in a right angle] |
| `meas_unique` | **it is unique** [segment trichotomy against C.N. 5 for figures] |
| `sumOf_of_cut₂`, `sumOf_of_cut₄` | Prop. II.1 at two and at four pieces, on the **supplied** rectangle |
| `meas_of_sumOf₂`, `meas_of_sumOf₄` | the measure of a sum is the sum of the measures |
| `i47_sumOf_of_sqOn` | **Prop. 1.47 on the supplied square** — see §5 |

## The class base

Everything from §3 on is stated at `prop_I_44_exists`'s own binder list
(`BookI_44_exists.lean:69-71`), which is character-for-character `prop_I_47_full`'s:

    [ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS]
    [ElemAngleArm] [ElemAngleCN5] [ElemAngles] [ElemParallel] [ElemArea] [ElemAreaHalves]

with `[ElemAreaCN5]` added where uniqueness is used (`meas_unique`, and everything below it).
`prop_II_12` and `prop_II_13` bound neither `[ElemParallel]` nor `[ElemAreaHalves]` before
this module existed; both are now bound, as a **design change** recorded in
`books/book-ii/repair-v2/RR02_BOUND_BASES.tsv` and in those two files' own headers.  No class,
no field and no axiom is added; nothing under `elements/Elements/BookI*` is touched.
-/
namespace Elements

namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  The ruler — segment arithmetic on one ray

Every magnitude below is carried by a point of one fixed ray, the production of `Ob Oo`
beyond `Oo`.  `RLen Ob Oo X A B` says the point `X` stands for the straight-line `AB`;
`RAdd Ob Oo X Y Z` says `Oo Z` is `Oo X` produced by a straight-line equal to `Oo Y`.
Both are *functional* — `onRay_cong_unique` (`Order.lean`, C.N. 5) makes the representing
point unique — so the arithmetic below is equational, not merely congruence-wise.
-/

/-- `RLen Oo X A B` — the ruler point `X` stands for the straight-line `AB`. -/
def RLen (Ob Oo X A B : P) : Prop := Btw Ob Oo X ∧ SegCong Oo X A B

/-- `RAdd Ob Oo X Y Z` — `Oo Z` is `Oo X` produced by a straight-line equal to `Oo Y`.
The two addends are required to be ruler points, so that every derived magnitude is one
too (`radd_rpt`) and the arithmetic below needs no side conditions. -/
def RAdd (Ob Oo X Y Z : P) : Prop :=
  Btw Ob Oo X ∧ Btw Ob Oo Y ∧ Btw Oo X Z ∧ SegCong X Z Oo Y

section Ruler

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- AUXILIARY.  **Outer transitivity of betweenness.**  From `Btw O X W` and `Btw O W V`
follows `Btw O X V`.  Euclid: diagrammatic; here `btw_inner` plus the produced-ray lemma. -/
theorem btw_outer {O X W V : P} (h₁ : Btw O X W) (h₂ : Btw O W V) : Btw O X V :=
  btw_of_onRay_extend h₁ (Or.inr (Or.inr (Or.inr (btw_inner h₁ h₂))))
    (Ne.symm (ne₁₃_of_btw (btw_inner h₁ h₂)))

/--
**Two pieces of a cut straight-line may be exchanged.**  If `Y` lies between `X` and `Z`
there is a second interior point `Y'` cutting off the two pieces in the other order.  This
is the one commutativity fact the whole module rests on, and it is C.N. 3 for segments:
lay off `XY' ≅ YZ` inside `XZ` [Prop. 1.3], and the remainder `Y'Z` is `XY` because equal
wholes less equal parts leave equal remainders.
-/
theorem seg_swap {X Y Z : P} (h : Btw X Y Z) :
    ∃ Y' : P, Btw X Y' Z ∧ SegCong X Y' Y Z ∧ SegCong Y' Z X Y := by
  have hZYX : Btw Z Y X := ElemPlane.btw_symm h
  have hXZ : X ≠ Z := ne₁₃_of_btw h
  obtain ⟨Y', hXY'Z, hc⟩ :=
    exists_part_of_segCong hXZ hZYX (segCong_flip_right (segCong_refl Z X))
  refine ⟨Y', hXY'Z, segCong_flip_right (segCong_symm hc), ?_⟩
  exact segCong_flip_right
    (ElemPlane.cn3_seg hXY'Z hZYX (segCong_symm hc) (segCong_flip_right (segCong_refl X Z)))

variable {Ob Oo : P}

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] in
/-- Ruler points are distinct from the origin. -/
theorem rpt_ne {X : P} (h : Btw Ob Oo X) : X ≠ Oo := Ne.symm (ne₂₃_of_btw h)

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- Two ruler points at equal distances from the origin coincide  [C.N. 5]. -/
theorem rpt_unique {X Y : P} (hX : Btw Ob Oo X) (hY : Btw Ob Oo Y)
    (hc : SegCong Oo X Oo Y) : X = Y :=
  onRay_cong_unique (Ne.symm (rpt_ne hX)) (onRay_self Oo X)
    (onRay_of_btw_of_btw hX hY) (rpt_ne hX) (rpt_ne hY) hc

/-- **Every straight-line has a ruler point**  [Post. 2, Prop. 1.3]. -/
theorem rlen_exists {Of : P} (hray : Btw Ob Oo Of) {A B : P} (hAB : A ≠ B) :
    ∃ X : P, RLen Ob Oo X A B := by
  obtain ⟨X, hXray, hXO, hc⟩ := segment_transfer (ne₂₃_of_btw hray) hAB
  exact ⟨X, btw_of_onRay_extend hray hXray hXO, hc⟩

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- The ruler point of a straight-line is unique. -/
theorem rlen_unique {X Y A B : P} (hX : RLen Ob Oo X A B) (hY : RLen Ob Oo Y A B) : X = Y :=
  rpt_unique hX.1 hY.1 (segCong_trans' hX.2 (segCong_symm hY.2))

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- A sum is a ruler point. -/
theorem radd_rpt {X Y Z : P} (h : RAdd Ob Oo X Y Z) : Btw Ob Oo Z :=
  btw_of_onRay_extend h.1 (Or.inr (Or.inr (Or.inr h.2.2.1)))
    (Ne.symm (ne₁₃_of_btw h.2.2.1))

/-- **Sums exist**  [Post. 2, Prop. 1.3]. -/
theorem radd_exists {X Y : P} (hX : Btw Ob Oo X) (hY : Btw Ob Oo Y) :
    ∃ Z : P, RAdd Ob Oo X Y Z := by
  obtain ⟨W, hW⟩ := ElemPlane.btw_extend (ne₂₃_of_btw hX)
  obtain ⟨Z, hZray, hZX, hc⟩ := segment_transfer (ne₂₃_of_btw hW) (ne₂₃_of_btw hY)
  exact ⟨Z, hX, hY, btw_of_onRay_extend hW hZray hZX, hc⟩

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- **Sums are unique**  [C.N. 2, then C.N. 5]. -/
theorem radd_unique {X Y Z Z' : P} (h : RAdd Ob Oo X Y Z) (h' : RAdd Ob Oo X Y Z') : Z = Z' :=
  onRay_cong_unique (ne₁₂_of_btw h.2.2.1) (Or.inr (Or.inr (Or.inr h.2.2.1)))
    (Or.inr (Or.inr (Or.inr h'.2.2.1)))
    (Ne.symm (ne₁₃_of_btw h.2.2.1)) (Ne.symm (ne₁₃_of_btw h'.2.2.1))
    (ElemPlane.cn2_seg h.2.2.1 h'.2.2.1 (segCong_refl Oo X)
      (segCong_trans' h.2.2.2 (segCong_symm h'.2.2.2)))

/-- **Addition of magnitudes is commutative** — `seg_swap`, read on the ruler. -/
theorem radd_comm {X Y Z : P} (h : RAdd Ob Oo X Y Z) : RAdd Ob Oo Y X Z := by
  obtain ⟨Y', hOoY'Z, hc₁, hc₂⟩ := seg_swap h.2.2.1
  have hZ : Btw Ob Oo Z := radd_rpt h
  have hY' : Btw Ob Oo Y' :=
    ElemPlane.btw_symm (btw_inner (ElemPlane.btw_symm hOoY'Z) (ElemPlane.btw_symm hZ))
  have hYY' : Y' = Y := rpt_unique hY' h.2.1 (segCong_trans' hc₁ h.2.2.2)
  exact ⟨h.2.1, h.1, hYY' ▸ hOoY'Z, hYY' ▸ hc₂⟩

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- **Addition of magnitudes is associative**, in the grouping direction. -/
theorem radd_assoc {X Y Z W V U : P}
    (h₁ : RAdd Ob Oo X Y W) (h₂ : RAdd Ob Oo W Z V) (h₃ : RAdd Ob Oo Y Z U) :
    RAdd Ob Oo X U V :=
  ⟨h₁.1, radd_rpt h₃, btw_outer h₁.2.2.1 h₂.2.2.1,
    ElemPlane.cn2_seg (btw_inner h₁.2.2.1 h₂.2.2.1) h₃.2.2.1 h₁.2.2.2
      (segCong_trans' h₂.2.2.2 (segCong_symm h₃.2.2.2))⟩

/-- **Associativity, the regrouping direction.**  If `V` is `X` produced by `U`, and `U` is
`Y` produced by `Z`, then `V` is `X` produced by `Y`, produced by `Z`. -/
theorem radd_assoc' {X Y Z U V : P} (h₃ : RAdd Ob Oo Y Z U) (h : RAdd Ob Oo X U V) :
    ∃ W : P, RAdd Ob Oo X Y W ∧ RAdd Ob Oo W Z V := by
  obtain ⟨W, hW⟩ := radd_exists h.1 h₃.1
  obtain ⟨V', hV'⟩ := radd_exists (radd_rpt hW) h₃.2.1
  have hVV' : V' = V := radd_unique (radd_assoc hW hV' h₃) h
  exact ⟨W, hW, hVV' ▸ hV'⟩

/-- **Two adjacent addends may be exchanged**: `(X + Y) + Z` is `(X + Z) + Y`. -/
theorem radd_swap {X Y Z W V : P}
    (h₁ : RAdd Ob Oo X Y W) (h₂ : RAdd Ob Oo W Z V) :
    ∃ W' : P, RAdd Ob Oo X Z W' ∧ RAdd Ob Oo W' Y V := by
  obtain ⟨U, hU⟩ := radd_exists h₁.2.1 h₂.2.1
  exact radd_assoc' (radd_comm hU) (radd_assoc h₁ h₂ hU)

end Ruler

/-! ## §2  Sums of several magnitudes, and their rearrangement

`RSum Ob Oo xs Z` — `Z` is the magnitude made by laying the magnitudes `xs` off end to end,
in that order.  Euclid never orders a sum, and `Dissect` always does
(`Axioms.lean:1276`); the three lemmas below are what closes that gap without any
re-dissection of a hypothesis carrier:

* `rsum_unique` — the order fixed, the total is determined;
* `rsum_expand` — an addend may be replaced, **in place**, by a sum it is the total of;
* `rsum_swap`  — two adjacent addends may be exchanged.

`rsum_swap` uses commutativity (`radd_comm`, through `seg_swap` and C.N. 3 for segments),
reassociation (`radd_assoc`, through C.N. 2), and uniqueness of ruler points and sums
(`rpt_unique`, `radd_unique`). Repeated, it carries the rearrangements used below.
-/

/-- `RFold Ob Oo X xs Z` — `Z` is `X` produced, in turn, by each of `xs`. -/
def RFold (Ob Oo : P) : P → List P → P → Prop
  | X, [], Z => Btw Ob Oo X ∧ Z = X
  | X, y :: ys, Z => ∃ W : P, RAdd Ob Oo X y W ∧ RFold Ob Oo W ys Z

/-- `RSum Ob Oo xs Z` — `Z` is the sum of the non-empty list of magnitudes `xs`. -/
def RSum (Ob Oo : P) : List P → P → Prop
  | [], _ => False
  | x :: xs, Z => RFold Ob Oo x xs Z

section Folds

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] {Ob Oo : P}

omit [ElemCircleRay P] [ElemCircleCircle P] in
omit [ElemDim P] in
/-- A total is a ruler point. -/
theorem rfold_rpt : ∀ (xs : List P) {X Z : P}, RFold Ob Oo X xs Z → Btw Ob Oo Z := by
  intro xs
  induction xs with
  | nil => intro X Z h; exact h.2 ▸ h.1
  | cons y ys ih => intro X Z h; obtain ⟨W, _, h₂⟩ := h; exact ih h₂

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- The total of a list, in the order given, is unique. -/
theorem rfold_unique : ∀ (xs : List P) {X Z Z' : P},
    RFold Ob Oo X xs Z → RFold Ob Oo X xs Z' → Z = Z' := by
  intro xs
  induction xs with
  | nil => intro X Z Z' h h'; exact h.2.trans h'.2.symm
  | cons y ys ih =>
      intro X Z Z' h h'
      obtain ⟨W, h₁, h₂⟩ := h
      obtain ⟨W', h₁', h₂'⟩ := h'
      exact ih h₂ (radd_unique h₁' h₁ ▸ h₂')

omit [ElemCircleRay P] [ElemCircleCircle P] in
omit [ElemDim P] in
/-- Folding a concatenation is folding one list after the other. -/
theorem rfold_append : ∀ (xs : List P) {X W : P} {ys : List P} {Z : P},
    RFold Ob Oo X xs W → RFold Ob Oo W ys Z → RFold Ob Oo X (xs ++ ys) Z := by
  intro xs
  induction xs with
  | nil =>
      intro X W ys Z h h'
      obtain ⟨-, rfl⟩ := h
      simpa using h'
  | cons y ys' ih =>
      intro X W ys Z h h'
      obtain ⟨U, h₁, h₂⟩ := h
      exact ⟨U, h₁, ih h₂ h'⟩

/-- **An addend may be unfolded.**  If `y` is itself the sum of `u` and `us`, then
producing `W` by `y` is producing it by `u` and then by each of `us`. -/
theorem rfold_shift {W V : P} : ∀ (us : List P) {u y : P},
    RFold Ob Oo u us y → RAdd Ob Oo W y V → RFold Ob Oo W (u :: us) V := by
  intro us
  induction us with
  | nil => intro u y h h'; exact ⟨V, h.2 ▸ h', radd_rpt h', rfl⟩
  | cons s ss ih =>
      intro u y h h'
      obtain ⟨u₁, hu₁, hss⟩ := h
      obtain ⟨W₂, hW₂, hrest⟩ := ih hss h'
      obtain ⟨W₁, hW₁, hW₁s⟩ := radd_assoc' hu₁ hW₂
      exact ⟨W₁, hW₁, W₂, hW₁s, hrest⟩

/-- **An addend may be unfolded in place**, wherever it stands in the list. -/
theorem rfold_expand : ∀ (pre : List P) {X y : P} {post : List P} {Z u : P} {us : List P},
    RFold Ob Oo X (pre ++ y :: post) Z → RFold Ob Oo u us y →
    RFold Ob Oo X (pre ++ (u :: us) ++ post) Z := by
  intro pre
  induction pre with
  | nil =>
      intro X y post Z u us h hsub
      obtain ⟨W, hW, hpost⟩ := h
      simpa using rfold_append (u :: us) (rfold_shift us hsub hW) hpost
  | cons p pre' ih =>
      intro X y post Z u us h hsub
      obtain ⟨W, hW, hrest⟩ := h
      exact ⟨W, hW, ih hrest hsub⟩

/-- **Two adjacent addends may be exchanged**, wherever they stand in the list. -/
theorem rfold_swap : ∀ (pre : List P) {X a b : P} {post : List P} {Z : P},
    RFold Ob Oo X (pre ++ a :: b :: post) Z → RFold Ob Oo X (pre ++ b :: a :: post) Z := by
  intro pre
  induction pre with
  | nil =>
      intro X a b post Z h
      obtain ⟨W, hW, V, hV, hrest⟩ := h
      obtain ⟨W', hW', hV'⟩ := radd_swap hW hV
      exact ⟨W', hW', V, hV', hrest⟩
  | cons p pre' ih =>
      intro X a b post Z h
      obtain ⟨W, hW, hrest⟩ := h
      exact ⟨W, hW, ih hrest⟩

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- The sum of a list, in the order given, is unique. -/
theorem rsum_unique : ∀ {xs : List P} {Z Z' : P},
    RSum Ob Oo xs Z → RSum Ob Oo xs Z' → Z = Z' := by
  intro xs
  cases xs with
  | nil => intro Z Z' h _; exact h.elim
  | cons x xs' => intro Z Z' h h'; exact rfold_unique xs' h h'

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] in
/-- A sum is a ruler point. -/
theorem rsum_rpt : ∀ {xs : List P} {Z : P}, RSum Ob Oo xs Z → Btw Ob Oo Z := by
  intro xs
  cases xs with
  | nil => intro Z h; exact h.elim
  | cons x xs' => intro Z h; exact rfold_rpt xs' h

/-- **A summand may be replaced, in place, by a sum it is the total of.** -/
theorem rsum_expand : ∀ (pre : List P) {y : P} {post : List P} {Z : P} {sub : List P},
    RSum Ob Oo (pre ++ y :: post) Z → RSum Ob Oo sub y →
    RSum Ob Oo (pre ++ sub ++ post) Z := by
  intro pre
  induction pre with
  | nil =>
      intro y post Z sub h hsub
      cases sub with
      | nil => exact hsub.elim
      | cons u us => simpa [RSum] using rfold_append us hsub h
  | cons p pre' ih =>
      intro y post Z sub h hsub
      cases sub with
      | nil => exact hsub.elim
      | cons u us => exact rfold_expand pre' h hsub

/-- **Two adjacent summands may be exchanged.** -/
theorem rsum_swap : ∀ (pre : List P) {a b : P} {post : List P} {Z : P},
    RSum Ob Oo (pre ++ a :: b :: post) Z → RSum Ob Oo (pre ++ b :: a :: post) Z := by
  intro pre
  cases pre with
  | nil =>
      intro a b post Z h
      obtain ⟨W, hW, hrest⟩ := h
      exact ⟨W, radd_comm hW, hrest⟩
  | cons p pre' => intro a b post Z h; exact rfold_swap pre' h

end Folds

section FoldExist

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] {Ob Oo : P}

/-- The sum of two ruler points exists. -/
theorem rsum_exists₂ {x₁ x₂ : P} (h₁ : Btw Ob Oo x₁) (h₂ : Btw Ob Oo x₂) :
    ∃ Z : P, RSum Ob Oo [x₁, x₂] Z := by
  obtain ⟨Z, hZ⟩ := radd_exists h₁ h₂
  exact ⟨Z, Z, hZ, radd_rpt hZ, rfl⟩

/-- The sum of four ruler points exists. -/
theorem rsum_exists₄ {x₁ x₂ x₃ x₄ : P} (h₁ : Btw Ob Oo x₁) (h₂ : Btw Ob Oo x₂)
    (h₃ : Btw Ob Oo x₃) (h₄ : Btw Ob Oo x₄) :
    ∃ Z : P, RSum Ob Oo [x₁, x₂, x₃, x₄] Z := by
  obtain ⟨W₂, hW₂⟩ := radd_exists h₁ h₂
  obtain ⟨W₃, hW₃⟩ := radd_exists (radd_rpt hW₂) h₃
  obtain ⟨W₄, hW₄⟩ := radd_exists (radd_rpt hW₃) h₄
  exact ⟨W₄, W₂, hW₂, W₃, hW₃, W₄, hW₄, radd_rpt hW₄, rfl⟩

end FoldExist

/-! ## §3  Measuring a figure on one base

`Meas U V F X Y` says the rectangle contained by the base `UV` and the straight-line `XY`
is equal to `F` — "`F` measures `XY` on the base `UV`".  Three facts make this a
measurement rather than a name:

* **it is well defined** — `meas_figEq`, by `figEq_rect` (V3's own well-definedness);
* **it exists** — `meas_exists`, which is Prop. 1.44, *application of areas*, in a right
  angle;  this is the one place the module leaves Book II's own apparatus;
* **it is unique** — `meas_unique`, by segment trichotomy and C.N. 5 for figures: a longer
  straight-line carries a strictly greater rectangle on the same base, so equal rectangles
  on one base stand on equal straight-lines.
-/

section Base

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]

/-- `Meas U V F X Y` — on the base `UV`, the figure `F` measures the straight-line `XY`. -/
def Meas (U V : P) (F : Fig P) (X Y : P) : Prop :=
  X ≠ Y ∧ ∃ R : Fig P, RectOn R U V X Y ∧ FigEq R F

variable {U V : P}

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] in
/-- The rectangle contained by the base and a straight-line measures that straight-line. -/
theorem meas_of_rectOn {R : Fig P} {X Y : P} (hR : RectOn R U V X Y) (hXY : X ≠ Y) :
    Meas U V R X Y := ⟨hXY, R, hR, figEq_refl R⟩

omit [ElemCircleRay P] [ElemCircleCircle P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemParallel P] in
/-- **Well-definedness.**  Figures measuring equal straight-lines on one base are equal. -/
theorem meas_figEq {F G : Fig P} {X Y X' Y' : P}
    (h : Meas U V F X Y) (h' : Meas U V G X' Y') (hc : SegCong X Y X' Y') : FigEq F G := by
  obtain ⟨-, R, hR, hRF⟩ := h
  obtain ⟨-, R', hR', hR'G⟩ := h'
  exact figEq_trans (figEq_symm hRF)
    (figEq_trans (figEq_rectOn hR hR' (segCong_refl U V) hc) hR'G)

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] in
/-- Equal figures measure the same straight-line. -/
theorem meas_congr_fig {F G : Fig P} {X Y : P} (h : Meas U V F X Y) (hFG : FigEq F G) :
    Meas U V G X Y := by
  obtain ⟨hXY, R, hR, hRF⟩ := h
  exact ⟨hXY, R, hR, figEq_trans hRF hFG⟩

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] in
/-- A figure measures every straight-line equal to the one it measures. -/
theorem meas_congr_seg {F : Fig P} {X Y X' Y' : P} (h : Meas U V F X Y)
    (hc : SegCong X Y X' Y') (hne : X' ≠ Y') : Meas U V F X' Y' := by
  obtain ⟨-, R, ⟨a, b, c, d, rfl, hr, hab, hbc⟩, hRF⟩ := h
  exact ⟨hne, [a, b, c, d], ⟨a, b, c, d, rfl, hr, hab, segCong_trans' hbc hc⟩, hRF⟩

/--
**On one base, the greater straight-line carries the greater rectangle.**  `R'` is cut
across at the point which lays off `XY` on its own side [Prop. 1.3], and the piece so cut
off is the rectangle contained by the base and `XY`.  This is what gives `FigLt` — Euclid's
"the whole is greater than the part" — its content here.
-/
theorem figLt_rectOn_of_segLt {R R' : Fig P} {X Y X' Y' : P}
    (hR : RectOn R U V X Y) (hR' : RectOn R' U V X' Y') (hlt : SegLt X Y X' Y') :
    FigLt R R' := by
  obtain ⟨a, b, c, d, rfl, hr', hab', hbc'⟩ := hR'
  have hbc : b ≠ c := ne₂₃_of_not_collinear hr'.2.2.2.1.1
  obtain ⟨E, hbEc, hXYbE⟩ := segLt_congr_right hbc hlt (segCong_symm hbc')
  obtain ⟨F₀, -, hR1, -, hdis⟩ := exists_rect_cut_second hr' hbEc
  have hRO : RectOn ([a, b, E, F₀] : Fig P) U V X Y :=
    ⟨a, b, E, F₀, rfl, hR1.rot.rot.rot, hab', segCong_symm hXYbE⟩
  refine ⟨[[F₀, a, b, E], [E, c, d, F₀]], hdis, by simp, [F₀, a, b, E],
    List.mem_cons_self .., ?_⟩
  exact figEq_trans (figEq_rectOn hR hRO (segCong_refl U V) (segCong_refl X Y))
    (figEq_rot ⟨[a, b, E], [F₀], rfl, rfl⟩)

/-- **Uniqueness of the measure** — segment trichotomy against C.N. 5 for figures. -/
theorem meas_unique [ElemAreaCN5 P] {F G : Fig P} {X Y X' Y' : P}
    (h : Meas U V F X Y) (h' : Meas U V G X' Y') (hFG : FigEq F G) :
    SegCong X Y X' Y' := by
  obtain ⟨hXY, R, hR, hRF⟩ := h
  obtain ⟨hX'Y', R', hR', hR'G⟩ := h'
  have hRR' : FigEq R R' := figEq_trans hRF (figEq_trans hFG (figEq_symm hR'G))
  rcases segLt_trichotomy hXY hX'Y' with hlt | heq | hgt
  · exact absurd hRR' (fun he => figEq_not_figLt (figLt_rectOn_of_segLt hR hR' hlt) he)
  · exact heq
  · exact absurd (figEq_symm hRR')
      (fun he => figEq_not_figLt (figLt_rectOn_of_segLt hR' hR hgt) he)

/--
**Application of areas.**  Every triangle measures some straight-line on the base `UV`:
Prop. 1.44 applies to `UV` a parallelogram equal to it in a given angle, and the given
angle is taken right [Prop. 1.11], so the parallelogram is a rectangle
[Props. 1.29, 1.34 — `rect_of_parallelogram_right`].
-/
theorem meas_exists_tri [ElemAreaHalves P] (hUV : U ≠ V) {p q r : P} (hnc : ¬ Collinear p q r) :
    ∃ X Y : P, Meas U V ([p, q, r] : Fig P) X Y := by
  obtain ⟨g, hUg, hVg⟩ := ElemPlane.post_1 hUV
  obtain ⟨D₀, -, -, -, -, hrD₀, -, -, -⟩ := exists_perp_pair hUV hUg hVg
  obtain ⟨m, kl, ah, fe, L, M, hpar₁, hpar₂, hUm, hVm, hLkl, hMkl, hUah, hLah, hVfe, hMfe,
    hncUVM, hfig, hang⟩ := prop_I_44_exists hUV hnc hrD₀.1
  have hrMVU : IsRight M V U := isRight_flip (isRight_congr hrD₀ hncUVM hang)
  have hrect : Rect V U L M :=
    rect_of_parallelogram_right hpar₁ (parallel_symm hpar₂) hVm hUm hMkl hLkl hVfe hMfe
      hUah hLah hrMVU
  have hUL : U ≠ L := ne₂₃_of_not_collinear hrect.2.2.2.1.1
  refine ⟨U, L, hUL, [L, M, V, U], ⟨L, M, V, U, rfl, hrect.rot.rot, ?_, ?_⟩, ?_⟩
  · exact segCong_flip_left (segCong_flip_right (segCong_symm hrect.1))
  · exact segCong_flip_left (segCong_symm hrect.2.1)
  · have hrev : ([U, V, M, L] : Fig P).reverse = [L, M, V, U] := by simp
    exact figEq_symm (figEq_trans hfig (hrev ▸ figEq_reverse ([U, V, M, L] : Fig P)))

/-- **Every rectangle measures some straight-line on the base.**  A rectangle is equal to a
triangle (`exists_tri_figEq_rect`, Props. 1.34/1.38), and that triangle to a rectangle on
the base [Prop. 1.44]. -/
theorem meas_exists_rectOn [ElemAreaHalves P] (hUV : U ≠ V) {F : Fig P} {Z W Z' W' : P}
    (hF : RectOn F Z W Z' W') : ∃ X Y : P, Meas U V F X Y := by
  obtain ⟨a, b, c, d, rfl, hr, -, -⟩ := hF
  obtain ⟨p, q, r, hnc, hfe⟩ := exists_tri_figEq_rect hr
  obtain ⟨X, Y, hm⟩ := meas_exists_tri hUV hnc
  exact ⟨X, Y, meas_congr_fig hm (figEq_symm hfe)⟩

/-- The same for a square, through `rectOn_of_sqOn` (V4). -/
theorem meas_exists_sqOn [ElemAreaHalves P] (hUV : U ≠ V) {S : Fig P} {Z W : P}
    (hS : SqOn S Z W) : ∃ X Y : P, Meas U V S X Y :=
  meas_exists_rectOn hUV (rectOn_of_sqOn hS)

end Base

/-! ## §4  A cut of the base's companion straight-line is a sum of the pieces

`prop_II_1_construction` (`RectCut.lean`) is Prop. II.1 with its rectangle **supplied**:
the rectangle contained by an uncut straight-line and a cut one divides into the rectangles
contained by the uncut one and the pieces.  It is the whole of the additivity this module
needs, at any number of pieces, and it consumes the supplied figure — which is what lets
the two propositions below dissect a ∀-quantified square without transport.
-/

section Chains

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]

variable {U V : P}

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] in
/-- AUXILIARY.  The rectangle a measure names, read on any equal straight-line. -/
theorem meas_rectOn {F : Fig P} {X Y X' Y' : P} (h : Meas U V F X Y)
    (hc : SegCong X Y X' Y') : ∃ R : Fig P, RectOn R U V X' Y' ∧ FigEq R F := by
  obtain ⟨-, R, ⟨a, b, c, d, rfl, hr, hab, hbc⟩, hRF⟩ := h
  exact ⟨[a, b, c, d], ⟨a, b, c, d, rfl, hr, hab, segCong_trans' hbc hc⟩, hRF⟩

/-- **Two pieces.**  The rectangle contained by `UV` and `BC`, with `BC` cut at `c`, is the
sum of the figures measuring the two pieces. -/
theorem sumOf_of_cut₂ (hUV : U ≠ V) {B c C : P} (hcut : Btw B c C)
    {Ω F₁ F₂ : Fig P} (hΩ : RectOn Ω U V B C)
    (h₁ : Meas U V F₁ B c) (h₂ : Meas U V F₂ c C) : SumOf Ω [F₁, F₂] := by
  obtain ⟨R₁, hR₁, hR₁F⟩ := meas_rectOn h₁ (segCong_refl B c)
  obtain ⟨R₂, hR₂, hR₂F⟩ := meas_rectOn h₂ (segCong_refl c C)
  have hsum : SumOf Ω [R₁, R₂] := by
    refine prop_II_1_construction U V B C [c] hUV ⟨hcut, ne₂₃_of_btw hcut⟩ Ω hΩ [R₁, R₂] rfl ?_
    intro q hq
    simp only [cutPieces, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hR₁
    · exact hR₂
  exact sumOf_congr_parts hsum ⟨hR₁F, hR₂F, trivial⟩

/-- **Four pieces.**  The same at a straight-line cut at three points. -/
theorem sumOf_of_cut₄ (hUV : U ≠ V) {B c₁ c₂ c₃ C : P} (hcut : CutInto B C [c₁, c₂, c₃])
    {Ω F₁ F₂ F₃ F₄ : Fig P} (hΩ : RectOn Ω U V B C)
    (h₁ : Meas U V F₁ B c₁) (h₂ : Meas U V F₂ c₁ c₂)
    (h₃ : Meas U V F₃ c₂ c₃) (h₄ : Meas U V F₄ c₃ C) : SumOf Ω [F₁, F₂, F₃, F₄] := by
  obtain ⟨R₁, hR₁, hR₁F⟩ := meas_rectOn h₁ (segCong_refl B c₁)
  obtain ⟨R₂, hR₂, hR₂F⟩ := meas_rectOn h₂ (segCong_refl c₁ c₂)
  obtain ⟨R₃, hR₃, hR₃F⟩ := meas_rectOn h₃ (segCong_refl c₂ c₃)
  obtain ⟨R₄, hR₄, hR₄F⟩ := meas_rectOn h₄ (segCong_refl c₃ C)
  have hsum : SumOf Ω [R₁, R₂, R₃, R₄] := by
    refine prop_II_1_construction U V B C [c₁, c₂, c₃] hUV hcut Ω hΩ [R₁, R₂, R₃, R₄] rfl ?_
    intro q hq
    simp only [cutPieces, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hR₁
    · exact hR₂
    · exact hR₃
    · exact hR₄
  exact sumOf_congr_parts hsum ⟨hR₁F, hR₂F, hR₃F, hR₄F, trivial⟩

variable {Ob Oo : P}

omit [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] in
omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- A fold of a non-empty list runs forward along the ruler. -/
theorem rfold_btw : ∀ (xs : List P) {X Z : P}, xs ≠ [] → RFold Ob Oo X xs Z →
    Btw Oo X Z := by
  intro xs
  induction xs with
  | nil => intro X Z hne; exact absurd rfl hne
  | cons y ys ih =>
      intro X Z _ h
      obtain ⟨W, hW, hrest⟩ := h
      cases ys with
      | nil => exact hrest.2 ▸ hW.2.2.1
      | cons y' ys' => exact btw_outer hW.2.2.1 (ih (by simp) hrest)

/-- **A sum of two magnitudes is measured by the rectangle on the sum.** -/
theorem meas_of_sumOf₂ (hUV : U ≠ V) {x₁ x₂ Z : P} (hs : RSum Ob Oo [x₁, x₂] Z)
    {F F₁ F₂ : Fig P} (h₁ : Meas U V F₁ Oo x₁) (h₂ : Meas U V F₂ Oo x₂)
    (hF : SumOf F [F₁, F₂]) : Meas U V F Oo Z := by
  obtain ⟨W, hW, hWb, rfl⟩ := hs
  have hOoZ : Oo ≠ Z := ne₁₃_of_btw hW.2.2.1
  obtain ⟨Ω, hΩ⟩ := exists_rectOn hUV hOoZ
  have hsum : SumOf Ω [F₁, F₂] :=
    sumOf_of_cut₂ hUV hW.2.2.1 hΩ h₁
      (meas_congr_seg h₂ (segCong_symm hW.2.2.2) (ne₂₃_of_btw hW.2.2.1))
  exact meas_congr_fig (meas_of_rectOn hΩ hOoZ) (figEq_of_sumOf_sumOf hsum hF)

/-- **A sum of four magnitudes is measured by the rectangle on the sum.** -/
theorem meas_of_sumOf₄ (hUV : U ≠ V) {x₁ x₂ x₃ x₄ Z : P}
    (hs : RSum Ob Oo [x₁, x₂, x₃, x₄] Z)
    {F F₁ F₂ F₃ F₄ : Fig P} (h₁ : Meas U V F₁ Oo x₁) (h₂ : Meas U V F₂ Oo x₂)
    (h₃ : Meas U V F₃ Oo x₃) (h₄ : Meas U V F₄ Oo x₄)
    (hF : SumOf F [F₁, F₂, F₃, F₄]) : Meas U V F Oo Z := by
  obtain ⟨W₂, hW₂, W₃, hW₃, W₄, hW₄, -, rfl⟩ := hs
  have b₁ : Btw Oo x₁ W₂ := hW₂.2.2.1
  have b₂ : Btw Oo W₂ W₃ := hW₃.2.2.1
  have b₃ : Btw Oo W₃ Z := hW₄.2.2.1
  have b₂₄ : Btw Oo W₂ Z := btw_outer b₂ b₃
  have b₁₄ : Btw Oo x₁ Z := btw_outer b₁ b₂₄
  have hOoZ : Oo ≠ Z := ne₁₃_of_btw b₁₄
  obtain ⟨Ω, hΩ⟩ := exists_rectOn hUV hOoZ
  have hcut : CutInto Oo Z [x₁, W₂, W₃] :=
    ⟨b₁₄, btw_inner b₁ b₂₄, btw_inner b₂ b₃, ne₂₃_of_btw b₃⟩
  have hsum : SumOf Ω [F₁, F₂, F₃, F₄] :=
    sumOf_of_cut₄ hUV hcut hΩ h₁
      (meas_congr_seg h₂ (segCong_symm hW₂.2.2.2) (ne₂₃_of_btw b₁))
      (meas_congr_seg h₃ (segCong_symm hW₃.2.2.2) (ne₂₃_of_btw b₂))
      (meas_congr_seg h₄ (segCong_symm hW₄.2.2.2) (ne₂₃_of_btw b₃))
  exact meas_congr_fig (meas_of_rectOn hΩ hOoZ) (figEq_of_sumOf_sumOf hsum hF)

/-- **The ruler point of a figure** — its measure, laid off from the ruler's origin. -/
theorem mr_exists [ElemAreaHalves P] (hray : Btw Ob Oo Of) (hUV : U ≠ V)
    {F : Fig P} {Z W Z' W' : P} (hF : RectOn F Z W Z' W') :
    ∃ x : P, Btw Ob Oo x ∧ Meas U V F Oo x := by
  obtain ⟨X, Y, hm⟩ := meas_exists_rectOn hUV hF
  obtain ⟨x, hx⟩ := rlen_exists hray hm.1
  exact ⟨x, hx.1, meas_congr_seg hm (segCong_symm hx.2) (Ne.symm (rpt_ne hx.1))⟩

end Chains

/-! ## §5  Prop. 1.47 on the **supplied** square

`exists_sqOn_dissect_of_isRight` (`DoubleSquare.lean`) produces *a* square on the
hypotenuse carrying Prop. 1.47's dissection — Euclid's own drawn one.  Book II's
propositions quantify over **every** square on the hypotenuse (idiom rule 1), and a square
merely *equal* to a dissected one is not dissected: that is `TransportConvex`, refuted at
`[ElemArea]` (`DissectTransport.lean`).  `ii4_cells_of_sqOn` (`RectGrid.lean`) solves the
same problem for II.4 by laying the cut off on the supplied square's own side [Prop. 1.3];
Prop. 1.47 cannot be treated that way directly, because its chord's foot is the foot of the
perpendicular and the drawn pieces are never exhibited as rectangles.

The measure supplies the missing point.  The two leg-squares measure two straight-lines on
the base `BC`; their sum measures a straight-line equal to `BC` itself, **because** the
drawn square is a square on `BC` and the measure is unique; so the sum's own division point
transfers into `BC` [Prop. 1.3], and cutting the supplied square there gives two rectangles
contained by `BC` and the two pieces — which are the two leg-squares.  No dissection is
carried across `FigEq` at any step: every dissection below is of a figure cut by a chord of
its own.
-/

section Pythagoras

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaHalves P] [ElemAreaCN5 P]

/--
**Prop. 1.47, on the square the caller supplies.**  For a triangle right-angled at `A`,
*every* figure which is the square on `BC` divides into two parts equal, in order, to the
caller's designated squares on `AC` and on `AB`.
-/
theorem i47_sumOf_of_sqOn {A B C : P} (hnc : ¬ Collinear A B C) (hright : IsRight B A C)
    {S Sb Sc : Fig P} (hS : SqOn S B C) (hSb : SqOn Sb A B) (hSc : SqOn Sc A C) :
    SumOf S [Sc, Sb] := by
  have hBC : B ≠ C := ne₂₃_of_not_collinear hnc
  -- the ruler: the production of `BC` beyond `C`
  obtain ⟨Of, hray⟩ := ElemPlane.btw_extend hBC
  -- the two leg-squares measure two straight-lines on the base `BC`  [Prop. 1.44]
  obtain ⟨xc, hxc, hmc⟩ := mr_exists hray hBC (rectOn_of_sqOn hSc)
  obtain ⟨xb, hxb, hmb⟩ := mr_exists hray hBC (rectOn_of_sqOn hSb)
  obtain ⟨Z, hZ⟩ := radd_exists hxc hxb
  have hrsum : RSum B C [xc, xb] Z := ⟨Z, hZ, radd_rpt hZ, rfl⟩
  -- Euclid's own square on `BC`, with his dissection  [Prop. 1.47]
  obtain ⟨Z₀, hZ₀sq, hZ₀sum⟩ := exists_sqOn_sumOf_of_isRight hnc hright hSb hSc
  have hmZ₀ : Meas B C Z₀ C Z := meas_of_sumOf₂ hBC hrsum hmc hmb hZ₀sum
  have hmS : Meas B C S B C := meas_of_rectOn (rectOn_of_sqOn hS) hBC
  -- so the sum measures `BC` itself, and its division point transfers into `BC`
  have hCZBC : SegCong C Z B C :=
    meas_unique hmZ₀ hmS (figEq_sqOn hZ₀sq hS (segCong_refl B C))
  obtain ⟨L, hBLC, hCxcBL⟩ := exists_part_of_segCong hBC hZ.2.2.1 hCZBC
  have hxcZLC : SegCong xc Z L C :=
    ElemPlane.cn3_seg hZ.2.2.1 hBLC hCxcBL hCZBC
  refine sumOf_of_cut₂ hBC hBLC (rectOn_of_sqOn hS) ?_ ?_
  · exact meas_congr_seg hmc hCxcBL (ne₁₂_of_btw hBLC)
  · exact meas_congr_seg hmb
      (segCong_trans' (segCong_symm hZ.2.2.2) hxcZLC) (ne₂₃_of_btw hBLC)

end Pythagoras

/-! ## §6  Audit — every declaration closes over the allowed axiom closure, no `sorryAx` -/

section Audit

/-- info: 'Elements.BookII.seg_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seg_swap

/-- info: 'Elements.BookII.radd_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms radd_comm

/-- info: 'Elements.BookII.radd_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms radd_swap

/-- info: 'Elements.BookII.rsum_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsum_swap

/-- info: 'Elements.BookII.rsum_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsum_expand

/-- info: 'Elements.BookII.meas_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms meas_unique

/-- info: 'Elements.BookII.meas_exists_rectOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms meas_exists_rectOn

/-- info: 'Elements.BookII.sumOf_of_cut₄' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumOf_of_cut₄

/-- info: 'Elements.BookII.meas_of_sumOf₄' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms meas_of_sumOf₄

/-- info: 'Elements.BookII.i47_sumOf_of_sqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i47_sumOf_of_sqOn

end Audit

end BookII

end Elements
