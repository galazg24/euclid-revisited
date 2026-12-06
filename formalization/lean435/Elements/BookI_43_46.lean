module

public import Elements.BookI_42_45

@[expose] public section


/-!
# Book I, Proposition 1.46 — the square on a given straight-line

Stage E23.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

## What is here

* **Prop. 1.46** — `prop_I_46`, **PROVED, and as a genuine existence theorem**: for any two
  distinct points `A`, `B` there are points `E`, `D` with `Square A B E D`.  Nothing about
  the figure is assumed; the square is *constructed*, and the construction is discharged
  down to the postulates and the one remaining permanent named hypothesis, `sss` (`sss` and
  `bis`, until stage V4's WS-E2 discharged `EquidistOffLineHyp`).
* `prop_I_46_side` — the same square **on a prescribed side**: given any `Q` off the base
  line, the square can be described with both its far vertices separated from `Q` by that
  line.  This is the form Prop. 1.47 needs (its three squares stand outside the triangle),
  and Euclid reads the side clause off his diagram without stating it.
* One auxiliary the base lacked: `isRight_congr` — **any** angle equal to a right angle is
  right.  `Elements/BookI_48.lean` has `isRight_of_angCong`, which is the same statement
  restricted to two angles sharing a vertex and an arm; the square needs the unrestricted
  form, since its right angles at different vertices are compared.  Proved from
  `supplements_cong` (the working content of Prop. 1.13); nothing is assumed.  The other two
  right-angle moves used here, `isRight_flip` and `isRight_supp`, were already in
  `Elements/BookI_30_34.lean`.
* **Props. 1.43, 1.44, 1.45** — **not in this file**, which is stage E23; none of the three
  is stated or assumed here.  The
  obstruction is not mine and not new: it is `no_edge_to_edge_chord_of_triangle` of
  `Elements/BookI_42_45.lean`, which I re-checked independently and confirm — and which
  **still stands**.  What does not follow from it is that the propositions are unreachable:
  stage E28 proved I.43 and I.44 (`prop_I_43` — since WS-B4 renamed `prop_I_43_of_medians` and
  moved to `Elements/BookI_38_median.lean` — and `prop_I_44`, `Elements/BookI_43_44.lean`) by a
  route that
  never draws the edge-to-edge chord, and I.45 for a convex quadrilateral is
  `prop_I_45` (`Elements/BookI_43_45.lean`).  See "Why 1.43 does not go through" below for the argument
  about *Euclid's* route, which is the part that survives.

## The headline about Prop. 1.47

`prop_I_47` (`Elements/BookI_46_48.lean`) does **not** construct its squares and does not
obtain them from any hypothesis standing in for Prop. 1.46.  It takes the entire Euclidean
diagram as an argument list: the three squares are supplied as `Square`-predicates on points
that are themselves supplied, together with the lines carrying their sides, the perpendicular
`AL` and every betweenness fact of the figure.  So Pythagoras there is a **conditional**
statement — "if the figure exists, the dissection holds" — and until now nothing in the
repository said any such figure exists.  `prop_I_46` supplies exactly the missing half for
one square: given a side, the square on it exists.

> **SUPERSEDED as to the last clause — and this is the correction that matters.**  "Nothing
> in the repository says any such figure exists" was true at stage E23 and is **false now**.
> `prop_I_47_full` (`Elements/BookI_47_assembly.lean`, stage E27) states Pythagoras
> unconditionally: from `¬ Collinear A B C` and `IsRight B A C` alone it produces all eight
> further points, the three squares, the foot and every betweenness fact, and concludes the
> dissection.  The programme sketched in the next paragraph is what was carried out — three
> applications of `prop_I_46_side`, plus the perpendicular and the order facts — so the
> paragraph is a correct plan and no longer a description of an outstanding debt.
> `prop_I_47` itself remains conditional, and that is a *selection* question (audit item
> A-P1-05), not a gap.

I have **not** touched that file.  But `prop_I_46_side` is stated in the shape `prop_I_47`
would need to become unconditional in its squares: it produces the square on `AB` lying away
from any prescribed point `Q`, which for a triangle `ABC` is the square on `AB` outside the
triangle.  Three applications of it, one per side, would replace `prop_I_47`'s nine square
hypotheses by an existence claim.  What that rewrite still owes, and what this stage does not
supply, is the *rest* of `prop_I_47`'s diagram — the perpendicular `AL` and its foot, and the
betweenness facts tying the squares' vertices to it; those are separate obligations, not
consequences of Prop. 1.46.

## The construction, and where it departs from Euclid

Euclid I.46: erect `AC ⊥ AB`, cut off `AD ≅ AB`, draw `DE ∥ AB` and `BE ∥ AD`, and take `E`
to be their meet.  That last step is one Euclid leaves tacit.  (Earlier stages called it "a
Post.-5 obligation this repository does not discharge".  **Not so**: stage E25 derived the
meet from Def. 1.23 alone — `lines_meet_of_not_parallel`,
`lines_meet_of_not_parallel` (now `Elements/Meet.lean`).  The construction below still
avoids the meet, and is not
weakened by that; only the stated reason was wrong.)

**So the meet is not used.**  Instead: after `AD ≅ AB` is cut off on the perpendicular
[Props. 1.11, 1.3] and the parallel `m` to `AB` through `D` is drawn [Prop. 1.31], the fourth
vertex `E` is *cut off along `m`*, at distance `AB` from `D` and on the side of the diagonal
`BD` away from `A` — a segment transfer, not an intersection.  Then `AB` and `DE` are equal
and parallel, so `AD` and `BE` are equal and parallel [**Prop. 1.33**], which is the
parallelogram Euclid's meet was supposed to produce.  The remaining three right angles come
from one application of Prop. 1.29 (through an explicit `TransConfig`) and two of Prop. 1.34
— the second with the parallelogram relabelled, so that the *other* pair of opposite angles
is the one Prop. 1.34 returns.

This is a **strengthening** relative to the diagram-given discipline of `prop_I_41`,
`prop_I_42` and `prop_I_47`, not a narrowing: no part of the figure is hypothesised.  Nor is
any generality lost at the one case-split (which of the two points of `m` at distance `AB`
from `D` is the vertex): the choice is forced, being the one on the far side of the diagonal
`BD`, and both perpendicular directions at `A` remain available — that is what
`prop_I_46_side` exploits.

## Why 1.43 does not go through, and 1.44, 1.45 with it

Euclid's I.43 subtracts the two triangles about the diagonal from the two halves of the
parallelogram.  Rendered as dissections, each subtraction needs the triangle `ABC` divided by
a chord running from an interior point of one side to an interior point of an *adjacent*
side.  `CutChain` (`Elements/Axioms.lean`) can name an interior-to-interior chord only
through a boundary listing of length at least four, and a triangle's is three; the two edges
being adjacent, their common vertex would have to be listed twice.  That is
`no_edge_to_edge_chord_of_triangle`, proved one file earlier, and I confirm it: I looked for
a route around it through the *parallelogram* level — the whole parallelogram does dissect
into the four small parallelograms, by three applications of `dissect_parallelogram_chord` —
but the subtraction Euclid performs is between the two triangular halves, and no regrouping
of the four parallelograms reproduces it without the blocked chord.  Fixing this is a change
to `Cut` in `Elements/Axioms.lean` (item L1 of `docs/PLAN-AREA.md` §6.1), which this stage
does not own.  Props. 1.44 and 1.45 consume 1.43 and were left out with it *at this stage*;
1.44 is also the one place in Book I besides 1.29 where Euclid himself cites Post. 5.
(**Superseded**: stage E28 obtained I.43 and I.44 without touching `Cut`, by subtracting along
the other diagonal on cevians alone — `prop_I_44` (`Elements/BookI_43_44.lean`) and stage
E28's I.43, since WS-B4 the canonical `Elements.prop_I_43`
(`Elements/BookI_38_median.lean`).  Item L1 is
still open, and is still what I.45 for an *arbitrary* rectilinear figure needs.)

## Post. 5 and named hypotheses

`prop_I_46` carries `[ElemParallel P]`, inherited from Props. 1.29/1.33/1.34 — the parallel
theory, not from a meet of its own.  It threads `SSSHyp` (Prop. 1.8, permanent per
`docs/REPORT-E18.md`), already carried by Props. 1.11, 1.31, 1.33 and 1.34.  It threaded
`EquidistOffLineHyp` beside it until stage V4, when WS-E2 discharged that one in place.
**No new hypothesis is introduced, and no axiom.**
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## One auxiliary about right angles

`IsRight` is Def. 1.10 in its `∃`-form: `∠ABC` is right when some production of `AB` beyond
`B` makes the two adjacent angles equal.  The base can move that property across an angle
congruence only when the two angles share a vertex and an arm (`isRight_of_angCong`,
`Elements/BookI_48.lean`); the square needs it across different vertices. -/

/--
AUXILIARY.  **An angle equal to a right angle is right.**

Euclid uses this constantly and never states it (it is the reading of Post. 4 under which
"right angle" is a property of the angle and not of the diagram).  Proof: produce `de` beyond
`e` to `Z`; the supplements of equal angles are equal [Prop. 1.13], so `∠feZ ≅ ∠cbX`, and
chaining, `∠def ≅ ∠Zef` — which is Def. 1.10 for `∠def`.
-/
theorem isRight_congr [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] {a b c d e f : P}
    (h : IsRight a b c) (hnc : ¬ Collinear d e f) (hc : AngCong d e f a b c) :
    IsRight d e f := by
  obtain ⟨hnc', X, hbtw, hcong⟩ := h
  obtain ⟨Z, hZ⟩ := ElemPlane.btw_extend (ne₁₂_of_not_collinear hnc)
  have hsupp : AngCong c b X f e Z :=
    supplements_cong hbtw hZ hnc' hnc (angCong_symm hc)
  refine ⟨hnc, Z, hZ, ?_⟩
  exact angCong_trans' hc
    (angCong_trans' hcong
      (angCong_trans' (ElemPlane.angCong_rev X b c)
        (angCong_trans' hsupp (ElemPlane.angCong_rev f e Z))))

/-! ## Proposition 1.46 -/

/--
AUXILIARY, and the working half of Prop. 1.46 — **the square, once the right angle and the
equal side are in hand.**

`AB` lies on `g`, `D` is off `g`, the angle `∠DAB` is right and `AD ≅ AB`.  Then there is a
fourth point `E` with `A B E D` a square, and `E` on the same side of `g` as `D`.

Separated out from `prop_I_46` for one reason: the side clause.  `prop_I_47` needs squares
standing on prescribed sides of their bases, and this lemma says the square is on whichever
side `D` was chosen; `prop_I_46_side` below then chooses `D`.

Euclid's meet of the two parallels is **not** used (the file header argues why, and what
replaces it): `E` is cut off along the parallel to `AB` through `D`, at distance `AB`, on
the far side of the diagonal `BD` from `A`; then `AB`, `DE` being equal and parallel makes
`AD`, `BE` equal and parallel [Prop. 1.33].  The three remaining right angles come from one
application of Prop. 1.29 and two of Prop. 1.34, the second with the parallelogram
relabelled so that Prop. 1.34 returns the *other* pair of opposite angles.
-/
theorem square_of_right_isosceles [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {g : Line P} {A B D : P} (hAB : A ≠ B) (hAg : On A g) (hBg : On B g)
    (hDg : ¬ On D g) (hrDAB : IsRight D A B) (hADAB : SegCong A D A B) :
    ∃ E : P, Square A B E D ∧ SameSide g D E := by
  have hDA : D ≠ A := fun he => hDg (by rw [he]; exact hAg)
  obtain ⟨k, hDk, hAk⟩ := ElemPlane.post_1 hDA
  have hrBAD : IsRight B A D := isRight_flip hrDAB
  -- the parallel to `AB` through `D`  [Prop. 1.31]
  obtain ⟨m, hDm, hmg⟩ := prop_I_31 hDg
  have hgm : Parallel g m := parallel_symm hmg
  have hBm : ¬ On B m := fun hx => hgm.2 ⟨B, hBg, hx⟩
  have hAm : ¬ On A m := fun hx => hgm.2 ⟨A, hAg, hx⟩
  -- a second point of `m`, to have a ray to transfer along
  obtain ⟨X₁, X₂, hX12, hX1m, hX2m⟩ := ElemPlane.line_two_points (P := P) m
  obtain ⟨X, hXm, hXD⟩ : ∃ X : P, On X m ∧ X ≠ D := by
    by_cases h : X₁ = D
    · exact ⟨X₂, hX2m, fun he => hX12 (h.trans he.symm)⟩
    · exact ⟨X₁, hX1m, h⟩
  -- the diagonal `BD`
  have hBD : B ≠ D := fun he => hDg (by rw [← he]; exact hBg)
  obtain ⟨n, hBn, hDn⟩ := ElemPlane.post_1 hBD
  have hAn : ¬ On A n := by
    intro hAn
    have hng : n = g := ElemPlane.line_unique hAB hAn hBn hAg hBg
    exact hDg (by rw [← hng]; exact hDn)
  have hmn : m ≠ n := fun he => hBm (by rw [he]; exact hBn)
  have hoff : ∀ Y : P, On Y m → Y ≠ D → ¬ On Y n := fun Y hYm hYD hYn =>
    hmn (ElemPlane.line_unique hYD hYm hDm hYn hDn)
  -- the fourth vertex: on `m`, at distance `AB` from `D`, beyond the diagonal from `A`
  obtain ⟨E, hEm, hED, hDEAB, hsepAE⟩ :
      ∃ E : P, On E m ∧ E ≠ D ∧ SegCong D E A B ∧ Sep n A E := by
    obtain ⟨E₀, hE₀ray, hE₀D, hE₀c⟩ := segment_transfer (Ne.symm' hXD) hAB
    have hE₀m : On E₀ m := on_of_onRay hE₀ray (Ne.symm' hXD) hDm hXm
    rcases sameSide_or_sep hAn (hoff E₀ hE₀m hE₀D) with hs | hsep
    · -- `E₀` fell on `A`'s side: take the point of `m` on the other side of `D` instead
      obtain ⟨Y, hY⟩ := ElemPlane.btw_extend hE₀D
      have hYm : On Y m := on₃_of_btw hY hE₀m hDm
      have hDY : D ≠ Y := ne₂₃_of_btw hY
      obtain ⟨E, hEray, hED, hEc⟩ := segment_transfer hDY hAB
      have hEm : On E m := on_of_onRay hEray hDY hDm hYm
      have hEn : ¬ On E n := hoff E hEm hED
      have hYn : ¬ On Y n := hoff Y hYm (Ne.symm' hDY)
      have hsepE₀Y : Sep n E₀ Y := sep_of_btw hDn (hoff E₀ hE₀m hE₀D) hYn hY
      have hsameEY : SameSide n E Y := sameSide_of_onRay hDn hEray hED hYn hEn
      have h₁ : Sep n E₀ E := sep_of_sep_of_sameSide hsepE₀Y (sameSide_symm hsameEY)
      exact ⟨E, hEm, hED, hEc,
        sep_symm (sep_of_sep_of_sameSide (sep_symm h₁) (sameSide_symm hs))⟩
    · exact ⟨E₀, hE₀m, hE₀D, hE₀c, hsep⟩
  have hEg : ¬ On E g := fun hx => hgm.2 ⟨E, hx, hEm⟩
  have hBE : B ≠ E := fun he => hEg (by rw [← he]; exact hBg)
  obtain ⟨l, hBl, hEl⟩ := ElemPlane.post_1 hBE
  -- `AD` and `BE` are equal and parallel, `AB` and `DE` being so  [Prop. 1.33]
  obtain ⟨hADBE, hparkl⟩ :=
    prop_I_33 hgm hAg hBg hDm hEm hBn hDn hAk hDk hBl hEl
      (segCong_symm hDEAB) hsepAE
  -- ---------------------------------------------------------------- the four sides
  have hABBE : SegCong A B B E := segCong_trans' (segCong_symm hADAB) hADBE
  have hABED : SegCong A B E D := segCong_flip_right (segCong_symm hDEAB)
  have hBEED : SegCong B E E D :=
    segCong_trans' (segCong_symm hADBE) (segCong_trans' hADAB hABED)
  have hEDDA : SegCong E D D A :=
    segCong_flip_right (segCong_trans' (segCong_symm hABED) (segCong_symm hADAB))
  -- ---------------------------------------------------------------- the angle at `B`
  -- the transversal `AB` across the parallels `AD`, `BE`  [Prop. 1.29]
  obtain ⟨D₂, hD₂⟩ := ElemPlane.btw_extend hDA
  obtain ⟨E₂, hE₂⟩ := ElemPlane.btw_extend (Ne.symm' hBE)
  obtain ⟨A₀, hA₀⟩ := ElemPlane.btw_extend (Ne.symm' hAB)
  have hD₂k : On D₂ k := on₃_of_btw hD₂ hDk hAk
  have hE₂l : On E₂ l := on₃_of_btw hE₂ hEl hBl
  have hBk : ¬ On B k := fun hBk => hDg (by
    rw [← ElemPlane.line_unique hAB hAk hBk hAg hBg]; exact hDk)
  have hAl : ¬ On A l := fun hAl => hparkl.2 ⟨A, hAk, hAl⟩
  have hcfg : TransConfig k l g D₂ A D E₂ B E :=
    { gne := hparkl.1
      Gg := hAk, Gi := hAg, Hh := hBl, Hi := hBg
      Hg := hBk, Gh := hAl
      Ag := hD₂k, Bg := hDk, AGB := ElemPlane.btw_symm hD₂
      Ch := hE₂l, Dh := hEl, CHD := ElemPlane.btw_symm hE₂
      BD := sameSide_of_parallel hgm hDm hEm }
  obtain ⟨halt, -, -⟩ := prop_I_29 hcfg hparkl (ElemPlane.btw_symm hA₀)
  have hncABE : ¬ Collinear A B E := not_collinear_of_off_line hAB hAg hBg hEg
  have hrABE : IsRight A B E :=
    isRight_congr (isRight_supp hrDAB hD₂) hncABE (angCong_symm halt)
  -- ---------------------------------------------------------------- the angle at `E`
  -- opposite angles of the parallelogram, across the diagonal `BD`  [Prop. 1.34]
  obtain ⟨-, -, hopp₁, -⟩ :=
    prop_I_34 hgm hparkl hAg hBg hDm hEm hAk hDk hBl hEl hBn hDn
  have hncDEB : ¬ Collinear D E B :=
    not_collinear_of_off_line (Ne.symm' hED) hDm hEm hBm
  have hrBED : IsRight B E D :=
    isRight_flip (isRight_congr hrBAD hncDEB (angCong_symm hopp₁))
  -- ---------------------------------------------------------------- the angle at `D`
  -- the same, with the parallelogram relabelled: the other diagonal, the other pair
  have hAE : A ≠ E := fun he => hAm (by rw [he]; exact hEm)
  obtain ⟨p, hAp, hEp⟩ := ElemPlane.post_1 hAE
  obtain ⟨-, -, hopp₂, -⟩ :=
    prop_I_34 hgm (parallel_symm hparkl) hBg hAg hEm hDm hBl hEl hAk hDk hAp hEp
  have hncEDA : ¬ Collinear E D A := not_collinear_of_off_line hED hEm hDm hAm
  have hrEDA : IsRight E D A := isRight_congr hrABE hncEDA (angCong_symm hopp₂)
  exact ⟨E, ⟨hABBE, hBEED, hEDDA, hrDAB, hrABE, hrBED, hrEDA⟩,
    sameSide_of_parallel hgm hDm hEm⟩

/--
AUXILIARY.  **The perpendicular foot pair.**  At `A` on `g`, and for a given `B ≠ A` on `g`,
there are two points `D`, `D'` off `g`, one on each side, with `∠DAB` and `∠D'AB` right and
`AD ≅ AD' ≅ AB`.  These are the two candidate fourth-from-`B` vertices of a square on `AB`;
`prop_I_46` takes either, `prop_I_46_side` picks by side.

Props. 1.11 (the perpendicular) and 1.3 (cutting off `AD ≅ AB`), plus Post. 2 to produce the
perpendicular through `A` and a second transfer on the produced part.
-/
theorem exists_perp_pair [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {g : Line P} {A B : P}
    (hAB : A ≠ B) (hAg : On A g) (hBg : On B g) :
    ∃ D D' : P, ¬ On D g ∧ ¬ On D' g ∧ Sep g D D' ∧
      IsRight D A B ∧ IsRight D' A B ∧ SegCong A D A B ∧ SegCong A D' A B := by
  -- the perpendicular at `A`  [Prop. 1.11]
  obtain ⟨F, hrF⟩ := prop_I_11 (Ne.symm' hAB) hBg hAg
  have hFg : ¬ On F g := fun hF => hrF.1 ⟨g, hBg, hAg, hF⟩
  have hAF : A ≠ F := fun he => hFg (by rw [← he]; exact hAg)
  obtain ⟨k, hAk, hFk⟩ := ElemPlane.post_1 hAF
  have hkg : ∀ Y : P, On Y k → Y ≠ A → ¬ On Y g := fun Y hYk hYA hYg =>
    hFg (by rw [← ElemPlane.line_unique hYA hYk hAk hYg hAg]; exact hFk)
  -- the two cut-offs, one on each ray of the perpendicular  [Prop. 1.3, twice]
  obtain ⟨D, hDray, hDA, hADAB⟩ := segment_transfer hAF hAB
  obtain ⟨F', hFAF'⟩ := ElemPlane.btw_extend (Ne.symm' hAF)
  have hAF' : A ≠ F' := ne₂₃_of_btw hFAF'
  obtain ⟨D', hD'ray, hD'A, hAD'AB⟩ := segment_transfer hAF' hAB
  have hDk : On D k := on_of_onRay hDray hAF hAk hFk
  have hF'k : On F' k := on₃_of_btw hFAF' hFk hAk
  have hD'k : On D' k := on_of_onRay hD'ray hAF' hAk hF'k
  have hDg : ¬ On D g := hkg D hDk hDA
  have hD'g : ¬ On D' g := hkg D' hD'k hD'A
  -- `D` and `D'` straddle `A`, so `g` separates them
  have hFAD' : Btw F A D' := btw_of_onRay_extend hFAF' hD'ray hD'A
  have hDAD' : Btw D' A D :=
    btw_of_onRay_extend (ElemPlane.btw_symm hFAD') hDray hDA
  -- the right angle at `A`, on the arm `AD`  [arm-invariance on Prop. 1.11's `∠BAF`]
  have hncBAD : ¬ Collinear B A D := not_collinear_of_off_line (Ne.symm' hAB) hBg hAg hDg
  have harm : AngCong F A B D A B := ElemAngleArm.arm hDray hDA
  have hrBAD : IsRight B A D :=
    isRight_congr hrF hncBAD (angCong_flip_right (angCong_flip_left (angCong_symm harm)))
  have hrDAB : IsRight D A B := isRight_flip hrBAD
  exact ⟨D, D', hDg, hD'g, sep_symm (sep_of_btw hAg hD'g hDg hDAD'),
    hrDAB, isRight_supp hrDAB (ElemPlane.btw_symm hDAD'), hADAB, hAD'AB⟩

/--
**Proposition 1.46.**

> "To describe a square on a given straight-line."

Given two distinct points `A`, `B`, there are points `E`, `D` such that `A B E D` is a
square in the sense of Def. 1.22 (`Square`, `Elements/BookI_46_48.lean`): the four sides are
equal — beginning with the given `AB` — and the four angles are right.

**This is an existence theorem: no part of the figure is assumed.**  Euclid's construction is
followed except at his one tacit step, the meet of the two drawn parallels, which this file
does not use (it is *derivable* — `lines_meet_of_not_parallel`,
`lines_meet_of_not_parallel` (now `Elements/Meet.lean`), stage E25 — and the earlier
description of it as an
undischarged Post.-5 obligation was wrong); `square_of_right_isosceles` above
replaces it by a segment transfer along the parallel, and the file header argues the
substitution in full.

`prop_I_46_side` below is the same square with its side prescribed.

Consumes Props. 1.11, 1.3, 1.31, 1.29, 1.33, 1.34, and the named hypothesis `sss`
that all of those already carry (`sss` and `bis`, until stage V4's WS-E2).  `[ElemParallel P]` is inherited from the parallel theory
(Prop. 1.29), not used for a meet.
-/
theorem prop_I_46 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {A B : P} (hAB : A ≠ B) :
    ∃ E D : P, Square A B E D := by
  obtain ⟨g, hAg, hBg⟩ := ElemPlane.post_1 hAB
  obtain ⟨D, -, hDg, -, -, hrDAB, -, hADAB, -⟩ := exists_perp_pair hAB hAg hBg
  obtain ⟨E, hsq, -⟩ := square_of_right_isosceles hAB hAg hBg hDg hrDAB hADAB
  exact ⟨E, D, hsq⟩

/--
**Proposition 1.46, with the side prescribed** — a corollary, not a separate proposition.

Given `AB` on `g` and any point `Q` off `g`, the square on `AB` can be described *on the far
side of `g` from `Q`*: both its other two vertices are separated from `Q` by `g`.

This is the form Euclid actually uses at Prop. 1.47, where each square must stand outside the
triangle, i.e. away from the opposite vertex.  He never states the side clause; it is read
off the diagram.  Here it comes from `exists_perp_pair` — the perpendicular at `A` meets both
sides of `g` — plus the fact that a square lies wholly on the side of its base that its
fourth vertex is on (`square_of_right_isosceles`'s `SameSide` clause).
-/
theorem prop_I_46_side [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {g : Line P} {A B Q : P} (hAB : A ≠ B) (hAg : On A g) (hBg : On B g)
    (hQg : ¬ On Q g) :
    ∃ E D : P, Square A B E D ∧ Sep g Q D ∧ Sep g Q E := by
  obtain ⟨D, D', hDg, hD'g, hsepDD', hrDAB, hrD'AB, hADAB, hAD'AB⟩ :=
    exists_perp_pair hAB hAg hBg
  -- take whichever of the two perpendicular cut-offs is on the far side from `Q`
  obtain ⟨D₀, hD₀g, hrD₀, hAD₀, hsepQD₀⟩ :
      ∃ D₀ : P, ¬ On D₀ g ∧ IsRight D₀ A B ∧ SegCong A D₀ A B ∧ Sep g Q D₀ := by
    rcases sameSide_or_sep hQg hDg with hs | hsep
    · exact ⟨D', hD'g, hrD'AB, hAD'AB,
        sep_symm (sep_of_sep_of_sameSide (sep_symm hsepDD') (sameSide_symm hs))⟩
    · exact ⟨D, hDg, hrDAB, hADAB, hsep⟩
  obtain ⟨E, hsq, hside⟩ :=
    square_of_right_isosceles hAB hAg hBg hD₀g hrD₀ hAD₀
  exact ⟨E, D₀, hsq, hsepQD₀, sep_of_sep_of_sameSide hsepQD₀ hside⟩

/-! ## Audit -/

/-- info: 'Elements.isRight_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isRight_congr

/-- info: 'Elements.prop_I_46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_46

/-- info: 'Elements.prop_I_46_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_46_side

end Elements
