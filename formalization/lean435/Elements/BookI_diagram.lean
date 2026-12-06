module

public import Elements.BookI_47_full

@[expose] public section


/-!
# The diagram of Prop. 1.47, constructed

Stage E27.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

## What this file closes

`prop_I_47` (`Elements/BookI_46_48.lean`) takes Euclid's whole figure as hypotheses.
`Elements/BookI_47_full.lean` (stage E25) derived the three squares and the two straight-lines
of Prop. 1.14 from "`ABC` is a triangle right-angled at `A`", and named three groups of facts
it could not derive.  **All three are derived here.**

1. **The eight parallelisms** (§2).  Six of them say that opposite sides of a square are
   parallel; each is one application of Prop. 1.28 through an explicitly built `TransConfig`,
   and the machine that builds it is `square_side_parallel`.  `square_parallels` then gets
   *both* pairs of a square from one same-side datum — the second pair's same-side datum being
   read off the first pair's parallelism.  The remaining two carry the straight-line `AL`, and
   come from Props. 1.31 and 1.30.

2. **The foot of the perpendicular falls between `B` and `C`** (§3).  Prop. 1.12 drops the
   perpendicular from `A` to `BC` and puts the foot *on the line*; `perp_foot_between` puts it
   between `B` and `C`.  The argument is Euclid's own materials: both base angles of a triangle
   right-angled at `A` are less than a right angle [Prop. 1.17], and each of the three excluded
   positions of the foot makes one of them at least a right angle — at `B` or at `C` outright,
   and beyond `B` or beyond `C` by the exterior-angle theorem [Prop. 1.16], the right angle at
   the foot being *exterior* to the triangle cut off.  Four positions, three refuted.

3. **The order fact on the parallelogram completion** (§4), and this is the headline.

## §4, stated plainly: the order fact is a THEOREM, not axiom debt

`prop_I_41` (and `prop_I_37` under it, and `prop_I_47` above it) assumes `Btw E D F`: the
completion point `F` of the second parallelogram falls *beyond* `D` on the upper parallel,
not between `E` and `D`.  Stage E25 recorded this as "a fact about a translation, and there
is no translation", i.e. as genuine axiom debt, and four stages before it called the
completion point a Post.-5 obligation.

**Both readings are wrong, and `parallelogram_completion_order` proves it.**  The point is
that `prop_I_41` does not merely assume that `F` exists: it assumes `Parallel p₂ q₂`, that
`DB` and `FC` are parallel.  That pins `F` — the parallel to `DB` through `C` is unique, and
it meets the upper parallel once — so the order of `E`, `D`, `F` is *determined* by the rest
of the figure and cannot need a new principle.  Recovering it needs no translation, no
metric, and no new axiom: **Pasch, twice, and the two-sides field.**  The proof is

* `AC` cuts the side `ED` of the triangle `EDB` at `A` [given, `Btw E A D`], and cannot cut
  `EB`, being parallel to it; so by Pasch it cuts `DB`, at a point `Z` **[Pasch, 1]**;
* `Z` is inside the segment `DB`, so `Z` is on `B`'s side of the upper parallel and on `D`'s
  side of the lower one; hence `Z` is on `C`'s side of the upper parallel and on `A`'s side
  of the lower one, which excludes both of the other two positions of `Z` on the line `AC`
  **[order trichotomy]**, leaving `Btw A Z C`;
* so `DB` separates `A` from `C`; `A` is on `E`'s side of `DB` (as `Btw E A D`), and `C` is
  on `F`'s side (as `FC ∥ DB`); so `DB` separates `E` from `F`, and `DB` meets the upper
  parallel only at `D`.  That is `Btw E D F`.

Nothing here is added to `Elements/Axioms.lean`, and nothing is assumed.  The candidate axiom
four stage reports were circling does not exist.

## What is still not assembled: `prop_I_47_full`

**`prop_I_47_full` is NOT stated in this file.**  Every *principle* it needed is now a theorem;
what is missing *here* is four items of assembly, listed exactly in §6.  Nothing is assumed in
their place, and there is no `sorry` and no new axiom anywhere in this file.

> **All four were discharged at the next stage.**  `Elements/BookI_47_assembly.lean` (E30)
> states and proves `prop_I_47_full`.  §6's list below is therefore a completed
> to-do, not an outstanding one; read it as the record of what E27 handed forward.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  Two small tools -/

/-- AUXILIARY.  A point off a line makes a genuine triangle with two distinct points of it. -/
private theorem notColl_off {l : Line P} {X Y Z : P} (hXY : X ≠ Y) (hX : On X l) (hY : On Y l)
    (hZ : ¬ On Z l) : ¬ Collinear Z X Y :=
  fun ⟨_, hZn, hXn, hYn⟩ => hZ (ElemPlane.line_unique hXY hXn hYn hX hY ▸ hZn)

/-- AUXILIARY.  A point of `l` on the far side of the transversal `i` from `X` is beyond the
crossing `O`.  (`Elements/BookI_27_29.lean` has this as a `private` lemma; re-proved here
rather than exported from another file.) -/
private theorem btw_of_sep_on_line {l i : Line P} {O X Y : P} (hli : l ≠ i)
    (hOl : On O l) (hOi : On O i) (hXl : On X l) (hYl : On Y l) (hs : Sep i X Y) :
    Btw X O Y := by
  obtain ⟨Z, hZi, hXZY⟩ := hs.2.2
  have hZl : On Z l := onMid_of_btw hXZY hXl hYl
  have hZO : Z = O := by
    by_contra hne
    exact hli (ElemPlane.line_unique hne hZl hOl hZi hOi)
  exact hZO ▸ hXZY

/--
AUXILIARY.  **Two right angles together are two right angles.**

`SumTwoRight` (Prop. 1.13's arithmetic-free rendering of "together equal to two
right-angles") holds of any two right angles.  Clause (i) is witnessed by the right angle's
own linear pair — the supplement of a right angle is right [`isRight_supp`] — and clause (ii)
is Post. 4 applied at whatever linear pair is offered.  No addition of angles occurs.
-/
theorem sumTwoRight_of_isRight [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] [ElemAngles P] {a b c d e f : P}
    (h₁ : IsRight a b c) (h₂ : IsRight d e f) : SumTwoRight a b c d e f := by
  constructor
  · obtain ⟨hnc, X, hbtw, -⟩ := id h₁
    exact ⟨a, b, c, X, hbtw, hnc, angCong_refl a b c,
      ElemAngles.post_4 h₂ (isRight_flip (isRight_supp h₁ hbtw))⟩
  · intro X V Y Z hXVZ hncXVY hcong
    have hr : IsRight X V Y := isRight_congr h₁ hncXVY (angCong_symm hcong)
    exact ElemAngles.post_4 h₂ (isRight_flip (isRight_supp hr hXVZ))

/-! ## §2  The eight parallelisms

Euclid never argues that the opposite sides of a square are parallel; he draws it.  Here it
is Prop. 1.28's second case: the two right angles at the ends of one side are the co-interior
angles of that side taken as transversal, and two right angles are two right angles
(`sumTwoRight_of_isRight`).

The one thing `Square` (Def. 1.22, four equal sides and four right angles) does **not** say
is that the figure is not crossed — that the two vertices off the base line lie on one side
of it.  Euclid reads that off the diagram; here it is a hypothesis of the lemma, and it is
discharged at every use from `prop_I_46_side`, which builds the square with both far vertices
separated from a prescribed point by the base line. -/

/--
**Opposite sides of a square are parallel** — one application of Prop. 1.28.

`Square A B C D` has boundary `A → B → C → D`.  Take `AB` as the transversal: it carries the
two right angles `∠DAB` and `∠ABC`, which are the co-interior angles for the two lines `AD`
and `BC`, and they are together two right angles.  Prop. 1.28 concludes `AD ∥ BC`.

`hside` is the non-crossing datum discussed in the section header: `C` and `D` are on one
side of the line `AB`.
-/
theorem square_side_parallel [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g k h : Line P} {A B C D : P} (hsq : Square A B C D)
    (hAg : On A g) (hBg : On B g) (hAk : On A k) (hDk : On D k)
    (hBh : On B h) (hCh : On C h) (hside : SameSide g D C) :
    Parallel k h := by
  obtain ⟨-, -, -, hrDAB, hrABC, -, -⟩ := hsq
  have hncDAB : ¬ Collinear D A B := hrDAB.1
  have hncABC : ¬ Collinear A B C := hrABC.1
  have hDA : D ≠ A := ne₁₂_of_not_collinear hncDAB
  have hCB : C ≠ B := by
    intro he
    exact hncABC ⟨g, hAg, hBg, he ▸ hBg⟩
  have hBk : ¬ On B k := fun hx => hncDAB ⟨k, hDk, hAk, hx⟩
  have hAh : ¬ On A h := fun hx => hncABC ⟨h, hx, hBh, hCh⟩
  -- produce `DA` beyond `A`, and `CB` beyond `B`
  obtain ⟨A', hDAA'⟩ := ElemPlane.btw_extend hDA
  obtain ⟨B', hCBB'⟩ := ElemPlane.btw_extend hCB
  have hA'k : On A' k := on₃_of_btw hDAA' hDk hAk
  have hB'h : On B' h := on₃_of_btw hCBB' hCh hBh
  have hcfg : TransConfig k h g A' A D B' B C :=
    { gne := fun he => hAh (by rw [← he]; exact hAk)
      Gg := hAk, Gi := hAg, Hh := hBh, Hi := hBg
      Hg := hBk, Gh := hAh
      Ag := hA'k, Bg := hDk, AGB := ElemPlane.btw_symm hDAA'
      Ch := hB'h, Dh := hCh, CHD := ElemPlane.btw_symm hCBB'
      BD := hside }
  exact prop_I_28_supplementary hcfg (sumTwoRight_of_isRight hrDAB hrABC)

/--
**Both pairs of opposite sides of a square are parallel.**

The second pair is the first pair read at the square rotated by one vertex (`Square.rot`),
and its own non-crossing datum is *derived*: the first parallelism puts `B` and `C` on the
line `h`, which misses `k`, so they are on one side of `k` [`sameSide_of_parallel`].  So one
same-side datum yields both parallelisms, and that is what `prop_I_46_side` hands over.
-/
theorem square_parallels [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g k h j : Line P} {A B C D : P} (hsq : Square A B C D)
    (hAg : On A g) (hBg : On B g) (hAk : On A k) (hDk : On D k)
    (hBh : On B h) (hCh : On C h) (hCj : On C j) (hDj : On D j)
    (hside : SameSide g D C) :
    Parallel k h ∧ Parallel j g := by
  have hkh : Parallel k h := square_side_parallel hsq hAg hBg hAk hDk hBh hCh hside
  -- the square read from `D`: base `DA`, transversal `k`, sides `CD` and `AB`
  have hside' : SameSide k C B := sameSide_symm (sameSide_of_parallel hkh hBh hCh)
  exact ⟨hkh, square_side_parallel hsq.rot hDk hAk hDj hCj hAg hBg hside'⟩

/--
**The square on a prescribed side, with both pairs of opposite sides parallel.**

`prop_I_46_side` and `square_parallels` in one package.  Given `AB` on `g` and a point `Q` off
`g`, the square on `AB` away from `Q` exists, and the straight-lines carrying its four sides
satisfy `AD ∥ BE` and `ED ∥ AB`.  The non-crossing datum `square_side_parallel` needs is
supplied here, not assumed: `prop_I_46_side` returns both far vertices separated from `Q` by
`g`, and two points separated from a common third are on one side [`sameSide_of_sep_of_sep`].
-/
theorem square_on_side_parallels [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {g : Line P} {A B Q : P} (hAB : A ≠ B) (hAg : On A g) (hBg : On B g)
    (hQg : ¬ On Q g) :
    ∃ (E D : P) (k h j : Line P),
      Square A B E D ∧ Sep g Q D ∧ Sep g Q E ∧
      On A k ∧ On D k ∧ On B h ∧ On E h ∧ On E j ∧ On D j ∧
      Parallel k h ∧ Parallel j g := by
  obtain ⟨E, D, hsq, hsepD, hsepE⟩ := prop_I_46_side hAB hAg hBg hQg
  have hAD : A ≠ D := Ne.symm' (ne₁₂_of_not_collinear hsq.2.2.2.1.1)
  have hBE : B ≠ E := ne₁₂_of_not_collinear hsq.2.2.2.2.2.1.1
  have hED : E ≠ D := ne₁₂_of_not_collinear hsq.2.2.2.2.2.2.1
  obtain ⟨k, hAk, hDk⟩ := ElemPlane.post_1 hAD
  obtain ⟨h, hBh, hEh⟩ := ElemPlane.post_1 hBE
  obtain ⟨j, hEj, hDj⟩ := ElemPlane.post_1 hED
  obtain ⟨hp₁, hp₂⟩ := square_parallels hsq hAg hBg hAk hDk hBh hEh hEj hDj
    (sameSide_of_sep_of_sep hsepD hsepE)
  exact ⟨E, D, k, h, j, hsq, hsepD, hsepE, hAk, hDk, hBh, hEh, hEj, hDj, hp₁, hp₂⟩

/-! ## §3  The foot of the perpendicular falls between `B` and `C`

Prop. 1.12 drops the perpendicular from `A` to the straight-line `BC` and reports a foot
*somewhere on that line*.  Euclid's Prop. 1.47 needs it *between* `B` and `C`, and reads that
off his diagram.  It is a theorem, and the proof uses nothing later than Prop. 1.17. -/

/--
AUXILIARY.  **The perpendicular is perpendicular to every point of the line.**

Prop. 1.12 returns the right angle `∠WHA` at the foot `H` against *one* companion point `W`
of the line.  For any other point `X ≠ H` of the line, `∠XHA` is right too: either `X` lies
on the ray `HW`, and arm-invariance renames the angle, or `W`, `H`, `X` are in that order and
`∠XHA` is the supplement of `∠WHA`, right by `isRight_supp`.
-/
private theorem isRight_foot_transfer [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] {l : Line P} {W H A X : P}
    (hWl : On W l) (hHl : On H l) (hXl : On X l) (hWH : W ≠ H) (hXH : X ≠ H)
    (hAl : ¬ On A l) (h : IsRight W H A) : IsRight X H A := by
  have hncXHA : ¬ Collinear X H A := fun ⟨n, hXn, hHn, hAn⟩ =>
    hAl (ElemPlane.line_unique hXH hXn hHn hXl hHl ▸ hAn)
  by_cases hWX : W = X
  · exact hWX ▸ h
  · have hray : OnRay H W X → IsRight X H A := fun hr =>
      isRight_congr h hncXHA (angCong_symm (ElemAngleArm.arm hr hXH))
    rcases ElemPlane.btw_total hWl hHl hXl hWH (Ne.symm' hXH) hWX with hb | hb | hb
    · exact isRight_supp h hb
    · exact hray (Or.inr (Or.inr (Or.inr hb)))
    · exact hray (Or.inr (Or.inr (Or.inl (ElemPlane.btw_symm hb))))

/--
AUXILIARY.  **A base angle of a right-angled triangle is less than a right angle.**

`ABC` is a triangle right-angled at `A`; then `∠ABC` is less than *any* right angle.  This is
Prop. 1.17 in the supplement rendering that file adopts: read at the triangle `BAC`, its third
pairing says `∠ABC` is less than the supplement of `∠BAC`, and the supplement of a right angle
is right [`isRight_supp`], so Post. 4 substitutes any other right angle for it
[`angLt_congr_right`].  No angle is added anywhere.
-/
theorem base_angle_lt_right [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]     {A B C R S T : P} (hnc : ¬ Collinear A B C) (hright : IsRight B A C)
    (hR : IsRight R S T) : AngLt A B C R S T := by
  have hncBAC : ¬ Collinear B A C := fun ⟨n, hB, hA, hC⟩ => hnc ⟨n, hA, hB, hC⟩
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨D₀, hD₀⟩ := ElemPlane.btw_extend hAC
  obtain ⟨E₀, hE₀⟩ := ElemPlane.btw_extend (Ne.symm' hAC)
  obtain ⟨-, -, hlt⟩ := prop_I_17 hncBAC hD₀ hE₀
  -- `∠BAE₀` is the supplement of the right angle `∠BAC`, hence right
  have hrBAE : IsRight B A E₀ := isRight_flip (isRight_supp (isRight_flip hright) hE₀)
  exact angLt_congr_right hR.1 hlt (ElemAngles.post_4 hrBAE hR)

/--
**The foot of the perpendicular from the right angle lies between the other two vertices.**

`ABC` is a triangle right-angled at `A`, and `bc` is the straight-line `BC`.  Then the foot
`L` of the perpendicular dropped from `A` to `bc` [Prop. 1.12] satisfies `Btw B L C`, and
`AL` stands at right angles on `LB` and on `LC`.

This is `prop_I_47`'s hypothesis `hL`, and it is not decoration: the dissection of the square
on the hypotenuse by the chord `LM` needs `L` interior to the side `CB`.

**Proof.**  There are four positions for `L` on `bc`: at `B`, at `C`, outside beyond `B`,
outside beyond `C`, or between.  Both base angles `∠ABC` and `∠ACB` are less than a right
angle [`base_angle_lt_right`, i.e. Prop. 1.17], so:

* `L = B` makes `∠ABC` itself right — a right angle less than itself, refused by C.N. 5;
* `L = C` likewise for `∠ACB`;
* `Btw L B C` makes the right angle `∠ALB` an *interior and opposite* angle of the triangle
  `ALB` whose side `LB` is produced to `C`, so the exterior angle `∠CBA` is greater than it
  [Prop. 1.16]; but `∠ABC` is less than that same right angle, and `AngLt` is asymmetric;
* `Btw B C L` likewise at `C`.

Only `Btw B L C` survives.  Prop. 1.16 is used strictly, with no angle sum.
-/
theorem perp_foot_between [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {bc : Line P} {A B C : P} (hnc : ¬ Collinear A B C) (hright : IsRight B A C)
    (hBbc : On B bc) (hCbc : On C bc) :
    ∃ L : P, On L bc ∧ Btw B L C ∧ IsRight A L B ∧ IsRight A L C := by
  have hAbc : ¬ On A bc := fun hx => hnc ⟨bc, hx, hBbc, hCbc⟩
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hBC : B ≠ C := by
    obtain ⟨n, hAn, hBn⟩ := ElemPlane.post_1 hAB
    exact fun he => hnc ⟨n, hAn, hBn, he ▸ hBn⟩
  have hncACB : ¬ Collinear A C B := fun h => hnc h.perm₂₃
  -- the perpendicular  [Prop. 1.12]
  obtain ⟨L, W, hLbc, hWbc, hWL, hrWLA⟩ := prop_I_12 hAbc
  by_cases hLB : L = B
  · -- the angle at `B` would be right
    have hr : IsRight A B C := isRight_flip
      (hLB ▸ isRight_foot_transfer hWbc hLbc hCbc hWL
        (by rw [hLB]; exact Ne.symm' hBC) hAbc hrWLA)
    exact absurd (base_angle_lt_right hnc hright hr) ElemAngleCN5.cn5_ang
  by_cases hLC : L = C
  · have hr : IsRight A C B := isRight_flip
      (hLC ▸ isRight_foot_transfer hWbc hLbc hBbc hWL
        (by rw [hLC]; exact hBC) hAbc hrWLA)
    exact absurd (base_angle_lt_right hncACB (isRight_flip hright) hr)
      ElemAngleCN5.cn5_ang
  · have hBL : B ≠ L := fun he => hLB he.symm
    have hLCne : L ≠ C := hLC
    have hrBLA : IsRight B L A :=
      isRight_foot_transfer hWbc hLbc hBbc hWL hBL hAbc hrWLA
    have hrCLA : IsRight C L A :=
      isRight_foot_transfer hWbc hLbc hCbc hWL (Ne.symm' hLCne) hAbc hrWLA
    rcases ElemPlane.btw_total hBbc hLbc hCbc hBL hLCne hBC with hb | hb | hb
    · exact ⟨L, hLbc, hb, isRight_flip hrBLA, isRight_flip hrCLA⟩
    · -- `L` beyond `B`: the right angle `∠ALB` is interior and opposite to `∠CBA`
      exfalso
      have hncALB : ¬ Collinear A L B := fun ⟨n, hA, hL, hB⟩ =>
        hAbc (ElemPlane.line_unique hBL hB hL hBbc hLbc ▸ hA)
      have h16 : AngLt A L B A B C :=
        angLt_congr_right hnc (prop_I_16_adjacent hncALB hb)
          (ElemPlane.angCong_rev C B A)
      exact ElemAngleCN5.angLt_asymm
        (base_angle_lt_right hnc hright (isRight_flip hrBLA)) h16
    · -- `L` beyond `C`
      exfalso
      have hncALC : ¬ Collinear A L C := fun ⟨n, hA, hL, hC⟩ =>
        hAbc (ElemPlane.line_unique hLCne hL hC hLbc hCbc ▸ hA)
      have h16 : AngLt A L C A C B :=
        angLt_congr_right hncACB
          (prop_I_16_adjacent hncALC (ElemPlane.btw_symm hb))
          (ElemPlane.angCong_rev B C A)
      exact ElemAngleCN5.angLt_asymm
        (base_angle_lt_right hncACB (isRight_flip hright) (isRight_flip hrCLA)) h16

/-! ## §4  The order fact on the parallelogram completion — a THEOREM

See the file header.  This *was* the fact `prop_I_41` assumed as `hEDF`, `prop_I_37` before
it, and `prop_I_47` four times over; four stage reports called it a Post.-5 obligation or a
statement about a translation, and it is neither.

**No consumer since V6.**  Work stream WS-A1 proved the positional content of Props.
1.35–1.41 outright, in every configuration, at `Elements/BookI_35_order.lean` — which sits
*below* the area layer, where this file cannot be used, and whose `base_not_interior` needs
no `Btw` hypothesis at all.  The theorem below is retained, unchanged and proved; it is no
longer reached by any canonical proposition. -/

/--
**The completion of the second parallelogram falls beyond the first — PROVED.**

The configuration is exactly `prop_I_41`'s, minus its conclusion's order hypothesis: `g` and
`m` are two parallels, `E`, `A`, `D`, `F` lie on `g` and `B`, `C` on `m`; `EB ∥ AC` makes
`EBCA` a parallelogram and `DB ∥ FC` makes `DBCF` one; and `Btw E A D` is given.  Then
`Btw E D F`.

**Nothing is assumed and no axiom is added.**  The reason the fact is available at all is that
`F` is not merely *some* point of `g`: the hypothesis `Parallel p₂ q₂` pins it, the parallel
to `DB` through `C` being unique and meeting `g` once.  The proof reads its position off the
plane-separation toolkit:

1. In the triangle `EDB`, the straight-line `AC` cuts the side `ED` (at `A`, given) and cannot
   cut `EB`, being parallel to it; so by **Pasch** it cuts `DB`, at a point `Z`.
2. `Z` is interior to `DB`, hence on `B`'s side of `g` and on `D`'s side of `m`; so `Z` is on
   `C`'s side of `g` (as `BC ∥ g`) and on `A`'s side of `m` (as `AD ∥ m`).  Of the three
   possible orders of `A`, `Z`, `C` on the straight-line `AC`, that refutes two, leaving
   `Btw A Z C`.
3. So `DB` separates `A` from `C`.  `A` is on `E`'s side of `DB` (from `Btw E A D`, the line
   `DB` passing through `D`), and `C` is on `F`'s side (from `FC ∥ DB`).  Hence `DB` separates
   `E` from `F`; and `DB` meets `g` only at `D`.  That is `Btw E D F`.
-/
theorem parallelogram_completion_order
    {g m p₁ q₁ p₂ q₂ : Line P} {A B C D E F : P}
    (hpar : Parallel g m) (hpar₁ : Parallel p₁ q₁) (hpar₂ : Parallel p₂ q₂)
    (hAg : On A g) (hDg : On D g) (hEg : On E g) (hFg : On F g)
    (hBm : On B m) (hCm : On C m)
    (hEp₁ : On E p₁) (hBp₁ : On B p₁) (hAq₁ : On A q₁) (hCq₁ : On C q₁)
    (hDp₂ : On D p₂) (hBp₂ : On B p₂) (hFq₂ : On F q₂) (hCq₂ : On C q₂)
    (hEAD : Btw E A D) : Btw E D F := by
  -- the points of each parallel are off the other
  have hBg : ¬ On B g := off_of_parallel (parallel_symm hpar) hBm
  have hCg : ¬ On C g := off_of_parallel (parallel_symm hpar) hCm
  have hDm : ¬ On D m := off_of_parallel hpar hDg
  have hAm : ¬ On A m := off_of_parallel hpar hAg
  have hAD : A ≠ D := ne₂₃_of_btw hEAD
  have hED : E ≠ D := ne₁₃_of_btw hEAD
  have hBC : B ≠ C := fun he => hpar₁.2 ⟨B, hBp₁, he ▸ hCq₁⟩
  -- ------------------------------------------------------------------ Pasch, on `EDB`
  have hEq₁ : ¬ On E q₁ := off_of_parallel hpar₁ hEp₁
  have hBq₁ : ¬ On B q₁ := off_of_parallel hpar₁ hBp₁
  have hDq₁ : ¬ On D q₁ := fun hx =>
    hEq₁ (ElemPlane.line_unique hAD hAg hDg hAq₁ hx ▸ hEg)
  have hncEDB : ¬ Collinear E D B := fun ⟨n, hEn, hDn, hBn⟩ =>
    hBg (ElemPlane.line_unique hED hEn hDn hEg hDg ▸ hBn)
  obtain ⟨Z, hZq₁, hDZB⟩ : ∃ Z : P, On Z q₁ ∧ Btw D Z B := by
    rcases ElemPlane.pasch hncEDB hEq₁ hDq₁ hBq₁ ⟨A, hAq₁, hEAD⟩ with ⟨Y, hYq₁, hEYB⟩ | h
    · exact absurd ⟨Y, onMid_of_btw hEYB hEp₁ hBp₁, hYq₁⟩ hpar₁.2
    · exact h
  have hZp₂ : On Z p₂ := onMid_of_btw hDZB hDp₂ hBp₂
  -- ------------------------------------------------------- `Z` is between `A` and `C`
  have hsZB : SameSide g Z B :=
    sameSide_of_btw_end (ElemPlane.btw_symm hDZB) hDg hBg
  have hsZC : SameSide g Z C := sameSide_trans hsZB (sameSide_of_parallel hpar hBm hCm)
  have hsZA : SameSide m Z A :=
    sameSide_trans (sameSide_of_btw_end hDZB hBm hDm)
      (sameSide_of_parallel (parallel_symm hpar) hDg hAg)
  have hAp₂ : ¬ On A p₂ := fun hx =>
    hBg (ElemPlane.line_unique hAD hx hDp₂ hAg hDg ▸ hBp₂)
  have hCp₂ : ¬ On C p₂ := fun hx =>
    hDm (ElemPlane.line_unique hBC hBp₂ hx hBm hCm ▸ hDp₂)
  have hAZC : Btw A Z C := by
    have hAZ : A ≠ Z := fun he => hAp₂ (he ▸ hZp₂)
    have hZC : Z ≠ C := fun he => hCp₂ (he ▸ hZp₂)
    have hAC : A ≠ C := fun he => hCg (he ▸ hAg)
    rcases ElemPlane.btw_total hAq₁ hZq₁ hCq₁ hAZ hZC hAC with hb | hb | hb
    · exact hb
    · exact absurd ⟨A, hAg, hb⟩ hsZC.2.2
    · exact absurd ⟨C, hCm, hb⟩ (sameSide_symm hsZA).2.2
  -- --------------------------------------------------- `DB` separates `E` from `F`
  have hEp₂ : ¬ On E p₂ := fun hx =>
    hBg (ElemPlane.line_unique hED hx hDp₂ hEg hDg ▸ hBp₂)
  have hsEA : SameSide p₂ A E := sameSide_of_btw_end hEAD hDp₂ hEp₂
  have hsepEC : Sep p₂ E C :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm ⟨hAp₂, hCp₂, Z, hZp₂, hAZC⟩) hsEA)
  have hsepEF : Sep p₂ E F :=
    sep_of_sep_of_sameSide hsepEC (sameSide_symm (sameSide_of_parallel hpar₂ hFq₂ hCq₂))
  exact btw_of_sep_on_line (fun he => hBg (by rw [he]; exact hBp₂)) hDg hDp₂ hEg hFg hsepEF

/-! ## §5  The straight-line `AL`, and the eight parallelisms together -/

/--
**The parallel to `BD` through `A` is also parallel to `CE`** — the last two of the eight.

`AL` is drawn through `A` parallel to `BD` [Prop. 1.31]; that it is then parallel to `CE`
follows from Prop. 1.30 — two straight-lines parallel to the same one either coincide or are
parallel — once `A` is known to be off `CE`.

That last point is the only thing that needs an argument, and it is `§3`'s: if `A` lay on `CE`
then, `∠ECB` being a right angle of the square, `∠ACB` would be a right angle too
[`isRight_foot_transfer`], and a base angle of a triangle right-angled at `A` is less than a
right angle.  The same argument at `B` puts `A` off `BD`, which is what Prop. 1.31 needs.
-/
theorem exists_altitude_line [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {bd ce : Line P} {A B C D E : P}
    (hnc : ¬ Collinear A B C) (hright : IsRight B A C) (hsq : Square B D E C)
    (hBbd : On B bd) (hDbd : On D bd) (hCce : On C ce) (hEce : On E ce)
    (hp : Parallel bd ce) :
    ∃ al : Line P, On A al ∧ Parallel al bd ∧ Parallel al ce := by
  have hncACB : ¬ Collinear A C B := fun h => hnc h.perm₂₃
  have hCbd : ¬ On C bd := off_of_parallel (parallel_symm hp) hCce
  have hBce : ¬ On B ce := off_of_parallel hp hBbd
  have hDB : D ≠ B := Ne.symm' (ne₁₂_of_not_collinear hsq.2.2.2.2.1.1)
  have hEC : E ≠ C := ne₁₂_of_not_collinear hsq.2.2.2.2.2.2.1
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hAbd : ¬ On A bd := fun hx =>
    ElemAngleCN5.cn5_ang (base_angle_lt_right hnc hright
      (isRight_foot_transfer hDbd hBbd hx hDB hAB hCbd (isRight_flip hsq.2.2.2.1)))
  have hAce : ¬ On A ce := fun hx =>
    ElemAngleCN5.cn5_ang (base_angle_lt_right hncACB (isRight_flip hright)
      (isRight_foot_transfer hEce hCce hx hEC hAC hBce hsq.2.2.2.2.2.2))
  obtain ⟨al, hAal, hparal⟩ := prop_I_31 hAbd
  refine ⟨al, hAal, hparal, ?_⟩
  rcases prop_I_30 hparal (parallel_symm hp) with he | hp'
  · exact absurd (he ▸ hAal) hAce
  · exact hp'

/--
**All eight parallelisms of Prop. 1.47's figure, from the triangle alone.**

`ABC` is a triangle right-angled at `A`; nothing else is given.  The three squares stand
outside it (each away from the opposite vertex), and the eight straight-line parallelisms
that `prop_I_47` takes as hypotheses are produced:

* `BD ∥ CE` and `BC ∥ ED` — the square on the hypotenuse;
* `GA ∥ BF` and `FG ∥ AB` — the square on `AB`;
* `HA ∥ CK` and `KH ∥ AC` — the square on `AC`;
* `AL ∥ BD` and `AL ∥ CE` — the straight-line drawn through `A`.

Six applications of Prop. 1.28 (three squares, two pairs each), one of Prop. 1.31 and one of
Prop. 1.30.  Euclid argues none of them; he draws the figure.

`ga`, `ha` are here the straight-lines `GA` and `HA`; that they are the straight-lines `AC`
and `AB` produced is `right_triangle_squares`' `Btw G A C` and `Btw H A B`
(`Elements/BookI_47_full.lean`, Prop. 1.14), which is a separate fact and is not repeated.
-/
theorem right_triangle_eight_parallels [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {A B C : P} (hnc : ¬ Collinear A B C) (hright : IsRight B A C) :
    ∃ (D E F G H K : P) (ab ac bc bd ce de al ga bf fg ha ck hk : Line P),
      Square B D E C ∧ Square A B F G ∧ Square A C K H ∧
      On A ab ∧ On B ab ∧ On A ac ∧ On C ac ∧ On B bc ∧ On C bc ∧
      On B bd ∧ On D bd ∧ On C ce ∧ On E ce ∧ On E de ∧ On D de ∧ On A al ∧
      On G ga ∧ On A ga ∧ On B bf ∧ On F bf ∧ On F fg ∧ On G fg ∧
      On H ha ∧ On A ha ∧ On C ck ∧ On K ck ∧ On K hk ∧ On H hk ∧
      Parallel bd ce ∧ Parallel bc de ∧ Parallel al bd ∧ Parallel al ce ∧
      Parallel ga bf ∧ Parallel fg ab ∧ Parallel ha ck ∧ Parallel hk ac := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨ab, hAab, hBab⟩ := ElemPlane.post_1 hAB
  obtain ⟨ac, hAac, hCac⟩ := ElemPlane.post_1 hAC
  have hBC : B ≠ C := fun he => hnc ⟨ab, hAab, hBab, he ▸ hBab⟩
  obtain ⟨bc, hBbc, hCbc⟩ := ElemPlane.post_1 hBC
  have hCab : ¬ On C ab := fun hx => hnc ⟨ab, hAab, hBab, hx⟩
  have hBac : ¬ On B ac := fun hx => hnc ⟨ac, hAac, hx, hCac⟩
  have hAbc : ¬ On A bc := fun hx => hnc ⟨bc, hx, hBbc, hCbc⟩
  -- the square on the hypotenuse, and its two parallelisms
  obtain ⟨E, D, bd, ce, de, hsqBC, -, -, hBbd, hDbd, hCce, hEce, hEde, hDde, hp₁, hp₂⟩ :=
    square_on_side_parallels hBC hBbc hCbc hAbc
  -- the square on `AB`
  obtain ⟨F, G, ga, bf, fg, hsqAB, -, -, hAga, hGga, hBbf, hFbf, hFfg, hGfg, hp₃, hp₄⟩ :=
    square_on_side_parallels hAB hAab hBab hCab
  -- the square on `AC`
  obtain ⟨K, H, ha, ck, hk, hsqAC, -, -, hAha, hHha, hCck, hKck, hKhk, hHhk, hp₅, hp₆⟩ :=
    square_on_side_parallels hAC hAac hCac hBac
  -- the straight-line `AL`
  obtain ⟨al, hAal, hp₇, hp₈⟩ :=
    exists_altitude_line hnc hright hsqBC.rev.rot hBbd hDbd hCce hEce hp₁
  exact ⟨D, E, F, G, H, K, ab, ac, bc, bd, ce, de, al, ga, bf, fg, ha, ck, hk,
    hsqBC.rev.rot, hsqAB, hsqAC,
    hAab, hBab, hAac, hCac, hBbc, hCbc, hBbd, hDbd, hCce, hEce, hEde, hDde, hAal,
    hGga, hAga, hBbf, hFbf, hFfg, hGfg, hHha, hAha, hCck, hKck, hKhk, hHhk,
    hp₁, parallel_symm hp₂, hp₇, hp₈, hp₃, hp₄, hp₅, hp₆⟩

/-! ## §6  What `prop_I_47_full` still needs — an exact list, and no `sorry`

All three groups `Elements/BookI_47_full.lean` named are now theorems: the eight parallelisms
(§2, §5), the interiority of the perpendicular foot (§3), and the order fact on the
parallelogram completion (§4).  **`prop_I_47_full` is nevertheless NOT stated here**, and the
reason is that `prop_I_47`'s hypothesis list contains four further items which are *assembly*,
not principle, and which this stage did not write.  They are named exactly, so that the next
stage starts from a list and not from a survey:

1. **`L` as the meet of `AL` with `BC`, rather than as Prop. 1.12's foot.**  §3 produces the
   foot of the perpendicular and puts it between `B` and `C`; `prop_I_47` wants the point
   where the *parallel* `al` of §5 crosses `bc`.  The two coincide — `al` is perpendicular to
   `bc`, being parallel to `bd` — but identifying them is the uniqueness of the perpendicular
   from a point to a line, which this repository has not stated.  (The alternative route,
   taking `L` as the meet outright and re-running §3's four-position argument on it, needs the
   right angle at that meet, i.e. Prop. 1.29 across `bc`.)

2. **`M`, the meet of `al` with `de`, with `Btw D M E` and `Btw A L M`.**  Existence is free
   (`lines_meet_of_not_parallel`, `Elements/Meet.lean`, once `Parallel bc de` — which
   §2 now supplies — makes `al` non-parallel to `de`).  The two order facts are of §4's kind
   and should fall to the same Pasch argument; neither is written.

3. **The four completion points `P₁ … P₄` with their order facts.**  Existence:
   `exists_parallel_completion`.  Order: `parallelogram_completion_order` of §4 is exactly the
   statement needed, `Btw M A P₁` and its three siblings being `Btw E D F` in the four
   configurations.  What remains is to check the four instantiations, one per application of
   Prop. 1.41 inside `prop_I_47`.

4. **The four `InteriorAngle` facts** of Euclid's C.N.-2 step (`hiABD`, `hiCBF`, `hiACE`,
   `hiBCK`) — that the triangle's own angle lies inside the angle formed with the square's
   side.  These are plane-separation facts about the constructed figure and were not derived.

Nothing in this list is a new principle, and none of it is assumed anywhere: no theorem in
this file has a hypothesis standing in for any of it.

**Superseded, and the list above is closed.**  `prop_I_47_full` was **PROVED at stage E30**,
`Elements/BookI_47_assembly.lean`, and is the development's selected primary for
Prop. 1.47; the four items above were discharged there, drawing on this file's own §2 and §4
(that file's §"WHAT WAS STILL MISSING AT THIS STAGE" records which piece closed which).
It is not stated in *this* file, which is stage E27 and upstream of the assembly — a
statement about this file alone.  The unscoped form of that sentence, which stood here, is
the claim-shape behind the published I.47 disclosure error (`docs/PLAN-AUDIT-V2.md` §1.2),
and is why the scope is now written out. -/

/-! ## Audit -/

/-- info: 'Elements.sumTwoRight_of_isRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumTwoRight_of_isRight

/-- info: 'Elements.square_side_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_side_parallel

/-- info: 'Elements.square_parallels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_parallels

/-- info: 'Elements.base_angle_lt_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms base_angle_lt_right

/-- info: 'Elements.perp_foot_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms perp_foot_between

/-- info: 'Elements.parallelogram_completion_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parallelogram_completion_order

/-- info: 'Elements.square_on_side_parallels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_on_side_parallels

/-- info: 'Elements.exists_altitude_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_altitude_line

/-- info: 'Elements.right_triangle_eight_parallels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms right_triangle_eight_parallels

end Elements
