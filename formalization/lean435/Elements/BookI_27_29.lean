module

public import Elements.BookI_16_18
public import Elements.BookI_24_26
public import Elements.BookI_AngTri0

@[expose] public section


/-!
# Book I, Propositions 27–29 — **the parallel boundary**

Stage E13.  This file crosses the one boundary that organises the whole of Book I.

* **Prop. 1.27** — a transversal making the alternate angles equal leaves the two
  straight-lines parallel.  **NEUTRAL.**
* **Prop. 1.28** — the same conclusion from equal *corresponding* angles, and from
  same-side interior angles summing to two right-angles.  **NEUTRAL.**
* **Prop. 1.29** — the converse: a transversal across *parallels* makes the alternate
  angles equal, the corresponding angles equal, and the same-side interior angles sum to
  two right-angles.  **THIS ONE USES POSTULATE 5**, and is the first declaration in this
  repository to carry `[ElemParallel P]`.

## THE BOUNDARY, readable off the signatures

`ElemParallel` holds Post. 5 and nothing else, precisely so that neutrality is a
*signature* property rather than an audit result.  Up to and including Prop. 1.26 no
declaration in this repository carries it.  In this file:

* `prop_I_27`, `prop_I_28_corresponding`, `prop_I_28_supplementary`, `prop_I_28` — **no
  `[ElemParallel P]`**.  They consume Prop. 1.16 (strict exterior-angle inequality),
  Prop. 1.15, Prop. 1.13's `SumTwoRight`, arm-invariance and C.N. 5 for angles.  Nothing
  else.
* `prop_I_29` — **`[ElemParallel P]`**, its single essential use being one application of
  `ElemParallel.post_5` in each of the two branches of the trichotomy.

That is Euclid's own division (Post. 5 is first cited at I.29, and in Book I only again at
I.44), and it is now machine-checkable here by reading the four signatures.

## The configuration

`TransConfig g h i A G B C H D` packages the figure once: the transversal `i` cuts `g` at
`G` and `h` at `H`; `A`, `B` are points of `g` with `Btw A G B`, and `C`, `D` points of `h`
with `Btw C H D`; and `B`, `D` lie on the same side of `i`.  So `A`, `C` lie on the other
side (`TransConfig.CA`), the *alternate* angles are `∠AGH` and `∠GHD`, the *same-side
interior* angles are `∠BGH` and `∠GHD`, and — once `E` is placed on `i` with `Btw E G H` —
the *corresponding* angles are `∠EGB` and `∠GHD`.  `TransConfig.swap` exchanges the two
lines together with the two labellings; it is what discharges Euclid's twice-repeated
"similarly, it can be shown …" without repeating the argument.

## What `SumTwoRight` was asked to do, and whether it sufficed

`SumTwoRight` (Prop. 1.13's relational rendering of "together equal to two right-angles";
`Elements/BookI_13_15.lean`) is **adequate for both directions, and no angle arithmetic was
introduced**.

* *Consuming it* (I.28, second case).  Euclid adds `∠BGH` to `∠AGH` and to `∠GHD` and
  subtracts it again.  Here that whole step is clause (ii) of `SumTwoRight` read at the one
  configuration the figure already supplies — `Btw B G A` with `∠BGH` as the first adjacent
  angle — which returns `∠GHD ≅ ∠HGA` directly.  The subtraction is not simulated; it is
  not needed.
* *Producing it* (I.29, third conclusion).  Clause (i) is witnessed by the figure itself;
  clause (ii) is exactly `supplements_cong`, i.e. Prop. 1.13's working content, composed
  with the alternate-angle equality already proved.  Euclid's "let `BGH` be added to both"
  is again absent, and again unmissed.

The one thing `SumTwoRight` does *not* give is a comparison: it says nothing about *unequal*
sums.  That is why I.29 needs the hypothesis discussed next, and it is the honest reason
Euclid's "one of them is greater" cannot be rendered in this base for free.

## Named hypothesis: `AngTrichotomyHyp` — I.29 only  [**RESOLVED: now a theorem**]

**Status update.**  Everything below records why angle trichotomy was *introduced* as a
named hypothesis.  It is no longer one: `angTrichotomy_raw` (`Elements/BookI_AngTri0.lean`)
proves it outright from `sss` (Prop. 1.8) and `tri` (Prop. 1.20), using a two-sided form of
Prop. 1.23 and the half-plane ray-ordering lemma whose absence is lamented below.  `prop_I_29`
therefore no longer takes an `AngTrichotomyHyp` binder; it takes `sss` instead (`sss` and
`bis`, until stage V4's WS-E2 discharged `EquidistOffLineHyp`), and `AngTrichotomyHyp`
survives only as the name of the statement.

Euclid's I.29 opens "if `∠AGH` is unequal to `∠GHD`, one of them is greater".  That is
trichotomy for angle magnitude.  This base has `AngLt` as a *defined* relation and assumes
only its **asymmetry** (`ElemAngleCN5`, Block B); comparability is neither assumed nor
derived anywhere, and `ElemAngleCN5`'s doc-comment records the deliberate omission.  It is
therefore threaded as the named hypothesis `AngTrichotomyHyp`, in the lesson-L5 shape used
by `SSSHyp` (and, until stage V4, by `EquidistOffLineHyp`).

**Why it is not proved here.**  The standard route is Hilbert's: transfer `∠GHD` to the
vertex `G`, onto the arm `GH`, on the side of `A` — that is Prop. 1.23, which *is* available
in this repository (`prop_I_23`) — and then compare the transferred ray with the ray `GA`.
The comparison step is the missing piece: it needs "of two rays from `G` into the same open
half-plane bounded by the line `GH`, either they coincide or one lies interior to the angle
the other makes with `GH`".  That is a half-plane ray-ordering fact of the same family as
`Order.btw_or_btw_of_onRay`, but for *rays about a vertex* rather than points on a line, and
`Elements/Order.lean` has nothing of that shape.  Supplying it is order theory, not I.29's
business; it is recorded here for the stage that extends `Order.lean`, exactly as I.18's
missing `btw_trans` was recorded at stage E7.  **No axiom is added and nothing is weakened**:
I.29 is stated in full, with the hypothesis visible in its signature.

`prop_I_27` and `prop_I_28` thread `sss` only, and only because Prop. 1.16 does.  (They
threaded `bis` too, until WS-E2 discharged it at stage V4.)

## Fidelity notes

* Euclid's I.27 argues "either in the direction of `B` and `D`, or of `A` and `C`", proves
  the first and waves at the second ("similarly, it can be shown").  Both are discharged
  here, the second by `TransConfig.swap` applied to the first.
* The meeting point of two non-parallel lines is obtained from Def. 1.23 (`Parallel`) by
  pure logic — no continuity, no `[ElemCircle*]` beyond what Prop. 1.16 already spends.
* I.29's three conclusions are stated as a conjunction, as Euclid states them.
-/

namespace Elements

universe u

/-! ############################################################################
    # §0  The transversal configuration
    ############################################################################ -/

section Config

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY.  **A second line meets a line only at their common point.**  If `g ≠ i` meet at
`G`, then no other point of `g` lies on `i`.  Euclid reads this off the diagram at every
"the straight-line falling across the two straight-lines".
-/
private theorem off_second {g i : Line P} {G X : P} (hgi : g ≠ i)
    (hGg : On G g) (hGi : On G i) (hXg : On X g) (hXG : X ≠ G) : ¬ On X i :=
  fun hXi => hgi (ElemPlane.line_unique hXG hXg hGg hXi hGi)

/--
**The figure of Props. 1.27–1.29, packaged once.**

The transversal `i` falls across the two straight-lines `g` and `h`, cutting `g` at `G` and
`h` at `H`.  On `g` the points `A` and `B` straddle `G`; on `h` the points `C` and `D`
straddle `H`; and `B`, `D` are on one side of `i`.

The premises `¬ On H g` and `¬ On G h` are Euclid's "two straight-lines" — they make the
figure genuine, and they are exactly the premises `ElemParallel.post_5` also carries.  Note
that `g ≠ i`, `h ≠ i`, `G ≠ H` and the position of `A`, `C` on the far side of `i` are all
*derived* below, not assumed.
-/
structure TransConfig (g h i : Line P) (A G B C H D : P) : Prop where
  /-- The two straight-lines the transversal falls across are distinct. -/
  gne : g ≠ h
  /-- `G` is the crossing of `g` with the transversal. -/
  Gg : On G g
  /-- `G` lies on the transversal. -/
  Gi : On G i
  /-- `H` is the crossing of `h` with the transversal. -/
  Hh : On H h
  /-- `H` lies on the transversal. -/
  Hi : On H i
  /-- `H` is not on `g`: the two lines are genuinely two. -/
  Hg : ¬ On H g
  /-- `G` is not on `h`. -/
  Gh : ¬ On G h
  /-- `A` is a point of `g`. -/
  Ag : On A g
  /-- `B` is a point of `g`. -/
  Bg : On B g
  /-- `A` and `B` straddle the crossing `G`. -/
  AGB : Btw A G B
  /-- `C` is a point of `h`. -/
  Ch : On C h
  /-- `D` is a point of `h`. -/
  Dh : On D h
  /-- `C` and `D` straddle the crossing `H`. -/
  CHD : Btw C H D
  /-- `B` and `D` lie on the same side of the transversal. -/
  BD : SameSide i B D

namespace TransConfig

variable {g h i : Line P} {A G B C H D : P}

/-- The transversal is not one of the two lines it falls across. -/
theorem gi (c : TransConfig g h i A G B C H D) : g ≠ i :=
  fun he => c.Hg (by rw [he]; exact c.Hi)

/-- The transversal is not the second line either. -/
theorem hi (c : TransConfig g h i A G B C H D) : h ≠ i :=
  fun he => c.Gh (by rw [he]; exact c.Gi)

/-- The two crossings are distinct. -/
theorem GH (c : TransConfig g h i A G B C H D) : G ≠ H :=
  fun he => c.Hg (by rw [← he]; exact c.Gg)

/-- `A` is off the transversal. -/
theorem Ai (c : TransConfig g h i A G B C H D) : ¬ On A i :=
  off_second c.gi c.Gg c.Gi c.Ag (ne₁₂_of_btw c.AGB)

/-- `B` is off the transversal. -/
theorem Bi (c : TransConfig g h i A G B C H D) : ¬ On B i :=
  off_second c.gi c.Gg c.Gi c.Bg (Ne.symm' (ne₂₃_of_btw c.AGB))

/-- `C` is off the transversal. -/
theorem Ci (c : TransConfig g h i A G B C H D) : ¬ On C i :=
  off_second c.hi c.Hh c.Hi c.Ch (ne₁₂_of_btw c.CHD)

/-- `D` is off the transversal. -/
theorem Di (c : TransConfig g h i A G B C H D) : ¬ On D i :=
  off_second c.hi c.Hh c.Hi c.Dh (Ne.symm' (ne₂₃_of_btw c.CHD))

/-- The transversal separates the two points of `g`. -/
theorem sepAB (c : TransConfig g h i A G B C H D) : Sep i A B :=
  ⟨c.Ai, c.Bi, G, c.Gi, c.AGB⟩

/-- The transversal separates the two points of `h`. -/
theorem sepCD (c : TransConfig g h i A G B C H D) : Sep i C D :=
  ⟨c.Ci, c.Di, H, c.Hi, c.CHD⟩

/-- `A` and `D` are on opposite sides: they are the *alternate* pair. -/
theorem sepAD (c : TransConfig g h i A G B C H D) : Sep i A D :=
  sep_of_sep_of_sameSide c.sepAB c.BD

/-- `C` and `A` lie on one side of the transversal — the side `B`, `D` are not on. -/
theorem CA (c : TransConfig g h i A G B C H D) : SameSide i C A :=
  sameSide_of_sep_of_sep (sep_symm c.sepCD) (sep_symm c.sepAD)

/-- **Exchange the two straight-lines.**  The figure is symmetric under swapping `g` with
`h`, `G` with `H`, `A` with `D` and `B` with `C`; this is Euclid's "similarly, it can be
shown" at I.27, and the second branch of the trichotomy at I.29. -/
theorem swap (c : TransConfig g h i A G B C H D) : TransConfig h g i D H C B G A where
  gne := Ne.symm' c.gne
  Gg := c.Hh
  Gi := c.Hi
  Hh := c.Gg
  Hi := c.Gi
  Hg := c.Gh
  Gh := c.Hg
  Ag := c.Dh
  Bg := c.Ch
  AGB := ElemPlane.btw_symm c.CHD
  Ch := c.Bg
  Dh := c.Ag
  CHD := ElemPlane.btw_symm c.AGB
  BD := c.CA

end TransConfig

/-- AUXILIARY.  **A point of `g` on the far side of the transversal from `A` is beyond the
crossing.**  Euclid's "produced in the direction of `B`". -/
private theorem btw_of_sep_on_line {l i : Line P} {O X Y : P} (hli : l ≠ i)
    (hOl : On O l) (hOi : On O i) (hXl : On X l) (hYl : On Y l) (hs : Sep i X Y) :
    Btw X O Y := by
  obtain ⟨Z, hZi, hXZY⟩ := hs.2.2
  have hZl : On Z l := onMid_of_btw hXZY hXl hYl
  have : Z = O := by
    by_contra hne
    exact hli (ElemPlane.line_unique hne hZl hOl hZi hOi)
  exact this ▸ hXZY

/-- AUXILIARY.  **A point of `l` on the same side of the transversal as `Y` lies on the ray
from the crossing through `Y`.**  The companion of `btw_of_sep_on_line`. -/
private theorem onRay_of_sameSide_on_line {l i : Line P} {O X Y : P} (_hli : l ≠ i)
    (hOl : On O l) (hOi : On O i) (hXl : On X l) (hYl : On Y l) (hs : SameSide i X Y) :
    OnRay O Y X := by
  have hXO : X ≠ O := fun he => hs.1 (by rw [he]; exact hOi)
  have hYO : Y ≠ O := fun he => hs.2.1 (by rw [he]; exact hOi)
  by_cases hXY : X = Y
  · exact Or.inr (Or.inl hXY)
  · rcases ElemPlane.btw_total hXl hOl hYl hXO (Ne.symm' hYO) hXY with hb | hb | hb
    · exact absurd ⟨O, hOi, hb⟩ hs.2.2
    · exact onRay_of_btw_mid hb
    · exact onRay_of_btw (ElemPlane.btw_symm hb)

end Config

/-! ############################################################################
    # §1  Proposition 1.27 — NEUTRAL
    ############################################################################ -/

section TwentySeven

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY — **the whole content of Euclid's I.27 reductio, one direction.**

In the configuration of `TransConfig`, with the alternate angles equal, the two
straight-lines do not meet on the side of `B` and `D`.

Euclid: "let them meet at `G`; so, for the triangle `GEF`, the external angle `AEF` is
equal to the interior and opposite `EFG` — the very thing is impossible [Prop. 1.16]."
Carried out here with each diagram-reading named: the meeting point `X` is off the
transversal, lies beyond `G` on `g` (`btw_of_sep_on_line`) and on the ray `H→D` on `h`
(`onRay_of_sameSide_on_line`), so `∠GHX` *is* `∠GHD` by arm-invariance, and Prop. 1.16 —
in its **strict** form, the only form this development has — makes `∠XHG` strictly less
than the exterior angle `∠HGA`.  The hypothesis makes them equal, and
`not_angLt_of_angCong` (C.N. 5) closes it.

**No `[ElemParallel P]`.**
-/
private theorem no_meet_beyond [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g h i : Line P} {A G B C H D X : P} (c : TransConfig g h i A G B C H D)
    (halt : AngCong A G H G H D)
    (hXg : On X g) (hXh : On X h) (hXB : SameSide i X B) : False := by
  have hXG : X ≠ G := fun he => c.Gh (he ▸ hXh)
  have hXH : X ≠ H := fun he => c.Hg (he ▸ hXg)
  -- `X` is on the ray `H→D`, so `∠GHX` and `∠GHD` are the same angle
  have hXD : SameSide i X D := sameSide_trans hXB c.BD
  have hray : OnRay H D X := onRay_of_sameSide_on_line c.hi c.Hh c.Hi hXh c.Dh hXD
  -- `X` is beyond `G` on `g`, so `∠AGH` is the exterior angle at `G` of the triangle `XGH`
  have hAX : Sep i A X := sep_of_sep_of_sameSide c.sepAB (sameSide_symm hXB)
  have hAGX : Btw A G X := btw_of_sep_on_line c.gi c.Gg c.Gi c.Ag hXg hAX
  -- the triangle `H X G` is genuine
  have hncHXG : ¬ Collinear H X G := fun ⟨k, hHk, hXk, hGk⟩ =>
    c.Hg (ElemPlane.line_unique hXG hXk hGk hXg c.Gg ▸ hHk)
  -- Prop. 1.16: the exterior angle at `G` exceeds the interior opposite angle at `H`
  have hlt : AngLt X H G H G A :=
    prop_I_16_remote hncHXG (ElemPlane.btw_symm hAGX)
  -- but the hypothesis makes them equal
  have hcong : AngCong X H G H G A :=
    angCong_trans'
      (angCong_trans' (angCong_symm (ElemAngleArm.arm hray hXH : AngCong D H G X H G))
        (ElemPlane.angCong_rev D H G))
      (angCong_trans' (angCong_symm halt) (ElemPlane.angCong_rev A G H))
  exact not_angLt_of_angCong hcong hlt

/--
**Proposition 1.27.**

> "If a straight-line falling across two straight-lines makes the alternate angles equal to
> one another, then the two straight-lines will be parallel to one another."

In the configuration `TransConfig g h i A G B C H D`, if the alternate angles `∠AGH` and
`∠GHD` are equal then `g` and `h` are parallel (Def. 1.23: distinct and without a common
point).

**NEUTRAL — no `[ElemParallel P]`.**  Consumes Prop. 1.16 (hence, transitively, the named
hypothesis `sss` = Prop. 1.8, exactly as Prop. 1.16 does), arm-invariance, and C.N. 5 for
angles.

Both of Euclid's directions are proved: the meeting point either lies on the `B`,`D` side
(`no_meet_beyond`) or on the `A`,`C` side, and the second is the first applied to
`TransConfig.swap`, with the alternate-angle hypothesis read from the other line.
-/
theorem prop_I_27 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g h i : Line P} {A G B C H D : P} (c : TransConfig g h i A G B C H D)
    (halt : AngCong A G H G H D) :
    Parallel g h := by
  refine ⟨c.gne, ?_⟩
  rintro ⟨X, hXg, hXh⟩
  have hXi : ¬ On X i := by
    intro hXi
    by_cases hXG : X = G
    · exact c.Gh (hXG ▸ hXh)
    · exact c.gi (ElemPlane.line_unique hXG hXg c.Gg hXi c.Gi)
  rcases sameSide_or_sep hXi c.Bi with hs | hsep
  · exact no_meet_beyond c halt hXg hXh hs
  · -- the other direction: swap the two lines and read the same angles from `h`
    have hXA : SameSide i X A :=
      sameSide_of_sep_of_sep (sep_symm hsep) (sep_symm c.sepAB)
    have hXC : SameSide i X C := sameSide_trans hXA (sameSide_symm c.CA)
    exact no_meet_beyond c.swap
      (angCong_flip_right (angCong_flip_left (angCong_symm halt))) hXh hXg hXC

end TwentySeven

/-! ############################################################################
    # §2  Proposition 1.28 — NEUTRAL
    ############################################################################ -/

section TwentyEight

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.28, first case — equal corresponding angles.**

> "If a straight-line falling across two straight-lines makes the external angle equal to
> the internal and opposite angle on the same side … the two straight-lines will be
> parallel."

`E` is the point of the transversal beyond `G` (`Btw E G H`), so `∠EGB` is the *external*
angle and `∠GHD` the internal and opposite one on the same side.  Their equality gives
parallelism.

Euclid's proof exactly: `∠EGB ≅ ∠AGH` because they are vertically opposite [Prop. 1.15],
so the alternate angles are equal and Prop. 1.27 applies.

**NEUTRAL — no `[ElemParallel P]`.**
-/
theorem prop_I_28_corresponding [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g h i : Line P} {A G B C H D E : P} (c : TransConfig g h i A G B C H D)
    (hE : Btw E G H) (hcorr : AngCong E G B G H D) :
    Parallel g h := by
  -- `E` lies on the transversal and off `g`
  have hEi : On E i := on₃_of_btw (ElemPlane.btw_symm hE) c.Hi c.Gi
  have hEg : ¬ On E g := fun hEg =>
    c.gi (ElemPlane.line_unique (ne₁₂_of_btw hE) hEg c.Gg hEi c.Gi)
  have hBG : B ≠ G := Ne.symm' (ne₂₃_of_btw c.AGB)
  have hncBGE : ¬ Collinear B G E := not_collinear_of_off_line hBG c.Bg c.Gg hEg
  -- vertical angles at `G`  [Prop. 1.15]
  have hvert : AngCong B G E H G A :=
    prop_I_15 (ElemPlane.btw_symm c.AGB) hE hncBGE
  refine prop_I_27 c ?_
  exact angCong_trans'
    (angCong_trans' (ElemPlane.angCong_rev A G H)
      (angCong_trans' (angCong_symm hvert) (ElemPlane.angCong_rev B G E)))
    hcorr

/--
**Proposition 1.28, second case — same-side interior angles summing to two right-angles.**

> "… or (makes) the (sum of the) internal (angles) on the same side equal to two
> right-angles, (then) the two straight-lines will be parallel."

`∠BGH` and `∠GHD` are the interior angles on the side of `B` and `D`; the hypothesis is
that they sum to two right-angles, in the `SumTwoRight` sense of Prop. 1.13.

Euclid subtracts the common `∠BGH` from the two sums.  **Here no subtraction happens**:
clause (ii) of `SumTwoRight`, read at the linear pair the figure already carries
(`Btw B G A`, first adjacent angle `∠BGH`), returns `∠GHD ≅ ∠HGA` outright.  That is the
alternate-angle equality, and Prop. 1.27 finishes.

**NEUTRAL — no `[ElemParallel P]`.**
-/
theorem prop_I_28_supplementary [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g h i : Line P} {A G B C H D : P} (c : TransConfig g h i A G B C H D)
    (hsum : SumTwoRight B G H G H D) :
    Parallel g h := by
  have hBG : B ≠ G := Ne.symm' (ne₂₃_of_btw c.AGB)
  have hncBGH : ¬ Collinear B G H := not_collinear_of_off_line hBG c.Bg c.Gg c.Hg
  have key : AngCong G H D H G A :=
    hsum.2 (ElemPlane.btw_symm c.AGB) hncBGH (angCong_refl B G H)
  exact prop_I_27 c (angCong_flip_left (angCong_symm key))

/--
**Proposition 1.28**, both cases together, as Euclid states it (a disjunction of
hypotheses with one conclusion).

**NEUTRAL — no `[ElemParallel P]`.**
-/
theorem prop_I_28 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g h i : Line P} {A G B C H D E : P} (c : TransConfig g h i A G B C H D)
    (hE : Btw E G H)
    (hyp : AngCong E G B G H D ∨ SumTwoRight B G H G H D) :
    Parallel g h := by
  rcases hyp with hcorr | hsum
  · exact prop_I_28_corresponding c hE hcorr
  · exact prop_I_28_supplementary c hsum

end TwentyEight

/-! ############################################################################
    # §3  Proposition 1.29 — **the first consumer of Postulate 5**
    ############################################################################ -/

section TwentyNine

variable {P : Type u} [ElemPlane P]

/--
**Angle trichotomy — a named hypothesis, consumed by Prop. 1.29 only.**

> Of two genuine angles, either they are equal, or the first is less than the second, or
> the second is less than the first.

Euclid's I.29 opens with it ("if `∠AGH` is unequal to `∠GHD`, one of them is greater"), as
a common notion about magnitudes.  This base has no magnitudes: `AngLt` is *defined*
(a congruent copy sits inside), and the only comparison principle assumed is asymmetry
(`ElemAngleCN5`, Block B), whose doc-comment records that comparability was deliberately
left out at stage E2 for want of a consumer.  I.29 is that consumer.

**PROVED, elsewhere.**  This is no longer an open hypothesis: `angTrichotomy_raw`
(`Elements/BookI_AngTri0.lean`) derives exactly this statement from `sss` and `tri`, the
missing half-plane ray-ordering lemma having been supplied there as `ray_trichotomy`.  The
abbreviation is kept because the statement is worth a name.

The two non-collinearity premises are Def. 1.8's "not lying in a straight-line" — stronger
premises make a weaker hypothesis, exactly as in `SSSHyp`.
-/
abbrev AngTrichotomyHyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {a b c d e f : P}, ¬ Collinear a b c → ¬ Collinear d e f →
    AngCong a b c d e f ∨ AngLt a b c d e f ∨ AngLt d e f a b c

/--
**Proposition 1.29 — the converse, and the FIRST use of Postulate 5 in this development.**

> "A straight-line falling across parallel straight-lines makes the alternate angles equal
> to one another, the external (angle) equal to the internal and opposite (angle), and the
> (sum of the) internal (angles) on the same side equal to two right-angles."

In the configuration `TransConfig g h i A G B C H D` with `g` and `h` parallel, and `E` the
point of the transversal beyond `G` (`Btw E G H`), all three of Euclid's conclusions:

1. **alternate** — `∠AGH ≅ ∠GHD`;
2. **corresponding** — `∠EGB ≅ ∠GHD`;
3. **same-side interior** — `∠BGH` and `∠GHD` sum to two right-angles (`SumTwoRight`).

**THIS THEOREM CARRIES `[ElemParallel P]`, AND IT IS THE ONLY ONE IN BOOK I SO FAR THAT
DOES.**  Post. 5 is used exactly twice, once in each branch of the trichotomy, and in the
supplement form in which `ElemParallel.post_5` is stated — which is the form in which
Euclid himself uses it here, so the DISCLOSED DEVIATION of that field costs nothing at its
first consumer.  Concretely: "`∠BGH` and `∠GHD` are together less than two right-angles" is
`AngLt D H G A G H`, `∠AGH` being the supplement of `∠BGH` along `Btw B G A`; and post_5
then produces a common point of `g` and `h`, contradicting `Parallel`.

Conclusions 2 and 3 are Euclid's own corollaries of 1: 2 by the vertical angles at `G`
[Prop. 1.15], and 3 by `supplements_cong` — Prop. 1.13's working content — with no angle
addition anywhere (see the file header).

**Consumes**: `[ElemParallel]` (Post. 5), `[ElemDim]`, `[ElemSAS]`, `[ElemAngleArm]`,
`[ElemCircleRay]`, `[ElemCircleCircle]` (the last four only through Props. 1.13 and 1.15),
`[ElemAngleCN5]`, `[ElemAngles]`, and the named hypothesis `sss` (Prop. 1.8).  It replaces
what used to be an open `AngTrichotomyHyp` binder: angle trichotomy is now the theorem
`angTrichotomy_raw` (`Elements/BookI_AngTri0.lean`), which is fed exactly `sss` and
`triIneqHyp`.  One open hypothesis traded for one that every neighbouring proposition
already carries — for two, until stage V4's WS-E2 discharged the second of them,
`EquidistOffLineHyp`.
-/
theorem prop_I_29 [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] [ElemParallel P] [ElemAngleCN5 P] [ElemAngles P]
    {g h i : Line P} {A G B C H D E : P} (c : TransConfig g h i A G B C H D)
    (hpar : Parallel g h) (hE : Btw E G H) :
    AngCong A G H G H D ∧ AngCong E G B G H D ∧ SumTwoRight B G H G H D := by
  have hAG : A ≠ G := ne₁₂_of_btw c.AGB
  have hBG : B ≠ G := Ne.symm' (ne₂₃_of_btw c.AGB)
  have hDH : D ≠ H := Ne.symm' (ne₂₃_of_btw c.CHD)
  have hncAGH : ¬ Collinear A G H := not_collinear_of_off_line hAG c.Ag c.Gg c.Hg
  have hncDHG : ¬ Collinear D H G := not_collinear_of_off_line hDH c.Dh c.Hh c.Gh
  have hncBGH : ¬ Collinear B G H := not_collinear_of_off_line hBG c.Bg c.Gg c.Hg
  -- ---------------------------------------------------------------- (1) alternate angles
  have halt : AngCong A G H G H D := by
    rcases angTrichotomy_raw hncAGH hncDHG with hc | hlt | hlt
    · exact angCong_flip_right hc
    · -- `∠AGH` less: Post. 5 on the side of `A` and `C`
      exfalso
      obtain ⟨X, hXh, hXg, -⟩ :=
        ElemParallel.post_5 (Ne.symm' c.gne) c.Hh c.Hi c.Gg c.Gi (Ne.symm' c.GH)
          c.Gh c.Hg c.Ch c.Ag c.CA c.Dh c.CHD hlt
      exact hpar.2 ⟨X, hXg, hXh⟩
    · -- `∠GHD` less: Post. 5 on the side of `B` and `D`
      exfalso
      obtain ⟨X, hXg, hXh, -⟩ :=
        ElemParallel.post_5 c.gne c.Gg c.Gi c.Hh c.Hi c.GH c.Hg c.Gh c.Bg c.Dh c.BD
          c.Ag (ElemPlane.btw_symm c.AGB) hlt
      exact hpar.2 ⟨X, hXg, hXh⟩
  -- --------------------------------------------------------- (2) corresponding angles
  have hEi : On E i := on₃_of_btw (ElemPlane.btw_symm hE) c.Hi c.Gi
  have hEg : ¬ On E g := fun hEg =>
    c.gi (ElemPlane.line_unique (ne₁₂_of_btw hE) hEg c.Gg hEi c.Gi)
  have hncBGE : ¬ Collinear B G E := not_collinear_of_off_line hBG c.Bg c.Gg hEg
  have hvert : AngCong B G E H G A :=
    prop_I_15 (ElemPlane.btw_symm c.AGB) hE hncBGE
  have hcorr : AngCong E G B G H D :=
    angCong_trans'
      (angCong_trans' (ElemPlane.angCong_rev E G B)
        (angCong_trans' hvert (ElemPlane.angCong_rev H G A)))
      halt
  -- ----------------------------------------------------- (3) the same-side interior sum
  have hGA : AngCong G H D H G A := angCong_flip_right (angCong_symm halt)
  refine ⟨halt, hcorr, ⟨⟨B, G, H, A, ElemPlane.btw_symm c.AGB, hncBGH,
    angCong_refl B G H, hGA⟩, ?_⟩⟩
  intro X V Y Z hXVZ hncXVY hcong
  exact angCong_trans' hGA
    (supplements_cong (ElemPlane.btw_symm c.AGB) hXVZ hncBGH hncXVY hcong)

end TwentyNine

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else; the semantic guard is `Elements/Model.lean`. -/

/-- info: 'Elements.prop_I_27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_27

/-- info: 'Elements.prop_I_28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_28

/-- info: 'Elements.prop_I_29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_29

end Elements
