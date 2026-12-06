module

public import Elements.BookI_07
public import Elements.BookI_09_12
public import Elements.BookI_13_15

@[expose] public section


/-!
# Book I, Propositions 16–18: the exterior-angle layer

Stage E7.

* **Prop. 1.16** — for any triangle, when one side is produced, the exterior angle is
  **greater than** each of the two interior and opposite angles;
* **Prop. 1.17** — any two angles of a triangle, taken together, are less than two
  right-angles;
* **Prop. 1.18** — **not in this file.**  It was proved one stage later, at E10
  (`prop_I_18`, `Elements/BookI_18_21.lean`), by the very route this file's diagnosis
  identifies and then rules out.  The diagnosis is in "What is not in this file" below,
  together with the one ingredient it was right to say was missing at E7.

## I.16 is a STRICT INEQUALITY, and that is the whole point

Euclid's I.16 says *greater than*, and this file states and proves exactly that:
`AngLt` and nothing else.  The equality form of the exterior-angle theorem — "the exterior
angle **equals the sum of** the two interior and opposite angles" — is Prop. 1.32, it is
**not** neutral, and it appears **nowhere in this file, in any guise**.  There is no angle
addition here at all; the only angle relations used are `AngCong`, `InteriorAngle` and
`AngLt`.

The reason is circularity, not taste.  I.16 feeds I.27/I.28 (alternate angles ⟹ parallel),
which feed the existence half of Playfair, which is what makes the angle sum of a triangle
available at I.32.  A development that reached for the equality form here would be assuming
its own conclusion, and every "neutral" claim downstream of it would be worthless.

## What "the sum of two angles is less than two right-angles" means here (I.17)

There is no magnitude here and no angle-addition *operation*, so I.17's sum has to be
rendered by a relation.
The rendering is the one this base already commits to twice — at `ElemParallel.post_5`
(whose DISCLOSED DEVIATION paragraph adopts it) and at `SumTwoRight`
(`Elements/BookI_13_15.lean`): **two angles together are less than two right-angles exactly
when the first is less than the *supplement* of the second**, the supplement being the
remaining adjacent angle of any straight-line standing on a straight-line at the second's
vertex.  `supplements_cong` (Prop. 1.13's working content) is what makes that supplement
well defined up to congruence, so the rendering does not depend on which production is
chosen.

Under that rendering **I.17 *is* I.16**, pair for pair: "∠ABC and ∠BCA together are less
than two right-angles" is literally "∠ABC is less than the exterior angle ∠DCA at `C`".
That is not a shortcut taken here — it is Euclid's own proof of I.17, which cites I.16 and
then adds `∠ACB` to both sides; the addition step is exactly what the supplement rendering
lets us skip, and skipping it is what keeps the angle C.N. 2 out of the base.

## The arm asymmetry of `AngLt` — DISCLOSED

`AngLt a b c d e f` unfolds to "some ray interior to `∠def` makes, **with the arm `ed`**, an
angle congruent to `∠abc`".  Which arm carries the witness is therefore part of the token,
and the base has no way to move it: swapping it is `AngLt a b c d e f → AngLt a b c f e d`,
which needs angle transfer (Hilbert III.4 — Euclid's own Prop. 1.23, not yet available).

Consequence, stated loudly: the two clauses of `prop_I_16` come out **on opposite arms** of
the same exterior angle `∠ACD` —

* clause 1: `AngLt B A C A C D` — `∠BAC` less than `∠ACD`, witness on the arm `CA`;
* clause 2: `AngLt A B C D C A` — `∠ABC` less than `∠ACD`, witness on the arm `CD`.

Both are full "greater than" claims about the *same* exterior angle (`∠ACD` and `∠DCA` are
one angle, by the naming convention `angCong_rev`); nothing is weakened, and neither clause
is a special case of the other.  The asymmetry is an artefact of the point-indexed `AngLt`,
and it disappears at the stage that proves I.23.

## What is not in this file, and why (no `sorry`, no silent weakening)

**Scope.**  What follows is about *this file at stage E7*, not about the repository.

**Prop. 1.18 — not in this file; PROVED at stage E10.**  `prop_I_18`
(`Elements/BookI_18_21.lean`) proves it, taking exactly the "third route" set out below —
crossbar to a point `W` of `AB`, laying `AW` off along `AD`, SAS on `△ABW' ↔ △ADW`, and no
right-substitution and no transitivity anywhere.  The single ingredient this diagnosis names
as missing is what supplied it: the compound betweenness law `Btw A W' D → Btw A D C →
Btw A W' C` is the theorem `btw_outer` (`Elements/BookI_18_21.lean`), proved from
`btw_total`, `btw_asymm` and `btw_inner` — **no Pasch, no new field, no named hypothesis**,
exactly as this paragraph hoped.

*The diagnosis was correct at E7 and is not retracted.*  `btw_outer` rests on `btw_inner`,
which is a **stage-E9** theorem: it did not exist when this was written, and the file that
then held it (`Elements/BookI_12_22_23.lean`) is not one this file imports.  `btw_inner` has
since been promoted to `Elements/Order.lean`, which every Book I file does import; that is a
later fact and does not change what was available at E7.
So the route really was closed here, and it opened by machinery arriving two stages later.
The stage-E7 text follows, unchanged.

Euclid cuts off `AD ≅ AB` from the greater side `AC`, joins
`BD`, and argues: `∠ADB` is exterior to triangle `BCD`, so `∠ADB > ∠DCB` [Prop. 1.16];
`∠ADB ≅ ∠ABD` [Prop. 1.5]; "thus `∠ABC` is *much greater* than `∠ACB`".  Two of those steps
are unavailable here:

1. replacing `∠ADB` by the congruent `∠ABD` on the **greater** side of `<` is *right-hand
   substitution*, which `Elements/Axioms.lean` (`ElemAngleCN5`'s doc-comment) records as
   deliberately unassumed and which needs angle transfer;
2. "much greater" is transitivity of `AngLt`, which the same doc-comment records as
   strictly stronger than the asymmetry field that *is* assumed.

   *Both of 1 and 2 are true as statements about what is **assumed**, and both are now false
   as statements about what is **derivable**: `angLt_congr_right` and `angLt_trans` are
   theorems (`angLt_congr_right` in `Elements/BookI_AngTri0.lean`, `angLt_trans` in
   `Elements/BookI_21_24_25.lean`, stage
   E12).  That is recorded at `ElemAngleCN5`'s doc-comment, which has been corrected.  It
   makes no difference to Prop. 1.18, whose proof uses neither.*

There is a third route which needs neither, and which the next stage should take.  The
isosceles triangle `ABD` carries its own reflection: with `X` interior to `∠ADB` and
`∠BCD ≅ ∠ADX`, crossbar puts `Y` on `AB` with `Btw A Y B` and `∠ADX ≅ ∠ADY`; transferring
`AY` onto the ray `A→D` gives `Y'`, and SAS on `△AYD ↔ △AY'B` (two sides and the *common*
angle at `A`, by arm-invariance) yields `∠ADY ≅ ∠ABY'` — the arms land correctly, so no
right-substitution and no transitivity is wanted.  It fails on a **fourth** missing
ingredient: to see `Y'` inside `∠ABC` one needs `Btw A Y' D → Btw A D C → Btw A Y' C`, i.e.
**transitivity of betweenness**, and `Elements/Order.lean` has no compound betweenness law
of that shape (`btw_of_onRay_extend` extends along a ray; it does not compose two segments).
Deriving it from Pasch is standard order theory and is not I.18's business; stating I.18
with it as a named hypothesis would put a piece of Hilbert's group II into a proposition's
signature for no gain.  Recorded for the stage that adds `btw_trans` to `Order.lean`.

## Liveness (DESIGN.md §7)

`ElemAngles.crossbar` was re-designated at stage E5 after I.9/I.10 finished without it.
**I.16 and I.17 also finish without it**: Euclid's I.16 never takes a given ray into an
angle's interior — it *produces* the interior ray by bisection and reads its interiority off
plane separation.  No declaration in this file takes `[ElemAngles P]`, so neither `crossbar`
nor `post_4` is consumed *here*.  Per §7's rule that is a finding, not a shrug.

**CORRECTION.**  This paragraph used to add "so `post_4` still has no consumer either", and
to leave the impression that `crossbar` had none.  That was already wrong when written:
`crossbar` acquired its first consumer one stage earlier, at E6, in `prop_I_7_dichotomy`
(`Elements/BookI_07.lean`; called in its own proof and twice more in that file) — and this
file *imports*
`Elements/BookI_07`.  `post_4`'s statement was correct at E7; it acquired its first consumer
at E14, `prop_I_31` (`Elements/BookI_30_34.lean`).  Both claims are about *this file*
only, and are true read that way.

Postulate-5 neutrality: **nothing here takes `[ElemParallel P]`.**
-/

namespace Elements

universe u

section Helpers

/-! The helpers below are `private`: each duplicates or generalises a step that other
stage files also needed, and promoting them centrally is a coordinator decision (this stage
owns one file). -/

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  `Collinear` is a property of the *set* of the three points; the one
transposition used here. -/
private theorem coll₁₂ {A B C : P} (h : Collinear A B C) : Collinear B A C :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₂, h₁, h₃⟩

/-- AUXILIARY.  **A line meets another line in at most one point.**  If `l` carries `O` and
misses `A`, and `n` carries `O`, `A` and `X`, then `l` misses every point `X ≠ O` of `n`.
Euclid reads this off the diagram at every "the straight-line cuts it at that point only". -/
private theorem off_of_line {O A X : P} {l n : Line P} (hOl : On O l) (hAl : ¬ On A l)
    (hOn : On O n) (hAn : On A n) (hXn : On X n) (hXO : X ≠ O) : ¬ On X l := fun hXl =>
  hAl (by rw [ElemPlane.line_unique hXO hXl hOl hXn hOn]; exact hAn)

end Helpers

/-! ############################################################################
    # §1  Vertical angles carry `AngLt`
    ############################################################################ -/

section Vertical

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY.  **`AngLt` transports across vertical angles.**

If `∠abc < ∠def`, and the two arms of `∠def` are produced through the vertex — `Btw d e d'`
and `Btw f e f'` — then `∠abc < ∠d'ef'`, the vertically opposite angle, *with the witness on
the corresponding arm* `ed'`.

This is not right-hand substitution (which is unassumed and unavailable, see the file
header): nothing is transported into a merely *congruent* angle.  The interior witness `X`
of `∠def` is **produced through the vertex** to `X'`, which plane separation puts inside
`∠d'ef'`, and Prop. 1.15 identifies `∠deX` with `∠d'eX'`.  It is Euclid's own move at
Prop. 1.16 ("`BCG` — that is to say `ACD`"), carried out rather than waved at.

No non-degeneracy premise is needed: `AngLt d e f`-hood already forces `∠def` to be a
genuine angle, since its interior witness is off both arms' lines.

**Consumes**: `[ElemDim]`, `[ElemSAS]`, `[ElemAngleArm]`, `[ElemCircleRay]`,
`[ElemCircleCircle]` — all five only through `prop_I_15`.  Not `[ElemAngles]`, not
`[ElemAngleCN5]`, not `[ElemParallel]`.
-/
theorem angLt_vertical [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P]
    {a b c d e f d' f' : P}
    (hd : Btw d e d') (hf : Btw f e f') (h : AngLt a b c d e f) :
    AngLt a b c d' e f' := by
  obtain ⟨X, hint, hcong⟩ := h
  have hde : d ≠ e := ne₁₂_of_btw hd
  have hfe : f ≠ e := ne₁₂_of_btw hf
  have hed' : e ≠ d' := ne₂₃_of_btw hd
  have hef' : e ≠ f' := ne₂₃_of_btw hf
  obtain ⟨p, hdp, hep, hd'p⟩ := ElemPlane.btw_collinear hd
  obtain ⟨q, hfq, heq, hf'q⟩ := ElemPlane.btw_collinear hf
  -- `X` is off both arms' lines, so it is not the vertex
  obtain ⟨g, hdg, heg⟩ := ElemPlane.post_1 hde
  have hsg : SameSide g X f := hint.1 g heg hdg
  have hXg : ¬ On X g := hsg.1
  have hXe : X ≠ e := fun he => hXg (by rw [he]; exact heg)
  -- produce `Xe` beyond the vertex  [Post. 2]
  obtain ⟨X', hXX'⟩ := ElemPlane.btw_extend hXe
  obtain ⟨n, hXn, hen, hX'n⟩ := ElemPlane.btw_collinear hXX'
  have hX'e : X' ≠ e := Ne.symm' (ne₂₃_of_btw hXX')
  -- off-line facts, uniformly: any line through `e` missing `X` also misses `X'`
  have key : ∀ (l : Line P), On e l → ¬ On X l → ¬ On X' l := by
    intro l hel hXl hX'l
    exact hXl (by rw [ElemPlane.line_unique hX'e hX'l hel hX'n hen]; exact hXn)
  refine ⟨X', ⟨fun l hel hd'l => ?_, fun l hel hf'l => ?_⟩, ?_⟩
  · -- the arm `ed'`: `X'` and `f'` are both cut off from `X`, resp. `f`, by `l`
    have hdl : On d l := by
      rw [ElemPlane.line_unique hed' hel hd'l hep hd'p]; exact hdp
    have hs : SameSide l X f := hint.1 l hel hdl
    have hX'l : ¬ On X' l := key l hel hs.1
    have hf'l : ¬ On f' l := by
      intro hf'l
      exact hs.2.1 (by rw [ElemPlane.line_unique hef' hel hf'l heq hf'q]; exact hfq)
    have s₁ : Sep l X' f :=
      sep_of_sep_of_sameSide (sep_symm ⟨hs.1, hX'l, e, hel, hXX'⟩) hs
    exact sameSide_of_sep_of_sep (sep_symm s₁) ⟨hs.2.1, hf'l, e, hel, hf⟩
  · -- the arm `ef'`: the same argument with the two arms exchanged
    have hfl : On f l := by
      rw [ElemPlane.line_unique hef' hel hf'l heq hf'q]; exact hfq
    have hs : SameSide l X d := hint.2 l hel hfl
    have hX'l : ¬ On X' l := key l hel hs.1
    have hd'l : ¬ On d' l := by
      intro hd'l
      exact hs.2.1 (by rw [ElemPlane.line_unique hed' hel hd'l hep hd'p]; exact hdp)
    have s₁ : Sep l X' d :=
      sep_of_sep_of_sameSide (sep_symm ⟨hs.1, hX'l, e, hel, hXX'⟩) hs
    exact sameSide_of_sep_of_sep (sep_symm s₁) ⟨hs.2.1, hd'l, e, hel, hd⟩
  · -- `∠deX ≅ ∠d'eX'`  [Prop. 1.15, vertical angles]
    have hncdeX : ¬ Collinear d e X := not_collinear_of_off_line hde hdg heg hXg
    have hvert : AngCong d e X X' e d' := prop_I_15 hd hXX' hncdeX
    exact angCong_trans' (angCong_trans' hcong hvert) (ElemPlane.angCong_rev X' e d')

end Vertical

/-! ############################################################################
    # §2  Proposition 1.16 — the exterior angle is GREATER
    ############################################################################ -/

section Sixteen

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.16, first clause.**

> "For any triangle, when one of the sides is produced, the external angle is greater than
> each of the internal and opposite angles."

Triangle `ABC`, side `BC` produced beyond `C` to `D`.  This clause is the one at the
*remote* vertex `A`: `∠BAC` is **less than** the exterior angle `∠ACD`.

**Euclid's own proof**, with each of his diagram-readings named.  Cut `AC` in half at `E`
[Prop. 1.10]; join `BE` and produce it beyond `E` to `F` with `EF ≅ EB` [Post. 2 + Prop. 1.3,
here `segment_transfer`]; join `FC`.  Then `AE ≅ EC`, `EB ≅ EF`, and `∠AEB ≅ ∠CEF` because
they are vertically opposite [Prop. 1.15]; so `∠EAB ≅ ∠ECF` [Prop. 1.4, i.e. SAS].  Finally
`F` falls **inside** the angle `∠ACD` — the step Fitzpatrick footnotes as an implicit
assumption of Euclid's, and which is proved here rather than assumed: `F` and `D` are cut off
from `B` by the line `AC` (crossings at `E` and at `C`), and `F` is on the same side of the
line `BC` as `E`, hence as `A`.  Therefore `∠ACF < ∠ACD` [C.N. 5 in configuration form,
`cn5_angLt_of_interior`, which costs no assumption], and `∠BAC ≅ ∠ACF` re-bases the lesser
side [`angLt_congr_left`].

Arm-invariance is what lets `∠EAB` be renamed `∠CAB` (`E` on the ray `A→C`) and `∠ECF` be
renamed `∠ACF` (`E` on the ray `C→A`); Euclid does both silently, and `ElemAngleArm`'s
doc-comment names this very proposition as one of its consumers.

**STRICT INEQUALITY ONLY.**  Nothing here computes, states or presupposes the *sum* of
`∠BAC` and `∠ABC`; see the file header for why that matters.

**Named hypothesis threaded** (lesson-L5 protocol, not a field, not an axiom): `sss` — the
one hypothesis `prop_I_10` still has.  Euclid's I.16 bisects `AC`, and I.10's proof in this
development is the one that needs SSS (pending Prop. 1.8).

*Stage V4 (WS-E2).*  A second hypothesis, `bis : EquidistOffLineHyp P`, was threaded here
until stage V4, for the perpendicular-bisector non-degeneracy that I.10 needs.  It is gone:
`prop_I_10` obtains that step from `equidist_off_line` (`Elements/BookI_Equidist.lean`),
which is proved outright.  The old circularity caveat — "`EquidistOffLineHyp`'s doc-comment
warns against proving *it* from I.16; we consume it, we do not prove it" — is therefore moot
on this path: nothing here assumes it.  `[ElemAngleCN5 P]` in the signature below is the
price, inherited through I.10.
-/
theorem prop_I_16_remote [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P} (hnc : ¬ Collinear A B C) (hD : Btw B C D) :
    AngLt B A C A C D := by
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hBC : B ≠ C := ne₁₂_of_btw hD
  have hDC : D ≠ C := Ne.symm' (ne₂₃_of_btw hD)
  -- the line `AC`, and `B` off it
  obtain ⟨k, hAk, hCk⟩ := ElemPlane.post_1 hAC
  have hBk : ¬ On B k := fun h => hnc ⟨k, hAk, h, hCk⟩
  -- the line `BC`, carrying `D`, and `A` off it
  obtain ⟨m, hBm, hCm⟩ := ElemPlane.post_1 hBC
  have hDm : On D m := on₃_of_btw hD hBm hCm
  have hAm : ¬ On A m := fun h => hnc ⟨m, h, hBm, hCm⟩
  have hDk : ¬ On D k := off_of_line hCk hBk hCm hBm hDm hDC
  -- cut `AC` in half at `E`  [Prop. 1.10]
  obtain ⟨E, hAEC, hAEEC⟩ := prop_I_10 hAC
  have hEk : On E k := onMid_of_btw hAEC hAk hCk
  have hAE : A ≠ E := ne₁₂_of_btw hAEC
  have hEC : E ≠ C := ne₂₃_of_btw hAEC
  have hBE : B ≠ E := fun he => hBk (by rw [he]; exact hEk)
  have hEm : ¬ On E m := off_of_line hCm hAm hCk hAk hEk hEC
  -- join `BE`, produce beyond `E`, and cut off `EF ≅ EB`  [Post. 2 + Prop. 1.3]
  obtain ⟨F₀, hBEF₀⟩ := ElemPlane.btw_extend hBE
  obtain ⟨F, hFray, hFE, hEFEB⟩ :=
    segment_transfer (P := P) (ne₂₃_of_btw hBEF₀) (Ne.symm' hBE)
  have hBEF : Btw B E F := btw_of_onRay_extend hBEF₀ hFray hFE
  have hFB : F ≠ B := Ne.symm' (ne₁₃_of_btw hBEF)
  obtain ⟨n, hBn, hEn, hFn⟩ := ElemPlane.btw_collinear hBEF
  have hFk : ¬ On F k := off_of_line hEk hBk hEn hBn hFn hFE
  have hFm : ¬ On F m := off_of_line hBm hEm hBn hEn hFn hFB
  -- `F` lies INSIDE the exterior angle `∠ACD`
  have hFD : SameSide k F D :=
    sameSide_of_sep_of_sep ⟨hBk, hFk, E, hEk, hBEF⟩ ⟨hBk, hDk, C, hCk, hD⟩
  have hFA : SameSide m F A :=
    sameSide_trans (sameSide_of_onRay hBm (onRay_of_btw hBEF) hFB hEm hFm)
      (sameSide_of_btw_end hAEC hCm hAm)
  have hInt : InteriorAngle A C D F :=
    interiorAngle_mk hAC hDC hCk hAk hCm hDm hFD hFA
  -- `∠EAB ≅ ∠ECF`  [Prop. 1.4, on the vertical angles at `E`]
  have hncAEB : ¬ Collinear A E B := not_collinear_of_off_line hAE hAk hEk hBk
  have hncEAB : ¬ Collinear E A B := fun h => hncAEB (coll₁₂ h)
  have hncECF : ¬ Collinear E C F := not_collinear_of_off_line hEC hEk hCk hFk
  obtain ⟨-, hEAB, -⟩ :=
    ElemSAS.sas hncEAB hncECF (segCong_flip_left hAEEC) (segCong_symm hEFEB)
      (angCong_flip_right (prop_I_15 hAEC hBEF hncAEB))
  -- rename the arms: `∠BAC ≅ ∠CAB ≅ ∠EAB ≅ ∠ECF ≅ ∠ACF`
  have hchain : AngCong B A C A C F :=
    angCong_trans'
      (angCong_trans' (ElemPlane.angCong_rev B A C)
        (ElemAngleArm.arm (onRay_of_btw_mid hAEC) (Ne.symm' hAE) : AngCong C A B E A B))
      (angCong_trans' hEAB
        (ElemAngleArm.arm (onRay_of_btw (ElemPlane.btw_symm hAEC)) hAC :
          AngCong E C F A C F))
  exact angLt_congr_left (cn5_angLt_of_interior hInt) (angCong_symm hchain)

/--
**Proposition 1.16, second clause** — the same exterior angle, the *adjacent* interior
opposite angle.

Triangle `ABC` with `BC` produced beyond `C` to `D`: `∠ABC` is **less than** `∠DCA`.

Euclid's "similarly, by having cut `BC` in half, it can be shown that `BCG` — that is to say
`ACD` — is also greater than `ABC`", discharged in full.  The first clause, applied to the
same triangle with `AC` produced beyond `C` to `G` [Post. 2], gives `∠ABC < ∠BCG`; and
`∠BCG` and `∠ACD` are vertically opposite, so `angLt_vertical` carries the inequality across
— with the witness landing on the arm `CD`.  See the file header on why the arm differs from
the first clause's, and why that is a disclosure and not a weakening.
-/
theorem prop_I_16_adjacent [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P} (hnc : ¬ Collinear A B C) (hD : Btw B C D) :
    AngLt A B C D C A := by
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨G, hACG⟩ := ElemPlane.btw_extend hAC
  have hncBAC : ¬ Collinear B A C := fun h => hnc (coll₁₂ h)
  exact angLt_vertical hD (ElemPlane.btw_symm hACG)
    (prop_I_16_remote hncBAC hACG)

/--
**Proposition 1.16.**

> "For any triangle, when one of the sides is produced, the external angle is greater than
> each of the internal and opposite angles."

Both clauses together, for the triangle `ABC` with `BC` produced to `D`.  **Strict
inequality**, in neutral geometry: no `[ElemParallel P]`, and no angle sum anywhere.
-/
theorem prop_I_16 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P} (hnc : ¬ Collinear A B C) (hD : Btw B C D) :
    AngLt B A C A C D ∧ AngLt A B C D C A :=
  ⟨prop_I_16_remote hnc hD, prop_I_16_adjacent hnc hD⟩

end Sixteen

/-! ############################################################################
    # §3  Proposition 1.17
    ############################################################################ -/

section Seventeen

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.17.**

> "For any triangle, (the sum of) two angles taken together in any (possible way) is less
> than two right-angles."

`ABC` a triangle, `BC` produced beyond `C` to `D`, and `CB` produced beyond `B` to `E`.  The
three pairings, each in the supplement rendering the file header explains (and which
`ElemParallel.post_5` and `SumTwoRight` already commit this base to) — "the first is less
than the supplement of the second":

* `∠BAC` with `∠ACB` — `AngLt B A C A C D`;
* `∠ABC` with `∠BCA` — `AngLt A B C D C A`;
* `∠BAC` with `∠ABC` — `AngLt B A C A B E`.

Those are all three of Euclid's pairings; nothing is omitted.

**The proof is Euclid's, minus his addition step.**  He says: `∠ACD` is exterior, hence
greater than `∠ABC` [Prop. 1.16]; add `∠ACB` to both; but `∠ACD` and `∠ACB` together are two
right-angles [Prop. 1.13]; hence `∠ABC` and `∠BCA` are less than two right-angles.  In the
supplement rendering, the last two sentences *are* the first: "less than two right-angles
together with `∠BCA`" means "less than the supplement of `∠BCA`", and the supplement of
`∠BCA` is `∠ACD`.  So I.17 is I.16 read through the rendering — no addition is performed
and no angle C.N. 2 is invoked, which is exactly the economy `supplements_cong` bought at
stage E3.  (C.N. 2 for angles is not a *field* of this base, but neither is it unavailable:
it is *derived*, `NeutralAngleCN.angSumCongr_neutral`.  I.17 simply does not need it.)

The third pairing is the first clause of I.16 applied to the same triangle with the *other*
side produced (`CB` beyond `B`).
-/
theorem prop_I_17 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D E : P} (hnc : ¬ Collinear A B C) (hD : Btw B C D) (hE : Btw C B E) :
    AngLt B A C A C D ∧ AngLt A B C D C A ∧ AngLt B A C A B E := by
  have hncACB : ¬ Collinear A C B := fun h => hnc h.perm₂₃
  refine ⟨prop_I_16_remote hnc hD, prop_I_16_adjacent hnc hD, ?_⟩
  exact angLt_congr_left (prop_I_16_remote hncACB hE)
    (ElemPlane.angCong_rev C A B)

end Seventeen

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else; the semantic guard is `Elements/Model.lean`. -/

/-- info: 'Elements.angLt_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angLt_vertical

/-- info: 'Elements.prop_I_16_remote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_16_remote

/-- info: 'Elements.prop_I_16_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_16_adjacent

/-- info: 'Elements.prop_I_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_16

/-- info: 'Elements.prop_I_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_17

end Elements
