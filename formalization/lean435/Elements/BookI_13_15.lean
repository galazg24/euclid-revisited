module

public import Elements.BookI

@[expose] public section


/-!
# Book I, Propositions 13–15: the supplement layer

Stage E3.  Three propositions about the pair of adjacent angles a straight-line makes when
it stands on a straight-line:

* **Prop. 1.13** — a straight-line standing on a straight-line makes either two
  right-angles or angles whose sum equals two right-angles;
* **Prop. 1.14** — the converse: two straight-lines on opposite sides of a straight-line,
  making adjacent angles whose sum equals two right-angles, are straight-on with one
  another;
* **Prop. 1.15** — vertical angles are equal.

## How "the sum equals two right-angles" is expressed, with no magnitude

There is no `Ang`, no addition, no `π`.  Two angles cannot be added here, so
"their sum equals two right-angles" has to be rendered by a relation.  The rendering used
is the one this base already commits to at `ElemParallel.post_5` (whose DISCLOSED DEVIATION
paragraph names Prop. 1.13 as the equivalence that licenses it): **a pair of angles sums to
two right-angles exactly when it is, member for member, the pair of adjacent angles made by
some straight-line standing on some straight-line.**  That is `SumTwoRight` below, in a
two-clause form — one linear pair realises the two angles, and *every* linear pair realising
the first realises the second.  The second clause is the whole content; without it the
notion would be trivially true of the configuration one starts from.

Semantic check against the intended plane: the second clause says that the supplement of an
angle is well defined up to congruence, so `SumTwoRight ∠1 ∠2` holds iff `∠2 = π − ∠1`,
i.e. iff their sum is `π`.  **Disclosed limitation**: `SumTwoRight` is a `∀`-statement over
realising configurations, so it is *weak* about angles that no linear pair realises.  It is
never used that way here — every consumer supplies the configuration.

## What the layer actually rests on

The load-bearing theorem is `supplements_cong`: **supplements of equal angles are equal**.
It is Euclid's Prop. 1.13 doing its work, and everything else in this file is a corollary of
it.  It is *proved*, not assumed, and the proof is not Euclid's: see its doc-comment for the
disclosure and for why Euclid's own route is unavailable in this base.

That is literal, and at V4/WS-H it was made literal in the proof terms too: Prop. 1.13's
discriminating case needs the vertical-angle fact of Prop. 1.15, and until then it took it
by *calling* `prop_I_15`, which made 1.13 → 1.15 a forward proposition edge — one of the
only two direct rows of `tools/forward-edges.ledger`.  It now takes it from
`supplements_cong`, so no proposition in this file depends on another
(`docs/PLAN-V4.md` D3(ii)).

## Liveness FINDING (DESIGN.md §7's rule: a designated proposition done without its
designated consumer is a finding, not a shrug)

`ElemAngles.post_4` ("all right-angles are equal") was designated in DESIGN.md §2/§7 as
first consumed at **I.11/I.13**.  **I.13 is proved here without it**, and so are I.14 and
I.15 — *no declaration in this file takes `[ElemAngles P]` at all*, so neither `post_4` nor
`crossbar` is consumed.  The reason is structural: Euclid reaches "two right-angles" by
erecting the perpendicular of Prop. 1.11 and *adding* angles, which needs the angle C.N. 2
that this base deliberately does not have; the supplement rendering above reaches the same
conclusion through congruence alone, and congruence of *right* angles is exactly what
`post_4` would supply and what is not needed.  `post_4`'s first consumer must therefore be
re-designated by the stage that owns I.11 (or by whichever proposition first compares two
right angles constructed independently).

Likewise the gap ledger in `Elements/Axioms.lean` reserves "C.N. 2 / C.N. 3 for ANGLES
(adjacent-angle additivity) — first consumer I.13".  **No such field was needed and none is
added**: what Euclid gets by adding and subtracting angles is got here by
`supplements_cong` out of SAS, segment transfer and arm-invariance.  See §"What replaces
angle addition" in `supplements_cong`'s doc-comment.

Postulate-5 neutrality: nothing here takes `[ElemParallel P]`.
-/

namespace Elements

universe u

section Helpers

/-! The five auxiliaries below are `private`: each is a plausible promotion candidate for
`Elements/Basic.lean` or `Elements/Order.lean`, but this stage owns only this file, and two
sibling files were being written concurrently.  `private` makes a name clash across those
files impossible; promoting them centrally is a coordinator decision. -/

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  `Collinear` is a property of the *set* of the three points; the two
transpositions used in this file. -/
private theorem collPerm₁₂ {A B C : P} (h : Collinear A B C) : Collinear B A C :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₂, h₁, h₃⟩

/-- AUXILIARY.  Reverse the triple. -/
private theorem collPerm₁₃ {A B C : P} (h : Collinear A B C) : Collinear C B A :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₃, h₂, h₁⟩

/-- AUXILIARY.  **Producing a side of a triangle leaves a triangle.**  If `ABC` is a genuine
triangle and `AB` is produced beyond `B` to `D`, then `DBC` is a genuine triangle.  Euclid
reads this off the diagram at every "produce `AB` to `D`". -/
private theorem not_collinear_shift {A B C D : P} (hnc : ¬ Collinear A B C) (h : Btw A B D) :
    ¬ Collinear D B C := by
  intro hcol
  obtain ⟨k, hDk, hBk, hCk⟩ := hcol
  obtain ⟨l, hAl, hBl, hDl⟩ := ElemPlane.btw_collinear h
  exact hnc ⟨l, hAl, hBl, ElemPlane.line_unique (Ne.symm' (ne₂₃_of_btw h)) hDl hBl hDk hBk ▸ hCk⟩

/-- AUXILIARY.  A non-origin point of a ray whose defining point is off a line through the
origin is itself off that line. -/
private theorem not_on_of_onRay {B C X : P} {g : Line P} (hBC : B ≠ C) (hBg : On B g)
    (hCg : ¬ On C g) (h : OnRay B C X) (hXB : X ≠ B) : ¬ On X g := by
  intro hXg
  obtain ⟨k, hBk, hCk⟩ := ElemPlane.post_1 hBC
  exact hCg (ElemPlane.line_unique hXB hXg hBg (on_of_onRay h hBC hBk hCk) hBk ▸ hCk)

/-- AUXILIARY.  **Arm-invariance on the second arm.**  `ElemAngleArm.arm` moves the *first*
arm's defining point; the second follows by the naming convention `angCong_rev`, applied
twice.  (This is the "moving the second follows by `angCong_rev`" clause of the
`ElemAngleArm` doc-comment, cashed.) -/
private theorem angCong_arm₂ [ElemAngleArm P] {V X Y Y' : P} (h : OnRay V Y Y') (hne : Y' ≠ V) :
    AngCong X V Y X V Y' :=
  angCong_trans' (ElemPlane.angCong_rev X V Y)
    (angCong_trans' (ElemAngleArm.arm h hne) (ElemPlane.angCong_rev Y' V X))

end Helpers

section Supplements

variable {P : Type u} [ElemPlane P]

/--
**"The two angles together equal two right-angles", with no magnitude.**

`SumTwoRight a b c d e f` says: (i) there is a straight-line standing on a straight-line
whose two adjacent angles are `∠abc` and `∠def` respectively, and (ii) *every* such
standing which realises `∠abc` as its first adjacent angle realises `∠def` as its second.

Clause (ii) is the content — it says the supplement of an angle is well defined up to
congruence, which in the intended plane is exactly `∠def = π − ∠abc`.  Clause (i) keeps the
notion from being vacuously true of angles no linear pair realises.  See this file's header
for the disclosure, and `ElemParallel.post_5` for the same rendering used as a hypothesis.
-/
def SumTwoRight (a b c d e f : P) : Prop :=
  (∃ X V Y Z : P, Btw X V Z ∧ ¬ Collinear X V Y ∧
      AngCong a b c X V Y ∧ AngCong d e f Y V Z) ∧
  (∀ {X V Y Z : P}, Btw X V Z → ¬ Collinear X V Y →
      AngCong a b c X V Y → AngCong d e f Y V Z)

/--
**Supplements of equal angles are equal — the working content of Prop. 1.13.**

If `BC` stands on the straight-line `AD` at `B`, and `B'C'` stands on `A'D'` at `B'`, and
`∠ABC ≅ ∠A'B'C'`, then the remaining adjacent angles are equal: `∠CBD ≅ ∠C'B'D'`.

**Proved — and NOT by Euclid's route; disclosed.**  Euclid's Prop. 1.13 erects the
perpendicular `BE` of Prop. 1.11 and then *adds* angles ("`CBE` is equal to the two angles
`CBA` and `ABE`, let `EBD` be added to both [C.N. 2]").  Two things block that here.  First,
adjacent-angle additivity — C.N. 2/C.N. 3 for angles — is not in this base; the gap ledger
in `Elements/Axioms.lean` reserved it with I.13 as its designated first consumer, and the
finding of this stage is that **it is not needed**.  Second, Prop. 1.11 belongs to another
stage's scope, and taking it as a hypothesis would import a construction this proof can do
without.

### What replaces angle addition

Hilbert's route (his Theorem 14), which consumes only what this track already *proves* or
already assumes.  Transfer `B'A'`, `B'C'`, `B'D'` onto the rays `BA`, `BC`, `BD` — segment
transfer is a **theorem** of this track (`segment_transfer`, from Props. 1.2/1.3), not an
axiom — landing on `A₁`, `C₁`, `D₁`.  Then three applications of SAS walk the congruence
across the figure:

1. `△BA₁C₁ ≅ △B'A'C'`  (two sides and the given angle at `B`);
2. `△A₁D₁C₁ ≅ △A'D'C'`  (the whole base `A₁D₁ ≅ A'D'` by **C.N. 2 for segments**, which is
   in the base as `cn2_seg`, plus the angle at `A₁` carried over from 1);
3. `△D₁BC₁ ≅ △D'B'C'`, whose angle at `B` is the conclusion.

Arm-invariance (`ElemAngleArm.arm`) is what lets each angle be renamed between its two
descriptions — `∠BA₁C₁` and `∠D₁A₁C₁` are the same angle because `B` lies on the ray
`A₁→D₁`.  Euclid does this renaming silently throughout (see `ElemAngleArm`'s doc-comment);
it is the one place where the point-indexed `AngCong` of this base costs something.

**Consumes**: `[ElemDim]`, `[ElemSAS]`, `[ElemAngleArm]`, `[ElemCircleRay]`,
`[ElemCircleCircle]` — the last two only through `segment_transfer`.  Not `[ElemAngles]`
(no Post. 4, no crossbar), not `[ElemAngleCN5]`, and **not** `[ElemParallel]`.
-/
theorem supplements_cong [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D A' B' C' D' : P}
    (h : Btw A B D) (h' : Btw A' B' D')
    (hnc : ¬ Collinear A B C) (hnc' : ¬ Collinear A' B' C')
    (hc : AngCong A B C A' B' C') :
    AngCong C B D C' B' D' := by
  -- the six distinctness facts Euclid's diagram carries
  have hBA : B ≠ A := Ne.symm' (ne₁₂_of_btw h)
  have hBD : B ≠ D := ne₂₃_of_btw h
  have hB'A' : B' ≠ A' := Ne.symm' (ne₁₂_of_btw h')
  have hB'D' : B' ≠ D' := ne₂₃_of_btw h'
  have hBC : B ≠ C := ne₁₃_of_not_collinear (fun hx => hnc (collPerm₁₂ hx))
  have hB'C' : B' ≠ C' := ne₁₃_of_not_collinear (fun hx => hnc' (collPerm₁₂ hx))
  -- transfer the three primed sides onto the three unprimed rays  [Prop. 1.3]
  obtain ⟨A₁, hA₁ray, hA₁B, hA₁seg⟩ := segment_transfer (P := P) hBA hB'A'
  obtain ⟨C₁, hC₁ray, hC₁B, hC₁seg⟩ := segment_transfer (P := P) hBC hB'C'
  obtain ⟨D₁, hD₁ray, hD₁B, hD₁seg⟩ := segment_transfer (P := P) hBD hB'D'
  -- the two base lines
  obtain ⟨g, hBg, hAg⟩ := ElemPlane.post_1 hBA
  have hCg : ¬ On C g := fun hx => hnc ⟨g, hAg, hBg, hx⟩
  have hA₁g : On A₁ g := on_of_onRay hA₁ray hBA hBg hAg
  have hDg : On D g := on₃_of_btw h hAg hBg
  have hD₁g : On D₁ g := on_of_onRay hD₁ray hBD hBg hDg
  have hC₁g : ¬ On C₁ g := not_on_of_onRay hBC hBg hCg hC₁ray hC₁B
  obtain ⟨g', hB'g', hA'g'⟩ := ElemPlane.post_1 hB'A'
  have hC'g' : ¬ On C' g' := fun hx => hnc' ⟨g', hA'g', hB'g', hx⟩
  have hD'g' : On D' g' := on₃_of_btw h' hA'g' hB'g'
  -- the transferred points still straddle `B`
  have hA₁BD : Btw A₁ B D :=
    ElemPlane.btw_symm (btw_of_onRay_extend (ElemPlane.btw_symm h) hA₁ray hA₁B)
  have hA₁BD₁ : Btw A₁ B D₁ := btw_of_onRay_extend hA₁BD hD₁ray hD₁B
  -- (1)  △BA₁C₁ ≅ △B'A'C'
  have e1 : AngCong A₁ B C₁ A' B' C' :=
    angCong_trans'
      (angCong_symm (angCong_trans' (ElemAngleArm.arm hA₁ray hA₁B :
        AngCong A B C A₁ B C) (angCong_arm₂ hC₁ray hC₁B))) hc
  have nc1 : ¬ Collinear B A₁ C₁ := not_collinear_of_off_line (Ne.symm' hA₁B) hBg hA₁g hC₁g
  have nc1' : ¬ Collinear B' A' C' := fun hx => hnc' (collPerm₁₂ hx)
  obtain ⟨s1, a1, -⟩ := ElemSAS.sas nc1 nc1' hA₁seg hC₁seg e1
  -- (2)  △A₁D₁C₁ ≅ △A'D'C'  — the whole base by C.N. 2 for segments
  have hbase : SegCong A₁ D₁ A' D' :=
    ElemPlane.cn2_seg hA₁BD₁ h' (segCong_flip_right (segCong_flip_left hA₁seg)) hD₁seg
  have e2 : AngCong D₁ A₁ C₁ D' A' C' :=
    angCong_trans'
      (angCong_trans' (ElemAngleArm.arm (onRay_of_btw_mid hA₁BD₁)
        (Ne.symm' (ne₁₂_of_btw hA₁BD₁)) : AngCong D₁ A₁ C₁ B A₁ C₁) a1)
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid h') (Ne.symm' (ne₁₂_of_btw h')) :
        AngCong D' A' C' B' A' C'))
  have nc2 : ¬ Collinear A₁ D₁ C₁ :=
    not_collinear_of_off_line (ne₁₃_of_btw hA₁BD₁) hA₁g hD₁g hC₁g
  have nc2' : ¬ Collinear A' D' C' :=
    not_collinear_of_off_line (ne₁₃_of_btw h') hA'g' hD'g' hC'g'
  obtain ⟨s2, a2, -⟩ := ElemSAS.sas nc2 nc2' hbase s1 e2
  -- (3)  △D₁BC₁ ≅ △D'B'C'
  have e3 : AngCong B D₁ C₁ B' D' C' :=
    angCong_trans'
      (angCong_trans' (angCong_symm (ElemAngleArm.arm
        (onRay_of_btw_mid (ElemPlane.btw_symm hA₁BD₁)) (ne₂₃_of_btw hA₁BD₁) :
          AngCong A₁ D₁ C₁ B D₁ C₁)) a2)
      (ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm h')) (ne₂₃_of_btw h') :
        AngCong A' D' C' B' D' C')
  have nc3 : ¬ Collinear D₁ B C₁ := not_collinear_of_off_line hD₁B hD₁g hBg hC₁g
  have nc3' : ¬ Collinear D' B' C' :=
    not_collinear_of_off_line (Ne.symm' hB'D') hD'g' hB'g' hC'g'
  obtain ⟨-, a3, -⟩ :=
    ElemSAS.sas nc3 nc3' (segCong_flip_right (segCong_flip_left hD₁seg)) s2 e3
  -- rename the arms back: `D₁ → D` and `C₁ → C`
  have final : AngCong D B C D' B' C' :=
    angCong_trans'
      (angCong_trans' (angCong_arm₂ hC₁ray hC₁B : AngCong D B C D B C₁)
        (ElemAngleArm.arm hD₁ray hD₁B : AngCong D B C₁ D₁ B C₁)) a3
  exact angCong_trans' (angCong_trans' (ElemPlane.angCong_rev C B D) final)
    (ElemPlane.angCong_rev D' B' C')

end Supplements

section Props

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.15.**

> "If two straight-lines cut one another then they make the vertically opposite angles equal
> to one another."

Two straight-lines cutting at `E` — `Btw A E B` and `Btw C E D` — make `∠AEC ≅ ∠DEB`.

Euclid's own proof, with the sums replaced by the supplement relation: `∠AEC` and `∠CEB` are
the adjacent angles of `AB` at `E`; `∠DEB` and `∠BEC` are the adjacent angles of `CD` at
`E`; the two *first* members are the same angle (`angCong_rev`), so the two *second* members
are equal by `supplements_cong` — which is what Euclid's "subtract the common angle `CEB`
from two right-angles twice" comes to here.  The proposition is therefore `supplements_cong`
plus angle-reversal bookkeeping, and nothing else.

`¬ Collinear A E C` is Def. 1.8's "not lying in a straight-line" for the angle at the
crossing; it is Euclid's "cut one another" (two *distinct* lines), not an extra hypothesis.

Prop. 1.13's discriminating case needs this same fact at one particular configuration.  It
does **not** obtain it from here: see that proof's third `have`, and the disclosure in its
doc-comment.
-/
theorem prop_I_15 [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D E : P} (h₁ : Btw A E B) (h₂ : Btw C E D) (hnc : ¬ Collinear A E C) :
    AngCong A E C D E B := by
  have n1 : ¬ Collinear B E C := not_collinear_shift hnc h₁
  have n2 : ¬ Collinear C E B := fun hx => n1 (collPerm₁₃ hx)
  have key : AngCong B E D C E A :=
    supplements_cong h₂ (ElemPlane.btw_symm h₁) n2 n1 (ElemPlane.angCong_rev C E B)
  exact angCong_trans' (angCong_trans' (ElemPlane.angCong_rev A E C) (angCong_symm key))
    (ElemPlane.angCong_rev B E D)

/--
**Proposition 1.13.**

> "If a straight-line stood on a(nother) straight-line makes angles, it will certainly
> either make two right-angles, or (angles whose sum is) equal to two right-angles."

`BC` stands on the straight-line `AD` at `B` (`Btw A B D`, and `¬ Collinear A B C` so that
there are two angles at all).  Then:

* **the discriminating case** — if the two adjacent angles are equal, both are right-angles
  [Def. 1.10]; and
* **always** — the two adjacent angles sum to two right-angles, in the sense of
  `SumTwoRight`.

**Stated as a conjunction, which is STRONGER than Euclid's disjunction** (his "certainly
either … or" is inclusive, and the second alternative in fact holds unconditionally — that
is the theorem's real content).  The disjunction follows immediately by `Or.inr` on the
second component.  Nothing is narrowed.

The second component is `supplements_cong` instantiated at this configuration; the first is
Def. 1.10 read twice, the second reading through the vertical angles at `B` (`∠CBD ≅ ∠ABC ≅
∠XBD`, where `CB` is produced beyond `B` to `X`) — which is Prop. 1.15's content, and which
is taken here **from `supplements_cong` directly**, in the three-line form that proposition
also has.  **Note the reordering relative to Euclid**, disclosed: his I.15 cites his I.13,
whereas here `supplements_cong` — the working content of I.13 — is proved first and *both*
I.13 and I.15 are corollaries of it, so there is no circularity.

**Disclosed change, V4/WS-H (`docs/PLAN-V4.md` D3(ii)).**  Until V4 the vertical-angle step
called the numbered `prop_I_15`, and that call was one of the two *direct* forward
proposition edges of `tools/forward-edges.ledger` (1.13 → 1.15).  Deriving the step from
the engine instead removes the edge.  Nothing is weakened: the statement is unchanged, the
proof is Euclid's, and the three lines it now inlines are `prop_I_15`'s own — the price of
not depending on a later-numbered proposition for a fact that the earlier `supplements_cong`
already yields.  The 1.15 → 1.13 direction of Euclid's text is not reintroduced.

Does **not** consume `[ElemAngles P]`: neither Post. 4 nor crossbar.  See the file header's
liveness finding.
-/
theorem prop_I_13 [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D : P} (h : Btw A B D) (hnc : ¬ Collinear A B C) :
    (AngCong A B C C B D → IsRight A B C ∧ IsRight C B D) ∧ SumTwoRight A B C C B D := by
  constructor
  · intro heq
    have hDBC : ¬ Collinear D B C := not_collinear_shift hnc h
    have hCBD : ¬ Collinear C B D := fun hx => hDBC (collPerm₁₃ hx)
    have hCB : C ≠ B := Ne.symm' (ne₁₃_of_not_collinear (fun hx => hnc (collPerm₁₂ hx)))
    obtain ⟨X, hCBX⟩ := ElemPlane.btw_extend hCB
    -- `∠ABC ≅ ∠XBD` — vertical angles at `B`, i.e. Prop. 1.15's content, taken from the
    -- ENGINE (`supplements_cong`) and not from the later-numbered proposition: see the
    -- doc-comment.  `AB` and `CX` are the two straight-lines cutting at `B`.
    have vert : AngCong A B C X B D :=
      angCong_trans'
        (angCong_trans' (ElemPlane.angCong_rev A B C)
          (angCong_symm (supplements_cong hCBX (ElemPlane.btw_symm h) hCBD hDBC
            (ElemPlane.angCong_rev C B D))))
        (ElemPlane.angCong_rev D B X)
    exact ⟨⟨hnc, D, h, angCong_trans' heq (ElemPlane.angCong_rev C B D)⟩,
           ⟨hCBD, X, hCBX, angCong_trans' (angCong_symm heq) vert⟩⟩
  · refine ⟨⟨A, B, C, D, h, hnc, angCong_refl A B C, angCong_refl C B D⟩, ?_⟩
    intro X V Y Z hXVZ hncXVY hcc
    exact supplements_cong h hXVZ hnc hncXVY hcc

/--
**Proposition 1.14.**

> "If two straight-lines, not lying on the same side, make adjacent angles (whose sum is)
> equal to two right-angles with some straight-line, at a point on it, then the two
> straight-lines will be straight-on with respect to one another."

`g` is the straight-line, `A` and `B` two of its points, and `BC`, `BD` the two
straight-lines at `B`, *not lying on the same side* of `g` (`Sep g C D`).  The
sum-hypothesis is in the supplement form the header explains and `ElemParallel.post_5`
already uses: producing `CB` beyond `B` to `E` [Post. 2], `∠ABD` is equal to the supplement
`∠ABE` of `∠ABC`.  Conclusion: `CB` and `BD` are one straight-line, `Btw C B D`.

**`E` is universally quantified**, so the hypothesis is "for every production of `CB` beyond
`B`", which is equivalent to the `∃` form (any two such `E` lie on one ray) and is the form
that composes.

Euclid's own proof, with his "let `BE` be straight-on to `CB`" read as the *given* produced
point and his reductio run against `BD`: `D` and `E` lie on the same side of `g`
(`two_sides` — both are separated from `C`), so either they lie on one ray from `B`, in
which case `Btw C B D` follows from `Btw C B E` [`btw_of_onRay_extend`], or one of the two
rays falls inside the angle the other makes with `BA`.  In that case the interior ray makes
the lesser angle [C.N. 5 for angles, configuration form — `cn5_angLt_of_interior`], and the
sum-hypothesis makes the two angles equal: "the lesser to the greater, the very thing is
impossible" [`not_angLt_of_angCong`, i.e. `ElemAngleCN5`].  The second branch — `BD` outside
`∠ABE` — is where Euclid's "similarly we can show that neither is any other" is discharged
in full rather than waved at: the crossing point of `AD` with the line `BE` is shown to lie
on the ray `BE` itself, and *it* is the interior ray.

**Consumes**: `[ElemDim]` (`btw_of_onRay_extend`), `[ElemAngleArm]`, `[ElemAngleCN5]`.
Not SAS, not the circle axioms, not `[ElemAngles]`, and not `[ElemParallel]`.
-/
theorem prop_I_14 [ElemDim P] [ElemAngleArm P] [ElemAngleCN5 P]
    {A B C D E : P} {g : Line P}
    (hAB : A ≠ B) (hAg : On A g) (hBg : On B g)
    (hsep : Sep g C D) (hCBE : Btw C B E)
    (hsum : AngCong A B D A B E) :
    Btw C B D := by
  have hCg : ¬ On C g := hsep.1
  have hDg : ¬ On D g := hsep.2.1
  have hBE : B ≠ E := ne₂₃_of_btw hCBE
  have hDB : D ≠ B := fun he => hDg (by rw [he]; exact hBg)
  have hEg : ¬ On E g := by
    intro hEg
    obtain ⟨k, hCk, hBk, hEk⟩ := ElemPlane.btw_collinear hCBE
    exact hCg (ElemPlane.line_unique hBE hBg hEg hBk hEk ▸ hCk)
  -- `D` and `E` are both cut off from `C` by `g`, hence on one side of it
  have hDE : SameSide g D E :=
    ⟨hDg, hEg, ElemPlane.two_sides hCg hDg hEg hsep.2.2 ⟨B, hBg, hCBE⟩⟩
  obtain ⟨m, hBm, hEm⟩ := ElemPlane.post_1 hBE
  have hAm : ¬ On A m := fun hAm =>
    hEg (ElemPlane.line_unique hAB hAg hBg hAm hBm ▸ hEm)
  have key : OnRay B E D := by
    by_cases hDm : On D m
    · by_cases hDE' : D = E
      · rw [hDE']; exact onRay_self B E
      · rcases ElemPlane.btw_total hBm hEm hDm hBE (Ne.symm' hDE') (Ne.symm' hDB)
          with hb | hb | hb
        · exact onRay_of_btw hb
        · exact absurd ⟨B, hBg, ElemPlane.btw_symm hb⟩ hDE.2.2
        · exact onRay_of_btw_mid hb
    · -- `BD` off the line `BE`: both positions are absurd
      exfalso
      have hncABD : ¬ Collinear A B D := not_collinear_of_off_line hAB hAg hBg hDg
      rcases sameSide_or_sep hDm hAm with hs | hsp
      · -- `D` interior to `∠ABE`:  `∠ABD < ∠ABE`, yet they are equal
        have hint : InteriorAngle A B E D := by
          refine ⟨fun l hBl hAl => ?_, fun n hBn hEn => ?_⟩
          · rw [ElemPlane.line_unique hAB hAl hBl hAg hBg]; exact hDE
          · rw [ElemPlane.line_unique hBE hBn hEn hBm hEm]; exact hs
        exact not_angLt_of_angCong hsum (cn5_angLt_of_interior hint)
      · -- `AD` crosses the line `BE`, and the crossing lies on the ray `BE`
        obtain ⟨-, -, X, hXm, hDXA⟩ := hsp
        have hXB : X ≠ B := by
          intro he
          subst he
          exact hDg (on₃_of_btw (ElemPlane.btw_symm hDXA) hAg hBg)
        have hsXD : SameSide g X D := sameSide_of_btw_end hDXA hAg hDg
        have hsXE : SameSide g X E := sameSide_trans hsXD hDE
        have hrayX : OnRay B E X := by
          by_cases hXE : X = E
          · rw [hXE]; exact onRay_self B E
          · rcases ElemPlane.btw_total hBm hEm hXm hBE (Ne.symm' hXE) (Ne.symm' hXB)
              with hb | hb | hb
            · exact onRay_of_btw hb
            · exact absurd ⟨B, hBg, ElemPlane.btw_symm hb⟩ hsXE.2.2
            · exact onRay_of_btw_mid hb
        have hncDAB : ¬ Collinear D A B := fun ⟨l, h₁, h₂, h₃⟩ => hncABD ⟨l, h₂, h₃, h₁⟩
        have hlt : AngLt A B X A B D :=
          cn5_angLt_of_interior (interiorAngle_of_btw hncDAB hDXA)
        exact not_angLt_of_angCong (angCong_symm hsum)
          (angLt_congr_left hlt (angCong_symm (angCong_arm₂ hrayX hXB)))
  exact btw_of_onRay_extend hCBE key hDB

end Props

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else; the semantic guard is `Elements/Model.lean`. -/

/-- info: 'Elements.supplements_cong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms supplements_cong

/-- info: 'Elements.prop_I_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_13

/-- info: 'Elements.prop_I_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_14

/-- info: 'Elements.prop_I_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_15

end Elements
