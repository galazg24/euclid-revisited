module

public import Elements.BookI_27_29

@[expose] public section


/-!
# Book I, Proposition 30 — straight-lines parallel to the same straight-line

> "(Straight-lines) parallel to the same straight-line are also parallel to one another."

This file supplies the one proposition of the 30–34 block that stage E14 left out
(`docs/REPORT-E14.md` §4).  It contains **one proposition and one named hypothesis**, and
touches no other file.

## The shape of the difficulty, and the repair

Euclid opens by dropping a single transversal `EF` across all three straight-lines.
Formalized, *that line's existence is the whole problem*: with `g ∥ h` and `i ∥ h`, nothing
proved so far produces a line meeting all three.  Every direct route to one reduces to the
uniqueness of the parallel through a point, i.e. to Playfair, which is downstream.

The repair is the one recorded at `latex/REPORT-T3.md` §1.3 for the same defect in the
predecessor track, and it ports verbatim: **argue by contradiction**.  If `g` and `i` meet
at `X`, then `X ∉ h`, and for any `Q` of `h` the join `XQ` *is* a common transversal —
handed over free by the assumption being refuted.  Better, the two crossings of that
transversal with `g` and with `i` now **coincide at `X`**, so no order along the transversal
is needed: the alternate angle at `Q` is literally the same angle in both applications of
Prop. 1.29, and the two rays from `X` therefore make equal angles with `XQ` on one and the
same side of it.

## What that leaves, and why it is named rather than assumed away

The last step — *two rays from a point, on the same side of a line through it, making equal
angles with that line, lie along one straight-line* — is **Hilbert III.4's uniqueness
clause**.  It was long believed unavailable in this base, on the grounds that `prop_I_23`
proves angle transfer with an explicit `DISCLOSED NARROWING` that the copy's side is not
determined.  **That belief was wrong, and this file now discharges it**: `angRayUniqueHyp`
below proves `AngRayUniqueHyp` outright, using *segment* transfer (whose target ray, and
hence whose side, is fully determined) plus SAS and Prop. 1.7.  The abbrev is kept — other
files still name it — but nothing is assumed here.

**It is NOT Postulate 5 in disguise, and this file disagrees with `docs/REPORT-E14.md` §4
on that point.**  Hilbert III.4 belongs to the congruence group; it holds in every
Hilbert plane, hyperbolic ones included, and is independent of the parallel axiom.  What
*is* equivalent to Post. 5 here is the uniqueness of the parallel, and that content enters
by the honest door — `[ElemParallel P]`, via Prop. 1.29 — exactly as it does for I.32–I.34.
Naming III.4 alongside it costs no parallel-postulate content.  (Discharging it needs a
side-controlled angle transfer, now supplied as `prop_I_23_two_sided` in
`Elements/BookI_AngTri0.lean`.)

## Consumes

Prop. 1.29 and nothing else from Book I; classes `[ElemDim] [ElemSAS] [ElemAngleArm]
[ElemCircleRay] [ElemCircleCircle] [ElemParallel] [ElemAngles] [ElemAngleCN5]`; named
hypothesis `sss` only.  `atri` (`AngTrichotomyHyp`) is **no longer** taken — it is
discharged inside Prop. 1.29 by `angTrichotomy_raw` from `sss` and `triIneqHyp` —
and `auniq` is **no longer** taken either, since `AngRayUniqueHyp` is proved here as
`angRayUniqueHyp`.  Nor is `bis` (`EquidistOffLineHyp`), discharged for the whole development
by stage V4's WS-E2.  The contradiction route still builds no triangle of its own; `sss`
enters only as the fuel of the trichotomy.

No `axiom` command, no `sorry`, and no field added to `Elements/Axioms.lean`.
-/

namespace Elements

section Thirty

variable {P : Type u} [ElemPlane P]

/-!
## The named hypothesis
-/

/--
**Uniqueness of the angle at a ray on a given side — Hilbert III.4's second clause.  NOW A
THEOREM: see `angRayUniqueHyp` immediately below.**

> If `A` and `A'` lie on the same side of a straight-line carrying the two distinct points
> `X` and `Q`, and `∠AXQ` is equal to `∠A'XQ`, then `X`, `A`, `A'` lie in a straight-line.

Equivalently: on one side of `XQ` there is at most one ray out of `X` making a given angle
with `XQ`.  Euclid never states it; he reads it off the figure whenever he says "the
straight-lines will coincide".

**Historical note — why this was once a hypothesis.**  Its existence half is `prop_I_23`,
which is a *theorem* here but carries the `DISCLOSED NARROWING` that the circle–circle
intersection underlying it returns two points with no way to name one, so the side of the
copy is not controlled.  That was taken to block uniqueness too.  It does not: the proof
below never transfers an *angle*, only a *segment*, and segment transfer along a named ray
has no side ambiguity at all.  The abbrev survives only as a name for the statement; every
consumer in this file now uses the theorem.

**Not a form of Postulate 5.**  See the file header.  Both premises put `A`, `A'` off the
line `XQ`, so both angles are genuine under Def. 1.8 and no degenerate configuration is
asserted about.
-/
abbrev AngRayUniqueHyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {j : Line P} {X Q A A' : P}, On X j → On Q j → X ≠ Q →
    SameSide j A A' → AngCong A X Q A' X Q → Collinear X A A'

/--
**Hilbert III.4's uniqueness clause — a THEOREM, via Prop. 1.7.**

The doc-comment above records the historical belief that this was underivable in this base.
It is not: the missing side-control is supplied not by a side-controlled angle transfer but
by *segment* transfer, whose target ray — and hence whose side — is fully determined.

Euclid's own figure-reading, made honest.  Lay off `XA''  ≅ XA` along the ray `X→A'`
[Prop. 1.3 / `segment_transfer`]; `A''` is a non-origin point of a ray out of `X`, so it
lies on the same side of `XQ` as `A'`, hence as `A`.  Arm-invariance moves the second
angle's arm from `A'` to `A''`, so `∠AXQ ≅ ∠A''XQ`; SAS [Prop. 1.4] on `AXQ` and `A''XQ`
(equal sides `XA`, `XQ` about the equal included angle) yields `QA ≅ QA''`.  Now `A` and
`A''` are on one side of `XQ`, equidistant from *both* `X` and `Q` — which is precisely
Prop. 1.7's hypothesis, so `A = A''`.  Then `A` is on the ray `X→A'`, i.e. `X`, `A`, `A'`
are in a straight-line.

No `[ElemParallel P]`: Post. 5 plays no part, as the file header already argued.
-/
theorem angRayUniqueHyp [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngles P] [ElemAngleArm P] [ElemAngleCN5 P] : AngRayUniqueHyp P := by
  intro j X Q A A' hXj hQj hXQ hss hang
  have hAj : ¬ On A j := hss.1
  have hA'j : ¬ On A' j := hss.2.1
  have hXA : X ≠ A := fun he => hAj (he ▸ hXj)
  have hXA' : X ≠ A' := fun he => hA'j (he ▸ hXj)
  -- lay off `XA` along the ray `X→A'`  [Prop. 1.3]
  obtain ⟨A'', hray, hA''X, hseg⟩ := segment_transfer hXA' hXA
  obtain ⟨g, hXg, hA'g⟩ := ElemPlane.post_1 hXA'
  have hA''g : On A'' g := on_of_onRay hray hXA' hXg hA'g
  have hA''j : ¬ On A'' j := fun hm =>
    hA'j (ElemPlane.line_unique hA''X hA''g hXg hm hXj ▸ hA'g)
  -- the copy sits on the side of `j` that `A'` — hence `A` — is on
  have hss2 : SameSide j A A'' :=
    sameSide_trans hss (sameSide_symm (sameSide_of_onRay hXj hray hA''X hA'j hA''j))
  -- equal angles, after moving the arm from `A'` to `A''`  [arm-invariance + C.N. 1]
  have hang2 : AngCong A X Q A'' X Q := angCong_trans' hang (ElemAngleArm.arm hray hA''X)
  -- SAS on `AXQ` and `A''XQ`  [Prop. 1.4]
  have hncA : ¬ Collinear X A Q := fun h =>
    not_collinear_of_off_line hXQ hXj hQj hAj h.perm₂₃
  have hncA'' : ¬ Collinear X A'' Q := fun h =>
    not_collinear_of_off_line hXQ hXj hQj hA''j h.perm₂₃
  have hbase : SegCong X A X A'' := segCong_symm hseg
  obtain ⟨hAQ, -, -⟩ :=
    ElemSAS.sas hncA hncA'' hbase (segCong_refl X Q) hang2
  -- equidistant from both `X` and `Q`, on one side of `XQ`  [Prop. 1.7]
  have := prop_I_7 hXQ hXj hQj hss2 hbase (segCong_flip_left (segCong_flip_right hAQ))
  exact ⟨g, hXg, this ▸ hA''g, hA'g⟩

/-!
## Plumbing
-/

/-- AUXILIARY.  **Every point of a straight-line has two points of that line straddling
it.**  Take any second point `B` of the line [Hilbert I.3a] and produce `BX` beyond `X`
[Post. 2].  Euclid: diagrammatic, at every "let it have been produced". -/
private theorem exists_straddle {g : Line P} {X : P} (hX : On X g) :
    ∃ A B : P, On A g ∧ On B g ∧ Btw A X B := by
  obtain ⟨U, V, hUV, hU, hV⟩ := ElemPlane.line_two_points (P := P) g
  have hB : ∃ B : P, On B g ∧ B ≠ X := by
    by_cases hUX : U = X
    · exact ⟨V, hV, fun hVX => hUV (hUX.trans hVX.symm)⟩
    · exact ⟨U, hU, hUX⟩
  obtain ⟨B, hBg, hBX⟩ := hB
  obtain ⟨A, hBXA⟩ := ElemPlane.btw_extend hBX
  obtain ⟨m, hBm, hXm, hAm⟩ := ElemPlane.btw_collinear hBXA
  have hAg : On A g := ElemPlane.line_unique hBX hBm hXm hBg hX ▸ hAm
  exact ⟨A, B, hAg, hBg, ElemPlane.btw_symm hBXA⟩

/-- AUXILIARY.  A point of `g` other than the crossing `X` is off any *other* line through
`X`.  (`off_second` of `Elements/BookI_27_29.lean` is private to that file.) -/
private theorem off_other {g j : Line P} {X U : P} (hgj : g ≠ j)
    (hXg : On X g) (hXj : On X j) (hUg : On U g) (hUX : U ≠ X) : ¬ On U j :=
  fun hUj => hgj (ElemPlane.line_unique hUX hUg hXg hUj hXj)

/-!
## The alternate-angle step, once

Both applications of Prop. 1.29 below are the same application with a different line through
`X`, so it is done once here.  The transversal `j`, the crossing `Q` on `h` and the two
points `C`, `D` straddling `Q` are **fixed in advance and shared**, which is exactly what
makes the two alternate angles at `Q` literally the same angle.
-/

/--
AUXILIARY.  **The alternate angle at `X`, for any straight-line `k` through `X` parallel to
`h`.**  Returns the point `A` of `k` on the far side of the transversal from `D`, together
with Prop. 1.29's alternate-angle equality `∠AXQ ≅ ∠XQD`.

Which of the two points of `k` straddling `X` plays Euclid's `A` is decided here by plane
separation, not assumed.
-/
private theorem alt_angle_of_parallel [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] [ElemParallel P] [ElemAngleCN5 P] [ElemAngles P]
    {k h j : Line P} {X Q C D : P}
    (hpar : Parallel k h) (hXk : On X k) (hXj : On X j)
    (hQh : On Q h) (hQj : On Q j) (hCh : On C h) (hDh : On D h) (hCQD : Btw C Q D) :
    ∃ A : P, On A k ∧ Sep j A D ∧ AngCong A X Q X Q D := by
  -- the crossing `X` is off `h`, so it differs from `Q` and the transversal is genuine
  have hXh : ¬ On X h := fun hXh => hpar.2 ⟨X, hXk, hXh⟩
  have hQk : ¬ On Q k := fun hQk => hpar.2 ⟨Q, hQk, hQh⟩
  have hXQ : X ≠ Q := fun he => hXh (he ▸ hQh)
  have hkj : k ≠ j := fun he => hQk (he ▸ hQj)
  have hhj : h ≠ j := fun he => hXh (he ▸ hXj)
  -- `C` and `D` are off the transversal, and it separates them
  have hDQ : D ≠ Q := Ne.symm' (ne₂₃_of_btw hCQD)
  have hCQ : C ≠ Q := ne₁₂_of_btw hCQD
  have hDj : ¬ On D j := off_other hhj hQh hQj hDh hDQ
  have hCj : ¬ On C j := off_other hhj hQh hQj hCh hCQ
  have hCDsep : Sep j C D := sep_of_btw hQj hCj hDj hCQD
  -- the two points of `k` straddling `X`, both off the transversal
  obtain ⟨U, V, hUk, hVk, hUXV⟩ := exists_straddle hXk
  have hUj : ¬ On U j := off_other hkj hXk hXj hUk (ne₁₂_of_btw hUXV)
  have hVj : ¬ On V j := off_other hkj hXk hXj hVk (Ne.symm' (ne₂₃_of_btw hUXV))
  have hUVsep : Sep j U V := sep_of_btw hXj hUj hVj hUXV
  -- a point beyond `X` on the transversal, for Prop. 1.29's `E`
  obtain ⟨E, hQXE⟩ := ElemPlane.btw_extend (Ne.symm' hXQ)
  have hE : Btw E X Q := ElemPlane.btw_symm hQXE
  -- Euclid's `A` is whichever of `U`, `V` the transversal separates from `D`
  have main : ∀ A B : P, On A k → On B k → Btw A X B → Sep j A D → SameSide j B D →
      On A k ∧ Sep j A D ∧ AngCong A X Q X Q D := by
    intro A B hAk hBk hAXB hADsep hBDss
    have c : TransConfig k h j A X B C Q D :=
      { gne := hpar.1, Gg := hXk, Gi := hXj, Hh := hQh, Hi := hQj, Hg := hQk, Gh := hXh,
        Ag := hAk, Bg := hBk, AGB := hAXB, Ch := hCh, Dh := hDh, CHD := hCQD, BD := hBDss }
    exact ⟨hAk, hADsep, (prop_I_29 c hpar hE).1⟩
  rcases sameSide_or_sep hUj hDj with hUD | hUD
  · -- `U` is on `D`'s side, so `V` is Euclid's `A`
    exact ⟨V, main V U hVk hUk (ElemPlane.btw_symm hUXV)
      (sep_of_sep_of_sameSide (sep_symm hUVsep) hUD) hUD⟩
  · -- `U` is separated from `D`, so `U` is Euclid's `A`
    exact ⟨U, main U V hUk hVk hUXV hUD (sameSide_of_sep_of_sep hUVsep hUD)⟩

/-!
## Proposition 1.30
-/

/--
**Proposition 1.30 — PROVED.**

> "(Straight-lines) parallel to the same straight-line are also parallel to one another."

Stated with the degenerate case visible: `g` and `i` are either the *same* straight-line or
parallel.  Euclid's three straight-lines are three, so his statement is the second
disjunct; the first is unavoidable here because `Parallel` carries `g ≠ i` (Def. 1.23 —
parallel straight-lines are "in the same plane, and… do not meet"), and two names for one
line satisfy the premises.  **Nothing is weakened**: `hne : g ≠ i` turns this into Euclid's
own conclusion, and that corollary is `prop_I_30'` below.

**Proof.**  Suppose `g` and `i` met at `X`.  `X` is off `h` (it lies on `g`, which is
parallel to `h`).  Take any point `Q` of `h`, with `C`, `D` straddling it on `h`, and let
`j` be the straight-line `XQ` [Post. 1] — a transversal of all three, produced by the
assumption itself.  Prop. 1.29 applied to `g` and to `i` in turn gives points `A` of `g` and
`A'` of `i`, each on the far side of `j` from `D`, with `∠AXQ ≅ ∠XQD ≅ ∠A'XQ` [C.N. 1].
Being both separated from `D` by `j`, `A` and `A'` are on one and the same side of it, so
`X`, `A`, `A'` lie in a straight-line, whence `g = i` — contrary to assumption.

**Consumes** `[ElemParallel P]` — through Prop. 1.29, and only there.  That is correct and
expected: I.30 *is* one of the parallel postulate's equivalents.
-/
theorem prop_I_30 [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] [ElemParallel P]
    [ElemAngles P] [ElemAngleCN5 P]
    {g h i : Line P} (hgh : Parallel g h) (hih : Parallel i h) :
    g = i ∨ Parallel g i := by
  by_cases hne : g = i
  · exact Or.inl hne
  refine Or.inr ⟨hne, ?_⟩
  rintro ⟨X, hXg, hXi⟩
  -- the crossing is off `h`
  have hXh : ¬ On X h := fun hXh => hgh.2 ⟨X, hXg, hXh⟩
  -- a point `Q` of `h`, with `C`, `D` straddling it
  obtain ⟨Q, Q', hQQ', hQh, -⟩ := ElemPlane.line_two_points (P := P) h
  obtain ⟨C, D, hCh, hDh, hCQD⟩ := exists_straddle hQh
  have hXQ : X ≠ Q := fun he => hXh (he ▸ hQh)
  -- the transversal, handed over free by the assumption being refuted  [Post. 1]
  obtain ⟨j, hXj, hQj⟩ := ElemPlane.post_1 hXQ
  -- Prop. 1.29 on each of the two straight-lines through `X`
  obtain ⟨A, hAg, hADsep, hA⟩ :=
    alt_angle_of_parallel hgh hXg hXj hQh hQj hCh hDh hCQD
  obtain ⟨A', hA'i, hA'Dsep, hA'⟩ :=
    alt_angle_of_parallel hih hXi hXj hQh hQj hCh hDh hCQD
  -- both on the far side of the transversal from `D`, hence on one side of it
  have hAA' : SameSide j A A' :=
    sameSide_of_sep_of_sep (sep_symm hADsep) (sep_symm hA'Dsep)
  -- equal angles on one arm and one side  [C.N. 1]
  have hang : AngCong A X Q A' X Q := angCong_trans' hA (angCong_symm hA')
  -- so the two straight-lines coincide  [Hilbert III.4, the named hypothesis]
  obtain ⟨m, hXm, hAm, hA'm⟩ := angRayUniqueHyp hXj hQj hXQ hAA' hang
  have hXA : X ≠ A := fun he => hADsep.1 (he ▸ hXj)
  have hXA' : X ≠ A' := fun he => hA'Dsep.1 (he ▸ hXj)
  -- the straight-line `XAA'` is `g`, so `A'` is on `g` as well as on `i`
  have hA'g : On A' g := ElemPlane.line_unique hXA hXm hAm hXg hAg ▸ hA'm
  exact hne (ElemPlane.line_unique hXA' hXg hA'g hXi hA'i)

/-- **Proposition 1.30, in Euclid's own words**: three *distinct* straight-lines, the outer
two both parallel to the middle one, and the conclusion is parallelism outright. -/
theorem prop_I_30' [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] [ElemParallel P]
    [ElemAngles P] [ElemAngleCN5 P]
    {g h i : Line P} (hgh : Parallel g h) (hih : Parallel i h) (hne : g ≠ i) :
    Parallel g i :=
  (prop_I_30 hgh hih).elim (fun he => absurd he hne) id

end Thirty

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else. -/

/-- info: 'Elements.angRayUniqueHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angRayUniqueHyp

/-- info: 'Elements.prop_I_30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_30

/-- info: 'Elements.prop_I_30'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_30'

end Elements
