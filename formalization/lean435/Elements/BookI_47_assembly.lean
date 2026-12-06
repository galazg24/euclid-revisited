module

public import Elements.BookI_diagram

@[expose] public section


/-!
# Prop. 1.47, unconditional

Stage E30.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

**"Unconditional" here means: no part of Euclid's figure is received as a hypothesis.**  It
does not mean assumption-free.  `prop_I_47_full` carries eleven instance classes including
`[ElemParallel P]` — the same eleven as `prop_I_47` — and no named hypothesis: `SSSHyp` was
eliminated repository-wide at WS-B1 (V6), and `AngSumCongrHyp` is discharged unconditionally
inside `prop_I_47` itself at WS-B3 (V6).  (It assumed `EquidistOffLineHyp` as a third until
stage V4, when WS-E2 discharged it.)  Nowhere may the word "unconditional" be read as a claim
that eleven instance classes are not assumed.

## What this file does

`prop_I_47` (`Elements/BookI_46_48.lean`) proves Pythagoras *of a given diagram*: the three
squares, the eight parallelisms, the perpendicular `AL` with its two feet, the four
parallelogram completions and every betweenness Euclid reads off his figure are hypotheses.
`Elements/BookI_47_full.lean` (E25) built the three squares and the two straight-lines of
Prop. 1.14; `Elements/BookI_diagram.lean` (E27) proved the eight parallelisms, the
interiority of the perpendicular foot and the order fact on a parallelogram completion, and
left an exact list of four assembly items in its §6.

**All four are discharged here, and `prop_I_47_full` is stated**: Pythagoras from
"`ABC` is a triangle right-angled at `A`", and nothing else about the figure.

## DESIGNATION — `prop_I_47_full` is the selected primary for Prop. 1.47

`prop_I_47_full` (§5 below) is the **public statement of I.47 and the development's public
construction result** for it; it is what the English edition prints as its headline I.47.
`prop_I_47` (`Elements/BookI_46_48.lean`) is a **family member**: it isolates the *area*
content of the proposition against a diagram received as roughly fifty-five lines of
hypotheses.  That is deliberate labour-division and not a gap — the proof below constructs
exactly those hypotheses and closes with a single application of `prop_I_47` — but it means
`prop_I_47` must not be cited as the development's I.47, and any claim about construction
coverage at I.47 is a claim about `prop_I_47_full`.  This closes audit action item A-P1-05
(finding V2-P3-003).

The two carry **the same** instance classes and **the same** three named hypotheses; the
designation therefore costs nothing in assumptions.  What it costs is that the public
statement is an existential over eight points rather than a bare conjunction, which is why
the edition prints both.

### 1.  `L` — the first blocker, dissolved rather than forced

E27 §6 item 1 records that identifying Prop. 1.12's perpendicular foot with the crossing of
the parallel `AL` and the base is *uniqueness of the perpendicular from a point to a line*, a
statement this repository has never made.  It is not made here either, because it is not
needed: the order of construction is **reversed**.  Instead of drawing `AL` through `A`
parallel to `BD` [Prop. 1.31] and then asking where it meets `BC`, this file takes `L` to be
the foot of the perpendicular [Prop. 1.12, placed between `B` and `C` by `perp_foot_between`]
and takes `AL` to be the straight-line `AL` itself.  That it is parallel to `BD` is then one
application of **Prop. 1.27**: the base `BC` is a transversal falling across `AL` at `L` and
across `BD` at `B`, and the alternate angles `∠ALB` and `∠LBD` are two right angles, hence
equal [Post. 4].  `AL ∥ CE` follows by Prop. 1.30.

So the uniqueness of the perpendicular is neither proved nor assumed: the construction that
would have needed it is not performed.  (`exists_altitude_line` of E27 §5, which draws `AL`
by Prop. 1.31, is therefore *not* used by `prop_I_47_full`; it stays as it is.)

### 2.  `M`, and the order facts about it

`M` is not produced as a meet at all, but directly by **Pasch, twice**: `AL` cuts the side
`BC` of the triangle `BCE` internally at `L` and cannot cut `CE` (being parallel to it), so
it cuts `BE`, at `N`; and it cuts the side `BE` of the triangle `BED` at `N` and cannot cut
`BD`, so it cuts `DE` — which is `Btw D M E` with `M` on `AL` and on `DE` at once.  `Btw A L M`
is then plane separation: `M` lies on `DE`, which is parallel to `BC`, so `M` is on `D`'s
side of `BC`, and `A` is separated from `D` by `BC` — that is how the square on the
hypotenuse was placed.

### 3.  The four completions

`exists_parallel_completion` (E25) for existence, `parallelogram_completion_order` (E27 §4;
since V6/WS-A1 generalised Prop. 1.41 this file needs neither of them for the four
completions, which have gone from `prop_I_47`'s signature altogether)
for the order.  Only the four instantiations had to be checked; they are checked below.

### 4.  The four interior-angle facts of Euclid's Common-Notion-2 step

Euclid reads eight same-side facts off the diagram; they feed the four `InteriorAngle`
facts below, two apiece.  The split is **2 / 2 / 4**:

* **two are immediate** — one `sameSide_of_parallel` each, a straight-line parallel to one
  that carries both points (`hs_bf_AC`, `hs_ck_AB`);
* **two come from the foot `L`** — it is interior to `BC`, so it is on `C`'s side of `BD`
  and on `B`'s side of `CE`, and it shares `AL` with `A` (`hs_bd_CA`, `hs_ce_BA`);
* **the remaining four** are `sameSide_of_pencil` below, a single plane-separation lemma
  about three straight-lines through one point, applied **four** times (`hs_ab_CD`,
  `hs_bc_AF`, `hs_ac_BE`, `hs_bc_AK`).

(An earlier version of this paragraph counted 4 / 2 / 2.  That was a miscount, and the split
above is now read off the proof body.  Counting `sameSide_of_parallel` applications rather
than *facts* gives a different number and is not what is being counted here: the block below
uses it four times — twice standing alone, for the two immediate facts, and twice inside a
`sameSide_trans` for the two that come from the foot `L`.  `sameSide_of_pencil` is used four
times, once per fact.)

## Hypotheses of `prop_I_47_full`

`¬ Collinear A B C` and `IsRight B A C` — that is the whole geometric input.  Besides the
instance classes it carries **no named hypothesis**: `SSSHyp` was eliminated repository-wide
at WS-B1 (V6, `docs/REPORT-E18.md` for its origin), and `AngSumCongrHyp` — Common Notion 2 for
angles, needed because Euclid applies C.N. 2 to angles verbatim at I.47 while this base states
C.N. 2 for straight-lines and for figures but not for angles — is discharged unconditionally
inside `prop_I_47` itself at WS-B3 (V6); see `Elements/BookI_30_34.lean` (where the
abbreviation now lives) and `Elements/BookI_46_48.lean`'s header (the consumer side).

**No `sorry`, no `axiom`, no named hypothesis.**
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  Two tools re-proved

Both exist already as `private` lemmas of `Elements/BookI_diagram.lean` and are therefore not
in scope; they are re-proved here rather than exported by editing that file. -/

/-- AUXILIARY.  A point of `l` on the far side of the transversal `i` from `X` lies beyond
the crossing `O`. -/
theorem btw_of_sep_along_line {l i : Line P} {O X Y : P} (hli : l ≠ i)
    (hOl : On O l) (hOi : On O i) (hXl : On X l) (hYl : On Y l) (hs : Sep i X Y) :
    Btw X O Y := by
  obtain ⟨Z, hZi, hXZY⟩ := hs.2.2
  have hZl : On Z l := onMid_of_btw hXZY hXl hYl
  have hZO : Z = O := by
    by_contra hne
    exact hli (ElemPlane.line_unique hne hZl hOl hZi hOi)
  exact hZO ▸ hXZY

/-- AUXILIARY.  **A perpendicular stands right against every point of the line.**  If
`∠WHA` is right with `W`, `H` on `l` and `A` off it, so is `∠XHA` for every other point `X`
of `l`: either `X` is on the ray `HW`, and arm-invariance renames the angle, or `W`, `H`, `X`
lie in that order and the angle is the supplement of a right angle. -/
theorem isRight_along_line [ElemDim P] [ElemSAS P] [ElemAngleArm P]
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

/-! ## §2  A separation lemma about three straight-lines through one point

This is the shape of Euclid's silent "the angle `ABC` lies inside the angle `ABD`" at
Prop. 1.47.  Three straight-lines `l₁`, `l₂`, `l₃` pass through one point `B`, and one point
is marked on each: `U`, `V`, `W`.  If `l₂` separates `U` from `W`, while `V` and `U` are on
one side of `l₃`, then `V` and `W` are on one side of `l₁`.

The proof is Euclid's diagram made explicit.  Suppose `l₁` did cross `VW`, at `X`.  Then `X`
is on `W`'s side of `l₂` (the segment `XW` is part of `VW`, and `V` lies on `l₂`), hence on
the far side of `l₂` from `U`; but `U` and `X` are both on `l₁`, which meets `l₂` only at `B`,
so `B` lies between them.  That puts `X` on the far side of `l₃` from `U`, hence from `V` —
and yet `X` is on the segment `VW` with `W` on `l₃`, so it is on `V`'s side of `l₃`. -/
theorem sameSide_of_pencil {l₁ l₂ l₃ : Line P} {B U V W : P}
    (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃)
    (hB1 : On B l₁) (hB2 : On B l₂) (hB3 : On B l₃)
    (hU1 : On U l₁) (hV2 : On V l₂) (hW3 : On W l₃)
    (hsep : Sep l₂ U W) (hss : SameSide l₃ V U) :
    SameSide l₁ V W := by
  have hV3 : ¬ On V l₃ := hss.1
  have hU3 : ¬ On U l₃ := hss.2.1
  have hW2 : ¬ On W l₂ := hsep.2.1
  have hVB : V ≠ B := fun he => hV3 (he ▸ hB3)
  have hWB : W ≠ B := fun he => hW2 (he ▸ hB2)
  have hBW : B ≠ W := fun he => hWB he.symm
  have hV1 : ¬ On V l₁ := fun hx => h12 (ElemPlane.line_unique hVB hx hB1 hV2 hB2)
  have hW1 : ¬ On W l₁ := fun hx => h13 (ElemPlane.line_unique hWB hx hB1 hW3 hB3)
  refine ⟨hV1, hW1, ?_⟩
  rintro ⟨X, hX1, hVXW⟩
  have hX2 : ¬ On X l₂ := by
    intro hX2
    by_cases hXB : X = B
    · subst hXB
      obtain ⟨n, hVn, hXn, hWn⟩ := ElemPlane.btw_collinear hVXW
      exact hV3 (ElemPlane.line_unique hBW hXn hWn hB3 hW3 ▸ hVn)
    · exact h12 (ElemPlane.line_unique hXB hX1 hB1 hX2 hB2)
  have hsXW : SameSide l₂ X W :=
    sameSide_of_btw_end (ElemPlane.btw_symm hVXW) hV2 hW2
  have hsepUX : Sep l₂ U X := sep_of_sep_of_sameSide hsep (sameSide_symm hsXW)
  have hUBX : Btw U B X := btw_of_sep_along_line h12 hB1 hB2 hU1 hX1 hsepUX
  have hXB : X ≠ B := fun he => (ne₂₃_of_btw hUBX) he.symm
  have hX3 : ¬ On X l₃ := fun hx => h13 (ElemPlane.line_unique hXB hX1 hB1 hx hB3)
  have hsepXV : Sep l₃ X V :=
    sep_of_sep_of_sameSide (sep_symm (sep_of_btw hB3 hU3 hX3 hUBX)) (sameSide_symm hss)
  exact (sameSide_of_btw_end hVXW hW3 hV3).2.2 hsepXV.2.2

/-! ## §3  The straight-line `AL`

Euclid draws `AL` through `A` parallel to `BD`, and reads off his figure that it meets `BC`
at a point between `B` and `C`.  Here the two halves are taken in the other order: `L` is
Prop. 1.12's perpendicular foot, which `perp_foot_between` places between `B` and `C`, and
`AL` is the straight-line joining them.  Its parallelism to `BD` is one application of
Prop. 1.27, the base `BC` being the transversal and the two right angles at `L` and at `B`
the alternate angles; and Prop. 1.30 then carries it to `CE`.

This is the file header's item 1: the uniqueness of the perpendicular from a point to a line
never has to be stated, because the point that would have needed identifying is *defined* as
the foot. -/

/--
**The straight-line `AL` of Prop. 1.47, drawn through the foot of the perpendicular.**

`ABC` is a triangle right-angled at `A`, `BDEC` the square on the hypotenuse standing on the
far side of `BC` from `A` (which is what `hsepD` and `hsepE` say), and `bd`, `ce` the
straight-lines carrying its two sides at `B` and at `C`.  Then there are a point `L` and a
straight-line `al` with `L` between `B` and `C`, both `A` and `L` on `al`, and `al` parallel
to `bd` and to `ce`.
-/
theorem exists_altitude_through_foot [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {bc bd ce : Line P} {A B C D E : P}
    (hnc : ¬ Collinear A B C) (hright : IsRight B A C) (hsq : Square B D E C)
    (hBbc : On B bc) (hCbc : On C bc)
    (hBbd : On B bd) (hDbd : On D bd) (hCce : On C ce) (hEce : On E ce)
    (hp : Parallel bd ce) (hsepD : Sep bc A D) (hsepE : Sep bc A E) :
    ∃ (L : P) (al : Line P),
      On L bc ∧ On A al ∧ On L al ∧ Btw B L C ∧ Parallel al bd ∧ Parallel al ce := by
  have hAbc : ¬ On A bc := fun hx => hnc ⟨bc, hx, hBbc, hCbc⟩
  have hDbc : ¬ On D bc := hsepD.2.1
  have hEbc : ¬ On E bc := hsepE.2.1
  -- Prop. 1.12, with the foot placed between `B` and `C`  [E27 §3]
  obtain ⟨L, hLbc, hBLC, hrALB, -⟩ := perp_foot_between hnc hright hBbc hCbc
  have hBL : B ≠ L := ne₁₂_of_btw hBLC
  have hLC : L ≠ C := ne₂₃_of_btw hBLC
  have hCB : C ≠ B := Ne.symm' (ne₁₃_of_btw hBLC)
  have hAL : A ≠ L := fun he => hAbc (he ▸ hLbc)
  obtain ⟨al, hAal, hLal⟩ := ElemPlane.post_1 hAL
  have hBal : ¬ On B al := fun hx =>
    hAbc (ElemPlane.line_unique hBL hx hLal hBbc hLbc ▸ hAal)
  have hLbd : ¬ On L bd := fun hx =>
    hDbc (ElemPlane.line_unique hBL hBbd hx hBbc hLbc ▸ hDbd)
  have hne : al ≠ bd := fun he => hBal (by rw [he]; exact hBbd)
  -- produce `AL` beyond `L`, and `DB` beyond `B`
  obtain ⟨A₂, hALA₂⟩ := ElemPlane.btw_extend hAL
  have hDB : D ≠ B := fun he => hDbc (he ▸ hBbc)
  obtain ⟨D₂, hDBD₂⟩ := ElemPlane.btw_extend hDB
  have hA₂al : On A₂ al := on₃_of_btw hALA₂ hAal hLal
  have hD₂bd : On D₂ bd := on₃_of_btw hDBD₂ hDbd hBbd
  have hA₂bc : ¬ On A₂ bc := fun hx =>
    hAbc (ElemPlane.line_unique (ne₂₃_of_btw hALA₂) hLal hA₂al hLbc hx ▸ hAal)
  have hsA₂D : SameSide bc A₂ D :=
    sameSide_of_sep_of_sep (sep_of_btw hLbc hAbc hA₂bc hALA₂) hsepD
  have hcfg : TransConfig al bd bc A L A₂ D₂ B D :=
    { gne := hne
      Gg := hLal, Gi := hLbc, Hh := hBbd, Hi := hBbc
      Hg := hBal, Gh := hLbd
      Ag := hAal, Bg := hA₂al, AGB := hALA₂
      Ch := hD₂bd, Dh := hDbd, CHD := ElemPlane.btw_symm hDBD₂
      BD := hsA₂D }
  have hrLBD : IsRight L B D :=
    isRight_along_line hCbc hBbc hLbc hCB (Ne.symm' hBL) hDbc hsq.2.2.2.1
  have hpar₁ : Parallel al bd :=
    prop_I_27 hcfg (ElemAngles.post_4 hrALB hrLBD)
  have hpar₂ : Parallel al ce := by
    rcases prop_I_30 hpar₁ (parallel_symm hp) with he | h
    · exact absurd (ElemPlane.line_unique hLC (he ▸ hLal) hCce hLbc hCbc ▸ hEce) hEbc
    · exact h
  exact ⟨L, al, hLbc, hAal, hLal, hBLC, hpar₁, hpar₂⟩

/-! ## §4  The chord point `M`

Euclid's `AL` "meets `DE` at `M`", and his figure shows `M` between `D` and `E` and `L`
between `A` and `M`.  Both come out of Pasch, and the existence of the meet is not argued
separately: the second Pasch *produces* the point, already interior to `DE`. -/

/--
**`M`, with `Btw D M E` and `Btw A L M`.**

The configuration is Prop. 1.47's: `L` interior to `BC`, `AL` parallel to both sides `BD`
and `CE` of the square on the hypotenuse, `DE` its far side, parallel to `BC`, and the square
standing on the far side of `BC` from `A`.
-/
theorem exists_chord_point {al bc bd ce de : Line P} {A B C D E L : P}
    (hp_al_bd : Parallel al bd) (hp_al_ce : Parallel al ce) (hp_bc_de : Parallel bc de)
    (hBbc : On B bc) (hCbc : On C bc) (hLbc : On L bc)
    (hAal : On A al) (hLal : On L al)
    (hBbd : On B bd) (hDbd : On D bd) (hCce : On C ce) (hEce : On E ce)
    (hDde : On D de) (hEde : On E de) (hED : E ≠ D)
    (hBLC : Btw B L C) (hsepD : Sep bc A D) :
    ∃ M : P, On M al ∧ On M de ∧ Btw D M E ∧ Btw A L M := by
  have hAbc : ¬ On A bc := hsepD.1
  have hBal : ¬ On B al := off_of_parallel (parallel_symm hp_al_bd) hBbd
  have hDal : ¬ On D al := off_of_parallel (parallel_symm hp_al_bd) hDbd
  have hCal : ¬ On C al := off_of_parallel (parallel_symm hp_al_ce) hCce
  have hEal : ¬ On E al := off_of_parallel (parallel_symm hp_al_ce) hEce
  have hEbc : ¬ On E bc := off_of_parallel (parallel_symm hp_bc_de) hEde
  have hBC : B ≠ C := ne₁₃_of_btw hBLC
  -- Pasch on the triangle `BCE`: `AL` cuts `BC` at `L`, misses `CE`, so it cuts `BE`
  obtain ⟨N, hNal, hBNE⟩ : ∃ N : P, On N al ∧ Btw B N E := by
    rcases ElemPlane.pasch (not_collinear_of_off_line hBC hBbc hCbc hEbc)
        hBal hCal hEal ⟨L, hLal, hBLC⟩ with h | ⟨Z, hZal, hCZE⟩
    · exact h
    · exact absurd ⟨Z, hZal, onMid_of_btw hCZE hCce hEce⟩ hp_al_ce.2
  -- Pasch on the triangle `BED`: `AL` cuts `BE` at `N`, misses `BD`, so it cuts `ED`
  have hncBED : ¬ Collinear B E D := fun ⟨n, hBn, hEn, hDn⟩ =>
    hp_bc_de.2 ⟨B, hBbc, ElemPlane.line_unique hED hEn hDn hEde hDde ▸ hBn⟩
  obtain ⟨M, hMal, hEMD⟩ : ∃ M : P, On M al ∧ Btw E M D := by
    rcases ElemPlane.pasch hncBED hBal hEal hDal ⟨N, hNal, hBNE⟩ with ⟨Y, hYal, hBYD⟩ | h
    · exact absurd ⟨Y, hYal, onMid_of_btw hBYD hBbd hDbd⟩ hp_al_bd.2
    · exact h
  have hMde : On M de := onMid_of_btw hEMD hEde hDde
  have hsMD : SameSide bc M D := sameSide_of_parallel hp_bc_de hMde hDde
  have halbc : al ≠ bc := fun he => hBal (by rw [he]; exact hBbc)
  exact ⟨M, hMal, hMde, ElemPlane.btw_symm hEMD,
    btw_of_sep_along_line halbc hLal hLbc hAal hMal
      (sep_of_sep_of_sameSide hsepD (sameSide_symm hsMD))⟩

/-! ## §5  Pythagoras, unconditional -/

/--
**Proposition 1.47 — Pythagoras' theorem, with the diagram constructed.
THE SELECTED PRIMARY: this is the development's public I.47.**

> In right-angled triangles, the square on the side subtending the right-angle is equal to
> the (sum of the) squares on the sides containing the right-angle.

`ABC` is a triangle (`¬ Collinear A B C`) right-angled at `A`, and that is the whole
hypothesis.  Then the three squares of Euclid's figure exist — `BDEC` on the hypotenuse,
`ABFG` on `AB`, `ACKH` on `AC` — the perpendicular from `A` meets `BC` at a point `L` between
`B` and `C` and `DE` at a point `M` between `D` and `E`, and the chord `LM` divides the square
on the hypotenuse into two parts, of which one is equal to the square on `AC` and the other
to the square on `AB`.

As in `prop_I_47`, the conclusion is stated as a **dissection** and not as a sum: there is no
number, no magnitude, and no `+` anywhere on this track.  See the header of
`Elements/BookI_46_48.lean` for why that is closer to Euclid than `a² + b² = c²`.

**Nothing about the figure is assumed.**  The squares come from Prop. 1.46 taken on a
prescribed side, the two straight-lines `GAC` and `HAB` from Prop. 1.14, the eight
parallelisms from Props. 1.28 and 1.30, the point `L` from Prop. 1.12, the point `M` from
Pasch, and the four parallelogram completions of Prop. 1.41 from Def. 1.23 with their order
recovered by Pasch.  There is **no named hypothesis**: `SSSHyp` was eliminated repository-wide
at WS-B1 (V6), and `AngSumCongrHyp` — the last one `prop_I_47` carried — is now discharged
unconditionally inside `prop_I_47` itself (WS-B3, V6; see `BookI_46_48.lean`'s header).
(`EquidistOffLineHyp` was a third until stage V4's WS-E2 discharged it.)
"Nothing about the figure is assumed" is a claim about the *figure* and about nothing else:
eleven instance classes are assumed, exactly as everywhere else in this development.

**Family.**  `prop_I_47` (`Elements/BookI_46_48.lean`) is the member that isolates the area
reasoning against a supplied diagram; this theorem builds that diagram and applies it.  The
two carry identical instance-class lists and neither carries a named hypothesis, so choosing
this one as the primary widens nothing.  `prop_I_48`, the converse, consumed an I.47-shaped
dissection as a hypothesis rather than this theorem through V5 (audit A-P1-06); **since
WS-A5 (V6) it calls this theorem** — on the right-angled triangle `DAC` of Euclid's own
Prop. 1.48 figure — and takes no dissection, and no auxiliary square, as data.  That is why
`Elements/BookI_48.lean` now imports this module.
-/
theorem prop_I_47_full [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    {A B C : P} (hnc : ¬ Collinear A B C) (hright : IsRight B A C) :
    ∃ D E F G H K L M : P,
      Square B D E C ∧ Square A B F G ∧ Square A C K H ∧
      Btw B L C ∧ Btw D M E ∧ Btw A L M ∧
      Dissect ([B, D, E, C] : Fig P) [[M, E, C, L], [L, B, D, M]] ∧
        FigEq ([M, E, C, L] : Fig P) [A, C, K, H] ∧
        FigEq ([L, B, D, M] : Fig P) [A, B, F, G] := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨ab, hAab, hBab⟩ := ElemPlane.post_1 hAB
  obtain ⟨ac, hAac, hCac⟩ := ElemPlane.post_1 hAC
  have hBC : B ≠ C := fun he => hnc ⟨ab, hAab, hBab, he ▸ hBab⟩
  obtain ⟨bc, hBbc, hCbc⟩ := ElemPlane.post_1 hBC
  have hCab : ¬ On C ab := fun hx => hnc ⟨ab, hAab, hBab, hx⟩
  have hBac : ¬ On B ac := fun hx => hnc ⟨ac, hAac, hx, hCac⟩
  have hAbc : ¬ On A bc := fun hx => hnc ⟨bc, hx, hBbc, hCbc⟩
  -- ============================================================ the three squares [I.46]
  obtain ⟨E, D, bd, ce, de, hsq0BC, hsepD, hsepE, hBbd, hDbd, hCce, hEce, hEde, hDde,
    hp_bd_ce, hp_de_bc⟩ := square_on_side_parallels hBC hBbc hCbc hAbc
  obtain ⟨F, G, ga, bf, fg, hsqAB, hsepG, hsepF, hAga, hGga, hBbf, hFbf, hFfg, hGfg,
    hp_ga_bf, hp_fg_ab⟩ := square_on_side_parallels hAB hAab hBab hCab
  obtain ⟨K, H, ha, ck, hk, hsqAC, hsepH, hsepK, hAha, hHha, hCck, hKck, hKhk, hHhk,
    hp_ha_ck, hp_hk_ac⟩ := square_on_side_parallels hAC hAac hCac hBac
  have hsqBC : Square B D E C := hsq0BC.rev.rot
  have hp_bc_de : Parallel bc de := parallel_symm hp_de_bc
  -- ============================================ `GA` straight-on to `AC`, `HA` to `AB` [I.14]
  have hGAC : Btw G A C := by
    obtain ⟨C', hCAC'⟩ := ElemPlane.btw_extend (Ne.symm' hAC)
    have hr₁ : IsRight G A B := hsqAB.2.2.2.1
    have hr₂ : IsRight C' A B := isRight_supp (isRight_flip hright) hCAC'
    have hsum : AngCong B A G B A C' :=
      angCong_trans' (ElemPlane.angCong_rev B A G)
        (angCong_trans' (ElemAngles.post_4 hr₁ hr₂) (ElemPlane.angCong_rev C' A B))
    exact ElemPlane.btw_symm (prop_I_14 (Ne.symm' hAB) hBab hAab hsepG hCAC' hsum)
  have hHAB : Btw H A B := by
    obtain ⟨B', hBAB'⟩ := ElemPlane.btw_extend (Ne.symm' hAB)
    have hr₁ : IsRight H A C := hsqAC.2.2.2.1
    have hr₂ : IsRight B' A C := isRight_supp hright hBAB'
    have hsum : AngCong C A H C A B' :=
      angCong_trans' (ElemPlane.angCong_rev C A H)
        (angCong_trans' (ElemAngles.post_4 hr₁ hr₂) (ElemPlane.angCong_rev B' A C))
    exact ElemPlane.btw_symm (prop_I_14 (Ne.symm' hAC) hCac hAac hsepH hBAB' hsum)
  -- the straight-line `GA` **is** the straight-line `AC`, and `HA` is `AB`
  have hgaac : ga = ac := ElemPlane.line_unique hAC hAga (on₃_of_btw hGAC hGga hAga) hAac hCac
  have hhaab : ha = ab := ElemPlane.line_unique hAB hAha (on₃_of_btw hHAB hHha hAha) hAab hBab
  have hGac : On G ac := hgaac ▸ hGga
  have hHab : On H ab := hhaab ▸ hHha
  have hp_ac_bf : Parallel ac bf := hgaac ▸ hp_ga_bf
  have hp_ab_ck : Parallel ab ck := hhaab ▸ hp_ha_ck
  -- ============================================================ `L` and `AL`   [§3]
  obtain ⟨L, al, hLbc, hAal, hLal, hBLC, hp_al_bd, hp_al_ce⟩ :=
    exists_altitude_through_foot hnc hright hsqBC hBbc hCbc hBbd hDbd hCce hEce
      hp_bd_ce hsepD hsepE
  -- ============================================================ `M`             [§4]
  have hED : E ≠ D := Ne.symm' (ne₁₂_of_not_collinear hsqBC.2.2.2.2.2.1.1)
  obtain ⟨M, hMal, hMde, hDME, hALM⟩ :=
    exists_chord_point hp_al_bd hp_al_ce hp_bc_de hBbc hCbc hLbc hAal hLal hBbd hDbd
      hCce hEce hDde hEde hED hBLC hsepD
  -- ================================================= the four completions of Prop. 1.41
  have hAD : A ≠ D := ne_of_parallel hp_al_bd hAal hDbd
  have hAE : A ≠ E := ne_of_parallel hp_al_ce hAal hEce
  have hCF : C ≠ F := ne_of_parallel hp_ac_bf hCac hFbf
  have hBK : B ≠ K := ne_of_parallel hp_ab_ck hBab hKck
  have hDB : D ≠ B := fun he => (ne_of_parallel hp_bc_de hBbc hDde) he.symm
  have hEC : E ≠ C := fun he => (ne_of_parallel hp_bc_de hCbc hEde) he.symm
  have hFB : F ≠ B := fun he => (ne_of_parallel hp_fg_ab hFfg hBab) he
  have hKC : K ≠ C := fun he => (ne_of_parallel hp_hk_ac hKhk hCac) he
  -- (V6, WS-A1: the four completion parallelograms `prop_I_41` used to need — and their
  -- order facts, four `exists_parallel_completion`s and four
  -- `parallelogram_completion_order`s — are gone with the generalisation of Prop. 1.41.)
  -- =================================================== the four interior-angle facts
  have hCbd : ¬ On C bd := off_of_parallel (parallel_symm hp_bd_ce) hCce
  have hBce : ¬ On B ce := off_of_parallel hp_bd_ce hBbd
  have hAbd : ¬ On A bd := off_of_parallel hp_al_bd hAal
  have hAce : ¬ On A ce := off_of_parallel hp_al_ce hAal
  have hCbf : ¬ On C bf := off_of_parallel hp_ac_bf hCac
  have hBck : ¬ On B ck := off_of_parallel hp_ab_ck hBab
  -- the two facts read off the foot `L`
  have hs_bd_CA : SameSide bd C A :=
    sameSide_trans (sameSide_symm (sameSide_of_btw_end (ElemPlane.btw_symm hBLC) hBbd hCbd))
      (sameSide_of_parallel (parallel_symm hp_al_bd) hLal hAal)
  have hs_ce_BA : SameSide ce B A :=
    sameSide_trans (sameSide_symm (sameSide_of_btw_end hBLC hCce hBce))
      (sameSide_of_parallel (parallel_symm hp_al_ce) hLal hAal)
  -- the two facts read off a parallel
  have hs_bf_AC : SameSide bf A C := sameSide_of_parallel (parallel_symm hp_ac_bf) hAac hCac
  have hs_ck_AB : SameSide ck A B := sameSide_of_parallel (parallel_symm hp_ab_ck) hAab hBab
  -- the four facts needing §2
  have hs_ab_CD : SameSide ab C D :=
    sameSide_of_pencil (fun he => hAbc (by rw [← he]; exact hAab))
      (fun he => hAbd (by rw [← he]; exact hAab))
      hBab hBbc hBbd hAab hCbc hDbd hsepD hs_bd_CA
  have hs_bc_AF : SameSide bc A F :=
    sameSide_of_pencil (fun he => hCab (by rw [← he]; exact hCbc))
      (fun he => hCbf (by rw [← he]; exact hCbc))
      hBbc hBab hBbf hCbc hAab hFbf hsepF hs_bf_AC
  have hs_ac_BE : SameSide ac B E :=
    sameSide_of_pencil (fun he => hBac (by rw [he]; exact hBbc))
      (fun he => hAce (by rw [← he]; exact hAac))
      hCac hCbc hCce hAac hBbc hEce hsepE hs_ce_BA
  have hs_bc_AK : SameSide bc A K :=
    sameSide_of_pencil (fun he => hBac (by rw [← he]; exact hBbc))
      (fun he => hBck (by rw [← he]; exact hBbc))
      hCbc hCac hCck hBbc hAac hKck hsepK hs_ck_AB
  have hBD : B ≠ D := fun he => hDB he.symm
  have hBF : B ≠ F := fun he => hFB he.symm
  have hCE : C ≠ E := fun he => hEC he.symm
  have hCK : C ≠ K := fun he => hKC he.symm
  have hiABD : InteriorAngle A B D C := by
    refine ⟨fun l hBl hAl => ?_, fun m hBm hDm => ?_⟩
    · rw [ElemPlane.line_unique hAB hAl hBl hAab hBab]; exact hs_ab_CD
    · rw [ElemPlane.line_unique hBD hBm hDm hBbd hDbd]; exact hs_bd_CA
  have hiCBF : InteriorAngle C B F A := by
    refine ⟨fun l hBl hCl => ?_, fun m hBm hFm => ?_⟩
    · rw [ElemPlane.line_unique hBC hBl hCl hBbc hCbc]; exact hs_bc_AF
    · rw [ElemPlane.line_unique hBF hBm hFm hBbf hFbf]; exact hs_bf_AC
  have hiACE : InteriorAngle A C E B := by
    refine ⟨fun l hCl hAl => ?_, fun m hCm hEm => ?_⟩
    · rw [ElemPlane.line_unique hAC hAl hCl hAac hCac]; exact hs_ac_BE
    · rw [ElemPlane.line_unique hCE hCm hEm hCce hEce]; exact hs_ce_BA
  have hiBCK : InteriorAngle B C K A := by
    refine ⟨fun l hCl hBl => ?_, fun m hCm hKm => ?_⟩
    · rw [ElemPlane.line_unique (Ne.symm' hBC) hCl hBl hCbc hBbc]; exact hs_bc_AK
    · rw [ElemPlane.line_unique hCK hCm hKm hCck hKck]; exact hs_ck_AB
  -- =================================================== Prop. 1.47 on the built diagram
  refine ⟨D, E, F, G, H, K, L, M, hsqBC, hsqAB, hsqAC, hBLC, hDME, hALM, ?_⟩
  exact prop_I_47 hsqBC hsqAB hsqAC
    hp_bd_ce hp_bc_de hp_al_bd hp_al_ce (parallel_symm hp_fg_ab) hp_ac_bf
    (parallel_symm hp_hk_ac) hp_ab_ck
    hBbc hCbc hLbc hBbd hDbd hDde hEde hMde hCce hEce
    hAal hLal hMal
    hHab hAab hBab hGac hAac hCac
    hBbf hFbf hFfg hGfg hCck hKck hHhk hKhk
    (ElemPlane.btw_symm hBLC) hDME
    hiABD hiCBF hiACE hiBCK

/-! ## Audit -/

/-- info: 'Elements.sameSide_of_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sameSide_of_pencil

/-- info: 'Elements.exists_altitude_through_foot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_altitude_through_foot

/-- info: 'Elements.exists_chord_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_chord_point

/-- info: 'Elements.prop_I_47_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_47_full

end Elements
