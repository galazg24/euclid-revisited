module

public import Elements.BookI_21_24_25
public import Elements.BookI_27_29

@[expose] public section


/-!
# Book I, Propositions 30–34 — the parallel theory, and the angle sum

Stage E14.

* **Prop. 1.31** — through a given point, a straight-line parallel to a given
  straight-line.  **NEUTRAL — no `[ElemParallel P]`.**
* **Prop. 1.32** — the exterior angle of a triangle equals the two interior and opposite
  angles, and the three interior angles equal two right-angles.  Carries `[ElemParallel P]`
  through Prop. 1.29.
* **Prop. 1.33** — the joins of the ends of equal parallel straight-lines, on the same
  sides, are themselves equal and parallel.  Carries `[ElemParallel P]`.
* **Prop. 1.34** — in a parallelogram the opposite sides and angles are equal, and the
  diagonal cuts it in half.  Carries `[ElemParallel P]`.
* **Prop. 1.30** — **not in this file.**  It is proved as `prop_I_30` in
  `Elements/BookI_30.lean`
  (with the reversed form `prop_I_30'` in the same file), a file that exists precisely to supply
  what this stage left out.  The stage-E14 diagnosis is at the end of this header and
  **two of its claims are refuted**; see the correction box there.

## Prop. 1.31 is NEUTRAL, and it is not Euclid's construction

Euclid draws the parallel by transferring `∠ADC` to the point `A` on the straight-line `DA`
[Prop. 1.23] and then producing.  That step needs the transferred angle to fall on a
*named* side of `DA`, and `prop_I_23` in this repository explicitly declines to say which
side it lands on (its DISCLOSED NARROWING: Euclid's construction returns two circle
intersections with no way to name one).  So Euclid's own route is unavailable here.

What is used instead is the perpendicular route, which is available in full and which
delivers the side-information for free because a right angle is right on *both* sides:
drop the perpendicular from `A` to the given line `e` [Prop. 1.12], with foot `Ft`; erect
at `A` the perpendicular to `A Ft` [Prop. 1.11]; the alternate angles the transversal
`A Ft` makes with the two are then both right, hence equal [Post. 4], and Prop. 1.27 —
**neutral** — closes it.  This costs `[ElemAngles P]` (Post. 4), which the file header of
`Elements/BookI_13_15.lean` recorded as still *unconsumed*: **Prop. 1.31 is one of Post. 4's
two first consumers in this repository**, and the liveness finding of that stage is hereby
discharged.

*(V5, WS-I8.)*  It was the unique one until the Euclid-order I.8 chain landed.
`EuclidOrderI8.transfer_of_right_leg` (`Elements/EuclidOrderI8/Perpendicular.lean`) also
consumes `ElemAngles.post_4`; at V5 its module and this one were ≺-incomparable — neither
imported the other — so the development fixed no *unique* first consumer of Post. 4.
*(V6, WS-B1.)*  That incomparability lapsed when `Elements/BookI_09_12.lean` began importing
`Elements/BookI_08_sss.lean` (whose chain reaches `EuclidOrderI8.Perpendicular`): this
module now sits strictly ≺-above that one, so `EuclidOrderI8.transfer_of_right_leg` is the
**unique** ≺-minimal first consumer of Post. 4, and Prop. 1.31 is a later consumer on a
≺-comparable path.  The V5 paragraph is kept as the stage record.

## How "the three angles equal two right-angles" is rendered (Prop. 1.32)

This base has no angle *measure* and no angle-addition **axiom**, so the three-angle sum is
built from two relations, neither of which is arithmetic:

* `AngSum α β γ` — "`γ` is equal to `α` and `β` together": some ray *interior* to `γ` cuts
  it into two parts respectively congruent to `α` and to `β`.  This is dissection, not
  arithmetic; it is exactly what Euclid's figure exhibits at I.32 (the ray `CE` cutting the
  exterior angle `∠ACD` into `∠ACE ≅ ∠BAC` and `∠ECD ≅ ∠ABC`).
* `SumTwoRight` — Prop. 1.13's existing relation, unchanged and re-used.

Then `SumThreeTwoRight α β γ` := *there is an angle `δ` which is `α` and `β` together, and
`γ` together with `δ` is two right-angles*.  Euclid's own last two sentences, verbatim:
"the whole angle `ACD` is equal to the two `BAC`, `ABC`; let `ACB` be added to both; but
`ACD` and `ACB` are two right-angles [Prop. 1.13]".  No angle arithmetic is introduced —
`AngSum` is a configuration statement and `SumTwoRight` is Prop. 1.13's.

**Stage-E14 limitation claim (superseded).** At stage E14, the existential definition of
`AngSum` was taken to indicate that uniqueness of angle transfer on a specified side was
unavailable. This inference was incorrect. The theorem `angRayUniqueHyp` derives
specified-side ray uniqueness from its stated neutral hypotheses, without Post. 5.
The absence of a uniqueness clause in the definition of `AngSum` does not imply that such
uniqueness cannot be proved. The original diagnosis and its correction are recorded below.

## The equality form of the exterior-angle theorem

`prop_I_16` is a **strict inequality** in this development, deliberately.  Prop. 1.32 is
the first place where the *equality* form is legitimate, because it is the first place
downstream of Prop. 1.29 (Post. 5).  Nothing in the I.16 chain is touched; the equality
form appears here only, as `prop_I_32_exterior`.

## Prop. 1.30 — not in this file, and the stage-E14 diagnosis of why

**Scope.**  This section is about *this file at stage E14*.  Prop. 1.30 is proved at
`prop_I_30` (`Elements/BookI_30.lean`).

> **TWO CLAIMS BELOW ARE REFUTED, and the refutation is not a matter of later machinery.**
>
> 1. *"That is again Hilbert III.4's uniqueness half"* — right, and that identification is
>    kept.  *"…which this base does not have"* — **wrong.**  `angRayUniqueHyp`
>    (`angRayUniqueHyp`, `Elements/BookI_30.lean`) proves it outright.  The missing side-control comes not
>    from a side-controlled angle transfer but from **segment** transfer, whose target ray,
>    and hence whose side, is fully determined; then arm-invariance, SAS, and Prop. 1.7
>    (`prop_I_7`, stage E6) close it.  Every one of those was in the base at E14.  That file
>    says so in terms: *"That belief was wrong, and this file now discharges it."*
> 2. *"which is Playfair's axiom in disguise"* — **wrong, and this is the more serious of
>    the two.**  Hilbert III.4 belongs to the *congruence* group; it holds in every Hilbert
>    plane, hyperbolic ones included, and is independent of the parallel axiom.
>    `Elements/BookI_30.lean`'s header states the disagreement with `docs/REPORT-E14.md` §4
>    explicitly and gives that argument.  What *is* equivalent to Post. 5 here is uniqueness
>    of the **parallel**, and that content enters `prop_I_30` by the honest door,
>    `[ElemParallel P]` via Prop. 1.29 — the same door I.32–I.34 use in this very file.
>
> What survives is the analysis of the two routes: the transversal really does not exist on
> this base, the contradiction route really does reduce to III.4-uniqueness, and
> `Elements/BookI_30.lean` takes exactly the second of them.  So the *structure* of the
> diagnosis was right and its *verdict on availability* was wrong.  The stage-E14 text
> follows unchanged, and its reasoning is otherwise unreviewed.

Euclid's proof lets one transversal `GK` fall across all three straight-lines at three
*distinct* points and applies Prop. 1.29 twice and Prop. 1.27 once.  Formalized, the
missing step is the existence of that transversal: given `g ∥ e` and `h ∥ e` with `g` and
`h` meeting at `X`, the line joining a point of `g` to a point of `h` is not known to meet
`e` at all.  Routing around it — take the transversal `X D` with `D` on `e`, apply
Prop. 1.29 twice at the common vertex `X` — produces two rays from `X` into the same
half-plane making equal angles with `X D`, and then needs "equal angles on the same side of
an arm coincide" to conclude `g = h`.  That is again Hilbert III.4's uniqueness half.  Both
routes therefore stop at the same missing principle, which is Playfair's axiom in disguise;
it is *not* a consequence of `ElemParallel.post_5` alone in this base, and manufacturing it
as a named hypothesis would be naming Playfair and calling it a lemma.  **Nothing is faked
and nothing is weakened: I.30 is simply not here.**  The stage that supplies angle-transfer
uniqueness gets I.30 in about fifteen lines.

## Fidelity notes

* Prop. 1.33's hypothesis "joining … on the same sides" is rendered as `Sep i A D`: the
  diagonal `BC` separates the two remaining vertices.  That is Euclid's hypothesis, not an
  addition — without it `AC` and `BD` cross and the proposition is false.
* Prop. 1.34's "parallelogramic figure" is likewise rendered with `Sep i A D` in the data,
  and this one **is** an addition to the literal text: Euclid's "parallelogram `ACDB`" is
  read off the diagram as a non-self-crossing quadrilateral.  It is **derived**, not
  assumed, by `diagonal_sep` below — from the two parallelisms and Prop. 1.16 — so
  `prop_I_34` takes only the two parallelisms.  Disclosed here because the derivation is
  the one step of this file that Euclid does not take at all.
* Euclid's "the triangle is equal to the triangle" (figure equality) is absent throughout,
  exactly as at `prop_I_26`: this file stands below the area layer, where `FigEq` is not in
  scope.  (At Prop. 1.4 the same narrowing is repaired one layer up, by `prop_I_4_figure`,
  `Elements/Area.lean`; and the diagonal clause itself is restated and proved with figure
  equality at `prop_I_34_diagonal_halves`, `Elements/BookI_35_38.lean`.)
  Prop. 1.34's "the diagonal cuts the parallelogram in half" is therefore rendered
  as the full congruence of the two triangles the diagonal makes, which is the whole of
  what Euclid's proof of that clause establishes (he cites Prop. 1.4).
-/

namespace Elements

universe u

/-! ############################################################################
    # §0  Auxiliaries
    ############################################################################ -/

section Aux

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  A second line meets a line only at their common point. -/
private theorem off_snd {g i : Line P} {G X : P} (hgi : g ≠ i)
    (hGg : On G g) (hGi : On G i) (hXg : On X g) (hXG : X ≠ G) : ¬ On X i :=
  fun hXi => hgi (ElemPlane.line_unique hXG hXg hGg hXi hGi)

/-- AUXILIARY.  Three transpositions of `Collinear`. -/
private theorem coll12 {A B C : P} (h : Collinear A B C) : Collinear B A C :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₂, h₁, h₃⟩

private theorem coll13 {A B C : P} (h : Collinear A B C) : Collinear C B A :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₃, h₂, h₁⟩

private theorem coll_rot {A B C : P} (h : Collinear B C A) : Collinear A B C :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₃, h₁, h₂⟩

/-- AUXILIARY.  `Parallel` is symmetric (Def. 1.23 is symmetric in the two lines). -/
theorem parallel_symm {g h : Line P} (hp : Parallel g h) : Parallel h g :=
  ⟨Ne.symm' hp.1, fun ⟨X, hXh, hXg⟩ => hp.2 ⟨X, hXg, hXh⟩⟩

/--
AUXILIARY.  **A right angle is right read from either arm.**  `IsRight` is this base's
`∃`-form of Def. 1.10 and is stated about the *first* arm's production; the symmetric
reading is a theorem, by the vertical angles of Prop. 1.15.
-/
theorem isRight_flip [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] {A B C : P} (h : IsRight A B C) :
    IsRight C B A := by
  obtain ⟨hnc, D, hABD, hcong⟩ := h
  have hCB : C ≠ B := Ne.symm' (ne₁₃_of_not_collinear (fun hx => hnc (coll12 hx)))
  obtain ⟨E, hCBE⟩ := ElemPlane.btw_extend hCB
  have hncCBA : ¬ Collinear C B A := fun hx => hnc (coll13 hx)
  have hEBA : ¬ Collinear E B A := by
    intro hx
    obtain ⟨k, hCk, hBk, hEk⟩ := ElemPlane.btw_collinear hCBE
    obtain ⟨n, hEn, hBn, hAn⟩ := hx
    exact hncCBA ⟨k, hCk, hBk,
      ElemPlane.line_unique (ne₂₃_of_btw hCBE) hBk hEk hBn hEn ▸ hAn⟩
  -- vertical angles at `B`:  `∠EBA ≅ ∠DBC`  [Prop. 1.15]
  have hvert : AngCong E B A D B C := prop_I_15 (ElemPlane.btw_symm hCBE) hABD hEBA
  refine ⟨hncCBA, E, hCBE, ?_⟩
  exact angCong_symm (angCong_trans' (angCong_trans' hvert (angCong_symm hcong))
    (ElemPlane.angCong_rev A B C))

/--
AUXILIARY.  **The supplement of a right angle is right.**  If `∠ABC` is right and `AB` is
produced beyond `B` to `A'`, then `∠A'BC` is right.  (Def. 1.10 read at the other adjacent
angle; the two productions of `AB` beyond `B` name the same ray, so arm-invariance
transports the congruence.)
-/
theorem isRight_supp [ElemDim P] [ElemAngleArm P] {A B C A' : P}
    (h : IsRight A B C) (hA' : Btw A B A') : IsRight A' B C := by
  obtain ⟨hnc, D, hABD, hcong⟩ := h
  have hray : OnRay B D A' := onRay_of_btw_of_btw hABD hA'
  have hA'B : A' ≠ B := Ne.symm' (ne₂₃_of_btw hA')
  have hncA' : ¬ Collinear A' B C := by
    intro hx
    obtain ⟨k, hAk, hBk, hA'k⟩ := ElemPlane.btw_collinear hA'
    obtain ⟨n, hA'n, hBn, hCn⟩ := hx
    exact hnc ⟨k, hAk, hBk, ElemPlane.line_unique hA'B hA'k hBk hA'n hBn ▸ hCn⟩
  refine ⟨hncA', A, ElemPlane.btw_symm hA', ?_⟩
  exact angCong_symm (angCong_trans' hcong (ElemAngleArm.arm hray hA'B))

end Aux

/-! ############################################################################
    # §1  Proposition 1.31 — NEUTRAL
    ############################################################################ -/

section ThirtyOne

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.31.**

> "To draw a straight-line parallel to a given straight-line, through a given point."

Given a straight-line `e` and a point `A` not on it, there is a straight-line `m` through
`A` parallel to `e`.

**NEUTRAL — no `[ElemParallel P]`.**  Post. 5 is not used, and could not be: the *existence*
of a parallel is Euclid's I.27/I.28 territory, and only its *uniqueness* (Playfair) is
equivalent to Post. 5.  Uniqueness is not claimed here — see the file header on Prop. 1.30.

**Not Euclid's construction** (his uses Prop. 1.23, whose side-information this repository
does not have); the perpendicular construction is used instead, and the header explains why
in full.  On Post. 4 consumption and how the V5 two-minima situation resolved at
V6/WS-B1 — `EuclidOrderI8.transfer_of_right_leg` now strictly ≺-precedes this proposition —
see the file header's "*(V6, WS-B1)*" paragraph.

Consumes `[ElemAngles]` (Post. 4) and Props. 1.11, 1.12, 1.27.  The former `sss`
(Prop. 1.8) parameter was discharged at V6/WS-B1, the former `tri` (Prop. 1.20) parameter
is discharged inside I.12 itself since V6/WS-B2 (`triIneqHyp_order`, Euclid-order route),
and the former `bis` (`EquidistOffLineHyp`) by stage V4's WS-E2.
-/
theorem prop_I_31 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {e : Line P} {A : P} (hA : ¬ On A e) :
    ∃ m : Line P, On A m ∧ Parallel m e := by
  -- the perpendicular from `A` to `e`, with foot `Ft`  [Prop. 1.12]
  obtain ⟨Ft, W, hFte, hWe, hWFt, hrightW⟩ := prop_I_12 hA
  have hAFt : A ≠ Ft := fun he => hA (he ▸ hFte)
  obtain ⟨i, hAi, hFti⟩ := ElemPlane.post_1 hAFt
  -- the perpendicular to `A Ft` erected at `A`  [Prop. 1.11]
  obtain ⟨F, hrightF⟩ := prop_I_11 (Ne.symm' hAFt) hFti hAi
  have hAF : A ≠ F := ne₁₃_of_not_collinear (fun hx => hrightF.1 (coll12 hx))
  have hFi : ¬ On F i := fun hFi => hrightF.1 ⟨i, hFti, hAi, hFi⟩
  obtain ⟨m, hAm, hFm⟩ := ElemPlane.post_1 hAF
  have hmi : m ≠ i := fun he => hFi (he ▸ hFm)
  have hei : e ≠ i := fun he => hA (he ▸ hAi)
  -- produce both figures across the transversal
  obtain ⟨F', hFAF'⟩ := ElemPlane.btw_extend (Ne.symm' hAF)
  obtain ⟨W', hWFtW'⟩ := ElemPlane.btw_extend hWFt
  have hF'm : On F' m := on₃_of_btw hFAF' hFm hAm
  have hW'e : On W' e := on₃_of_btw hWFtW' hWe hFte
  have hF'i : ¬ On F' i := off_snd hmi hAm hAi hF'm (Ne.symm' (ne₂₃_of_btw hFAF'))
  have hWi : ¬ On W i := off_snd hei hFte hFti hWe hWFt
  have hW'i : ¬ On W' i := off_snd hei hFte hFti hW'e (Ne.symm' (ne₂₃_of_btw hWFtW'))
  have hsepFF' : Sep i F F' := sep_of_btw hAi hFi hF'i hFAF'
  -- the two right angles the transversal makes, both readable from either arm
  have hR2 : IsRight A Ft W := isRight_flip hrightW
  have hRF : IsRight F A Ft := isRight_flip hrightF
  have hRF' : IsRight F' A Ft := isRight_supp hRF hFAF'
  -- the shared frame of the configuration
  have hFtm : ¬ On Ft m := fun hFtm => hFi (by
    rw [ElemPlane.line_unique (Ne.symm' hAFt) hFtm hAm hFti hAi] at hFm; exact hFm)
  have hme : m ≠ e := fun he => hA (he ▸ hAm)
  refine ⟨m, hAm, ?_⟩
  rcases sameSide_or_sep hF'i hWi with hs | hsp
  · -- `F'` and `W` on one side: the alternate pair is `∠F A Ft` and `∠A Ft W`
    have c : TransConfig m e i F A F' W' Ft W :=
      { gne := hme, Gg := hAm, Gi := hAi, Hh := hFte, Hi := hFti, Hg := hFtm, Gh := hA,
        Ag := hFm, Bg := hF'm, AGB := hFAF', Ch := hW'e, Dh := hWe,
        CHD := ElemPlane.btw_symm hWFtW', BD := hs }
    exact prop_I_27 c (ElemAngles.post_4 hRF hR2)
  · have hs' : SameSide i F W := sameSide_of_sep_of_sep (sep_symm hsepFF') hsp
    have c : TransConfig m e i F' A F W' Ft W :=
      { gne := hme, Gg := hAm, Gi := hAi, Hh := hFte, Hi := hFti, Hg := hFtm, Gh := hA,
        Ag := hF'm, Bg := hFm, AGB := ElemPlane.btw_symm hFAF', Ch := hW'e, Dh := hWe,
        CHD := ElemPlane.btw_symm hWFtW', BD := hs' }
    exact prop_I_27 c (ElemAngles.post_4 hRF' hR2)

end ThirtyOne

/-! ############################################################################
    # §2  Proposition 1.32 — the angle sum
    ############################################################################ -/

section ThirtyTwo

variable {P : Type u} [ElemPlane P]

/--
**"The angle `∠ghi` is equal to the two angles `∠abc` and `∠def` together."**

A ray from the vertex, *interior* to `∠ghi`, cuts it into two parts respectively congruent
to `∠abc` and to `∠def`.  This is dissection, not arithmetic: no angle is added to another,
and nothing here is a magnitude.  It is exactly the configuration Euclid's I.32 figure
exhibits, and the only sense in which "the whole is equal to the two" is available in this
base.

`AngSum` is an existential relation: it requires an interior splitting ray with the two
specified angle congruences. Its definition contains no uniqueness clause for the splitting
witness or composite angle. Uniqueness of angle transfer on a specified side is treated
separately in the development (`angRayUniqueHyp`).

The theorem `NeutralAngleCN.angSumCongr_neutral` establishes `AngSumCongrHyp`: under its
stated neutral hypotheses, two angle compositions whose corresponding constituent angles
are congruent have congruent whole angles. This does not assert uniqueness or equality of
the individual splitting witnesses.
-/
def AngSum (a b c d e f g h i : P) : Prop :=
  ∃ X : P, InteriorAngle g h i X ∧ AngCong a b c g h X ∧ AngCong d e f X h i

/--
**Common Notion 2, for angles** — a named hypothesis.

> "If equal things are added to equal things then the wholes are equal."

Read through `AngSum` just above: "the angle `ghi` is the two angles `abc`, `def` together".
This base has C.N. 2 for straight-lines (`ElemPlane.cn2_seg`) and for figures
(`ElemArea.cn2_fig`) as fields, but not for angles; Euclid applies it to angles at Prop. 1.47,
and nothing in the base delivers it as an axiom.

**RELOCATED from `Elements/BookI_46_48.lean`** (WS-B3, V6): the abbreviation lives here, at
the module that defines `AngSum`, so that the discharge chain
`CopiedCrossbar → NeutralAngleCN → …` — which needs `AngSum`/`AngSumCongrHyp` but not
anything from `BookI_46_48` — can sit **below** `BookI_46_48` in the import DAG instead of
above it.  That is what lets Prop. 1.47 consume the discharged witness
`NeutralAngleCN.angSumCongr_neutral` directly, with no `cn2ang` binder in its signature and
no import cycle: see `BookI_46_48.lean`'s header for the consumer side of this move.
-/
abbrev AngSumCongrHyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {a b c d e f g h i a' b' c' d' e' f' g' h' i' : P},
    AngSum a b c d e f g h i → AngSum a' b' c' d' e' f' g' h' i' →
    AngCong a b c a' b' c' → AngCong d e f d' e' f' → AngCong g h i g' h' i'

/--
**"The three angles `∠abc`, `∠def`, `∠ghi` are together equal to two right-angles."**

There is an angle equal to the first two together (`AngSum`), and the third together with
*it* is two right-angles (`SumTwoRight`, Prop. 1.13's relation, unchanged).  This is
Euclid's own two-step wording at the end of I.32 — "the whole `ACD` is equal to the two
`BAC`, `ABC`; and `ACD`, `ACB` are two right-angles" — and it introduces no third notion.
-/
def SumThreeTwoRight (a b c d e f g h i : P) : Prop :=
  ∃ X Y Z : P, AngSum a b c d e f X Y Z ∧ SumTwoRight g h i X Y Z

/--
AUXILIARY for Prop. 1.32 — **the parallel through the vertex, placed on the right side.**

Given the triangle `ABC` with `BC` produced to `D`, there is a straight-line `m` through
`C`, parallel to `AB`, and two points `E`, `E'` of it with `Btw E' C E`, such that `E` lies
on the same side of `BD` as `A` and on the same side of `CA` as `D` — i.e. `E` is interior
to the exterior angle `∠ACD`.

Euclid draws `CE` "through `C` parallel to `AB`" and takes the placement from the diagram.
Here the first side is chosen (one of the two rays of `m` at `C` is on `A`'s side of `BD`),
and the second is then *forced*: were `E` on `B`'s side of `CA` it would be interior to
`∠ACB`, and the crossbar principle would drive the ray `CE` across the segment `AB`, giving
`m` and `AB` a common point against their parallelism.
-/
private theorem parallel_at_vertex [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P} {g j k : Line P} (hnc : ¬ Collinear A B C) (hD : Btw B C D)
    (hAg : On A g) (hBg : On B g) (hBj : On B j) (hCj : On C j)
    (hAk : On A k) (hCk : On C k) :
    ∃ (m : Line P) (E E' : P), Parallel m g ∧ On C m ∧ On E m ∧ On E' m ∧ Btw E' C E ∧
      SameSide j E A ∧ SameSide k E D := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hBC : B ≠ C := ne₁₂_of_btw hD
  have hCg : ¬ On C g := fun h => hnc ⟨g, hAg, hBg, h⟩
  have hAj : ¬ On A j := fun h => hnc ⟨j, h, hBj, hCj⟩
  have hBk : ¬ On B k := fun h => hnc ⟨k, hAk, h, hCk⟩
  have hDj : On D j := on₃_of_btw hD hBj hCj
  have hDk : ¬ On D k := off_snd (fun he => hBk (he ▸ hBj)) hCj hCk hDj
    (Ne.symm' (ne₂₃_of_btw hD))
  obtain ⟨m, hCm, hpar⟩ := prop_I_31 hCg
  have hAm : ¬ On A m := fun h => hpar.2 ⟨A, h, hAg⟩
  have hBm : ¬ On B m := fun h => hpar.2 ⟨B, h, hBg⟩
  have hmj : m ≠ j := fun he => hBm (he ▸ hBj)
  have hmk : m ≠ k := fun he => hAm (he ▸ hAk)
  -- a second point of `m`, and its opposite across `C`
  obtain ⟨U, V, hUV, hUm, hVm⟩ := ElemPlane.line_two_points (P := P) m
  have hpick : ∃ E₀ : P, On E₀ m ∧ E₀ ≠ C := by
    by_cases hU : U = C
    · exact ⟨V, hVm, fun he => hUV (hU.trans he.symm)⟩
    · exact ⟨U, hUm, hU⟩
  obtain ⟨E₀, hE₀m, hE₀C⟩ := hpick
  obtain ⟨E₁, hE₀CE₁⟩ := ElemPlane.btw_extend hE₀C
  have hE₁m : On E₁ m := on₃_of_btw hE₀CE₁ hE₀m hCm
  have hE₀j : ¬ On E₀ j := off_snd hmj hCm hCj hE₀m hE₀C
  have hE₁j : ¬ On E₁ j := off_snd hmj hCm hCj hE₁m (Ne.symm' (ne₂₃_of_btw hE₀CE₁))
  -- name `E` as the one on `A`'s side of `BD`
  have hside : ∃ E E' : P, On E m ∧ On E' m ∧ Btw E' C E ∧ SameSide j E A := by
    rcases sameSide_or_sep hE₀j hAj with hs | hsp
    · exact ⟨E₀, E₁, hE₀m, hE₁m, ElemPlane.btw_symm hE₀CE₁, hs⟩
    · exact ⟨E₁, E₀, hE₁m, hE₀m, hE₀CE₁,
        sameSide_of_sep_of_sep (sep_of_btw hCj hE₀j hE₁j hE₀CE₁) hsp⟩
  obtain ⟨E, E', hEm, hE'm, hE'CE, hEA⟩ := hside
  have hEC : E ≠ C := Ne.symm' (ne₂₃_of_btw hE'CE)
  have hEk : ¬ On E k := off_snd hmk hCm hCk hEm hEC
  refine ⟨m, E, E', hpar, hCm, hEm, hE'm, hE'CE, hEA, ?_⟩
  -- the second side is forced: `E` inside `∠ACB` would send the ray `CE` across `AB`
  have hEB : Sep k E B := by
    rcases sameSide_or_sep hEk hBk with hs | hsp
    · exfalso
      have hint : InteriorAngle A C B E :=
        interiorAngle_mk hAC hBC hCk hAk hCj hBj hs hEA
      obtain ⟨X, hAXB, hray⟩ := ElemAngles.crossbar hint
      exact hpar.2 ⟨X, on_of_onRay hray (Ne.symm' hEC) hCm hEm,
        onMid_of_btw hAXB hAg hBg⟩
    · exact hsp
  exact sameSide_of_sep_of_sep (sep_symm hEB)
    (sep_of_btw hCk hBk hDk hD)

/--
**Proposition 1.32, first half — the exterior angle, in its EQUALITY form.**

> "In any triangle, if one of the sides is produced then the external angle is equal to the
> (sum of the) two internal and opposite angles."

For a triangle `ABC` with `BC` produced to `D`, the exterior angle `∠ACD` is equal to the
two interior and opposite angles `∠BAC` and `∠ABC` together, in the `AngSum` sense: a ray
`CE` interior to `∠ACD` cuts it into `∠ACE ≅ ∠BAC` and `∠ECD ≅ ∠ABC`.

Prop. 1.16 establishes the neutral exterior-angle inequality `∠BAC < ∠ACD`.
The proof of this exterior-angle equality uses Post. 5 through Prop. 1.29 and therefore
carries `[ElemParallel P]`. The triangle angle-sum statement is then obtained from this
equality and Prop. 1.13.

Euclid's proof exactly: draw `CE` through `C` parallel to `AB` [Prop. 1.31]; the alternate
angles `∠BAC`, `∠ACE` for the transversal `AC` are equal [Prop. 1.29]; the alternate angles
`∠ABC`, `∠BCE'` for the transversal `BD` are equal [Prop. 1.29], and `∠BCE'` is `∠ECD` by
vertical angles [Prop. 1.15] — which is Euclid's "the external angle `ECD` is equal to the
internal and opposite `ABC`", his corresponding-angle reading of the same step.
-/
theorem prop_I_32_exterior [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {A B C D : P} (hnc : ¬ Collinear A B C) (hD : Btw B C D) :
    AngSum B A C A B C A C D := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hBC : B ≠ C := ne₁₂_of_btw hD
  obtain ⟨g, hAg, hBg⟩ := ElemPlane.post_1 hAB
  obtain ⟨j, hBj, hCj⟩ := ElemPlane.post_1 hBC
  obtain ⟨k, hAk, hCk⟩ := ElemPlane.post_1 hAC
  have hCg : ¬ On C g := fun h => hnc ⟨g, hAg, hBg, h⟩
  have hAj : ¬ On A j := fun h => hnc ⟨j, h, hBj, hCj⟩
  have hBk : ¬ On B k := fun h => hnc ⟨k, hAk, h, hCk⟩
  have hDj : On D j := on₃_of_btw hD hBj hCj
  have hDk : ¬ On D k := off_snd (fun he => hBk (he ▸ hBj)) hCj hCk hDj
    (Ne.symm' (ne₂₃_of_btw hD))
  obtain ⟨m, E, E', hpar, hCm, hEm, hE'm, hE'CE, hEA, hED⟩ :=
    parallel_at_vertex hnc hD hAg hBg hBj hCj hAk hCk
  have hAm : ¬ On A m := fun h => hpar.2 ⟨A, h, hAg⟩
  have hBm : ¬ On B m := fun h => hpar.2 ⟨B, h, hBg⟩
  have hmj : m ≠ j := fun he => hBm (he ▸ hBj)
  have hmk : m ≠ k := fun he => hAm (he ▸ hAk)
  have hEC : E ≠ C := Ne.symm' (ne₂₃_of_btw hE'CE)
  have hE'C : E' ≠ C := ne₁₂_of_btw hE'CE
  have hEj : ¬ On E j := off_snd hmj hCm hCj hEm hEC
  have hE'j : ¬ On E' j := off_snd hmj hCm hCj hE'm hE'C
  have hEk : ¬ On E k := off_snd hmk hCm hCk hEm hEC
  have hE'k : ¬ On E' k := off_snd hmk hCm hCk hE'm hE'C
  have hgm : g ≠ m := Ne.symm' hpar.1
  -- --------------------------------------------------- the transversal `AC`: `∠BAC ≅ ∠ACE`
  obtain ⟨B', hBAB'⟩ := ElemPlane.btw_extend (Ne.symm' hAB)
  have hB'g : On B' g := on₃_of_btw hBAB' hBg hAg
  have hB'k : ¬ On B' k := off_snd (fun he => hBk (he ▸ hBg)) hAg hAk hB'g
    (Ne.symm' (ne₂₃_of_btw hBAB'))
  have hsepBE : Sep k B E :=
    sep_of_sep_of_sameSide (sep_of_btw hCk hBk hDk hD) (sameSide_symm hED)
  have hcfg1 : TransConfig g m k B A B' E' C E :=
    { gne := hgm, Gg := hAg, Gi := hAk, Hh := hCm, Hi := hCk, Hg := hCg, Gh := hAm,
      Ag := hBg, Bg := hB'g, AGB := hBAB', Ch := hE'm, Dh := hEm, CHD := hE'CE,
      BD := sameSide_of_sep_of_sep (sep_of_btw hAk hBk hB'k hBAB') hsepBE }
  obtain ⟨X₁, hX₁⟩ := ElemPlane.btw_extend (Ne.symm' hAC)
  have halt1 : AngCong B A C A C E :=
    (prop_I_29 hcfg1 (parallel_symm hpar) (ElemPlane.btw_symm hX₁)).1
  -- --------------------------------------------------- the transversal `BD`: `∠ABC ≅ ∠BCE'`
  obtain ⟨A', hABA'⟩ := ElemPlane.btw_extend hAB
  have hA'g : On A' g := on₃_of_btw hABA' hAg hBg
  have hA'j : ¬ On A' j := off_snd (fun he => hAj (he ▸ hAg)) hBg hBj hA'g
    (Ne.symm' (ne₂₃_of_btw hABA'))
  have hcfg2 : TransConfig g m j A B A' E C E' :=
    { gne := hgm, Gg := hBg, Gi := hBj, Hh := hCm, Hi := hCj, Hg := hCg, Gh := hBm,
      Ag := hAg, Bg := hA'g, AGB := hABA', Ch := hEm, Dh := hE'm,
      CHD := ElemPlane.btw_symm hE'CE,
      BD := sameSide_of_sep_of_sep
        (sep_symm (sep_of_sep_of_sameSide
          (sep_symm (sep_of_btw hBj hAj hA'j hABA')) (sameSide_symm hEA)))
        (sep_of_btw hCj hEj hE'j (ElemPlane.btw_symm hE'CE)) }
  obtain ⟨X₂, hX₂⟩ := ElemPlane.btw_extend (Ne.symm' hBC)
  have halt2 : AngCong A B C B C E' :=
    (prop_I_29 hcfg2 (parallel_symm hpar) (ElemPlane.btw_symm hX₂)).1
  -- vertical angles at `C`:  `∠BCE' ≅ ∠ECD`  [Prop. 1.15]
  have hncBCE' : ¬ Collinear B C E' := not_collinear_of_off_line hBC hBj hCj hE'j
  have hvert : AngCong B C E' E C D := prop_I_15 hD hE'CE hncBCE'
  -- the dissection of the exterior angle
  refine ⟨E, ?_, halt1, angCong_trans' halt2 hvert⟩
  exact interiorAngle_mk hAC (Ne.symm' (ne₂₃_of_btw hD)) hCk hAk hCj hDj hED hEA

/--
**Proposition 1.32, second half — the three interior angles equal two right-angles.**

> "… and the (sum of the) three internal angles of the triangle is equal to two
> right-angles."

For any triangle `ABC`, the three angles `∠BAC`, `∠ABC`, `∠BCA` are together equal to two
right-angles, in the `SumThreeTwoRight` sense of this file's header: there is an angle
(namely the exterior angle `∠ACD`, `BC` produced to `D`) equal to the first two together,
and `∠BCA` together with it is two right-angles [Prop. 1.13].

The relation `AngSum` describes geometric angle composition without Post. 5.
The proof of this triangle angle-sum statement uses Post. 5 through Prop. 1.29 and
therefore carries `[ElemParallel P]`.
-/
theorem prop_I_32_sum [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {A B C : P} (hnc : ¬ Collinear A B C) :
    SumThreeTwoRight B A C A B C B C A := by
  have hncBCA : ¬ Collinear B C A := fun hx => hnc (coll_rot hx)
  have hBC : B ≠ C := ne₁₂_of_not_collinear hncBCA
  obtain ⟨D, hD⟩ := ElemPlane.btw_extend hBC
  exact ⟨A, C, D, prop_I_32_exterior hnc hD, (prop_I_13 hD hncBCA).2⟩

/-- **Proposition 1.32**, both halves together, as Euclid states them. -/
theorem prop_I_32 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {A B C D : P} (hnc : ¬ Collinear A B C) (hD : Btw B C D) :
    AngSum B A C A B C A C D ∧ SumThreeTwoRight B A C A B C B C A :=
  ⟨prop_I_32_exterior hnc hD, prop_I_32_sum hnc⟩

end ThirtyTwo

/-! ############################################################################
    # §3  Propositions 1.33 and 1.34
    ############################################################################ -/

section ThirtyThreeFour

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  **A straight-line parallel to another lies wholly on one side of it.**
Two points of `h` cannot be separated by `g`, for the crossing point would lie on both.
Euclid: diagrammatic, everywhere in the parallel theory. -/
theorem sameSide_of_parallel {g h : Line P} {X Y : P} (hp : Parallel g h)
    (hX : On X h) (hY : On Y h) : SameSide g X Y :=
  ⟨fun hxg => hp.2 ⟨X, hxg, hX⟩, fun hyg => hp.2 ⟨Y, hyg, hY⟩,
   fun ⟨Z, hZg, hZ⟩ => hp.2 ⟨Z, hZg, onMid_of_btw hZ hX hY⟩⟩

/--
AUXILIARY — **one application of Prop. 1.29, packaged for reuse.**

`AB` and `CD` are segments of the two parallels `g`, `h`; the transversal `i` joins `B` to
`C`; and `A`, `D` lie on opposite sides of it (Euclid's "on the same sides", read as: the
join is a genuine diagonal).  Then the alternate angles `∠ABC` and `∠BCD` are equal.

Carries `[ElemParallel P]` through Prop. 1.29, whose angle trichotomy is now discharged
from `sss`.
-/
theorem alt_of_parallel [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] [ElemParallel P] [ElemAngleCN5 P] [ElemAngles P]
    {g h i : Line P} {A B C D : P}
    (hpar : Parallel g h) (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hBi : On B i) (hCi : On C i) (hsep : Sep i A D) :
    AngCong A B C B C D := by
  have hAi : ¬ On A i := hsep.1
  have hDi : ¬ On D i := hsep.2.1
  have hAB : A ≠ B := fun he => hAi (he ▸ hBi)
  have hDC : D ≠ C := fun he => hDi (he ▸ hCi)
  have hCg : ¬ On C g := fun hx => hpar.2 ⟨C, hx, hCh⟩
  have hBh : ¬ On B h := fun hx => hpar.2 ⟨B, hBg, hx⟩
  have hgi : g ≠ i := fun he => hCg (he ▸ hCi)
  have hhi : h ≠ i := fun he => hBh (he ▸ hBi)
  obtain ⟨A', hAA'⟩ := ElemPlane.btw_extend hAB
  obtain ⟨D', hDD'⟩ := ElemPlane.btw_extend hDC
  have hA'g : On A' g := on₃_of_btw hAA' hAg hBg
  have hD'h : On D' h := on₃_of_btw hDD' hDh hCh
  have hA'i : ¬ On A' i := off_snd hgi hBg hBi hA'g (Ne.symm' (ne₂₃_of_btw hAA'))
  have hD'i : ¬ On D' i := off_snd hhi hCh hCi hD'h (Ne.symm' (ne₂₃_of_btw hDD'))
  have hcfg : TransConfig g h i A B A' D' C D :=
    { gne := hpar.1, Gg := hBg, Gi := hBi, Hh := hCh, Hi := hCi, Hg := hCg, Gh := hBh,
      Ag := hAg, Bg := hA'g, AGB := hAA', Ch := hD'h, Dh := hDh,
      CHD := ElemPlane.btw_symm hDD',
      BD := sameSide_of_sep_of_sep (sep_of_btw hBi hAi hA'i hAA') hsep }
  obtain ⟨X, hX⟩ := ElemPlane.btw_extend (fun he : C = B => hCg (he ▸ hBg))
  exact (prop_I_29 hcfg hpar (ElemPlane.btw_symm hX)).1

/--
**Proposition 1.33.**

> "Straight-lines joining equal and parallel (straight-lines) on the same sides are
> themselves also equal and parallel."

`A`, `B` lie on `g`; `C`, `D` on the parallel `h`; `AB ≅ CD`; the joins are `AC` (the line
`k`) and `BD` (the line `l`).  Euclid's "on the same sides" is `Sep i A D`, where `i` is the
diagonal `BC`: without it `AC` and `BD` cross and the proposition is false.  Conclusion:
`AC ≅ BD`, and `k` is parallel to `l`.

Euclid's proof exactly: join `BC`; the alternate angles `∠ABC`, `∠BCD` are equal
[Prop. 1.29]; `AB ≅ DC` and `BC` common, so the triangles `ABC`, `DCB` are congruent
[Prop. 1.4], giving `AC ≅ DB` and `∠ACB ≅ ∠CBD`; and those last are the alternate angles
the transversal `BC` makes with `AC` and `BD`, so those two are parallel [Prop. 1.27].

Carries `[ElemParallel P]` through Prop. 1.29.  Note that the *parallelism* half of the
conclusion is delivered by the **neutral** Prop. 1.27; only the input angle equality needs
Post. 5.
-/
theorem prop_I_33 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemParallel P] [ElemAngles P]
    {g h i k l : Line P} {A B C D : P}
    (hpar : Parallel g h) (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hBi : On B i) (hCi : On C i) (hAk : On A k) (hCk : On C k)
    (hBl : On B l) (hDl : On D l)
    (hcong : SegCong A B C D) (hsep : Sep i A D) :
    SegCong A C B D ∧ Parallel k l := by
  have hAi : ¬ On A i := hsep.1
  have hDi : ¬ On D i := hsep.2.1
  have hAB : A ≠ B := fun he => hAi (he ▸ hBi)
  have hAC : A ≠ C := fun he => hAi (he ▸ hCi)
  have hDB : D ≠ B := fun he => hDi (he ▸ hBi)
  have hDC : D ≠ C := fun he => hDi (he ▸ hCi)
  have hCg : ¬ On C g := fun hx => hpar.2 ⟨C, hx, hCh⟩
  have hBh : ¬ On B h := fun hx => hpar.2 ⟨B, hBg, hx⟩
  have hBC : B ≠ C := fun he => hCg (he ▸ hBg)
  -- the alternate angles at the diagonal  [Prop. 1.29]
  have halt : AngCong A B C B C D := alt_of_parallel hpar hAg hBg hCh hDh hBi hCi hsep
  -- the two triangles the diagonal makes  [Prop. 1.4]
  have nBAC : ¬ Collinear B A C := not_collinear_of_off_line (Ne.symm' hAB) hBg hAg hCg
  have nCDB : ¬ Collinear C D B := not_collinear_of_off_line (Ne.symm' hDC) hCh hDh hBh
  obtain ⟨hACDB, -, hBCA⟩ :=
    prop_I_4 nBAC nCDB (segCong_flip_left hcong) (ElemPlane.segCong_rev B C)
      (angCong_flip_right halt)
  refine ⟨segCong_flip_right hACDB, ?_⟩
  -- the joins make equal alternate angles with the same diagonal  [Prop. 1.27]
  have hBk : ¬ On B k := fun hx => hAi (by
    rw [ElemPlane.line_unique hBC hx hCk hBi hCi] at hAk; exact hAk)
  have hCl : ¬ On C l := fun hx => hDi (by
    rw [ElemPlane.line_unique (Ne.symm' hBC) hx hBl hCi hBi] at hDl; exact hDl)
  have hki : k ≠ i := fun he => hAi (he ▸ hAk)
  have hli : l ≠ i := fun he => hDi (he ▸ hDl)
  obtain ⟨A₂, hAA₂⟩ := ElemPlane.btw_extend hAC
  obtain ⟨D₂, hDD₂⟩ := ElemPlane.btw_extend hDB
  have hA₂k : On A₂ k := on₃_of_btw hAA₂ hAk hCk
  have hD₂l : On D₂ l := on₃_of_btw hDD₂ hDl hBl
  have hA₂i : ¬ On A₂ i := off_snd hki hCk hCi hA₂k (Ne.symm' (ne₂₃_of_btw hAA₂))
  have hD₂i : ¬ On D₂ i := off_snd hli hBl hBi hD₂l (Ne.symm' (ne₂₃_of_btw hDD₂))
  have hcfg : TransConfig k l i A C A₂ D₂ B D :=
    { gne := fun he => hCl (he ▸ hCk), Gg := hCk, Gi := hCi, Hh := hBl, Hi := hBi,
      Hg := hBk, Gh := hCl, Ag := hAk, Bg := hA₂k, AGB := hAA₂, Ch := hD₂l, Dh := hDl,
      CHD := ElemPlane.btw_symm hDD₂,
      BD := sameSide_of_sep_of_sep (sep_of_btw hCi hAi hA₂i hAA₂) hsep }
  exact prop_I_27 hcfg (angCong_flip_left hBCA)

/--
AUXILIARY for Prop. 1.34 — **the diagonal of a parallelogram separates the other two
vertices.**

Euclid reads this off the figure (his "parallelogramic figure `ACDB`" is a non-crossing
quadrilateral by drawing).  It is proved here, so that `prop_I_34` assumes only the two
parallelisms.

The argument is a double exterior-angle contradiction.  If `A` and `D` were on *one* side
of `BC`, then Prop. 1.29 applied to `g ∥ h` gives `∠A'BC ≅ ∠BCD` (`A'` the production of
`AB` beyond `B`), and applied to `k ∥ l` gives `∠ACB ≅ ∠CBD₂` (`D₂` the production of `DB`
beyond `B`).  But `∠CBA'` is the exterior angle at `B` of the triangle `CAB`, so it exceeds
the remote interior `∠ACB` [Prop. 1.16]; and `∠CBD₂` is the exterior angle at `B` of the
triangle `CDB`, so it exceeds `∠DCB`.  Chaining, `∠ACB < ∠DCB < ∠ACB` — impossible by the
asymmetry of `AngLt` (Block B).
-/
theorem diagonal_sep [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {g h k l i : Line P} {A B C D : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hCk : On C k) (hBl : On B l) (hDl : On D l)
    (hBi : On B i) (hCi : On C i) :
    Sep i A D := by
  have hCg : ¬ On C g := fun hx => hpar₁.2 ⟨C, hx, hCh⟩
  have hBh : ¬ On B h := fun hx => hpar₁.2 ⟨B, hBg, hx⟩
  have hAl : ¬ On A l := fun hx => hpar₂.2 ⟨A, hAk, hx⟩
  have hDk : ¬ On D k := fun hx => hpar₂.2 ⟨D, hx, hDl⟩
  have hAB : A ≠ B := fun he => hAl (he ▸ hBl)
  have hDC : D ≠ C := fun he => hDk (he ▸ hCk)
  have hAi : ¬ On A i := fun hx => hCg (by
    rw [ElemPlane.line_unique hAB hx hBi hAg hBg] at hCi; exact hCi)
  have hDi : ¬ On D i := fun hx => hBh (by
    rw [ElemPlane.line_unique hDC hx hCi hDh hCh] at hBi; exact hBi)
  by_contra hcon
  have hs : SameSide i A D := (sameSide_or_sep hAi hDi).resolve_right hcon
  -- the two productions beyond `B`
  obtain ⟨A', hAA'⟩ := ElemPlane.btw_extend hAB
  obtain ⟨D₂, hDD₂⟩ := ElemPlane.btw_extend (fun he : D = B => hDi (he ▸ hBi))
  have hA'g : On A' g := on₃_of_btw hAA' hAg hBg
  have hD₂l : On D₂ l := on₃_of_btw hDD₂ hDl hBl
  have hgi : g ≠ i := fun he => hCg (he ▸ hCi)
  have hli : l ≠ i := fun he => hDi (he ▸ hDl)
  have hA'i : ¬ On A' i := off_snd hgi hBg hBi hA'g (Ne.symm' (ne₂₃_of_btw hAA'))
  have hD₂i : ¬ On D₂ i := off_snd hli hBl hBi hD₂l (Ne.symm' (ne₂₃_of_btw hDD₂))
  -- the two crossed configurations, each an application of Prop. 1.29
  have hsepA'D : Sep i A' D :=
    sep_of_sep_of_sameSide (sep_symm (sep_of_btw hBi hAi hA'i hAA')) hs
  have halt₁ : AngCong A' B C B C D :=
    alt_of_parallel hpar₁ hA'g hBg hCh hDh hBi hCi hsepA'D
  have hsepAD₂ : Sep i A D₂ :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm (sep_of_btw hBi hDi hD₂i hDD₂))
      (sameSide_symm hs))
  have halt₂ : AngCong A C B C B D₂ :=
    alt_of_parallel hpar₂ hAk hCk hBl hD₂l hCi hBi hsepAD₂
  -- the two exterior-angle inequalities  [Prop. 1.16]
  have nABC : ¬ Collinear A B C := not_collinear_of_off_line hAB hAg hBg hCg
  have nDCB : ¬ Collinear D C B := not_collinear_of_off_line hDC hDh hCh hBh
  have nCAB : ¬ Collinear C A B := fun ⟨n, h₁, h₂, h₃⟩ => nABC ⟨n, h₂, h₃, h₁⟩
  have nCDB : ¬ Collinear C D B := fun ⟨n, h₁, h₂, h₃⟩ => nDCB ⟨n, h₂, h₁, h₃⟩
  have nACB : ¬ Collinear A C B := fun ⟨n, h₁, h₂, h₃⟩ => nABC ⟨n, h₁, h₃, h₂⟩
  have hlt₁ : AngLt A C B C B A' := prop_I_16_remote nCAB hAA'
  have hlt₂ : AngLt D C B C B D₂ := prop_I_16_remote nCDB hDD₂
  have step₁ : AngLt A C B D C B :=
    angLt_congr_right nDCB hlt₁ (angCong_flip_right (angCong_flip_left halt₁))
  have step₂ : AngLt D C B A C B :=
    angLt_congr_right nACB hlt₂ (angCong_symm halt₂)
  exact ElemAngleCN5.angLt_asymm step₁ step₂

/--
**Proposition 1.34.**

> "In parallelogramic figures, the opposite sides and angles are equal to one another, and
> a diagonal cuts them in half."

The parallelogram is given by its four vertices and its four sides: `A`, `B` on `g` and
`C`, `D` on the parallel `h`; `A`, `C` on `k` and `B`, `D` on the parallel `l`.  `i` is the
diagonal `BC`.  The conclusions, in order:

1. `AB ≅ CD` and `AC ≅ BD` — the opposite sides;
2. `∠BAC ≅ ∠CDB` — the opposite angles at `A` and `D`;
3. `∠ABC ≅ ∠DCB` and `∠BCA ≅ ∠CBD`, together with the two dissections `AngSum` — the
   opposite angles at `B` and `C`.  Euclid gets these by *adding*: "since `∠ABC ≅ ∠BCD` and
   `∠CBD ≅ ∠ACB`, the whole `∠ABD` is equal to the whole `∠ACD`".  What *this* theorem
   delivers is the two dissections themselves — the diagonal cuts `∠ABD` into `∠ABC`, `∠CBD`
   and cuts `∠ACD` into `∠ACB`, `∠BCD` — plus the crosswise congruence of the parts.
   Euclid's addition step is **not** performed here, and the reason is layering, not
   availability: it is performed once, in the canonical `prop_I_34_full`
   (`Elements/BookI_35_38.lean`), which concludes `AngCong A B D A C D` outright by
   `EuclidOrderI8.angSum_congr` — C.N. 2 for angles, discharged unconditionally in
   `Elements/NeutralAngleCN.lean` (`NeutralAngleCN.angSumCongr_neutral`) from an instance
   context that is a *strict subset* of this one's, and consumed directly by canonical I.47.
   C.N. 2 for angles is not a *field* of this base; it is a *theorem* of it.  This
   declaration keeps the dissections alone because that is the form Props. 1.35–1.47 call,
   and because the two `AngSum` conjuncts say strictly more than the equality of the wholes.
4. **the diagonal clause.**  Conclusions 1 and the two angle congruences of 3 *are* the
   full congruence of the triangles `ABC` and `DCB` (the third side `BC` being common).
   Euclid's "the triangle is equal to the triangle" is figure equality, out of scope in this
   file exactly as at `prop_I_26` (and, for Prop. 1.4, supplied one layer up by
   `prop_I_4_figure`, `Elements/Area.lean`); the congruence is all his proof of that
   clause establishes.

**`Sep i A D` is not assumed** — it is derived by `diagonal_sep` from the two parallelisms.
Carries `[ElemParallel P]` through Prop. 1.29.
-/
theorem prop_I_34 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {g h k l i : Line P} {A B C D : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hCk : On C k) (hBl : On B l) (hDl : On D l)
    (hBi : On B i) (hCi : On C i) :
    SegCong A B C D ∧ SegCong A C B D ∧ AngCong B A C C D B ∧
      AngCong A B C D C B ∧ AngCong B C A C B D ∧
      AngSum A B C C B D A B D ∧ AngSum A C B B C D A C D := by
  have hsep : Sep i A D := diagonal_sep hpar₁ hpar₂ hAg hBg hCh hDh
    hAk hCk hBl hDl hBi hCi
  have hAi : ¬ On A i := hsep.1
  have hDi : ¬ On D i := hsep.2.1
  have hCg : ¬ On C g := fun hx => hpar₁.2 ⟨C, hx, hCh⟩
  have hBh : ¬ On B h := fun hx => hpar₁.2 ⟨B, hBg, hx⟩
  have hAB : A ≠ B := fun he => hAi (he ▸ hBi)
  have hAC : A ≠ C := fun he => hAi (he ▸ hCi)
  have hDB : D ≠ B := fun he => hDi (he ▸ hBi)
  have hDC : D ≠ C := fun he => hDi (he ▸ hCi)
  -- the two alternate-angle equalities at the diagonal  [Prop. 1.29]
  have halt₁ : AngCong A B C B C D :=
    alt_of_parallel hpar₁ hAg hBg hCh hDh hBi hCi hsep
  have halt₂ : AngCong A C B C B D :=
    alt_of_parallel hpar₂ hAk hCk hBl hDl hCi hBi hsep
  have hB : AngCong A B C D C B := angCong_flip_right halt₁
  have hC : AngCong B C A C B D := angCong_flip_left halt₂
  -- the two triangles the diagonal makes  [Prop. 1.26, ASA]
  have nABC : ¬ Collinear A B C := not_collinear_of_off_line hAB hAg hBg hCg
  have nDCB : ¬ Collinear D C B := not_collinear_of_off_line hDC hDh hCh hBh
  obtain ⟨hABDC, hACDB, hBAC⟩ :=
    prop_I_26_asa nABC nDCB hB hC (ElemPlane.segCong_rev B C)
  refine ⟨segCong_flip_right hABDC, segCong_flip_right hACDB, hBAC, hB, hC, ?_, ?_⟩
  · exact ⟨C, interiorAngle_mk hAB hDB hBg hAg hBl hDl
      (sameSide_of_parallel hpar₁ hCh hDh) (sameSide_of_parallel (parallel_symm hpar₂) hCk hAk),
      angCong_refl A B C, angCong_refl C B D⟩
  · exact ⟨B, interiorAngle_mk hAC hDC hCk hAk hCh hDh
      (sameSide_of_parallel hpar₂ hBl hDl) (sameSide_of_parallel (parallel_symm hpar₁) hBg hAg),
      angCong_refl A C B, angCong_refl B C D⟩

end ThirtyThreeFour

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else; the semantic guard is `Elements/Model.lean`.  The **Post.-5 boundary** is
readable off the signatures: `prop_I_31` does not take `[ElemParallel P]`; `prop_I_32`,
`prop_I_33` and `prop_I_34` do, each through Prop. 1.29 alone. -/

/-- info: 'Elements.prop_I_31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_31

/-- info: 'Elements.prop_I_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_32

/-- info: 'Elements.prop_I_33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_33

/-- info: 'Elements.prop_I_34' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_34

end Elements
