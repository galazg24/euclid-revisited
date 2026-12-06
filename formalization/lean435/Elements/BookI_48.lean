module

public import Elements.BookI_47_assembly
public import Elements.BookI_SquareLt

@[expose] public section


/-!
# Book I, Proposition 1.48 — the converse of Pythagoras

Stage E22.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

## The headline

**Prop. 1.48 is PROVED**, and its proof **consumes Common Notion 5 for figures** at a step
that cannot be removed: `figEq_not_figLt`, "the greater is not equal to the lesser", applied
to the square on the greater of two unequal straight-lines.  The exact line is inside
`segCong_of_figEq_square`, and it is the pivot of the whole proposition.

This matters because on the predecessor track (`lean/`) the converse of Pythagoras came out
**false on the base**: nothing there forced any area to be non-zero, the all-areas-equal
reading satisfied every area axiom, and the proposition's final strict step evaporated.  Here
that reading is refuted outright — `Elements/Area.lean`'s `figEq_all_true_refutes_cn5` is a
theorem about *every* model of the base, and it is a theorem exactly because `Dissect` is a
definition with proved positive instances.  So `ElemAreaCN5.cn5_fig` has teeth, and the step
below is not vacuously satisfiable.  See "Why the C.N.-5 step is not vacuous" for the full
argument.

## What is here

* `figCong_quad`, `figEq_quad` — C.N. 4 for quadrilaterals: four sides and two diagonals.
* `figEq_square` — **squares on equal straight-lines are equal figures.**  Proved from
  Prop. 1.4 (twice, for the two diagonals), Post. 4, and C.N. 4.  Not assumed.
* `segCong_of_figEq_square` — **equal squares stand on equal straight-lines.**  This is the
  step Euclid takes silently at Prop. 1.48 ("the square on `DC` is equal to the square on
  `BC`; thus the side `DC` is equal to the side `BC`").  Proved by segment trichotomy
  (`segLt_trichotomy`) and **C.N. 5 for figures**.
* `isRight_of_angCong` — an angle equal to a right angle is right.  Needed because `IsRight`
  on this base is an `∃`-form of Def. 1.10 (see its doc-comment in `Elements/Axioms.lean`),
  so a congruence to a right angle has to be pushed through Prop. 1.13's "supplements of
  equal angles are equal" to produce the witness.
* `exists_perp_of_length` — **the perpendicular at a point of a straight-line, cut equal to a
  given straight-line.**  Props. 1.11 and 1.3.  This is Euclid's own opening move at
  Prop. 1.48 ("let `AD` have been drawn at right angles to `AC`, and let `AD` be made equal to
  `BA`"), and since WS-A5 (V6) it is carried out here rather than assumed.
* `prop_I_48` — the proposition.

## `SquareLtHyp`, and why it was the right hypothesis to name — DISCHARGED (WS-A6)

*Status at V6 (WS-A6).*  `SquareLtHyp` was, since WS-A5, the **sole** named hypothesis of
`prop_I_48` and the sole thing in its type beyond Euclid's own enunciation.  `SSSHyp` went at
WS-B1, and the auxiliary figure — the point `D`, its perpendicular equal segment, the two
auxiliary squares, and Prop. 1.47's dissection — is constructed below rather than supplied
(see "CONSTRUCTED, not given", which replaces the former narrowing disclosure).  **WS-A6
discharges `SquareLtHyp` generically**: `squareLtHyp_neutral`
(`Elements/BookI_SquareLt.lean`) proves it over the base with no further premise, and
`prop_I_48` and `segCong_of_figEq_square` now call it directly — the `sqlt` binder is gone
from both signatures.  `prop_I_48`'s type is now *exactly* Euclid's enunciation and nothing
else: no named hypothesis remains anywhere in Book I.  The rest of this section is the
original argument for naming *this* hypothesis and not a stronger one while it was still
threaded as one, kept for the record.

`SquareLtHyp` — **the square on the lesser straight-line is less than the square on the
greater**, in the `FigLt` sense of `Elements/Axioms.lean` (the greater is divided into at
least two parts, one of which is equal to the lesser).  Euclid uses this comparison tacitly
at Prop. 1.48; its proof is a *construction* — cut off on the greater side a part equal to
the lesser, draw the two parallels through the cut point, and the square on the greater falls
into the corner square and a gnomon — and, while the hypothesis stood, that construction had
not been carried out.  `squareLtHyp_neutral` now carries it out (in two chords rather than a
corner-square-plus-gnomon; see its file header), so the hypothesis is a theorem, not an axiom.

*The stage-E22 reason given here was "parallelogram completions this repository does not
discharge (the same boundary that leaves Prop. 1.46 unproved)", and **both halves have since
lapsed**: the completion meet needs no postulate and is a theorem since stage E25
(`lines_meet_of_not_parallel` / `exists_parallel_completion`,
`lines_meet_of_not_parallel` and `exists_parallel_completion`,
now `Elements/Meet.lean`), and Prop. 1.46 is proved outright at stage
E23 (`prop_I_46`, `Elements/BookI_43_46.lean`).  `SquareLtHyp` itself remained undischarged
until WS-A6; what lapsed earlier was the stated reason, not the hypothesis.*

**The choice of hypothesis was deliberate and was the point of the file while it stood.**
The tempting alternative was to name "equal squares have equal sides" directly.  That would
have been *strictly stronger*, and — decisively — it would have made the proof of Prop. 1.48
**not use C.N. 5 at all**: the whole converse would then have rested on an assumption doing
exactly the work the predecessor track's base could not do, and the failure would have been
hidden rather than fixed.  Naming the *monotone* form instead isolated the geometric
construction in the hypothesis and left the logical step — "equal, and yet less than:
impossible" — to Euclid's own Common Notion 5, where it belongs; now that the monotone form
is itself a theorem, that separation of concerns is preserved rather than mooted.

## CONSTRUCTED, not given — WS-A5 (V6)

**Through V5 this file carried a DISCLOSED NARROWING**: `prop_I_48` took the whole auxiliary
figure as hypothesis — the perpendicular `AD` with `AD ≅ AB`, *five* squares, and the
conclusion of Prop. 1.47 for the right-angled triangle `DAC` in exactly the shape `prop_I_47`
proves it.  The audit recorded that as `AUXILIARY_CONSTRUCTIONS_MISSING`
(`CONSTRUCTION_RECONCILIATION`) and `FAIL_AUXILIARY_AND_NAMED_PREMISES`
(`HYPOTHESIS_FIDELITY`).  **The narrowing is gone.**  What `prop_I_48` now assumes is exactly
Euclid's enunciation and nothing else:

* the triangle `BAC`;
* the three squares his enunciation names — `ABFG` on `AB`, `ACKH` on `AC`, `BCMN` on `BC`
  (these are the *referents of the given*, not auxiliaries: without them "the square on `BC`"
  has nothing to denote);
* the given itself: the square on `BC` is divided into two parts, one equal to the square on
  `AC` and the other to the square on `AB`.

Everything else is built:

| Euclid's auxiliary | built by | citing |
|---|---|---|
| `AD` at right angles to `AC` | `exists_perp_of_length` | Prop. 1.11 |
| `AD` made equal to `BA` | `exists_perp_of_length` (`segment_transfer`) | Prop. 1.3 |
| the square on `AD`, the square on `DC` | `prop_I_47_full` | Prop. 1.46 |
| the dissection of the square on `DC` | `prop_I_47_full` | Prop. 1.47 |

The two auxiliary squares and the dissection come out of one call: `prop_I_47_full`
(`Elements/BookI_47_assembly.lean`) builds Prop. 1.47's *entire* figure from a right-angled
triangle alone, so applying it to `DAC` yields the square on `DC`, the square on `AD`, a
third square on `AC`, and the division of the first into two parts equal to the other two.
The third square is reconciled with the given `ACKH` by `figEq_square` and `AC ≅ AC`.

The price is one import edge: this file now sits **above** `Elements.BookI_47_assembly` in
the DAG, where it used to sit just above `Elements.BookI_46_48`.  `Elements/BookI_42_45.lean`
consumed nothing from here and its `import Elements.BookI_48` was retargeted at
`Elements.BookI_46_48` to keep the DAG acyclic.  No proposition moved and no name changed.

`SSSHyp` — threaded here through V5, since Euclid cites Prop. 1.8 by name at Prop. 1.48 — was
removed repository-wide at WS-B1 (V6) and is discharged by `sssHyp_neutral`.

## Post. 5

**`prop_I_48` now carries `[ElemParallel P]`, and did not before V6.**  That is a real change
and it is disclosed here.  The reason is not a new appeal to the parallel postulate in
Prop. 1.48's own argument — Euclid's argument at Prop. 1.48 cites Props. 1.11, 1.3, 1.47, 1.8
and the common notions, and none of those is Post. 5.  It is that Prop. 1.47's conclusion is
no longer *taken as given*: the file now constructs it, and Prop. 1.47's own proof (like
Prop. 1.46's, and Prop. 1.29's beneath both) uses Post. 5.  So the instance argument tracks
Euclid exactly — his Prop. 1.48 cites his Prop. 1.47, whose proof uses his Post. 5 — where
before it tracked only the fragment of the argument that lay inside this file.  C10's
Postulate-5 discipline is unaffected: the earliest canonical use remains Prop. 1.29.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## C.N. 4 for quadrilaterals, and squares on equal straight-lines — moved

`figCong_quad`, `figEq_quad` and `figEq_square` now live in `Elements/BookI_46_48.lean`, next
to `Square` and `SquareLtHyp`, for the same reason `SquareLtHyp` moved there (see below):
`Elements/BookI_SquareLt.lean`'s `squareLtHyp_neutral` needs `figEq_square` for its own
closing step (C.N. 4, reconciling the corner square with the given `ABCD`), and that file
sits *below* the canonical `prop_I_48` in the import DAG, so these three cannot live in a
file `prop_I_48` imports without a cycle.  Nothing about their statements or proofs changed
in the move. -/

/-! ## `SquareLtHyp`

**The square on the lesser straight-line is less than the square on the greater.**  The
`abbrev` itself moved to `Elements/BookI_46_48.lean`, next to `Square`'s own definition
(Def. 1.22) — `Elements.BookI_SquareLt` needs it to state `squareLtHyp_neutral`, and that
file sits *below* this one in the import DAG (`Elements.BookI_48` imports it, not the other
way round), so the `abbrev` cannot live here without a cycle.  This was **Book I's last named
hypothesis** — the sole thing beyond Euclid's own enunciation in the type of `prop_I_48`,
WS-A5 (V6) having constructed every auxiliary — until **WS-A6** discharged it generically:
`squareLtHyp_neutral` (`Elements/BookI_SquareLt.lean`, imported above) proves it outright over
the base, by the construction that file's header describes (cut off on the greater a part
equal to the lesser, draw the two parallels through the cut point; the square on the greater
falls into a corner square and, here, two remaining parts rather than a decomposed gnomon).
No declaration in this file takes `SquareLtHyp` as a premise any longer.
-/

/--
**Equal squares stand on equal straight-lines** — and **this is where Common Notion 5 is
consumed.**

Euclid takes the step silently at Prop. 1.48: "the square on `DC` is equal to the square on
`BC`; thus the side `DC` is equal to the side `BC`".  Unpacked, it is trichotomy plus C.N. 5.
The two sides are less than, equal to, or greater than one another [`segLt_trichotomy`,
Prop. 1.3].  In either strict case the square on the lesser is *a part of* the square on the
greater [`SquareLtHyp`] — and a whole equal to its own part is impossible:

```
    figEq_not_figLt : FigLt F G → FigEq F G → False
```

which `Elements/Area.lean` derives from `ElemAreaCN5.cn5_fig` and C.N. 1, and which is
Euclid's own closing move at Props. 1.39, 1.40 ("the greater to the lesser, which is
impossible").  Only the middle case survives.

**Why this is not vacuous.**  `cn5_fig` would be satisfiable for free if `FigEq` could be the
total relation — that is precisely the collapse that made this proposition *false* on the
predecessor track.  On this base it cannot: `figEq_all_true_refutes_cn5` refutes the
all-figures-equal reading in **every** model carrying `ElemDim`, by exhibiting an actual
dissection (`dissect_cevian`, a theorem, not an assumption) and applying `cn5_fig` to it.
So the appeal below has content, and removing it breaks the proof: without C.N. 5 nothing in
the base excludes two unequal squares from being equal figures.
-/
theorem segCong_of_figEq_square [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaCN5 P]
    {A B C D A' B' C' D' : P}
    (h : Square A B C D) (h' : Square A' B' C' D')
    (heq : FigEq ([A, B, C, D] : Fig P) [A', B', C', D']) :
    SegCong A B A' B' := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear h.2.2.2.2.1.1
  have hAB' : A' ≠ B' := ne₁₂_of_not_collinear h'.2.2.2.2.1.1
  rcases segLt_trichotomy (P := P) hAB hAB' with hlt | hc | hlt
  · -- `AB` less: the square on `AB` is a part of the square on `A'B'`, and equal to it.
    exact absurd heq (fun he => figEq_not_figLt (squareLtHyp_neutral h h' hlt) he)
  · exact hc
  · -- `A'B'` less: the same, the other way round.
    exact absurd (figEq_symm heq) (fun he => figEq_not_figLt (squareLtHyp_neutral h' h hlt) he)

/-! ## From a congruence to a right angle -/

/--
AUXILIARY.  **An angle equal to a right angle is right.**

Not a triviality on this base.  `IsRight A B C` is the `∃`-form of Def. 1.10 — it asserts
*some* production of the arm `AB` beyond `B` makes equal adjacent angles — so a mere
congruence `∠ABC ≅ ∠DBC` with `∠DBC` right does not immediately hand over a witness for
`∠ABC`.  It has to be manufactured: produce `AB` beyond `B` to any `A'` [Post. 2], and
transport the equality to the supplements by Prop. 1.13's working content
(`supplements_cong`).  Stage E20 flagged exactly this gap at Prop. 1.46; here it is closed.
-/
theorem isRight_of_angCong [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] {A B C D : P}
    (hright : IsRight D B C) (hnc : ¬ Collinear A B C)
    (hcong : AngCong A B C D B C) : IsRight A B C := by
  obtain ⟨hncD, E, hDBE, hDcong⟩ := hright
  obtain ⟨A', hABA'⟩ := ElemPlane.btw_extend (ne₁₂_of_not_collinear hnc)
  -- supplements of equal angles are equal  [Prop. 1.13]
  have hsupp : AngCong C B A' C B E := supplements_cong hABA' hDBE hnc hncD hcong
  refine ⟨hnc, A', hABA', ?_⟩
  -- `∠ABC ≅ ∠DBC ≅ ∠EBC ≅ ∠CBE ≅ ∠CBA' ≅ ∠A'BC`
  exact angCong_trans'
    (angCong_trans'
      (angCong_trans' (angCong_trans' hcong hDcong) (ElemPlane.angCong_rev E B C))
      (angCong_symm hsupp))
    (ElemPlane.angCong_rev C B A')

/-! ## The perpendicular of prescribed length -/

/--
AUXILIARY.  **At `A` on `g` erect the perpendicular to `g` and cut off on it a straight-line
equal to a given one.**

`exists_perp_pair` (`Elements/BookI_43_46.lean`) does this for the one length its caller
needs — the base `AB` itself, since it is building a square — and returns both feet.  Prop.
1.48 needs the same construction with an *unrelated* length: `AD` perpendicular to `AC` and
equal to `AB`.  So the two lines of `exists_perp_pair` that fix the length are the only thing
that changes; everything else is Euclid's, and the one foot suffices because Prop. 1.48 never
chooses a side.

Props. 1.11 (the perpendicular at `A`) and 1.3 (`segment_transfer`, cutting off `AD` equal to
the given straight-line on the ray of the perpendicular), plus Post. 1 for the perpendicular's
own straight-line and `ElemAngleArm.arm` to move the right angle onto the arm `AD`.
-/
theorem exists_perp_of_length [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {g : Line P} {A C X Y : P}
    (hAC : A ≠ C) (hAg : On A g) (hCg : On C g) (hXY : X ≠ Y) :
    ∃ D : P, ¬ On D g ∧ IsRight D A C ∧ SegCong A D X Y := by
  -- the perpendicular at `A`  [Prop. 1.11]
  obtain ⟨F, hrF⟩ := prop_I_11 (Ne.symm' hAC) hCg hAg
  have hFg : ¬ On F g := fun hF => hrF.1 ⟨g, hCg, hAg, hF⟩
  have hAF : A ≠ F := fun he => hFg (by rw [← he]; exact hAg)
  obtain ⟨k, hAk, hFk⟩ := ElemPlane.post_1 hAF
  -- cut off `AD` equal to the given straight-line on the ray `AF`  [Prop. 1.3]
  obtain ⟨D, hDray, hDA, hADXY⟩ := segment_transfer hAF hXY
  have hDk : On D k := on_of_onRay hDray hAF hAk hFk
  have hDg : ¬ On D g := fun hD =>
    hFg (by rw [← ElemPlane.line_unique hDA hDk hAk hD hAg]; exact hFk)
  -- the right angle at `A`, carried onto the arm `AD`
  have hncCAD : ¬ Collinear C A D := not_collinear_of_off_line (Ne.symm' hAC) hCg hAg hDg
  have harm : AngCong F A C D A C := ElemAngleArm.arm hDray hDA
  have hrCAD : IsRight C A D :=
    isRight_congr hrF hncCAD (angCong_flip_right (angCong_flip_left (angCong_symm harm)))
  exact ⟨D, hDg, isRight_flip hrCAD, hADXY⟩

/-! ## Proposition 1.48 -/

/--
**Proposition 1.48 — the converse of Pythagoras.**

> If the square on one side of a triangle is divided into two parts equal to the squares on
> the remaining two sides, then the angle contained by those two sides is right.

The hypothesis is the *conclusion* of Prop. 1.47, verbatim: on a base with no arithmetic
"the square on `BC` equals the **sum** of the squares on `BA`, `AC`" cannot be an equation,
and is rendered — exactly as `prop_I_47` renders it, and as Euclid himself argues it — as a
dissection of the square on `BC` into two figures, one equal to the square on `AC` and the
other equal to the square on `AB`.

Euclid's letters.  `ABC` is the triangle; `BCMN` is the square on `BC`, `ABFG` on `AB`,
`ACKH` on `AC`.  `AD` is drawn at right angles to `AC` with `AD ≅ AB`; the square on `DC` and
the square on `AD` come out of Prop. 1.47 applied to `DAC`, and are named by that theorem.

**Every auxiliary is constructed here** (WS-A5, `docs/PLAN-V6.md`): the point `D` and its
perpendicular equal segment by `exists_perp_of_length` [Props. 1.11, 1.3], and the two
auxiliary squares together with Prop. 1.47's dissection of the square on `DC` by
`prop_I_47_full` [Prop. 1.47, which builds its own figure from the triangle alone].  What is
left as a premise is exactly Euclid's enunciation: the triangle, the three squares it names,
and the division of the square on `BC` into two parts equal to the squares on the other two
sides.

The proof is Euclid's, unchanged:

* `DA ≅ AB`, so the square on `DA` is equal to the square on `AB` [`figEq_square`, i.e.
  Prop. 1.4 and C.N. 4]; and the square Prop. 1.47 puts on `AC` is equal to the given one
  `ACKH`, by the same lemma with `AC ≅ AC`.
* The square on `DC` is divided into parts equal to the squares on `DA` and `AC`
  [Prop. 1.47, applied to the right-angled triangle `DAC`], and the square on `BC` is divided
  into parts equal to the squares on `AB` and `AC` [the hypothesis].  The corresponding parts
  are equal [C.N. 1], so the two squares are equal [**C.N. 2 for figures**, `cn2_fig`].
* Therefore `DC ≅ BC` [`segCong_of_figEq_square`: trichotomy and **C.N. 5**, the step this
  file exists to make honest].
* `AB ≅ AD`, `AC` common, `BC ≅ DC`; so `∠BAC ≅ ∠DAC` [Prop. 1.8, `sssHyp_neutral`].
* `∠DAC` is right, so `∠BAC` is right [`isRight_of_angCong`, i.e. Prop. 1.13].

**Post. 5 is used**, inside Prop. 1.47 and Prop. 1.46 — `[ElemParallel P]` is in the
signature and was not there before V6.  Euclid's own Prop. 1.48 cites Prop. 1.47, so this is
his usage and not an extra one; see the file header.

**No named hypothesis remains.**  `SquareLtHyp` was the one that stood after WS-A5, and
WS-A6's `squareLtHyp_neutral` (`Elements/BookI_SquareLt.lean`) discharges it generically, so
`prop_I_48` calls it directly rather than receiving it as a premise.  Nothing else about the
figure is assumed.
-/
theorem prop_I_48 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P] [ElemAreaCN5 P]
    {A B C F G H K M N : P} {Z₁ Z₂ : Fig P}
    -- the triangle
    (htri : ¬ Collinear B A C)
    -- the squares Euclid's enunciation names: on `AB`, on `AC`, on `BC`
    (hsqAB : Square A B F G) (hsqAC : Square A C K H) (hsqBC : Square B C M N)
    -- the hypothesis of the proposition: the square on `BC` falls into two parts equal to
    -- the squares on `AC` and on `AB`
    (hdisBC : Dissect ([B, C, M, N] : Fig P) [Z₁, Z₂])
    (hZ₁ : FigEq Z₁ ([A, C, K, H] : Fig P)) (hZ₂ : FigEq Z₂ ([A, B, F, G] : Fig P)) :
    IsRight B A C := by
  have hncABC : ¬ Collinear A B C := fun ⟨l, hA, hB, hC⟩ => htri ⟨l, hB, hA, hC⟩
  have hAB : A ≠ B := ne₁₂_of_not_collinear hncABC
  have hAC : A ≠ C := ne₁₃_of_not_collinear hncABC
  obtain ⟨ac, hAac, hCac⟩ := ElemPlane.post_1 hAC
  -- `AD` at right angles to `AC`, cut off equal to `AB`  [Props. 1.11, 1.3]
  obtain ⟨D, -, hright, hADAB⟩ := exists_perp_of_length hAC hAac hCac hAB
  have hncADC : ¬ Collinear A D C := fun ⟨l, hA, hD, hC⟩ => hright.1 ⟨l, hD, hA, hC⟩
  -- Prop. 1.47 on the right-angled triangle `DAC`: its three squares and its dissection,
  -- none of them assumed  [Prop. 1.47]
  obtain ⟨D₁, E₁, F₁, G₁, H₁, K₁, L₁, M₁, hsq47DC, hsq47AD, hsq47AC, -, -, -,
    hdisDC, hW₁, hW₂⟩ := prop_I_47_full hncADC hright
  -- the square on `AD` is equal to the square on `AB`, and the two squares on `AC` are
  -- equal to one another  [C.N. 4, via Prop. 1.4]
  have hsq : FigEq ([A, D, F₁, G₁] : Fig P) [A, B, F, G] := figEq_square hsq47AD hsqAB hADAB
  have hsqAC' : FigEq ([A, C, K₁, H₁] : Fig P) [A, C, K, H] :=
    figEq_square hsq47AC hsqAC (segCong_refl A C)
  -- the corresponding parts of the two dissections are equal  [C.N. 1]
  have hp₁ : FigEq Z₁ ([M₁, E₁, C, L₁] : Fig P) :=
    figEq_trans hZ₁ (figEq_symm (figEq_trans hW₁ hsqAC'))
  have hp₂ : FigEq Z₂ ([L₁, D, D₁, M₁] : Fig P) :=
    figEq_trans hZ₂ (figEq_symm (figEq_trans hW₂ hsq))
  -- hence the square on `BC` is equal to the square on `DC`  [C.N. 2 for figures]
  have hsqEq₀ : FigEq ([B, C, M, N] : Fig P) [D, D₁, E₁, C] :=
    ElemArea.cn2_fig hdisBC hdisDC ⟨hp₁, hp₂, trivial⟩
  -- Prop. 1.47 names the square on `DC` from the vertex `D` round the other way; read it
  -- from `D → C`, which is the same square and the same figure  [`Square.rev`/`Square.rot`,
  -- `figEq_reverse`/`figEq_rot`]
  have hsqDC : Square D C E₁ D₁ := hsq47DC.rev.rot
  have hsqEq : FigEq ([B, C, M, N] : Fig P) [D, C, E₁, D₁] :=
    figEq_trans hsqEq₀
      (figEq_trans (figEq_reverse _) (figEq_rot ⟨[C, E₁, D₁], [D], rfl, rfl⟩))
  -- hence the two straight-lines are equal  [trichotomy and C.N. 5 — the pivot]
  have hBCDC : SegCong B C D C := segCong_of_figEq_square hsqBC hsqDC hsqEq
  -- the two triangles are congruent  [Prop. 1.8]
  have hang : AngCong B A C D A C :=
    sssHyp_neutral hncABC hncADC (segCong_symm hADAB) (segCong_refl A C) hBCDC
  -- and an angle equal to a right angle is right  [Prop. 1.13]
  exact isRight_of_angCong hright htri hang

/-! ## What is NOT in this file

* **An existence form of Prop. 1.48.**  There is none, and there should be none: Prop. 1.48
  is a *conditional*, not a construction.  Its output is the right angle at `A`, and that is
  proved, not exhibited.
* **The three squares of the enunciation.**  `prop_I_48` still receives `ABFG`, `ACKH`,
  `BCMN` rather than building them from `prop_I_46`.  This is deliberate and is not the
  V5 narrowing: the given ("the square on `BC` is equal to the squares on `BA`, `AC`") cannot
  be *stated* without naming squares, so those three are the given's own data, universally
  quantified.  Because any two squares on the same straight-line are equal figures
  (`figEq_square`), the theorem is no weaker for taking whichever squares the caller has:
  that is precisely how the third square coming out of `prop_I_47_full` is reconciled with
  `ACKH` in the proof below.
* **The construction behind `SquareLtHyp` is not carried out here.**  It was the one named
  hypothesis left, and its generic discharge — `squareLtHyp_neutral`, a construction in its
  own right — lives in `Elements/BookI_SquareLt.lean` (WS-A6), imported and called by this
  file rather than reproduced in it.  What was never missing is the logical content of
  Prop. 1.48: given the comparison, C.N. 5 finishes it.

## Audit -/

/-- info: 'Elements.figEq_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms figEq_square

/-- info: 'Elements.segCong_of_figEq_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segCong_of_figEq_square

/-- info: 'Elements.exists_perp_of_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_perp_of_length

/-- info: 'Elements.prop_I_48' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_48

end Elements
