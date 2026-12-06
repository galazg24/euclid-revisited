module

public import Elements.BookII.Vocabulary
public import Elements.BookI_07
public import Elements.BookI_12_22_23
public import Elements.BookI_16_18
public import Elements.BookI_30_34
public import Elements.BookI_47_assembly
public import Elements.BookI_AngTri0

@[expose] public section


/-!
# II.12 and II.13 — the perpendicular foot is *constructed*, and its position is *proved*

`B2-RR04`.  `prop_II_12` and `prop_II_13` used to *receive* the foot `D` of the perpendicular,
together with the clause that says where it falls — `Btw C A D` (outside, beyond the obtuse
vertex) for II.12 and `Btw B D C` (inside, between the endpoints) for II.13.  Both files said,
in their headers, that this is "not a weakening, because I.12 supplies the existence
independently".  That is only half true and the half that is missing is the whole point:

> **I.12 supplies an *on-line* foot.  It says nothing about where on the line the foot falls.**

`prop_I_12` (`Elements/BookI_12_22_23.lean`) concludes `∃ H W, On H l ∧ On W l ∧ W ≠ H ∧
IsRight W H C` — the foot is somewhere on `l`, and that is all.  The exterior/interior clause
was therefore a *hypothesis with nothing behind it*, exactly the defect `B2-RR06` rejected for
II.11's section point `H` (`Elements/BookII/GoldenSection.lean`).  This file closes it the same
way: by building the object and proving the clause.

`CONSTRUCTION_POSTCONDITIONS_FINAL.tsv` states the obligation for both rows — "II.12: From
nondegenerate obtuse triangle produce `D` with `C-A-D` exterior order and `BD` perpendicular
`CA`"; "II.13: From source acute triangle produce internal `D`, `B-D-C` and `AD` perpendicular
`BC`" — and `REPAIR_REQUIREMENTS_FINAL.tsv` `B2-RR04` names the regression: "II.12 `C-A-D`
exterior order; II.13 `B-D-C` interior order".  §4 and §5 below are those two theorems.

## What is proved here

| § | theorem | content |
|---|---|---|
| 1 | `angLt_of_isAcute`, `angLt_of_isObtuse`, … | right/acute/obtuse are mutually exclusive |
| 2 | `isAcute_of_isRight_third` | a right angle in a triangle leaves the others acute [I.17] |
| 3 | `exists_perp_foot` | I.12's foot, standing right against **every** point of the line |
| 4 | `exists_perpFootOutside` | **II.12's foot, with `Btw C A D` proved** |
| 5 | `exists_perpFootInside` | **II.13's foot, with `Btw B D C` proved** |
| 6 | `isAcute_of_perpFootInside` | the interior position *forces* both base angles acute |
| 7 | `isObtuse_of_perpFootOutside` | the exterior position *forces* the vertex angle obtuse |

§6 and §7 are the converses, and they are not decoration.  §7 discharges `PII_12.lean`'s own
Row 1 adjudication ("the obtuseness is a consequence of the other two hypotheses and not an
independent restriction") by proof rather than by prose.  §6 settles finding `B2-REC-F020`:
an interior foot forces the angles at **`B` and at `C`** to be acute, so the sentence that used
to stand in `PII_13.lean` — that the general form additionally covers triangles "with an obtuse
angle at `A` **or at `C`**" whose foot still falls inside — is false in its `C` branch, and is
false as a *theorem* of this base, not merely as a coordinate computation.

## No new assumption, and no named hypothesis

Everything consumed is a frozen Book I theorem or an `Axioms.lean` field.  The class base is
`prop_I_12`'s own — `[ElemDim] [ElemCircleRay] [ElemCircleCircle] [ElemSAS] [ElemAngleArm]
[ElemAngleCN5] [ElemAngles]` (`Elements/BookI_12_22_23.lean`) — which is also `prop_I_16`'s and
`prop_I_17`'s (`Elements/BookI_16_18.lean`) and `isRight_along_line`'s
(`Elements/BookI_47_assembly.lean`).  **No `[ElemParallel]`**: nothing here needs Post. 5, and
the `[ElemParallel]`-visibility discipline (`Elements/Axioms.lean`, `ElemAreaCN5` doc-comment;
ruling S5) is preserved.  Every class named already has a ℂ instance in `elements-model/`; no
class is added and no `elements-model/` work is owed.

Source justification is per-proposition, not blanket: II.12's citation list is I.12, II.4,
I.47 and II.13's is I.12, II.7, I.47
(`handoff/book-ii-repair-v2/evidence/construction/book_ii_source_spec.md`).  Binding I.12's
base is binding what Euclid cites, at the two propositions that cite it.

## The domain of §5, and why it is what it is

§5 needs the angle at `C` acute as well as the angle at `B`, and §6 proves that it must:
`PerpFootInside A B C D` **entails** `IsAcute A C B`.  So no construction can deliver II.13's
interior foot from the angle at `B` alone — the statement `∃ D, PerpFootInside A B C D` is
*false* for a triangle acute at `B` and obtuse at `C`.  This is recorded as the reason
`prop_II_13` keeps a supplied foot and a universally quantified `D` while `prop_II_12` takes
the existential packaging of `prop_II_11`; the asymmetry is not an oversight and is disclosed
(`books/book-ii/DISCLOSED_DEVIATIONS.md`).  `CONSTRUCTION_POSTCONDITIONS_FINAL.tsv` anticipates
exactly this shape for II.13: "From source acute triangle produce internal `D` … **A broader
valid angle family may coexist, with source inclusion and domain justification**."  §5 is the
source-domain construction; `prop_II_13` is the broader family; §6 is the inclusion.
-/

namespace Elements
namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §0  Collinearity permutations

`Collinear` is symmetric under every permutation of its three points; `Basic.lean` exports only
`Collinear.perm₂₃`, and `Elements/BookI_30_34.lean`'s `coll12`/`coll13` are `private`.  The two
missing transpositions are restated here rather than exported by editing a frozen file. -/

private theorem coll_swap₁₂ {A B C : P} (h : Collinear A B C) : Collinear B A C := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h; exact ⟨l, h₂, h₁, h₃⟩

private theorem coll_rev {A B C : P} (h : Collinear A B C) : Collinear C B A := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h; exact ⟨l, h₃, h₂, h₁⟩

/-- AUXILIARY.  A non-collinear triple has distinct last two points.  (`Order.lean` exports
only `ne₁₂_of_not_collinear` and `ne₁₃_of_not_collinear`.) -/
private theorem ne₂₃_of_not_collinear' [ElemDim P] {A B C : P} (h : ¬ Collinear A B C) :
    B ≠ C :=
  ne₁₃_of_not_collinear (fun hc => h (coll_swap₁₂ hc))

/-! ## §1  Right, acute and obtuse are mutually exclusive

`IsAcute` and `IsObtuse` (`Elements/BookII/Vocabulary.lean`, V13) are existential over *some*
right angle.  Post. 4 (`ElemAngles.post_4`) makes all right angles equal, so each is equally a
statement about *every* right angle — which is what every use below needs. -/

section AngleOrder

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] in
/-- AUXILIARY.  The greater side of an angle comparison is a genuine angle. -/
private theorem notColl_of_angLt_right {a b c d e f : P} (h : AngLt a b c d e f) :
    ¬ Collinear d e f := by
  obtain ⟨W, hint, _⟩ := h
  exact notColl_of_interior hint

omit [ElemAngleCN5 P] in
/-- An acute angle is less than **every** right angle.  [Post. 4] -/
theorem angLt_of_isAcute {X Y Z A B C : P} (h : IsAcute X Y Z) (hr : IsRight A B C) :
    AngLt X Y Z A B C := by
  obtain ⟨D, E, F, hrDEF, hlt⟩ := h
  exact angLt_congr_right hr.1 hlt (ElemAngles.post_4 hrDEF hr)

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] in
/-- **Every** right angle is less than an obtuse angle.  [Post. 4] -/
theorem angLt_of_isObtuse {X Y Z A B C : P} (h : IsObtuse X Y Z) (hr : IsRight A B C) :
    AngLt A B C X Y Z := by
  obtain ⟨D, E, F, hrDEF, hlt⟩ := h
  exact angLt_congr_left hlt (ElemAngles.post_4 hrDEF hr)

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] in
/-- No angle is both acute and obtuse.  [C.N. 5 for angles] -/
theorem not_isAcute_isObtuse {X Y Z : P} (ha : IsAcute X Y Z) (ho : IsObtuse X Y Z) : False := by
  obtain ⟨D, E, F, hrDEF, hlt⟩ := ha
  exact ElemAngleCN5.angLt_asymm hlt (angLt_of_isObtuse ho hrDEF)

/-- A right angle is not acute. -/
theorem not_isAcute_of_isRight {X Y Z : P} (hr : IsRight X Y Z) (ha : IsAcute X Y Z) : False :=
  ElemAngleCN5.cn5_ang (angLt_of_isAcute ha hr)

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] in
/-- A right angle is not obtuse. -/
theorem not_isObtuse_of_isRight {X Y Z : P} (hr : IsRight X Y Z) (ho : IsObtuse X Y Z) : False :=
  ElemAngleCN5.cn5_ang (angLt_of_isObtuse ho hr)

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] in
/-- Acuteness does not care which arm is named first. -/
theorem isAcute_rev {X Y Z : P} (h : IsAcute X Y Z) : IsAcute Z Y X := by
  obtain ⟨D, E, F, hr, hlt⟩ := h
  exact ⟨D, E, F, hr, angLt_congr_left hlt (ElemPlane.angCong_rev X Y Z)⟩

omit [ElemAngleCN5 P] in
/-- Obtuseness does not care which arm is named first. -/
theorem isObtuse_rev {X Y Z : P} (h : IsObtuse X Y Z) : IsObtuse Z Y X := by
  obtain ⟨D, E, F, hr, hlt⟩ := h
  have hncZYX : ¬ Collinear Z Y X := fun hc => notColl_of_angLt_right hlt (coll_rev hc)
  exact ⟨D, E, F, hr, angLt_congr_right hncZYX hlt (ElemPlane.angCong_rev X Y Z)⟩

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] in
/-- An angle equal to an acute angle is acute. -/
theorem isAcute_congr {X Y Z A B C : P} (h : IsAcute X Y Z) (hc : AngCong X Y Z A B C) :
    IsAcute A B C := by
  obtain ⟨D, E, F, hr, hlt⟩ := h
  exact ⟨D, E, F, hr, angLt_congr_left hlt hc⟩

omit [ElemAngleCN5 P] in
/-- An angle equal to an obtuse angle is obtuse. -/
theorem isObtuse_congr {X Y Z A B C : P} (h : IsObtuse X Y Z) (hnc : ¬ Collinear A B C)
    (hc : AngCong X Y Z A B C) : IsObtuse A B C := by
  obtain ⟨D, E, F, hr, hlt⟩ := h
  exact ⟨D, E, F, hr, angLt_congr_right hnc hlt hc⟩

/-! ## §2  A right angle in a triangle leaves the other two acute -/

/--
**In a triangle with a right angle at `Z`, the angle at `Y` is acute.**

Euclid's I.17 ("the sum of two angles of a triangle is less than two right-angles") in this
track's supplement rendering: `∠XYZ` is less than the supplement of `∠YZX`, and the supplement
of a right angle is right (`isRight_supp`, Prop. 1.13 read at Def. 1.10).
-/
theorem isAcute_of_isRight_third {X Y Z : P} (hnc : ¬ Collinear Y X Z) (hr : IsRight Y Z X) :
    IsAcute X Y Z := by
  have hncXYZ : ¬ Collinear X Y Z := fun h => hnc (coll_swap₁₂ h)
  have hXZ : X ≠ Z := ne₁₃_of_not_collinear hncXYZ
  obtain ⟨D₀, hD₀⟩ := ElemPlane.btw_extend hXZ
  obtain ⟨E₀, hE₀⟩ := ElemPlane.btw_extend (Ne.symm' hXZ)
  exact ⟨Y, Z, D₀, isRight_flip (isRight_supp (isRight_flip hr) hD₀),
    (prop_I_17 hnc hD₀ hE₀).1⟩

end AngleOrder

/-! ## §3  I.12's foot, against every point of the line

`prop_I_12` produces a foot `H` on `l` and **one** further point `W` of `l` with `∠WHC` right.
`isRight_along_line` (`Elements/BookI_47_assembly.lean`) upgrades that to every point of `l`
other than `H`: on the ray `HW` by arm-invariance, on the opposite ray by supplement.  This is
the form both constructions below consume, because both need the right angle read against a
*named* point of the line (`C` at II.12, `B` and `C` at II.13). -/

section Foot

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]

/-- **The perpendicular from a point to a line** [Prop. 1.12], with its foot standing right
against every other point of the line. -/
theorem exists_perp_foot {l : Line P} {A : P} (hAl : ¬ On A l) :
    ∃ D : P, On D l ∧ ∀ X : P, On X l → X ≠ D → IsRight X D A := by
  obtain ⟨D, W, hDl, hWl, hWD, hr⟩ := prop_I_12 hAl
  exact ⟨D, hDl, fun X hXl hXD => isRight_along_line hWl hDl hXl hWD hXD hAl hr⟩


/-! ## §4  II.12 — the exterior foot, position proved

> "And let `BD` be drawn from point `B`, perpendicular to `CA` produced."
> (`vendor/fitzpatrick/Book02/Book2.tex`, Prop. 12)

Euclid produces `CA` *first* and drops the perpendicular onto the produced line, reading the
order `C-A-D` off the figure.  Here the perpendicular is dropped onto the whole line `CA`, and
the order `C-A-D` is **derived from the obtuse angle at `A`**: were the foot at `A`, the angle
at `A` would itself be right; were it anywhere on the ray `A → C`, the angle at `A` would be
an angle of a right-angled triangle other than its right angle, hence acute [§2, I.17]. -/

/-- AUXILIARY.  **The foot cannot lie on the ray `A → C`.**  If it did, `∠BAD` would be
`∠BAC` renamed along its own arm [arm-invariance], and `∠BAD` is acute because `∠ADB` is
right [§2] — so `∠BAC` would be both acute and obtuse. -/
private theorem obtuse_excludes_ray {A B C D : P} (hob : IsObtuse B A C) (hrADB : IsRight A D B) (hDA : D ≠ A) (hray : OnRay A C D) :
    False := by
  have hncADB : ¬ Collinear A D B := hrADB.1
  have hncABD : ¬ Collinear A B D := fun h => hncADB h.perm₂₃
  have hncBAD : ¬ Collinear B A D := fun h => hncADB (coll_swap₁₂ h).perm₂₃
  have hcong : AngCong B A C B A D :=
    angCong_flip_right (angCong_flip_left (ElemAngleArm.arm hray hDA))
  exact not_isAcute_isObtuse (isAcute_of_isRight_third hncABD hrADB)
    (isObtuse_congr hob hncBAD hcong)

/--
**II.12's foot is constructed, and falls outside.**

From a triangle obtuse at `A`, the perpendicular dropped from `B` onto the line `CA` has its
foot `D` **beyond `A`**: `Btw C A D`.  The conclusion is `PerpFootOutside A C D B`
(`Elements/BookII/Vocabulary.lean`, V15) in full — both conjuncts — with nothing received.
This is `CONSTRUCTION_POSTCONDITIONS_FINAL.tsv`'s II.12 row, "From nondegenerate obtuse
triangle produce `D` with `C-A-D` exterior order and `BD` perpendicular `CA`", and `B2-RR04`'s
named regression "II.12 `C-A-D` exterior order".
-/
theorem exists_perpFootOutside {A B C : P} (hT : ObtuseTriangle A B C) : ∃ D : P, PerpFootOutside A C D B := by
  obtain ⟨hnc, hob⟩ := hT
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hCA : C ≠ A := Ne.symm' hAC
  obtain ⟨l, hCl, hAl⟩ := ElemPlane.post_1 hCA
  have hBl : ¬ On B l := fun hB => hnc ⟨l, hAl, hB, hCl⟩
  obtain ⟨D, hDl, hperp⟩ := exists_perp_foot hBl
  -- the foot is not the obtuse vertex: there the angle would be right, not obtuse
  have hAD : A ≠ D := by
    intro he
    exact not_isObtuse_of_isRight (isRight_flip (hperp C hCl (he ▸ hCA))) (he ▸ hob)
  -- nor is it `C`: a right angle at `C` leaves the angle at `A` acute
  have hCD : C ≠ D := by
    intro he
    exact not_isAcute_isObtuse (isAcute_of_isRight_third hnc (he ▸ hperp A hAl (he ▸ hAC))) hob
  have hrADB : IsRight A D B := hperp A hAl hAD
  refine ⟨D, ?_, isRight_flip (hperp C hCl hCD)⟩
  -- of the three orders of `C`, `A`, `D` on `l`, the other two put `D` on the ray `A → C`
  rcases ElemPlane.btw_total hCl hAl hDl hCA hAD hCD with hb | hb | hb
  · exact hb
  · exact absurd hb (fun hb' =>
      obtuse_excludes_ray hob hrADB (Ne.symm' hAD) (onRay_of_btw hb'))
  · exact absurd hb (fun hb' =>
      obtuse_excludes_ray hob hrADB (Ne.symm' hAD)
        (onRay_of_btw_mid (ElemPlane.btw_symm hb')))

/-! ## §5  II.13 — the interior foot, position proved

> "And let `AD` have been drawn from point `A`, perpendicular to `BC`."
> (`vendor/fitzpatrick/Book02/Book2.tex`, Prop. 13)

`B-D-C` is read off Euclid's figure and is proved here from the acuteness of the angles at `B`
and at `C`.  Both are needed, and §6 proves they are needed: were the foot beyond `B`, the
angle at `B` would be an exterior angle of the right-angled triangle `ABD` and so greater than
its right angle at `D` [I.16]; were it beyond `C`, the same argument would make the angle at
`C` obtuse.

The angle at `A` is **unrestricted** — it may be acute, right or obtuse — so this domain
strictly contains Euclid's "acute-angled triangles" (Def. I.21) and the construction proves
more than the enunciation asks. -/

/--
**II.13's foot is constructed, and falls inside.**

From a triangle whose angles at `B` and at `C` are acute, the perpendicular dropped from `A`
onto the line `BC` has its foot `D` **strictly between `B` and `C`**.  The conclusion is
`PerpFootInside A B C D` (`Elements/BookII/Vocabulary.lean`, V15) in full, with nothing
received.  This is `CONSTRUCTION_POSTCONDITIONS_FINAL.tsv`'s II.13 row, "From source acute
triangle produce internal `D`, `B-D-C` and `AD` perpendicular `BC`", and `B2-RR04`'s named
regression "II.13 `B-D-C` interior order".

Every acute-angled triangle in Def. I.21's sense satisfies this antecedent, so Euclid's own
domain is contained in it; `isAcute_of_perpFootInside` (§6) shows the antecedent cannot be
weakened further — acuteness at `C` is not a convenience but a consequence of the conclusion.
-/
theorem exists_perpFootInside {A B C : P} (hnc : ¬ Collinear A B C) (hB : IsAcute A B C) (hC : IsAcute A C B) :
    ∃ D : P, PerpFootInside A B C D := by
  have hncBAC : ¬ Collinear B A C := fun h => hnc (coll_swap₁₂ h)
  have hBC : B ≠ C := ne₁₃_of_not_collinear hncBAC
  obtain ⟨l, hBl, hCl⟩ := ElemPlane.post_1 hBC
  have hAl : ¬ On A l := fun hA => hnc ⟨l, hA, hBl, hCl⟩
  obtain ⟨D, hDl, hperp⟩ := exists_perp_foot hAl
  -- the foot is not `B`: the angle at `B` would be right, not acute
  have hBD : B ≠ D := by
    intro he
    exact not_isAcute_of_isRight (isRight_flip (hperp C hCl (he ▸ Ne.symm' hBC))) (he ▸ hB)
  -- nor `C`
  have hCD : C ≠ D := by
    intro he
    exact not_isAcute_of_isRight (isRight_flip (hperp B hBl (he ▸ hBC))) (he ▸ hC)
  have hrADB : IsRight A D B := isRight_flip (hperp B hBl hBD)
  have hrADC : IsRight A D C := isRight_flip (hperp C hCl hCD)
  rcases ElemPlane.btw_total hBl hDl hCl hBD (Ne.symm' hCD) hBC with hb | hb | hb
  · exact ⟨D, hb, hrADB⟩
  · -- `D-B-C`: the angle at `B` is exterior to the right-angled triangle `ADB` [I.16]
    exact absurd hb (fun hb' => not_isAcute_isObtuse (isAcute_rev hB)
      ⟨A, D, B, hrADB, prop_I_16_adjacent hrADB.1 hb'⟩)
  · -- `B-C-D`: the same, at `C`
    exact absurd hb (fun hb' => not_isAcute_isObtuse (isAcute_rev hC)
      ⟨A, D, C, hrADC, prop_I_16_adjacent hrADC.1 (ElemPlane.btw_symm hb')⟩)

/-! ## §6  The converse — the interior position *forces* both base angles acute

This is the theorem that settles `B2-REC-F020`.  `PII_13.lean` used to say that the general
form of II.13 additionally covers triangles "with an obtuse angle at `A` **or at `C`**" whose
foot nevertheless falls inside `BC`.  The `C` branch of that sentence is false, and here it is
false by proof: an interior foot makes the angle at `C` an angle of the right-angled triangle
`ADC` other than its right angle, hence acute [§2, I.17].  The angle at `A` is genuinely
unrestricted; only the `C` branch was false. -/

/--
**An interior foot forces both base angles to be acute.**

`PerpFootInside A B C D` alone — without any angle hypothesis — entails that the angles at `B`
and at `C` are both acute.  Two consequences, both used:

* `prop_II_13`'s hypothesis `hB : IsAcute A B C` is *redundant* given its `hD`, so the
  statement is not strengthened by carrying it, and the domain of the theorem is exactly the
  set of triangles whose perpendicular from `A` falls inside `BC`;
* no construction can produce an interior foot from the angle at `B` alone: for a triangle
  acute at `B` and obtuse at `C`, `∃ D, PerpFootInside A B C D` is **false**, because any such
  `D` would make the angle at `C` acute as well.
-/
theorem isAcute_of_perpFootInside {A B C D : P} (h : PerpFootInside A B C D) : IsAcute A B C ∧ IsAcute A C B := by
  obtain ⟨hbtw, hrADB⟩ := h
  have hrADC : IsRight A D C := isRight_flip (isRight_supp (isRight_flip hrADB) hbtw)
  have hncADB : ¬ Collinear A D B := hrADB.1
  have hncADC : ¬ Collinear A D C := hrADC.1
  have hBD : B ≠ D := Ne.symm' (ne₂₃_of_not_collinear' hncADB)
  have hCD : C ≠ D := Ne.symm' (ne₂₃_of_not_collinear' hncADC)
  constructor
  · -- the angle at `B`, with the arm moved from `D` to `C` along the ray `B → D`
    have hacute : IsAcute A B D :=
      isAcute_of_isRight_third (fun hc => hncADB (coll_swap₁₂ hc).perm₂₃) (isRight_flip hrADB)
    have harm : AngCong D B A C B A :=
      ElemAngleArm.arm (Or.inr (Or.inr (Or.inr hbtw))) (Ne.symm' (ne₁₃_of_btw hbtw))
    exact isAcute_rev (isAcute_congr (isAcute_rev hacute) harm)
  · -- the angle at `C`, with the arm moved from `D` to `B` along the ray `C → D`
    have hacute : IsAcute A C D :=
      isAcute_of_isRight_third (fun hc => hncADC (coll_swap₁₂ hc).perm₂₃) (isRight_flip hrADC)
    have harm : AngCong D C A B C A :=
      ElemAngleArm.arm (Or.inr (Or.inr (Or.inr (ElemPlane.btw_symm hbtw))))
        (Ne.symm' (ne₁₃_of_btw (ElemPlane.btw_symm hbtw)))
    exact isAcute_rev (isAcute_congr (isAcute_rev hacute) harm)

/-! ## §7  The converse at II.12 — the exterior position *forces* the vertex angle obtuse

`PII_12.lean`'s Row 1 adjudication says, of the `ObtuseTriangle` clause: "the obtuseness is a
consequence of the other two hypotheses and not an independent restriction".  That was prose.
Here it is a theorem: an exterior foot beyond `A` makes `∠BAC` the exterior angle of the
right-angled triangle `BDA` at `A`, hence greater than its right angle at `D` [I.16]. -/

/-- **An exterior foot forces the vertex angle to be obtuse.** -/
theorem isObtuse_of_perpFootOutside {A B C D : P} (h : PerpFootOutside A C D B) : IsObtuse B A C := by
  obtain ⟨hbtw, hrBDC⟩ := h
  have hncBDC : ¬ Collinear B D C := hrBDC.1
  have hCD : C ≠ D := Ne.symm' (ne₂₃_of_not_collinear' hncBDC)
  have hAD : A ≠ D := ne₂₃_of_btw hbtw
  -- the right angle read against `A` instead of `C`: `A` lies on the ray `D → C`
  have hrBDA : IsRight B D A := by
    obtain ⟨l, hCl, hDl⟩ := ElemPlane.post_1 hCD
    have hAl : On A l := onMid_of_btw hbtw hCl hDl
    have hBl : ¬ On B l := fun hB => hncBDC ⟨l, hB, hDl, hCl⟩
    exact isRight_flip (isRight_along_line hCl hDl hAl hCD hAD hBl (isRight_flip hrBDC))
  exact isObtuse_rev ⟨B, D, A, hrBDA, prop_I_16_adjacent hrBDA.1 (ElemPlane.btw_symm hbtw)⟩

end Foot

/-! ## Audit

`#print axioms`, per the file-level discipline of `Elements/BookI.lean` and
`Elements/BookII/GoldenSection.lean`: this detects `axiom`/`sorry` reaching these theorems and
nothing else.  Every theorem of this file is kernel-clean — no `sorryAx`, no named hypothesis,
no new class. -/

/-- info: 'Elements.BookII.exists_perp_foot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_perp_foot

/-- info: 'Elements.BookII.exists_perpFootOutside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_perpFootOutside

/-- info: 'Elements.BookII.exists_perpFootInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_perpFootInside

/-- info: 'Elements.BookII.isAcute_of_perpFootInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isAcute_of_perpFootInside

/-- info: 'Elements.BookII.isObtuse_of_perpFootOutside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isObtuse_of_perpFootOutside

end BookII
end Elements
