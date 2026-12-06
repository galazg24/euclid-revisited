module

public import Elements.BookI_35_38

@[expose] public section


/-!
# Book I, Propositions 1.39–1.41

Stage E19.

* **Prop. 1.41** — a parallelogram on the same base as a triangle and between the same
  parallels is **double** the triangle.  Proved.
* **Props. 1.39, 1.40** — the converses of Props. 1.37, 1.38 — were **PROVED at stage E24**:
  `prop_I_40` and `prop_I_39` (`Elements/BookI_39_40.lean`), then from the named
  hypothesis `ApexHyp`; V6's work stream WS-A1 discharged it (`apexHyp_neutral`, same file),
  so neither converse carries a named hypothesis any more.
  Neither is stated or assumed in *this* file, which is stage E19, and
  nothing here depends on them.
  `docs/REPORT-E19.md` §2's obstacle is recorded below and **both halves of it lapsed**.  It
  said the converses need the meet of the parallel through `A` with `BD` — "the same Post.-5
  meet obligation that `prop_I_37` declines to manufacture" — and then a *negative* conclusion
  reached by refuting every alternative position.  The meet is **not** a Post.-5 obligation:
  it follows from Def. 1.23 alone (`lines_meet_of_not_parallel`,
  `lines_meet_of_not_parallel`, now `Elements/Meet.lean`, stage E25), and `ApexHyp`'s
  doc-comment (`Elements/BookI_39_40.lean`) says
  so outright.  The residual content was not manufactured but *named*, as `ApexHyp`.

## How "double" is rendered, and why no number occurs

`Double F G` is `Elements/Axioms.lean`'s definition

> `∃ G₁ G₂, Dissect F [G₁, G₂] ∧ FigEq G₁ G ∧ FigEq G₂ G`

— "`F` is divided into two figures, each of them equal to `G`".  There is no `2`, no
multiplication, and no area function: it is an existential over the *configuration* that
realises the doubling, exactly as `SumTwoRight` renders "equal to two right-angles" in
`Elements/BookI_13_15.lean` and `AngSum` renders the angle sum in `Elements/BookI_30_34.lean`.
Euclid's own words at Prop. 1.34 — "a diagonal cuts them in half" — are the same statement
read the other way round, and `prop_I_34_diagonal_halves` is where it enters.

Euclid is cited by number against `vendor/fitzpatrick/Book01`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  Equals may be substituted in the *doubled* argument: if `F` is double `G` and
`G` is equal to `G'`, then `F` is double `G'`.  C.N. 1, twice; no field. -/
theorem double_congr_right [ElemArea P] {F G G' : Fig P}
    (h : Double F G) (he : FigEq G G') : Double F G' := by
  obtain ⟨G₁, G₂, hd, h₁, h₂⟩ := h
  exact ⟨G₁, G₂, hd, figEq_trans h₁ he, figEq_trans h₂ he⟩

/--
**Proposition 1.41.**

> If a parallelogram has the same base as a triangle, and is between the same parallels, then
> the parallelogram is double the triangle.

The parallelogram is `EBCA` and the triangle is `DBC`, both on the base `BC` of the line `m`,
with `E`, `A`, `D` on the parallel `g`.  The conclusion is `Double [E,B,C,A] [D,B,C]` — see
the file header for the rendering, which introduces no arithmetic.

The proof is Euclid's: join `AB`; the parallelogram is double the triangle `ABC`, its diagonal
cutting it in half [Prop. 1.34]; and the triangle `ABC` is equal to the triangle `DBC`, being
on the same base and between the same parallels [Prop. 1.37]; so the parallelogram is double
`DBC` as well [C.N. 1, in the derived form `double_congr_right`].

**NO COMPLETION, AND NO POSITION (V6, work stream WS-A1).**  Until V6 this theorem inherited
from `prop_I_37` a second, *given* completion `F` with its parallels `p₂ ∥ q₂` and the order
`Btw E A D`, `Btw E D F`, on the ground that Prop. 1.31 gives the parallel through `C` to
`BD` but not its meet with `g`.  All of that has gone: `prop_I_37` now constructs its own
completions (`exists_parallel_completion`, `Elements/Meet.lean`) and needs no order at all,
because `prop_I_35` under it is proved in every configuration
(`parallelogram_pair_order`, `Elements/BookI_35_order.lean`).  What is left here is the
source's own data: the parallelogram `EBCA`, which Euclid gives, the apex `D` on the same
parallel, and nothing else.  In particular `D` may fall anywhere on `g` — between `E` and
`A`, at either of them, or beyond either — and the two former sibling narrowings, at
`prop_I_37` and at `docs/SWEEP-PROVENANCE.md` §4, are discharged with this one.

This is the gateway to Prop. 1.47: Pythagoras' whole area content is Prop. 1.41 applied twice
together with "doubles of equal things are equal" (`double_congr`, already derived in
`Elements/Area.lean`).
-/
theorem prop_I_41 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    {g m p₁ q₁ : Line P} {A B C D E : P}
    (hpar : Parallel g m) (hpar₁ : Parallel p₁ q₁)
    (hAg : On A g) (hDg : On D g) (hEg : On E g)
    (hBm : On B m) (hCm : On C m)
    (hEp₁ : On E p₁) (hBp₁ : On B p₁) (hAq₁ : On A q₁) (hCq₁ : On C q₁) :
    Double ([E, B, C, A] : Fig P) [D, B, C] := by
  have hBC : B ≠ C := fun he => hpar₁.2 ⟨C, he ▸ hBp₁, hCq₁⟩
  have hBA : B ≠ A := fun he => hpar.2 ⟨A, hAg, he ▸ hBm⟩
  obtain ⟨j₁, hBj₁, hAj₁⟩ := ElemPlane.post_1 hBA
  -- the diagonal `AB` cuts the parallelogram in half  [Prop. 1.34]
  have hdbl : Double ([E, B, C, A] : Fig P) [B, C, A] :=
    prop_I_34_diagonal_halves hpar₁ hpar hEp₁ hBp₁ hAq₁ hCq₁ hEg hAg hBm hCm
      hBj₁ hAj₁
  -- the two triangles on `BC` between the same parallels are equal  [Prop. 1.37]
  have h37 : FigEq ([A, B, C] : Fig P) [D, B, C] := prop_I_37 hpar hAg hDg hBm hCm hBC
  exact double_congr_right hdbl
    (figEq_trans (figEq_symm (figEq_rot ⟨[A], [B, C], rfl, rfl⟩)) h37)

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and nothing
else.  The **Post.-5 boundary**: the dependence is through Prop. 1.29 (via Props. 1.33/1.34)
alone; Fitzpatrick's ledger cites Post. 5 in Book I only at I.29 and I.44, and I.44 is not
reached by this stage. -/

/-- info: 'Elements.prop_I_41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_41

end Elements
