module

public import Elements.BookI_45_simple
public import Elements.I45.CertifiedUnconditional

@[expose] public section


/-!
# Proposition 1.45 for a given rectilinear figure, from the figure alone

Work stream **WS-V7-I** of `docs/PLAN-V7.md` (checkpoint **V7-8**), spine row 50 of
`handoff/book-i-v7-completion/I45_REPAIR_THEOREM_SPINE.md`; the controlling statement is
`handoff/book-i-v7-completion/I45_FINAL_CONTRACT.md`, which this file discharges.

## What this file adds, and to what

`Elements/BookI_45_simple.lean` proves Prop. 1.45 for any simple rectilinear figure **that
carries a `Triangulation`** (`prop_I_45_exists`).  That premise is not in Euclid: his
"*let the rectilinear figure be divided into the triangles*" is a step of his own
construction, and the V6 file discloses, under "What is NOT here", that it had to be
received instead of proved.  Everything the V7 programme built between checkpoints V7-1 and
V7-7 exists to remove it:

* the source-side parity, accessibility and one-cut soundness spine (`Elements/I45/`,
  spine rows 18–42);
* the source-only certificate producer
  `I45Research.exists_certifiedTriangulation_sound_unconditional` (row 43): *every* accepted
  `SimpleRectilinearFig` has a `CertifiedTriangulation`, with no caller input whatever;
* the root constructor `Dissect.triangulated` (row 45), which is the one place where such a
  certificate is read as a dissection.

`prop_I_45_unconditional` below is what those three make possible: Prop. 1.45 with the
figure and the angle as its **only** premises.

## The premises, exactly

`SimpleRectilinearFig vs` — Euclid's "given rectilinear figure" — and
`¬ Collinear d₁ d₂ d₃` — his "given rectilinear angle".  Nothing else: no `Triangulation`,
no `Dissect`, no chord, no `Cut`, no separation, no `TwoRegion`, no `StableInside`, no
accessibility or soundness evidence, and no wrapper carrying any of those.  The
triangulation, its split tree, its decisive chords and the whole dissection are produced
**inside** the proof.

## The proof, in three lines

1. `exists_certifiedTriangulation_sound_unconditional hvs` produces the triangle list `ts`
   together with its certificate (and, unused here, its source-soundness record);
2. `triangulation_of_certified` turns that certificate into the V6 interface
   `Triangulation vs ts` — the `Dissect` component is exactly `Dissect.triangulated`;
3. `prop_I_45_exists` is then applied unchanged, and with it the whole V6 assembly
   (`prop_I_42_exists`, `applied_parallelogram_list`, `applied_parallelogram_step`,
   `prop_I_44_exists_side`).  None of it is reimplemented here.

`prop_I_45_exists` and `Triangulation` therefore survive as an **internal, conditional**
interface — a caller who already holds a division into triangles may still use them — but
they are no longer the public statement of Prop. 1.45.  That designation moves to
`prop_I_45_unconditional`; the record is `docs/STAGE-DESIGNATION.md` §10.

## What is still not here

The concrete point/model fixture for the plus-shaped 12-gon of
`handoff/book-i-v7-completion/audit-v6/I45_DISSECTION_RESOLUTION.md` §"Plus-shaped 12-gon"
does not exist anywhere in this development (there is no coordinate `SimpleRectilinearFig`
witness in `elements-model` at any arity), so §3's twelve-vertex regression is stated over
an accepted figure of that arity rather than over those twelve coordinates.  The contract
asks for the coordinate witness *"when its point/model fixture is available"*; it is not.
`tools/v7/WSV7I_DEVIATIONS.md` records the search that established this.

Euclid is cited by number against `vendor/fitzpatrick/Book01`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  The bridge: a certificate is a triangulation -/

/--
**A `CertifiedTriangulation` is a `Triangulation`.**

Each of the four components is read off the certificate: the parent's membership in the
accepted class (`CertifiedTriangulation.simple`), the nonemptiness of the leaf list
(`.ne_nil`), the noncollinearity of every leaf (`.noncollinear`), and the dissection —
which is `Dissect.triangulated`, the V7 root constructor, applied to the certificate
itself.  The last is the whole content: `Triangulation`'s `Dissect` field is what no V6
argument could produce for a concave figure.

Nothing flows the other way.  A `Triangulation` is *not* a certificate: it records a list of
triangles and a dissection, not the recursive split geometry the certificate stores, and it
is precisely because the certificate stores that geometry that its soundness is a theorem
rather than an assumption.
-/
theorem triangulation_of_certified [ElemDim P] {vs : Fig P} {ts : List (P × P × P)}
    (h : I45Research.CertifiedTriangulation vs ts) : Triangulation vs ts :=
  ⟨h.simple, h.ne_nil, h.noncollinear, Dissect.triangulated h⟩

section Final

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/-! ## §2  Proposition 1.45 -/

/--
**Proposition 1.45** — *the canonical statement.*

> To construct, in a given rectilinear angle, a parallelogram equal to a given rectilinear
> figure.

The given rectilinear figure is any `SimpleRectilinearFig` — any arity from three upwards,
convex or concave — and the given angle is any nondegenerate angle.  These two are the
whole of the input.  The conclusion is Euclid's: a parallelogram (both pairs of parallels,
all eight incidences), equal to the given figure (`FigEq`, the development's figure
equality, not a numerical area), in the given angle (`AngCong`, congruence of angles, not
equality in some model).

This is the theorem `docs/PLAN-V7.md` exists to reach.  Its predecessor
`prop_I_45_exists` (`Elements/BookI_45_simple.lean`) proves the same conclusion from the
same figure *plus a `Triangulation` supplied by the caller*; that premise is discharged
here by `I45Research.exists_certifiedTriangulation_sound_unconditional`, so the
construction Euclid asserts without proof is now proved rather than assumed.  See
`docs/STAGE-DESIGNATION.md` §10.
-/
theorem prop_I_45_unconditional {vs : Fig P} {d₁ d₂ d₃ : P}
    (hvs : SimpleRectilinearFig vs) (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g h k l : Line P) (A B C D : P),
      Parallel g h ∧ Parallel k l ∧
      On A g ∧ On B g ∧ On C h ∧ On D h ∧ On A k ∧ On C k ∧ On B l ∧ On D l ∧
      FigEq vs [A, B, D, C] ∧ AngCong B D C d₁ d₂ d₃ := by
  obtain ⟨ts, hcert, -⟩ :=
    I45Research.exists_certifiedTriangulation_sound_unconditional hvs
  exact prop_I_45_exists (triangulation_of_certified hcert) hd

/-! ## §3  The mandated regressions

`I45_FINAL_CONTRACT.md` §"Required regression examples" lists five, and prefixes them:
*"Examples are regression witnesses, not substitutes for the generic theorem."*  Each one
below is `prop_I_45_unconditional` at a fixed shape; none of them adds mathematics, and
that is the point — at V6 the two pentagon regressions had to carry a triangulation or a
chord with its separations, and none of them does now.
-/

/--
**REGRESSION 1 (contract item 1): a convex simple polygon of length at least five.**

The list `A :: B :: C :: D :: E :: rest` is of length at least five by its shape, so no
arithmetic premise is needed; `rest` is arbitrary, so this is *every* convex figure of five
or more sides at once.  `simpleRectilinearFig_of_convexFig` is the V6 bridge: convex
figures are inside the accepted class, so the canonical theorem applies to them with no
extra work.  Five is the first arity Euclid's own proof does not treat and the first at
which V6 needed the missing general chord producer (`PLAN-AREA` §6.1 item L1).
-/
theorem prop_I_45_convex_ge_five {A B C D E : P} {rest : List P} {d₁ d₂ d₃ : P}
    (hF : ConvexFig ((A :: B :: C :: D :: E :: rest : List P) : Fig P))
    (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g h k l : Line P) (A' B' C' D' : P),
      Parallel g h ∧ Parallel k l ∧
      On A' g ∧ On B' g ∧ On C' h ∧ On D' h ∧ On A' k ∧ On C' k ∧ On B' l ∧ On D' l ∧
      FigEq ((A :: B :: C :: D :: E :: rest : List P) : Fig P) [A', B', D', C'] ∧
      AngCong B' D' C' d₁ d₂ d₃ :=
  prop_I_45_unconditional (simpleRectilinearFig_of_convexFig hF) hd

/--
**REGRESSION 2 (contract item 2): a concave simple polygon of length at least five.**

The same arity, with convexity explicitly *denied*: `_hconcave` is a genuine restriction of
the class of instances this statement covers, and it is unused in the proof because the
canonical theorem never asks for convexity.  That is exactly the regression being run —
before V7 a concave figure of arbitrary shape had no producible dissection at all, and
before V6 no area equality about one could even be stated.
-/
theorem prop_I_45_concave_ge_five {A B C D E : P} {rest : List P} {d₁ d₂ d₃ : P}
    (hF : SimpleRectilinearFig ((A :: B :: C :: D :: E :: rest : List P) : Fig P))
    (_hconcave : ¬ ConvexFig ((A :: B :: C :: D :: E :: rest : List P) : Fig P))
    (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g h k l : Line P) (A' B' C' D' : P),
      Parallel g h ∧ Parallel k l ∧
      On A' g ∧ On B' g ∧ On C' h ∧ On D' h ∧ On A' k ∧ On C' k ∧ On B' l ∧ On D' l ∧
      FigEq ((A :: B :: C :: D :: E :: rest : List P) : Fig P) [A', B', D', C'] ∧
      AngCong B' D' C' d₁ d₂ d₃ :=
  prop_I_45_unconditional hF hd

/--
**REGRESSION 3 (contract item 3): the `prop_I_45_convex_pentagon` setup.**

Statement for statement the V6 regression (`Elements/BookI_45_simple.lean` §6), proved the
new way.  V6 proved it through `triangulation_convex_pentagon`, whose chord `AC` and the
two-sided separation of `D` and `E` from `B` were supplied by `convexFig_pentagon_diag` —
the arity-five instance of a producer the V6 tree did not have in general.  Here nothing of
the kind occurs: the certificate producer builds the division for any accepted figure, and
the pentagon is one.  The V6 theorem is untouched and still proves the same statement.
-/
theorem prop_I_45_convex_pentagon_unconditional {A B C D E d₁ d₂ d₃ : P}
    (hF : ConvexFig ([A, B, C, D, E] : Fig P)) (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g h k l : Line P) (A' B' C' D' : P),
      Parallel g h ∧ Parallel k l ∧
      On A' g ∧ On B' g ∧ On C' h ∧ On D' h ∧ On A' k ∧ On C' k ∧ On B' l ∧ On D' l ∧
      FigEq ([A, B, C, D, E] : Fig P) [A', B', D', C'] ∧ AngCong B' D' C' d₁ d₂ d₃ :=
  prop_I_45_unconditional (simpleRectilinearFig_of_convexFig hF) hd

/--
**REGRESSION 4 (contract item 4): the `prop_I_45_concave_pentagon` setup, without the
caller's certificate.**

This is the regression the contract singles out — *"now without caller
triangulation/certificates"*.  The V6 form
(`prop_I_45_concave_pentagon`, `Elements/BookI_45_simple.lean` §6) needs **seven** premises
beyond the figure and the angle, all of them the caller's share of the construction:

```text
(hCDE : ¬ Collinear C D E)          the leaf triangle
(hquad : ConvexFig [E, A, B, C])    the leaf quadrilateral
(hCE : C ≠ E) (hCm : On C m) (hEm : On E m)     the chord CE
(hsepA : Sep m D A) (hsepB : Sep m D B)         its two separations
```

Every one of them is gone.  What remains is `SimpleRectilinearFig [A, B, C, D, E]` — which
in Euclid is not a premise at all but the meaning of "given rectilinear figure" — and the
angle.  The chord, the pieces and their separation are now found by the proof.
-/
theorem prop_I_45_concave_pentagon_unconditional {A B C D E d₁ d₂ d₃ : P}
    (hfig : SimpleRectilinearFig ([A, B, C, D, E] : Fig P)) (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g h k l : Line P) (A' B' C' D' : P),
      Parallel g h ∧ Parallel k l ∧
      On A' g ∧ On B' g ∧ On C' h ∧ On D' h ∧ On A' k ∧ On C' k ∧ On B' l ∧ On D' l ∧
      FigEq ([A, B, C, D, E] : Fig P) [A', B', D', C'] ∧ AngCong B' D' C' d₁ d₂ d₃ :=
  prop_I_45_unconditional hfig hd

/--
**REGRESSION 5 (contract item 5): a twelve-vertex concave figure.**

The contract's preferred instance is the plus-shaped simple 12-gon of
`handoff/book-i-v7-completion/audit-v6/I45_DISSECTION_RESOLUTION.md`, whose twelve
coordinates are

```text
(-1,3), (1,3), (1,1), (3,1), (3,-1), (1,-1),
(1,-3), (-1,-3), (-1,-1), (-3,-1), (-3,1), (-1,1)
```

and whose interest is that the exact checker reports **zero** two-convex splits over all
non-adjacent vertex pairs: none of its 8 ears satisfies `ChordSides`, so the V6 route to a
dissection is not merely unproved for it but unavailable.  The contract qualifies that
instance with *"when its point/model fixture is available"*, and it is not: no coordinate
`SimpleRectilinearFig` witness exists in `elements-model` or anywhere else in the tree at
any arity (`tools/v7/WSV7I_DEVIATIONS.md` D-I1 records the search).  The regression is
therefore stated at the arity of that witness, over an accepted figure with a denied
convexity, which is the strongest form available without inventing the fixture: it covers
the plus 12-gon as one of its instances the moment such a fixture is built.
-/
theorem prop_I_45_concave_twelve_gon
    {V₁ V₂ V₃ V₄ V₅ V₆ V₇ V₈ V₉ V₁₀ V₁₁ V₁₂ d₁ d₂ d₃ : P}
    (hfig : SimpleRectilinearFig
      ([V₁, V₂, V₃, V₄, V₅, V₆, V₇, V₈, V₉, V₁₀, V₁₁, V₁₂] : Fig P))
    (_hconcave : ¬ ConvexFig
      ([V₁, V₂, V₃, V₄, V₅, V₆, V₇, V₈, V₉, V₁₀, V₁₁, V₁₂] : Fig P))
    (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g h k l : Line P) (A' B' C' D' : P),
      Parallel g h ∧ Parallel k l ∧
      On A' g ∧ On B' g ∧ On C' h ∧ On D' h ∧ On A' k ∧ On C' k ∧ On B' l ∧ On D' l ∧
      FigEq ([V₁, V₂, V₃, V₄, V₅, V₆, V₇, V₈, V₉, V₁₀, V₁₁, V₁₂] : Fig P)
        [A', B', D', C'] ∧
      AngCong B' D' C' d₁ d₂ d₃ :=
  prop_I_45_unconditional hfig hd

end Final

/-! ## Audit

The `#guard_msgs`-enforced closures (`VALIDATION.md` §B) and the pinned elaborated type of
the canonical theorem.  The type is the test the contract asks for: its premises are the
figure and the angle, and there is no third.
-/

/-- info: 'Elements.triangulation_of_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triangulation_of_certified

/-- info: 'Elements.prop_I_45_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45_unconditional

/-- info: 'Elements.prop_I_45_convex_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45_convex_ge_five

/-- info: 'Elements.prop_I_45_concave_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45_concave_ge_five

/-- info: 'Elements.prop_I_45_convex_pentagon_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45_convex_pentagon_unconditional

/-- info: 'Elements.prop_I_45_concave_pentagon_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45_concave_pentagon_unconditional

/-- info: 'Elements.prop_I_45_concave_twelve_gon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45_concave_twelve_gon

/--
info: @prop_I_45_unconditional : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [inst_9 : ElemArea P] [ElemAreaHalves P]
  {vs : Fig P} {d₁ d₂ d₃ : P},
  SimpleRectilinearFig vs →
    ¬Collinear d₁ d₂ d₃ →
      ∃ g h k l A B C D,
        Parallel g h ∧
          Parallel k l ∧
            On A g ∧
              On B g ∧
                On C h ∧ On D h ∧ On A k ∧ On C k ∧ On B l ∧ On D l ∧ FigEq vs [A, B, D, C] ∧ AngCong B D C d₁ d₂ d₃
-/
#guard_msgs in
#check @prop_I_45_unconditional

end Elements
