module

public import Elements.Axioms

@[expose] public section


/-!
# First consequences of the base: the congruence calculus, and Post. 3 as a theorem

Everything here is **proved**; this file adds no assumptions.  Three jobs:

1. Derive the full equivalence/groupoid calculus of `SegCong` and `AngCong` from the two
   assumed fields per relation (`*_rev`, `*_trans` = C.N. 1) — reflexivity, symmetry,
   transitivity and the endpoint flips are theorems, not axioms.
2. Prove **Post. 3** ("to draw a circle with any center and radius") outright: with the
   collapsing-compass `Circle` of `Elements/Axioms.lean` its content is the structure
   constructor, so assuming it as well would corrupt the assumption count.
3. Derive the working forms of **C.N. 5** from the Block B field `seg_asymm`: no segment is
   less than itself; a segment congruent to another is not also less than it.

Naming: Euclid's own numbering, `post_3`, `cn5_*`; auxiliary lemmas carry no Euclid number
and are marked `AUXILIARY` in their doc-comment.
-/

namespace Elements

universe u

section Congruence

variable {P : Type u} [ElemPlane P]

/-! ## The segment-congruence calculus (C.N. 1 + the naming convention) -/

/-- AUXILIARY.  `AB ≅ AB`.  Derived: `BA ≅ AB` and `BA ≅ AB` give `AB ≅ AB` by C.N. 1. -/
theorem segCong_refl (A B : P) : SegCong A B A B :=
  ElemPlane.segCong_trans (ElemPlane.segCong_rev B A) (ElemPlane.segCong_rev B A)

/-- AUXILIARY.  Symmetry of segment equality.  Derived from C.N. 1 and reflexivity. -/
theorem segCong_symm {A B C D : P} (h : SegCong A B C D) : SegCong C D A B :=
  ElemPlane.segCong_trans h (segCong_refl A B)

/-- AUXILIARY.  Transitivity of segment equality, in the chainable direction.  This is
C.N. 1 as Euclid applies it ("`CA` and `CB` are each equal to `AB`; thus `CA` is equal to
`CB`", Prop. 1.1). -/
theorem segCong_trans' {A B C D E F : P}
    (h₁ : SegCong A B C D) (h₂ : SegCong C D E F) : SegCong A B E F :=
  ElemPlane.segCong_trans (segCong_symm h₁) h₂

/-- AUXILIARY.  Flip the endpoints of the left segment. -/
theorem segCong_flip_left {A B C D : P} (h : SegCong A B C D) : SegCong B A C D :=
  segCong_trans' (ElemPlane.segCong_rev B A) h

/-- AUXILIARY.  Flip the endpoints of the right segment. -/
theorem segCong_flip_right {A B C D : P} (h : SegCong A B C D) : SegCong A B D C :=
  segCong_trans' h (ElemPlane.segCong_rev C D)

/-! ## The angle-congruence calculus -/

/-- AUXILIARY.  `∠ABC ≅ ∠ABC`. -/
theorem angCong_refl (A B C : P) : AngCong A B C A B C :=
  ElemPlane.angCong_trans (ElemPlane.angCong_rev C B A) (ElemPlane.angCong_rev C B A)

/-- AUXILIARY.  Symmetry of angle equality. -/
theorem angCong_symm {A B C D E F : P} (h : AngCong A B C D E F) : AngCong D E F A B C :=
  ElemPlane.angCong_trans h (angCong_refl A B C)

/-- AUXILIARY.  Transitivity of angle equality, chainable direction. -/
theorem angCong_trans' {A B C D E F G H I : P}
    (h₁ : AngCong A B C D E F) (h₂ : AngCong D E F G H I) : AngCong A B C G H I :=
  ElemPlane.angCong_trans (angCong_symm h₁) h₂

end Congruence

section Betweenness

variable {P : Type u} [ElemPlane P]

/-! ## Collinearity basics -/

/-- AUXILIARY.  `Collinear` does not care about the order of the last two points.  (Needed
from Prop. 1.5 on, where Euclid re-lists a triangle's vertices freely.) -/
theorem Collinear.perm₂₃ {A B C : P} (h : Collinear A B C) : Collinear A C B := by
  obtain ⟨l, hA, hB, hC⟩ := h
  exact ⟨l, hA, hC, hB⟩

/-! ## Betweenness basics -/

/-- AUXILIARY.  `Btw A B C → A ≠ B`. -/
theorem ne₁₂_of_btw {A B C : P} (h : Btw A B C) : A ≠ B := (ElemPlane.btw_ne h).1

/-- AUXILIARY.  `Btw A B C → B ≠ C`. -/
theorem ne₂₃_of_btw {A B C : P} (h : Btw A B C) : B ≠ C := (ElemPlane.btw_ne h).2.1

/-- AUXILIARY.  `Btw A B C → A ≠ C`. -/
theorem ne₁₃_of_btw {A B C : P} (h : Btw A B C) : A ≠ C := (ElemPlane.btw_ne h).2.2

/-- AUXILIARY.  `Btw A B C` and `Btw A C B` cannot both hold (the other face of
Hilbert II.3's uniqueness, derived from `btw_asymm` and `btw_symm`). -/
theorem not_btw_acb {A B C : P} (h : Btw A B C) : ¬ Btw A C B :=
  fun h' => ElemPlane.btw_asymm (ElemPlane.btw_symm h') (ElemPlane.btw_symm h)

/-! ## Rays -/

/-- AUXILIARY.  The defining point lies on its own ray.  (The historically load-bearing
disjunct; see `OnRay`'s doc-comment.) -/
theorem onRay_self (A B : P) : OnRay A B B := Or.inr (Or.inl rfl)

/-- AUXILIARY.  A point strictly between origin and defining point lies on the ray. -/
theorem onRay_of_btw_mid {A B X : P} (h : Btw A X B) : OnRay A B X :=
  Or.inr (Or.inr (Or.inl h))

/-- AUXILIARY.  A point strictly beyond the defining point lies on the ray. -/
theorem onRay_of_btw {A B X : P} (h : Btw A B X) : OnRay A B X :=
  Or.inr (Or.inr (Or.inr h))

end Betweenness

section CN5

variable {P : Type u} [ElemPlane P]

/-! ## C.N. 5 and the comparison lemmas, derived from `seg_asymm` -/

/-- **C.N. 5, working form ("the whole is greater than the part"), derived.**  A segment is
not less than itself: `¬ SegLt A B A B`, i.e. `AB` is not congruent to a proper part of
itself.  This is the diagonal instance of `seg_asymm`. -/
theorem cn5_not_segLt_self (A B : P) : ¬ SegLt A B A B :=
  fun ⟨_, hE, hcE⟩ => ElemPlane.seg_asymm hE hcE hE hcE

/-- **Comparison exclusivity, derived.**  `AB < CD` and `CD < AB` cannot both hold.  This
is the Block B field `seg_asymm`, restated through the definition of `SegLt`. -/
theorem segLt_asymm {A B C D : P} (h₁ : SegLt A B C D) (h₂ : SegLt C D A B) : False :=
  let ⟨_, hE, hcE⟩ := h₁
  let ⟨_, hF, hcF⟩ := h₂
  ElemPlane.seg_asymm hE hcE hF hcF

/-- **C.N. 5, congruence form, derived.**  Equal segments are not also unequal: if
`AB ≅ CD` then `AB` is not less than `CD`.  (Proof: a witness `E` for `SegLt A B C D` gives
`CD ≅ CE` with `Btw C E D` by C.N. 1, i.e. `CD` less than itself, against
`cn5_not_segLt_self`.)  This is what makes transfer *unique*: doc 08 §6.4's
"uniqueness moves from Block C to Block A/B". -/
theorem not_segLt_of_segCong {A B C D : P} (hc : SegCong A B C D) : ¬ SegLt A B C D :=
  fun ⟨E, hE, hcE⟩ =>
    cn5_not_segLt_self C D ⟨E, hE, segCong_trans' (segCong_symm hc) hcE⟩

/-- AUXILIARY.  `Btw O X Y` excludes `OX ≅ OY` — the form of C.N. 5 the ray-uniqueness
lemma consumes. -/
theorem not_segCong_of_btw {O X Y : P} (h : Btw O X Y) : ¬ SegCong O X O Y :=
  fun hc => not_segLt_of_segCong hc ⟨X, h, segCong_refl O X⟩

/-! ## C.N. 5 for angles — what is DERIVED (stage E2)

Three of the five stage-E2 angle-comparison candidates are theorems, not fields.  Two of
them (`cn5_angLt_of_interior`, `angLt_congr_left`) consume **no assumption at all** beyond
the definition of `AngLt` and the C.N. 1 calculus above; the third
(`not_angLt_of_angCong`) consumes only the diagonal field `ElemAngleCN5.cn5_ang`.  See
that class's doc-comment for the ledger and for what is deliberately left unassumed. -/

/--
**C.N. 5 for angles, CONFIGURATION form — DERIVED.**

> "And the whole [is] greater than the part."

A ray interior to an angle makes the part less than the whole: if `X` is interior to
`∠ACB` then `∠ACX < ∠ACB`.  This is the fifth stage-E2 candidate, and it costs **no
assumption**: it is definitional, exactly as `Btw C E D → SegLt C E C D` is definitional on
the segment side (`SegLt`'s doc-comment).  `AngLt A C X A C B` asks for an interior ray
naming an angle congruent to `∠ACX`, and `X` itself is one.
-/
theorem cn5_angLt_of_interior {A C B X : P} (h : InteriorAngle A C B X) :
    AngLt A C X A C B :=
  ⟨X, h, angCong_refl A C X⟩

/--
**Left substitution in `AngLt` — DERIVED.**  A congruent angle may replace the *lesser*
side of `<`: from `∠abc < ∠def` and `∠abc ≅ ∠ghi`, `∠ghi < ∠def`.  Consumes no assumption
beyond C.N. 1 for angles (the witness of `AngLt` is untouched; only the congruence at the
end of the chain is re-based).  This is Euclid's step at Prop. 1.16 — "`BAE` is equal to
`ECF`. But `ECD` is greater than `ECF`. Thus, `ACD` is greater than `BAE`."

The *right*-hand substitution is not derivable and is not assumed; see `ElemAngleCN5`.
-/
theorem angLt_congr_left {a b c d e f g h i : P}
    (hlt : AngLt a b c d e f) (hc : AngCong a b c g h i) : AngLt g h i d e f :=
  let ⟨X, hint, hx⟩ := hlt
  ⟨X, hint, angCong_trans' (angCong_symm hc) hx⟩

/--
**`AngLt`-versus-`AngCong` exclusivity — DERIVED from the diagonal.**  Equal angles are not
also unequal: `∠abc ≅ ∠def` excludes `∠abc < ∠def`.  This is the fourth stage-E2 candidate,
and it is the exact angle analogue of `not_segLt_of_segCong`, derived by the same move —
push the congruence into the witness and land on the diagonal.  It is what makes Euclid's
"but it was shown to be greater — the very thing is impossible" a formal contradiction.
-/
theorem not_angLt_of_angCong [ElemAngleCN5 P] {a b c d e f : P}
    (hc : AngCong a b c d e f) : ¬ AngLt a b c d e f :=
  fun hlt => ElemAngleCN5.cn5_ang (angLt_congr_left hlt hc)

end CN5

section Circles

variable {P : Type u} [ElemPlane P]

/-! ## Post. 3 — proved, not assumed -/

/--
**[BLOCK A] Post. 3 — a theorem, not an assumption.**

> "To draw a circle with any center and radius."

With the collapsing-compass representation (`Circle` = centre + a point passed through,
Def. 1.15), the postulate's content is the structure constructor: for any centre `A` and
any radius-segment `AB` emanating from it, the circle exists and passes through `B`.
Assuming it as a field as well would be assuming something provable, which would corrupt
the assumption count — exactly the reasoning by which the old track proved its
`ax:circle_existence` (`lean/Euclid/Basic.lean`).  Stated under Euclid's number so later
files can cite `post_3` exactly as Fitzpatrick's apparatus cites `[Post. 3]`. -/
theorem post_3 (A : P) {B : P} (h : B ≠ A) :
    ∃ K : Circle P, K.center = A ∧ K.Mem B :=
  ⟨⟨A, B, h⟩, rfl, segCong_refl A B⟩

/-- AUXILIARY.  Membership of the defining point: every circle passes through the point
that defines its radius. -/
theorem Circle.mem_through (K : Circle P) : K.Mem K.through :=
  segCong_refl K.center K.through

/-- AUXILIARY.  The centre is inside (Def. 1.15: the centre is "amongst those lying inside
the figure"). -/
theorem Circle.inside_center (K : Circle P) : K.Inside K.center := Or.inl rfl

end Circles

/-! ## Audit

Machine-checked assertions that this file introduces no axioms.  **Scope of this guard,
stated as lesson L4 requires**: this guards against `axiom` and `sorry`, *not* against class
inconsistency — `#print axioms` cannot detect an inconsistent class; the historical proof of
`False` in the sibling track reported "does not depend on any axioms".  The semantic guard
is `Elements/Model.lean`. -/

/-- info: 'Elements.post_3' does not depend on any axioms -/
#guard_msgs in
#print axioms post_3

/-- info: 'Elements.segCong_trans'' does not depend on any axioms -/
#guard_msgs in
#print axioms segCong_trans'

/-- info: 'Elements.cn5_not_segLt_self' does not depend on any axioms -/
#guard_msgs in
#print axioms cn5_not_segLt_self

/-- info: 'Elements.not_segLt_of_segCong' does not depend on any axioms -/
#guard_msgs in
#print axioms not_segLt_of_segCong

/-- info: 'Elements.cn5_angLt_of_interior' does not depend on any axioms -/
#guard_msgs in
#print axioms cn5_angLt_of_interior

/-- info: 'Elements.not_angLt_of_angCong' does not depend on any axioms -/
#guard_msgs in
#print axioms not_angLt_of_angCong

end Elements
