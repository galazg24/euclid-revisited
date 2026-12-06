module

public import Elements.BookI_30
public import Elements.BookI_21_24_25
public import Elements.BookI_Equidist

@[expose] public section


/-!
# Angle trichotomy: the two named hypotheses, and the half-plane ray-ordering lemma

Two named hypotheses of Book I — `AngTrichotomyHyp` (`Elements/BookI_27_29.lean`) and
`AngTotalityHyp` (`Elements/BookI_21_24_25.lean`) — were introduced independently, by two
different propositions, with two different justifications.  They are **the same statement**,
up to the re-association of a three-way `Or`.  §1 proves that outright, so the ledger can
carry one debt instead of two.

§2 proves the lemma both files' headers name as the missing piece: a **half-plane
ray-ordering lemma**, which `Elements/Order.lean` does not have.  Given a line `g` through
`a` and `b`, a point `c` off `g`, and a point `G` on `c`'s side of `g`, the ray `b→G` is
either the ray `b→c` itself, or strictly inside the angle `∠abc`, or strictly outside it
(i.e. `c` is inside `∠abG`).  This is the ordering of the rays of a half-plane by the angle
they make with its edge — Hilbert's III.4 comparison machinery, in the one form the
trichotomy argument consumes.

Nothing here is metric.
-/

namespace Elements

universe u

/-! ## §1  The two hypotheses are one -/

section Equivalence

variable {P : Type u} [ElemPlane P]

/-- **`AngTotalityHyp` follows from `AngTrichotomyHyp`** — the two named hypotheses differ
only by the re-association of a three-way disjunction. -/
theorem angTotalityHyp_of_angTrichotomyHyp (h : AngTrichotomyHyp P) : AngTotalityHyp P := by
  intro a b c d e f h₁ h₂
  rcases h h₁ h₂ with hc | hlt | hgt
  · exact Or.inr (Or.inl hc)
  · exact Or.inl hlt
  · exact Or.inr (Or.inr hgt)

/-- **`AngTrichotomyHyp` follows from `AngTotalityHyp`** — the converse re-association. -/
theorem angTrichotomyHyp_of_angTotalityHyp (h : AngTotalityHyp P) : AngTrichotomyHyp P := by
  intro a b c d e f h₁ h₂
  rcases h h₁ h₂ with hlt | hc | hgt
  · exact Or.inr (Or.inl hlt)
  · exact Or.inl hc
  · exact Or.inr (Or.inr hgt)

end Equivalence

/-! ## §2  The trichotomy itself lives upstream

`ray_trichotomy`, `prop_I_23_two_sided` and the trichotomy proof now live in
`Elements/BookI_AngTri0.lean`, above Props. 1.25/1.29/1.30/1.32-1.34 in the import graph, so
that those propositions can discharge the hypothesis rather than assume it.  What remains
here is the named-hypothesis wrapper, kept for continuity.
-/

section Wrapper

variable {P : Type u} [ElemPlane P]

/-- **Angle trichotomy — PROVED.**  The named-hypothesis form of `angTrichotomy_raw`
(`Elements/BookI_AngTri0.lean`), which is the same statement with the abbreviation unfolded.
Since V6/WS-B1–B2 it consumes the classes only: `sss` (Prop. 1.8) and `tri` (Prop. 1.20)
are discharged in place (`sssHyp_neutral`, `triIneqHyp_order`); the name records the
historical assumption set. -/
theorem angTrichotomyHyp_of_sss_tri [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] : AngTrichotomyHyp P :=
  angTrichotomy_raw

end Wrapper

/-- info: 'Elements.angTrichotomyHyp_of_sss_tri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angTrichotomyHyp_of_sss_tri

/-- info: 'Elements.angTotalityHyp_of_angTrichotomyHyp' does not depend on any axioms -/
#guard_msgs in
#print axioms angTotalityHyp_of_angTrichotomyHyp

/-- info: 'Elements.angTrichotomyHyp_of_angTotalityHyp' does not depend on any axioms -/
#guard_msgs in
#print axioms angTrichotomyHyp_of_angTotalityHyp

end Elements
