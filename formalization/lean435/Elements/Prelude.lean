/-
The *Elements* track.  Foundation stage E0.
-/

module


@[expose] public section

/-!
# Prelude — the entire classical-logic toolkit of this development

This package imports **nothing**: no Mathlib, no Batteries, no `aesop`.  Everything below
this line is built on Lean 4 core alone.  The reason is auditability: the point of the
project is that an independent reader can check that our theorems consume *exactly* Euclid's
stated assumptions plus a short, explicitly listed set of additions.  An `import Mathlib`
would silently bring in `Real`, a complete ordered field, and Mathlib's own
`EuclideanGeometry`, after which that check is no longer possible by inspection.

This file supplies the only general-purpose conveniences the development uses: classical
`byContra` (plus the `by_contra` tactic macro built on it) and `Ne.symm'`.  It is
deliberately tiny.  **Do not grow it into a mini-Mathlib**: every addition here is an
addition to the trusted surface an auditor has to read.

Nothing in this file is an axiom.  Everything is proved from Lean core, whose own axioms are
`propext`, `Classical.choice` and `Quot.sound`; `#print axioms` on any declaration of this
project will list at most those three and never a project-local `axiom`.

(This file is the `lean/Euclid/Prelude.lean` of the existing track, carried over per
`workflow/08-foundation-design.md` §4.3, with only the namespace changed.)
-/

namespace Elements

universe u

/-! ## Classical logic

Lean core is constructive; Euclid's proofs are not (I.6, I.7, I.19, I.25, I.26 and the whole
parallel-postulate material argue by contradiction, and this stage's plane-separation
toolkit argues by dichotomy of "same side or separated").  We work classically throughout,
from `Classical.byContradiction`, which core provides. -/

/-- Proof by contradiction.  This is `Classical.byContradiction`, renamed so that the tactic
below reads the way Euclid's proofs read ("For, if not, ..."). -/
theorem byContra {p : Prop} (h : ¬p → False) : p :=
  Classical.byContradiction h

/-! ## The `by_contra` tactic

Batteries provides `by_contra`; we do not import Batteries, so here it is.  The macro is
three tokens long and expands to `Classical.byContradiction` followed by `intro`, so there
is nothing hidden in it. -/

/-- `by_contra h` replaces a goal `p` by `False`, adding `h : ¬p` to the context. -/
macro "by_contra " h:ident : tactic =>
  `(tactic| (refine Elements.byContra ?_; intro $h:ident))

/-- `by_contra` with an anonymous hypothesis name. -/
macro "by_contra" : tactic =>
  `(tactic| (refine Elements.byContra ?_; intro))

/-! ## Equality glue -/

/-- `a ≠ b` is symmetric.  Used whenever Euclid says "since `A` and `B` are distinct". -/
theorem Ne.symm' {α : Sort u} {a b : α} (h : a ≠ b) : b ≠ a :=
  fun hb => h hb.symm

end Elements
