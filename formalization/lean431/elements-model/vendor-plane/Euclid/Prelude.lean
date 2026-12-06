/-
VENDORED — FROZEN COPY.  DO NOT EDIT IN PLACE.

Source        : lean/Euclid/Prelude.lean   (in this repository)
Taken at      : commit 5bbcab7949a463e84dca42579c475a8ce4a1a732
Vendored on   : 2026-08-04

This is a verbatim snapshot of the file named above.  The only difference from the
source is this header; not one character of any declaration, statement or proof was
changed.  It exists so that the package `elements-model` (track 2) builds with no
reference whatever to track 1 — see `elements-model/VENDORED.md`.

DO NOT PATCH THIS FILE.  If the source changes and the change is wanted here, the file
is RE-VENDORED (recopied wholesale, header regenerated with the new commit), never
edited in place.  A local edit silently forks the snapshot from its source and makes
this header a lie.
-/

/-
Copyright (c) 2026. Euclid formalization project.
-/

/-!
# Prelude — the entire classical-logic toolkit of this development

This development imports **nothing**: no Mathlib, no Batteries, no `aesop`.  Everything below
this line is built on Lean 4 core alone.  The reason is auditability: the point of the project
is that an independent reader can check that our theorems consume *exactly* the axioms of the
book plus a short, explicitly listed set of additions.  An `import Mathlib` would silently
bring in `Real`, a complete ordered field, and Mathlib's own `EuclideanGeometry`, after which
that check is no longer possible by inspection.

The price is that a handful of conveniences everybody expects (`by_contra`, `push_neg`,
`linarith`, `ring`) do not exist.  This file supplies the ones this development actually
uses: classical `byContra` (plus the `by_contra` tactic macro built on it) and `Ne.symm'`.  It
is deliberately tiny.  **Do not grow it into a mini-Mathlib**: every addition here is an
addition to the trusted surface an auditor has to read.

Nothing in this file is an axiom.  Everything is proved from Lean core, whose own axioms are
`propext`, `Classical.choice` and `Quot.sound`; `#print axioms` on any declaration of this
project will list at most those three and never a project-local `axiom`.
-/
-- FIX-FINAL-5: the docstring above claimed to "supply the *only* ones this development actually
-- needs" while 5 of the file's 8 declarations (`em`, `not_not`, `not_imp`, `or_resolve_left`,
-- `or_resolve_right`) had zero consumers anywhere in the project (verified: `grep -rn` for each
-- name outside this file returns nothing). In the one file whose own stated rule is that every
-- declaration is trusted surface an auditor must read, an unused declaration plus a false
-- "only ones needed" claim is exactly the defect this file exists to prevent. Deleted the five
-- below and reworded the docstring's claim above to describe what actually remains
-- (`byContra`/`by_contra`/`Ne.symm'`).

namespace Euclid

universe u

/-! ## Classical logic

Lean core is constructive; Euclid's proofs are not (`prop:exterior_angle_greater`,
`prop:two_circles_meet_at_most_twice`, `thm:equal_base_angles_isosceles` and the whole of the
parallel-postulate material argue by contradiction and by trichotomy of magnitudes).  We work
classically throughout, from `Classical.byContradiction`, which core provides. -/

/-- Proof by contradiction.  This is `Classical.byContradiction`, renamed so that the tactic
below reads the way the book's proofs read ("Suppose, for contradiction, that ..."). -/
theorem byContra {p : Prop} (h : ¬p → False) : p :=
  Classical.byContradiction h

-- FIX-FINAL-5: deleted `not_not`, `em`, `or_resolve_left`, `or_resolve_right`, `not_imp` —
-- all had zero consumers anywhere in the project (checked by `grep -rn '\bNAME\b' Euclid/`
-- for each, outside this file: no hits). This is the file whose own design rule (DESIGN.md §1)
-- is that every addition is trusted surface an auditor has to read; an unused declaration here
-- is pure liability. If a later stage genuinely needs one of these back, re-derive it in one
-- line from `byContra`/`Classical.em`/`Or.elim`, same as before.

/-! ## The `by_contra` tactic

Batteries provides `by_contra`; we do not import Batteries, so here it is.  The macro is three
tokens long and expands to `Classical.byContradiction` followed by `intro`, so there is nothing
hidden in it. -/

/-- `by_contra h` replaces a goal `p` by `False`, adding `h : ¬p` to the context. -/
macro "by_contra " h:ident : tactic =>
  `(tactic| (refine Euclid.byContra ?_; intro $h:ident))

/-- `by_contra` with an anonymous hypothesis name. -/
macro "by_contra" : tactic =>
  `(tactic| (refine Euclid.byContra ?_; intro))

/-! ## Equality glue

The book restates equalities of lengths and angles constantly ("also ist ...").  `Eq.trans`,
`Eq.symm` and `rw` from core cover all of it; no further glue is needed. -/

/-- `a ≠ b` is symmetric.  Used whenever the book says "since `A` and `B` are distinct". -/
theorem Ne.symm' {α : Sort u} {a b : α} (h : a ≠ b) : b ≠ a :=
  fun hb => h hb.symm

end Euclid
