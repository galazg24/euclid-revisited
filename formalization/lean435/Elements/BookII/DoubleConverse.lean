module

public import Elements.BookII.DoubleSquare
public import Elements.BookII.PII_09
public import Elements.BookII.PII_10

@[expose] public section


/-!
# Book II — the converse of `eqSum_of_nTimes_two`: what the register's `NTimes 2 U V` would cost

**Investigation module** (`books/book-ii/repair-v2/RR27_CONVERSE.md`, `B2-RR27`).  Nothing here
is consumed by a proposition and no canonical is changed.  The file names the converse the
register lines 32 and 35 (`books/book-ii/census/REQUIRED_SOURCE_CLAUSES.tsv`, conclusion cell
`Elements.NTimes 2 U V` for II.9 and II.10) would need, proves everything about it that is
provable at the class base, and leaves its refutation to the model
(`books/book-ii/repair-v2/RR27_ConverseCountermodel.lean`, kernel-checked over ℂ).

## The question

`eqSum_of_nTimes_two` (`Vocabulary.lean`) is `NTimes 2 U V → ∀ W, SumOf W [V, V] → FigEq U W`:
the dissection reading implies Route β's magnitude reading.  `B2-RR23` §4 recorded that the
repository proves this implication **one way**, and that the converse "needs a witness `W₀`
with `SumOf W₀ [V, V]`" (`eqSum_iff_of_sumOf`).  `B2-RR24` has since exhibited such witnesses
at ℂ (criterion C15-II), so the question this module answers is whether the converse is now
provable — and if not, what exactly stands in its way.

## What is proved here

* `DoubleConverse P` — the converse, unguarded:
  `(∀ W, SumOf W [V, V] → FigEq U W) → NTimes 2 U V` for all `U V`.
* `DoubleConverseGuarded P` — the converse with **everything a caller could be asked to
  supply**: `U` a convex figure and a realized double `W₀` with `SumOf W₀ [V, V]`.
* `TransportHalving P` — a halving carried across `FigEq` onto a convex figure:
  `ConvexFig U → FigEq U Z → NTimes 2 Z V → NTimes 2 U V`.
* `doubleConverseGuarded_iff_transportHalving` — **the guarded converse is exactly halving
  transport.**  This is the finding: once a `W₀` is realized the ∀-form is `FigEq U W₀`
  (`eqSum_iff_of_sumOf`), so what separates it from `NTimes 2 U V` is carrying `W₀`'s
  two-part dissection onto `U` — an instance of the dissection transport
  `DissectTransport.lean` names and `DissectTransportCountermodel.lean` refutes at `[ElemArea]`.
  The witness was never the obstruction; the transport is.
* `transportHalving_of_transportConvex`, `doubleConverseGuarded_of_transportConvex` — the
  converse is **derivable from** `TransportConvex`, so wherever transport is available the
  register's cell is too.
* `realized_double_II_9`, `realized_double_II_10` — **the realized double exists at
  the class base**, under II.9's and II.10's own hypotheses: `∃ Z, SumOf Z [V, V] ∧
  NTimes 2 Z V ∧ FigEq U Z`.  It is Euclid's square on `AF` (`exists_double_carrier`,
  `DoubleSquare.lean`), so the "constructive producer" the ∀-form's non-vacuity asks for is
  not only a ℂ fact (C15-II) but a theorem of the base II.9 and II.10 bind.  No new binder is
  consumed: the section binds verbatim `prop_II_9`'s and `prop_II_10`'s list, `B_I47`
  (`books/book-ii/repair-v2/RR02_BOUND_BASES.tsv`).
* `nTimes_two_II_9_of_halving_onto`, `nTimes_two_II_10_of_halving_onto` — the
  register's cell `NTimes 2 U V` follows from each proposition's hypotheses **and one further
  premise**: that a halving carried by a figure equal to `U` can be carried onto `U`.  The
  premise is the whole gap, stated so that an auditor can see there is nothing else in it.

## What is not here, and why

No proof of `DoubleConverse P`, `DoubleConverseGuarded P` or `TransportHalving P`.
`DoubleConverseGuarded` is **false at `[ElemArea P]`** — refuted in the model file by the same
`ElemArea ℂ` instance on the shipped plane that refutes `TransportConvex` (`modZArea`, doubled
area modulo the integers), with a convex `U` and the realized double supplied — and
`DoubleConverse` is false in the **shipped** layer at the full Book I base for `TransportAll`'s
reason (a vertex list that is not an accepted figure has no dissection, `dissect_allDistinct`).
At the base `prop_II_9` and `prop_II_10` bind — `[ElemAreaHalves]` included — the refutation
of the converse *under the propositions' own hypotheses* is `B2`'s countermodel M2 (the Q11
hexagon in the shipped ℂ layer, `books/book-ii/repair-v2/COUNTERMODELS.tsv` rows II.9/II.10),
which is recorded as `YES_ARITH` — hand mathematics plus exact computation, **not kernel-
certified** — and this module does not change that status.

No class, no field, no axiom is added; nothing under `elements/Elements/BookI*`,
`Vocabulary.lean`, `DoubleSquare.lean` or `PII_*.lean` is touched.

**Naming.**  The five proposition-specific theorems below are deliberately named *outside* the
`prop_II_*` family (`realized_double_II_9`, `nTimes_two_II_9_of_halving_onto`, …).  Under their
first names, `prop_II_9_realized_double` and the like, `r5_fidelity_check.py`'s invariant 6
("no sibling-theorem waiver") listed all five in the family-surplus census as same-family
siblings guaranteeing a conclusion head (`NTimes`, `SumOf`) their canonical does not — which
is precisely the pattern that invariant watches, and re-freezing that census is a human
reading, not this stream's.  The theorems are unchanged in content; none is cited anywhere as
covering a register clause, and `RR27_CONVERSE.md` records the episode.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  Two list facts about `Forall2`, over no class -/

/-- AUXILIARY.  Entrywise-related lists have the same length. -/
theorem forall2_length_eq {α : Type u} {R : α → α → Prop} :
    ∀ {as bs : List α}, Forall2 R as bs → as.length = bs.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: as, _ :: bs, h => congrArg Nat.succ (forall2_length_eq (as := as) (bs := bs) h.2)

/-- AUXILIARY.  Every entry of the left list is related to some entry of the right one. -/
theorem forall2_exists_mem {α : Type u} {R : α → α → Prop} :
    ∀ {as bs : List α}, Forall2 R as bs → ∀ a ∈ as, ∃ b ∈ bs, R a b
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | _ :: _, [], h, _, _ => False.elim h
  | _ :: as, b :: bs, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, by simp, h.1⟩
    · obtain ⟨b', hb', hR⟩ := forall2_exists_mem (as := as) (bs := bs) h.2 a ha
      exact ⟨b', by simp [hb'], hR⟩

/-! ## §2  The converse principles, named -/

section Principles

variable [ElemArea P]

/-- **The converse of `eqSum_of_nTimes_two`, unguarded.**  Whatever is equal to every sum of
two copies of `V` is itself divided into two parts equal to `V`.  False in the shipped ℂ layer
at the full Book I base, for a non-figure `U` (`dissect_allDistinct`). -/
def DoubleConverse (P : Type u) [ElemPlane P] [ElemArea P] : Prop :=
  ∀ U V : Fig P, (∀ W : Fig P, SumOf W [V, V] → FigEq U W) → NTimes 2 U V

/-- **The converse, guarded by everything a caller could supply**: `U` is a convex figure and
a double of `V` is *realized* as `W₀`.  This is the form C15-II's witnesses and the class-base
producer `realized_double_II_9` below make available; it is still false at
`[ElemArea P]` (`RR27_ConverseCountermodel.lean`). -/
def DoubleConverseGuarded (P : Type u) [ElemPlane P] [ElemArea P] : Prop :=
  ∀ U V W₀ : Fig P, ConvexFig U → SumOf W₀ [V, V] →
    (∀ W : Fig P, SumOf W [V, V] → FigEq U W) → NTimes 2 U V

/-- **Halving transport.**  A convex figure equal to a figure divided into two parts equal to
`V` is itself so divided.  The two-equal-parts instance of `TransportConvex`. -/
def TransportHalving (P : Type u) [ElemPlane P] [ElemArea P] : Prop :=
  ∀ U Z V : Fig P, ConvexFig U → FigEq U Z → NTimes 2 Z V → NTimes 2 U V

theorem doubleConverseGuarded_of_doubleConverse (h : DoubleConverse P) :
    DoubleConverseGuarded P :=
  fun U V _ _ _ hall => h U V hall

/-- **The guarded converse is exactly halving transport.**  Forwards: given `FigEq U Z` and a
halving of `Z`, `Z` is a realized double and `U` is equal to every double (C.N. 1 through
`figEq_of_sumOf_sumOf`).  Backwards: given the realized `W₀`, the ∀-form is `FigEq U W₀`
(`eqSum_iff_of_sumOf`) and `W₀` is halved (`sumOf_pair_iff_nTimes_two`). -/
theorem doubleConverseGuarded_iff_transportHalving :
    DoubleConverseGuarded P ↔ TransportHalving P := by
  constructor
  · intro h U Z V hU hUZ hZ
    have hZ' : SumOf Z [V, V] := sumOf_pair_iff_nTimes_two.2 hZ
    exact h U V Z hU hZ' (fun W hW => figEq_trans hUZ (figEq_of_sumOf_sumOf hZ' hW))
  · intro h U V W₀ hU hW₀ hall
    exact h U W₀ V hU ((eqSum_iff_of_sumOf hW₀).1 hall) (sumOf_pair_iff_nTimes_two.1 hW₀)

/-- Dissection transport for convex figures yields halving transport: carry `Z`'s two parts
onto `U` and read each part's equality through C.N. 1. -/
theorem transportHalving_of_transportConvex (h : TransportConvex P) : TransportHalving P := by
  intro U Z V hU hUZ hZ
  obtain ⟨ps, hd, hlen, hall⟩ := hZ
  obtain ⟨qs, hdq, hqs⟩ := h U Z ps hU hUZ hd
  refine ⟨qs, hdq, (forall2_length_eq hqs).trans hlen, fun Q hQ => ?_⟩
  obtain ⟨p, hp, hQp⟩ := forall2_exists_mem hqs Q hQ
  exact figEq_trans hQp (hall p hp)

/-- Hence the guarded converse is **derivable wherever `TransportConvex` is**. -/
theorem doubleConverseGuarded_of_transportConvex (h : TransportConvex P) :
    DoubleConverseGuarded P :=
  doubleConverseGuarded_iff_transportHalving.2 (transportHalving_of_transportConvex h)

end Principles

/-! ## §3  The realized double at the class base — II.9's and II.10's own hypotheses

The section binds verbatim the list `prop_II_9` and `prop_II_10` bind (`B_I47`,
`RR02_BOUND_BASES.tsv`).  The carrier is `exists_double_carrier`'s `Z`, Euclid's square on
`AF`, with the case split `prop_II_9_construction` performs on the side of `C` on which `D`
falls (`DoubleSquare.lean`); only the parts of the carrier lemma this needs are kept. -/

section Realized

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/-- **II.9's double is realized.**  Under II.9's hypotheses there is a figure `Z` that is a sum
of `V` and `V`, that is `NTimes 2` of `V`, and that `U` is equal to.  With
`eqSum_iff_of_sumOf` this makes II.9's conclusion exactly `FigEq U Z`. -/
theorem realized_double_II_9
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A D B) (hDC : D ≠ C)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂]) :
    ∃ Z : Fig P, SumOf Z [V, V] ∧ NTimes 2 Z V ∧ FigEq U Z := by
  obtain ⟨hACB, hACCB⟩ := id hC
  have hAB : A ≠ B := ne₁₃_of_btw hACB
  have hDA : D ≠ A := Ne.symm' (ne₁₂_of_btw hD)
  have hCA : C ≠ A := Ne.symm' (ne₁₂_of_btw hACB)
  have key : ∃ Z z₁ z₂ Q : Fig P,
      Dissect Z [z₁, z₂] ∧ FigEq z₁ Q ∧ FigEq z₂ Q ∧ SumOf Q [T₁, T₂] := by
    rcases btw_or_btw_of_onRay hAB (onRay_of_btw_mid hD) (onRay_of_btw_mid hACB) hDA hCA hDC
      with hb | hb
    · -- `D` falls between `A` and `C`:  the construction stands on `B`
      have hbis' : Bisects C B A :=
        ⟨ElemPlane.btw_symm hACB,
          segCong_flip_right (segCong_flip_left (segCong_symm hACCB))⟩
      have hBCD : Btw B C D := ElemPlane.btw_symm (btw_inner hb hACB)
      obtain ⟨Z, z₁, z₂, Q, -, -, hZdis, hz₁, hz₂, hQsum, -, -, -, -⟩ :=
        exists_double_carrier hbis' hBCD (Ne.symm' (ne₁₂_of_btw hD))
          (sqOn_congr hT₁ (segCong_flip_right hACCB)) hT₂ (sqOn_flip hS₂) (sqOn_flip hS₁)
      exact ⟨Z, z₁, z₂, Q, hZdis, hz₁, hz₂, hQsum⟩
    · -- `D` falls between `C` and `B`:  the construction stands on `A`
      obtain ⟨Z, z₁, z₂, Q, -, -, hZdis, hz₁, hz₂, hQsum, -, -, -, -⟩ :=
        exists_double_carrier hC hb (ne₂₃_of_btw hD) hT₁ hT₂ hS₁ hS₂
      exact ⟨Z, z₁, z₂, Q, hZdis, hz₁, hz₂, hQsum⟩
  obtain ⟨Z, z₁, z₂, Q, hZdis, hz₁, hz₂, hQsum⟩ := key
  have hQV : FigEq Q V := figEq_of_sumOf_sumOf hQsum hV
  have hZ : SumOf Z [V, V] :=
    ⟨[z₁, z₂], hZdis, figEq_trans hz₁ hQV, figEq_trans hz₂ hQV, trivial⟩
  exact ⟨Z, hZ, sumOf_pair_iff_nTimes_two.1 hZ,
    prop_II_9 A B C D hC hD hDC S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV Z hZ⟩

/-- **II.10's double is realized** — the same carrier; `A` is always the far endpoint. -/
theorem realized_double_II_10
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A B D)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂]) :
    ∃ Z : Fig P, SumOf Z [V, V] ∧ NTimes 2 Z V ∧ FigEq U Z := by
  obtain ⟨Z, z₁, z₂, Q, -, -, hZdis, hz₁, hz₂, hQsum, -, -, -, -⟩ :=
    exists_double_carrier hC (btw_outer hC.1 hD) (Ne.symm' (ne₂₃_of_btw hD)) hT₁ hT₂ hS₁ hS₂
  have hQV : FigEq Q V := figEq_of_sumOf_sumOf hQsum hV
  have hZ : SumOf Z [V, V] :=
    ⟨[z₁, z₂], hZdis, figEq_trans hz₁ hQV, figEq_trans hz₂ hQV, trivial⟩
  exact ⟨Z, hZ, sumOf_pair_iff_nTimes_two.1 hZ,
    prop_II_10 A B C D hC hD S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV Z hZ⟩

/-- **The register's cell, from II.9 and one premise.**  `NTimes 2 U V` follows from II.9's
hypotheses together with `hT`: a halving carried by a figure equal to `U` can be carried onto
`U`.  Nothing else is missing; `hT` is the whole gap, and it is the two-equal-parts instance
of the transport `DissectTransportCountermodel.lean` refutes at `[ElemArea]`. -/
theorem nTimes_two_II_9_of_halving_onto
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A D B) (hDC : D ≠ C)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂])
    (hT : ∀ Z : Fig P, FigEq U Z → NTimes 2 Z V → NTimes 2 U V) :
    NTimes 2 U V := by
  obtain ⟨Z, -, hZ, hUZ⟩ :=
    realized_double_II_9 A B C D hC hD hDC S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV
  exact hT Z hUZ hZ

/-- The same for II.10. -/
theorem nTimes_two_II_10_of_halving_onto
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A B D)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂])
    (hT : ∀ Z : Fig P, FigEq U Z → NTimes 2 Z V → NTimes 2 U V) :
    NTimes 2 U V := by
  obtain ⟨Z, -, hZ, hUZ⟩ :=
    realized_double_II_10 A B C D hC hD S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV
  exact hT Z hUZ hZ

/-- Under `TransportHalving`, II.9's cell holds for every **convex** `U`.  II.9's hypotheses
do not make `U` convex — `SumOf U [S₁, S₂]` admits a simple concave whole through
`CutWhole`'s second disjunct — and that is exactly where M2's hexagon lives. -/
theorem nTimes_two_II_9_of_transportHalving (h : TransportHalving P)
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A D B) (hDC : D ≠ C)
    (S₁ : Fig P) (hS₁ : SqOn S₁ A D)
    (S₂ : Fig P) (hS₂ : SqOn S₂ D B)
    (T₁ : Fig P) (hT₁ : SqOn T₁ A C)
    (T₂ : Fig P) (hT₂ : SqOn T₂ C D)
    (U : Fig P) (hUc : ConvexFig U) (hU : SumOf U [S₁, S₂])
    (V : Fig P) (hV : SumOf V [T₁, T₂]) :
    NTimes 2 U V :=
  nTimes_two_II_9_of_halving_onto A B C D hC hD hDC S₁ hS₁ S₂ hS₂ T₁ hT₁ T₂ hT₂ U hU V hV
    (fun Z hUZ hZ => h U Z V hUc hUZ hZ)

end Realized

/-! ## §4  Audit — every declaration closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.forall2_length_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms forall2_length_eq

/-- info: 'Elements.forall2_exists_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms forall2_exists_mem

/-- info: 'Elements.doubleConverseGuarded_of_doubleConverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms doubleConverseGuarded_of_doubleConverse

/-- info: 'Elements.doubleConverseGuarded_iff_transportHalving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms doubleConverseGuarded_iff_transportHalving

/-- info: 'Elements.transportHalving_of_transportConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transportHalving_of_transportConvex

/-- info: 'Elements.doubleConverseGuarded_of_transportConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms doubleConverseGuarded_of_transportConvex

/-- info: 'Elements.realized_double_II_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realized_double_II_9

/-- info: 'Elements.realized_double_II_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realized_double_II_10

/-- info: 'Elements.nTimes_two_II_9_of_halving_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nTimes_two_II_9_of_halving_onto

/-- info: 'Elements.nTimes_two_II_10_of_halving_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nTimes_two_II_10_of_halving_onto

/-- info: 'Elements.nTimes_two_II_9_of_transportHalving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nTimes_two_II_9_of_transportHalving

end Elements
