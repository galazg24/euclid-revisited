module

public import Elements.BookI_39_41

@[expose] public section


/-!
# Book I, Propositions 1.36 and 1.38 — the equal-base forms

Stage E21.

* **Prop. 1.36** — parallelograms on *equal* bases and between the same parallels are equal.
  Proved.  At V6 (work stream WS-A1) Euclid's joining figure `EBCH` was replaced by a
  parallelogram the development can *construct* on the second base, and Prop. 1.35, now
  general, is applied twice — once on each of the two bases, exactly as Euclid applies it.
  All four `Btw` premises and the `Sep` that Prop. 1.33 needed are gone.
* **Prop. 1.38** — triangles on *equal* bases and between the same parallels are equal.
  Proved, as a line-for-line port of `prop_I_37` with Prop. 1.36 in place of Prop. 1.35; at
  V6 it constructs its two completions and carries no positional premise, which is what
  discharges `ApexHyp` for Props. 1.39 and 1.40.
* **Props. 1.39, 1.40** — the converses — were **proved at stage E24**: `prop_I_40`
  and `prop_I_39` (`Elements/BookI_39_40.lean`), then from the named hypothesis
  `ApexHyp`, which V6 discharges (`apexHyp_neutral`, same file).  They are not in *this*
  file, which is stage E21.  §4 below restates the E21 obstacle;
  see the boxed correction there for why both halves of it lapsed.  What *is* proved here is
  their common closing step, "the greater to the lesser, which is impossible" (§3), in
  `not_figEq_tri_of_btw_apex` (below in this file).  That was described as "the first proposition-level
  consumer of `ElemAreaCN5` on this track"; the qualifier is doing real work and the claim is
  not mechanically checkable — `not_figLt_self` and `figEq_not_figLt` (`Elements/Area.lean`)
  and `length_figEq_refutes_cn5` (`Elements/BookI_46_48.lean`) all carry `[ElemAreaCN5 P]`
  earlier in import order, and
  `not_figEq_tri_of_btw_apex` is itself a lemma rather than a numbered proposition.

Euclid is cited by number against `vendor/fitzpatrick/Book01`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ############################################################################
    # §1  Proposition 1.36
    ############################################################################ -/

section ThirtySix

/-- AUXILIARY.  **The half of Prop. 1.36 that is two applications of Prop. 1.35.**  Given a
parallelogram `AFGD` standing on the second base `FG` and having the *first* parallelogram's
upper side `AD` for its own upper side (`A` next to `F`, `D` next to `G`), Prop. 1.35 applied
on the base `AD` and again on the base `FG` identifies `ABCD` with `EFGH`.  `prop_I_36`
below constructs the parallelogram this takes and is the numbered proposition. -/
private theorem prop_I_36_aux [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P]
    {g m k₁ l₁ k₂ l₂ p q : Line P} {A B C D E F G H : P}
    (hpar : Parallel g m) (hpar₁ : Parallel k₁ l₁) (hpar₂ : Parallel k₂ l₂)
    (hpq : Parallel p q)
    (hAg : On A g) (hDg : On D g) (hEg : On E g) (hHg : On H g)
    (hBm : On B m) (hCm : On C m) (hFm : On F m) (hGm : On G m)
    (hDk₁ : On D k₁) (hCk₁ : On C k₁) (hAl₁ : On A l₁) (hBl₁ : On B l₁)
    (hEk₂ : On E k₂) (hFk₂ : On F k₂) (hHl₂ : On H l₂) (hGl₂ : On G l₂)
    (hAp : On A p) (hFp : On F p) (hDq : On D q) (hGq : On G q) :
    FigEq ([A, B, C, D] : Fig P) [E, F, G, H] := by
  -- `AFGD` and `EFGH` stand on the base `FG` between the same parallels  [Prop. 1.35]
  have h₁ : FigEq ([A, F, G, D] : Fig P) [E, F, G, H] :=
    prop_I_35 hpar (parallel_symm hpq) hpar₂ hAg hDg hEg hHg hFm hGm
      hDq hGq hAp hFp hFk₂ hEk₂ hGl₂ hHl₂
  -- `ABCD` and `AFGD` stand on the base `AD`, between the same parallels read the other
  -- way round  [Prop. 1.35 again]
  have h₂ : FigEq ([B, A, D, C] : Fig P) [F, A, D, G] :=
    prop_I_35 (parallel_symm hpar) hpar₁ hpq hBm hCm hFm hGm hAg hDg
      hCk₁ hDk₁ hBl₁ hAl₁ hAp hFp hDq hGq
  refine figEq_trans (figEq_trans (figEq_reverse ([A, B, C, D] : Fig P))
    (figEq_rot ⟨[D, C], [B, A], rfl, rfl⟩)) (figEq_trans h₂ (figEq_trans ?_ h₁))
  exact figEq_symm (figEq_trans (figEq_reverse ([A, F, G, D] : Fig P))
    (figEq_rot ⟨[D, G], [F, A], rfl, rfl⟩))

/--
**Proposition 1.36.**

> Parallelograms on equal bases and between the same parallels are equal.

The two parallelograms are `ABCD`, on the base `BC`, and `EFGH`, on the base `FG`; `A`, `D`,
`E`, `H` stand on the line `g` and `B`, `C`, `F`, `G` on the parallel `m`.  `k₁ = DC` is
parallel to `l₁ = AB`, and `k₂ = EF` is parallel to `l₂ = HG`.  The bases are equal:
`SegCong B C F G`.  **That is the whole hypothesis.**

**NO POSITIONAL PREMISE, AND NO JOINING FIGURE (V6, work stream WS-A1).**  Until V6 this
theorem read five things off Euclid's diagram: the orders `Btw A D E`, `Btw A E H` on `g`
and `Btw B C F`, `Btw B F G` on `m`, and the separation `Sep i E C` that Prop. 1.33 needs to
know which way round the joining figure `EBCH` closes.  The last of these was the honest
name for the one genuinely unavailable fact — **the two bases need not run the same way
round** — and it is what made the diagram data unremovable.

The general `prop_I_35` removes all five at once, and the joining figure with them.  Instead
of building a parallelogram on `BC` out of `E` and `H`, complete `A` against the *other*
base `FG` [`exists_parallel_completion`]: that gives a parallelogram `AFGA'` whose upper side
`AA'` is equal to `FG` [Prop. 1.34], hence to `AD` [C.N. 1].  Two points of `g` at equal
distances from `A` leave exactly two possibilities [line trichotomy and C.N. 5]:

* `D = A'`, and then `AFGD` is a parallelogram whose upper side is the very segment `AD`;
* `Btw D A A'`, and then completing `D` instead of `A` gives `DFGA` — the same conclusion
  read the other way round, `parallelogram_pair_order` (`Elements/BookI_35_order.lean`)
  identifying the second completion with `A` by ray uniqueness.

Either way one parallelogram stands on `FG` with upper side `AD`, and Prop. 1.35 is applied
twice to it: once on the base `AD`, against `ABCD`, and once on the base `FG`, against
`EFGH`.  So `ABCD` is equal to `EFGH` [C.N. 1].  This *is* Euclid's argument — "for the same
reason read on the other base" — with his `EBCH` replaced by a parallelogram the development
can construct rather than assume.

Carries `[ElemParallel P]` through Prop. 1.29 (via Props. 1.30, 1.34, 1.35).  No new
dissection and no new producer: everything comes through `prop_I_35`.
-/
theorem prop_I_36 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P]
    {g m k₁ l₁ k₂ l₂ : Line P} {A B C D E F G H : P}
    (hpar : Parallel g m) (hpar₁ : Parallel k₁ l₁) (hpar₂ : Parallel k₂ l₂)
    (hAg : On A g) (hDg : On D g) (hEg : On E g) (hHg : On H g)
    (hBm : On B m) (hCm : On C m) (hFm : On F m) (hGm : On G m)
    (hDk₁ : On D k₁) (hCk₁ : On C k₁) (hAl₁ : On A l₁) (hBl₁ : On B l₁)
    (hEk₂ : On E k₂) (hFk₂ : On F k₂) (hHl₂ : On H l₂) (hGl₂ : On G l₂)
    (hbase : SegCong B C F G) :
    FigEq ([A, B, C, D] : Fig P) [E, F, G, H] := by
  have hAD : A ≠ D := fun he => hpar₁.2 ⟨D, hDk₁, he ▸ hAl₁⟩
  have hFG : F ≠ G := fun he => hpar₂.2 ⟨G, he ▸ hFk₂, hGl₂⟩
  have hAC : A ≠ C := fun he => hpar.2 ⟨C, he ▸ hAg, hCm⟩
  have hAF : A ≠ F := fun he => hpar.2 ⟨F, he ▸ hAg, hFm⟩
  have hAG : A ≠ G := fun he => hpar.2 ⟨G, he ▸ hAg, hGm⟩
  have hDF : D ≠ F := fun he => hpar.2 ⟨F, he ▸ hDg, hFm⟩
  have hDG : D ≠ G := fun he => hpar.2 ⟨G, he ▸ hDg, hGm⟩
  -- "complete `A` against the other base"  [Prop. 1.31 and the meet, `Elements/Meet.lean`]
  obtain ⟨p, hAp, hFp⟩ := ElemPlane.post_1 hAF
  obtain ⟨q, A', hGq, hA'q, hA'g, hpq⟩ :=
    exists_parallel_completion hFG hpar hAg hFm hGm hAp hFp
  have hAA' : A ≠ A' := fun he => hpq.2 ⟨A', he ▸ hAp, hA'q⟩
  -- `AD ≅ BC ≅ FG ≅ AA'`  [Prop. 1.34 twice, C.N. 1]
  obtain ⟨j, hAj, hCj⟩ := ElemPlane.post_1 hAC
  obtain ⟨hDACB, -, -⟩ :=
    prop_I_34 hpar hpar₁ hDg hAg hCm hBm hDk₁ hCk₁ hAl₁ hBl₁ hAj hCj
  obtain ⟨j', hAj', hGj'⟩ := ElemPlane.post_1 hAG
  obtain ⟨hA'AGF, -, -⟩ :=
    prop_I_34 hpar (parallel_symm hpq) hA'g hAg hGm hFm hA'q hGq hAp hFp hAj' hGj'
  have hADFG : SegCong A D F G :=
    segCong_trans' (segCong_flip_right (segCong_flip_left hDACB)) hbase
  have hADAA' : SegCong A D A A' :=
    segCong_trans' hADFG
      (segCong_symm (segCong_flip_right (segCong_flip_left hA'AGF)))
  -- so `D` is either the completion itself, or its mirror image in `A`  [C.N. 5]
  by_cases hDA' : D = A'
  · subst hDA'
    exact prop_I_36_aux hpar hpar₁ hpar₂ hpq hAg hDg hEg hHg hBm hCm hFm hGm
      hDk₁ hCk₁ hAl₁ hBl₁ hEk₂ hFk₂ hHl₂ hGl₂ hAp hFp hA'q hGq
  · have hDAA' : Btw D A A' := by
      rcases ElemPlane.btw_total hAg hDg hA'g hAD hDA' hAA' with hb | hb | hb
      · exact absurd hADAA' (not_segCong_of_btw hb)
      · exact hb
      · exact absurd (segCong_symm hADAA') (not_segCong_of_btw hb)
    -- complete `D` instead, and identify that completion with `A`
    obtain ⟨p', hDp', hFp'⟩ := ElemPlane.post_1 hDF
    obtain ⟨q', D', hGq', hD'q', hD'g, hpq'⟩ :=
      exists_parallel_completion hFG hpar hDg hFm hGm hDp' hFp'
    obtain ⟨j'', hDj'', hGj''⟩ := ElemPlane.post_1 hDG
    obtain ⟨hD'DGF, -, -⟩ :=
      prop_I_34 hpar (parallel_symm hpq') hD'g hDg hGm hFm hD'q' hGq' hDp' hFp' hDj'' hGj''
    have hDADD' : SegCong D A D D' :=
      segCong_trans' (segCong_flip_left hADFG)
        (segCong_symm (segCong_flip_right (segCong_flip_left hD'DGF)))
    have hAD' : A = D' := by
      rcases parallelogram_pair_order hpar (parallel_symm hpq) hpq' hAg hA'g hDg hD'g
        hFm hGm hA'q hGq hAp hFp hFp' hDp' hGq' hD'q' hAD with ⟨hADD', hAA'D'⟩ | ⟨-, hDD'A'⟩
      · exact absurd hAA'D' (ElemPlane.btw_asymm
          (btw_of_onRay_extend (ElemPlane.btw_symm hDAA') (onRay_of_btw hADD')
            (Ne.symm' (ne₁₃_of_btw hADD'))))
      · exact onRay_cong_unique (ne₁₃_of_btw hDAA') (onRay_of_btw_mid hDAA')
          (onRay_of_btw_mid hDD'A') hAD (Ne.symm' (ne₁₂_of_btw hDD'A')) hDADD'
    subst hAD'
    -- `DCBA` is the same parallelogram read backwards, and it stands on `FG` with `DFGA`
    exact figEq_trans (figEq_reverse ([A, B, C, D] : Fig P))
      (prop_I_36_aux hpar (parallel_symm hpar₁) hpar₂ hpq' hDg hAg hEg hHg hCm hBm hFm hGm
        hAl₁ hBl₁ hDk₁ hCk₁ hEk₂ hFk₂ hHl₂ hGl₂ hDp' hFp' hD'q' hGq')

end ThirtySix


/-! ############################################################################
    # §2  Proposition 1.38
    ############################################################################ -/

section ThirtyEight

/--
**Proposition 1.38.**

> Triangles on equal bases and between the same parallels are equal.

The triangles are `ABC`, on the base `BC`, and `DEF`, on the base `EF`; `A` and `D` stand on
the line `g`, `B`, `C`, `E`, `F` on the parallel `m`, and the bases are equal.  **That is the
whole hypothesis**, apart from `B ≠ C` and `E ≠ F`, without which there are no bases.

The proof is Euclid's and is the same proof as `prop_I_37`, with Prop. 1.36 in the place of
Prop. 1.35: `AD` is produced both ways to `G` and `H`, `BG` is drawn parallel to `CA` and
`FH` parallel to `DE`; then `GBCA` and `DEFH` are parallelograms on the equal bases `BC` and
`EF` between the same parallels, hence equal [Prop. 1.36]; each is double its own triangle,
the diagonal cutting it in half [Prop. 1.34]; and halves of equal things are equal — the
common notion the transmitted text prints in brackets at this very proposition.

**THE COMPLETIONS ARE CONSTRUCTED, AND NO POSITION IS ASSUMED (V6, work stream WS-A1).**
Euclid draws `BG` and `FH` by Prop. 1.31 *and lets each meet `AD` produced*; until V6 both
completions, their parallelisms, their order on `g` (`Btw G A D`, `Btw G D H`), the order
`Btw B C E`, `Btw B E F` on `m` and the separation `Sep i D C` were hypotheses.  All of them
are gone.  The meet is a theorem of Def. 1.23 (`exists_parallel_completion`,
`Elements/Meet.lean`) and is taken here twice; the positions are theorems of
`Elements/BookI_35_order.lean` and are consumed inside `prop_I_36`.

**This is the statement `ApexHyp` names**, and `apexHyp_neutral`
(`Elements/BookI_39_40.lean`) is exactly this theorem eta-expanded, so Props. 1.39 and 1.40
no longer carry a named hypothesis.  `prop_I_38_median`
(`Elements/BookI_38_median.lean`) is the instance `A = D`, `B = E`, and
`prop_I_38_of_general` there records it.
-/
theorem prop_I_38 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    {g m : Line P} {A B C D E F : P}
    (hpar : Parallel g m)
    (hAg : On A g) (hDg : On D g)
    (hBm : On B m) (hCm : On C m) (hEm : On E m) (hFm : On F m)
    (hBC : B ≠ C) (hEF : E ≠ F) (hbase : SegCong B C E F) :
    FigEq ([A, B, C] : Fig P) [D, E, F] := by
  have hBA : B ≠ A := fun he => hpar.2 ⟨A, hAg, he ▸ hBm⟩
  have hDF : D ≠ F := fun he => hpar.2 ⟨D, hDg, he ▸ hFm⟩
  have hAC : A ≠ C := fun he => hpar.2 ⟨C, he ▸ hAg, hCm⟩
  have hDE : D ≠ E := fun he => hpar.2 ⟨E, he ▸ hDg, hEm⟩
  -- "through `B` let `BG` be drawn parallel to `CA`, and let it meet `AD` produced"
  obtain ⟨q₁, hAq₁, hCq₁⟩ := ElemPlane.post_1 hAC
  obtain ⟨p₁, G, hBp₁, hGp₁, hGg, hpar₁⟩ :=
    exists_parallel_completion (Ne.symm' hBC) hpar hAg hCm hBm hAq₁ hCq₁
  -- "through `F` let `FH` be drawn parallel to `DE`, and let it meet `AD` produced"
  obtain ⟨p₂, hDp₂, hEp₂⟩ := ElemPlane.post_1 hDE
  obtain ⟨q₂, H, hFq₂, hHq₂, hHg, hpar₂⟩ :=
    exists_parallel_completion hEF hpar hDg hEm hFm hDp₂ hEp₂
  obtain ⟨j₁, hBj₁, hAj₁⟩ := ElemPlane.post_1 hBA
  obtain ⟨j₂, hDj₂, hFj₂⟩ := ElemPlane.post_1 hDF
  -- the two completions are parallelograms on the equal bases `BC`, `EF`  [Prop. 1.36]
  have h36 : FigEq ([G, B, C, A] : Fig P) [D, E, F, H] :=
    prop_I_36 hpar hpar₁ hpar₂
      hGg hAg hDg hHg hBm hCm hEm hFm
      hAq₁ hCq₁ hGp₁ hBp₁ hDp₂ hEp₂ hHq₂ hFq₂ hbase
  -- each is double its triangle  [Prop. 1.34, the diagonal clause]
  obtain ⟨X₁, X₂, hdX, hX₁, hX₂⟩ :=
    prop_I_34_diagonal_halves (parallel_symm hpar₁) hpar hGp₁ hBp₁ hAq₁ hCq₁ hGg hAg hBm hCm
      hBj₁ hAj₁
  obtain ⟨Y₁, Y₂, hdY, hY₁, hY₂⟩ :=
    prop_I_34_diagonal_halves hpar (parallel_symm hpar₂) hHg hDg hFm hEm
      hHq₂ hFq₂ hDp₂ hEp₂ hDj₂ hFj₂
  -- "and the halves of equal things are equal to one another"
  have hhalf := ElemAreaHalves.fig_halves hdX hdY
    (figEq_trans hX₁ (figEq_symm hX₂)) (figEq_trans hY₁ (figEq_symm hY₂))
    (figEq_trans h36 (figEq_rot ⟨[D, E, F], [H], rfl, rfl⟩))
  exact figEq_trans (figEq_rot ⟨[A], [B, C], rfl, rfl⟩)
    (figEq_trans (figEq_symm hX₁) (figEq_trans hhalf hY₁))

end ThirtyEight

/-! ############################################################################
    # §3  Props. 1.39 and 1.40 — the half that is available
    ############################################################################ -/

section ThirtyNineForty

/--
**The closing move of Props. 1.39 and 1.40** — "the greater to the lesser, which is
impossible".

If the apex `E` lies strictly between the base-point `B` and the apex `D`, the triangle `CBE`
is a *part* of the triangle `CBD`: the straight-line `CE` drawn from the vertex `C` to the
point `E` of the side `BD` divides `CBD` into `CBE` and `EDC` (`dissect_cevian`, a theorem of
`Elements/Area.lean`).  Hence the two triangles are **not** equal [C.N. 5].

This is exactly the step at which Euclid ends both converses, and it is the **first
proposition-level consumer of `ElemAreaCN5` on this track** — the reports through stage E19
record that the field had none.  What the two converses still lack is everything *before* this
step; see the note below.
-/
theorem not_figEq_tri_of_btw_apex [ElemDim P] [ElemArea P] [ElemAreaCN5 P]
    {B C D E : P} (hnc : ¬ Collinear C B D) (hBED : Btw B E D) :
    ¬ FigEq ([C, B, E] : Fig P) [C, B, D] := by
  intro heq
  exact figEq_not_figLt
    ⟨[[C, B, E], [E, D, C]], dissect_cevian hnc hBED, by simp, [C, B, E], by simp,
      figEq_refl _⟩ heq

end ThirtyNineForty

/-! ## §4  Props. 1.39 and 1.40 — why they are still not here

Both are converses, and both are reached by refuting every alternative position of `AD`:
draw `AE` parallel to `BC` [Prop. 1.31], **let it meet `BD`** (or `BD` produced) at `E`, join
`EC`, and close with C.N. 5 — the last step being `not_figEq_tri_of_btw_apex` above.

> **SUPERSEDED — Props. 1.39 and 1.40 are PROVED.**  `prop_I_40`
> and `prop_I_39` (`Elements/BookI_39_40.lean`), at stage E24, each from the
> named hypothesis `ApexHyp`.  Both blockers listed below fell.  Blocker 1 was wrong on its
> own terms: the meet needs no postulate (`lines_meet_of_not_parallel`,
> `lines_meet_of_not_parallel`, now `Elements/Meet.lean`), and `ApexHyp`'s doc-comment
> (`Elements/BookI_39_40.lean`) says so
> directly.  Blocker 2 was not manufactured but *named*, as `ApexHyp`
> (`ApexHyp`, `Elements/BookI_39_40.lean`) — the honest move this section says is
> unavailable.
> What follows is the stage-E21 diagnosis, kept as the record of what the gap was thought
> to be.

Two things were thought to be missing, neither movable into the hypotheses honestly.

1. **The meet.**  `prop_I_31` gives the parallel through `A`; it does not give its
   intersection with the straight-line `BD`.  That was called the same Post.-5 obligation
   `prop_I_37` declines to manufacture — a misdiagnosis in both places, see the box above.
   Unlike Prop. 1.37, it cannot be *assumed*: the meet
   point `E` is produced only in the branch where `AD` is **not** parallel to `BC`, so an
   assumption about it is an assumption about the very configuration the proposition denies.
2. **Prop. 1.37 at the produced point.**  The contradiction needs the triangles `ABC` and
   `EBC` to be equal, i.e. Prop. 1.37 applied to a point `E` that the proof itself has just
   produced.  On this track Prop. 1.37 carries two *given* completing parallelograms, and
   there is no way to supply them for such an `E` short of assuming Prop. 1.37 in the
   completion-free form — which would be assuming a strictly stronger statement than the one
   the repository has proved.

Stopping was judged better than manufacturing either.  Nothing in this file, in
`Elements/Area.lean` or in `Elements/BookI_35_38.lean` presumes Props. 1.39 or 1.40; §3 is
the *conclusion* of their common argument, stated and proved on its own, and it presumes
neither.

## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and nothing
else.  The **Post.-5 boundary** is unchanged: the dependence is through Prop. 1.29 alone (via
Props. 1.33, 1.34, 1.35), and Fitzpatrick's ledger cites Post. 5 in Book I only at I.29 and
I.44. -/

/-- info: 'Elements.prop_I_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_36

/-- info: 'Elements.prop_I_38' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_38

/-- info: 'Elements.not_figEq_tri_of_btw_apex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_figEq_tri_of_btw_apex

end Elements
