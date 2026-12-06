module

public import Elements.BookII.CommonBase
public import Elements.BookI_45_final

@[expose] public section


/-!
# Book II — dissection transport onto a rectangle  (`B2-RR25`)

**This module carries out the programme `books/book-ii/repair-v2/DISSECT_TRANSPORT.md` §5.2
sketched and did not write, for the one target shape Book II needs: a rectangle.**

`DissectTransport.lean` names the principle — a figure equal to a dissected figure is itself
dissected into parts equal to the parts — and the countermodel `DissectTransportCountermodel.lean`
refutes it at `[ElemArea]`, the class `prop_II_4 … prop_II_8` bound.  The refutation is exact:
its area layer is not a model of `ElemAreaCN5` (`not_cn5`).  The theorem below,
`sumOf_rectOn_of_figEq`, is the principle **for a rectangle**, proved at the full Book I base
with C.N. 5 (`[ElemAreaCN5]`) and the bracketed "halves" (`[ElemAreaHalves]`):

    RectOn Ω U V B C → FigEq Ω Z → SumOf Z ps → SumOf Ω ps

Every figure Book II asks to be re-dissected is a square (II.4 `sq(AB)`, II.5 `sq(CB)`, II.6
`sq(CD)`, II.8 `sq(AD)`, II.12 `sq(BC)`), so this is the whole of what the six
composition-class clauses of `RR23_C2C3_DIAGNOSIS.md` §4 (c) need.

## The route, and where application of areas is used

**Application of areas is used as machinery, and only as machinery.**  Nothing here changes
which figure is dissected: the dissection produced is of `Ω` itself, by chords across `Ω`'s
own side, laid off by Prop. 1.3.  What Prop. 1.44 supplies is the *position* of those chords:

1. every summand `p ∈ ps` is equal to a convex part of `Z` (`dissect_parts_convex`), and every
   convex figure **measures a straight-line on the base `UV`** — Prop. 1.45 applies to it a
   parallelogram in a right angle (`meas_exists_convex`; this is the one place Book I's
   application-of-areas apparatus is consumed, through `prop_I_45_unconditional`);
2. the measures are laid off end to end along `Ω`'s side from `B` (`CommonBase.lean`'s
   ruler); their sum is the measure of `Z` (`meas_of_rsum`), which is the measure of `Ω`
   because `Ω ≡ Z`, and `Ω` measures its own side `BC` — so the sum **is** `C`
   (`meas_unique`, C.N. 5 for figures, then `rpt_unique`, C.N. 5 for straight-lines);
3. the partial sums are therefore points of `BC` in order (`rsum_cutInto`), and Prop. II.1 on
   the supplied rectangle `Ω` cut at them (`prop_II_1_construction`, `RectCut.lean`) is the
   dissection (`sumOf_of_rsum`).

Step 2 is where `[ElemAreaCN5]` is indispensable and the countermodel says so: in `modZArea`
two different heights carry rectangles equal to the same figure.  Step 1 is where
`[ElemAreaHalves]` enters, through Prop. 1.44's halving (`prop_I_41`).

## What this does **not** do

It does not touch the cell-granular conclusions of II.4–II.8 (`ecc14f7`, author ruling "RR05
conclusion shapes"), does not permute any cell list, and does not offer strips as *the* reading
of any proposition: `ComposedSums.lean` uses it to recover Euclid's *composed* clauses as
**additional** conjuncts beside the cells, never in their place.  It proves nothing about
`TransportConvex` for a non-rectangular target; that remains open (`DISSECT_TRANSPORT.md` §5.2,
step 4).  No class, no field and no axiom is added; nothing under `elements/Elements/BookI*`,
`Vocabulary.lean` or `Axioms.lean` is touched.

## Class base

The full `prop_I_45_unconditional` base — `prop_I_47_full`'s ten classes — plus
`[ElemAreaCN5]`; verbatim `prop_II_12`'s and `prop_II_13`'s binder list, and two classes
(`[ElemAreaCN5]`, `[ElemAreaHalves]`) beyond `prop_II_4 … prop_II_8`'s.  §6 pins that the
two are needed, as instance-synthesis controls.
-/

namespace Elements

namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  Lists on the ruler — existence of sums, and a sum read as a cut -/

section Ruler

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] {Ob Oo : P}

/-- A fold of ruler points exists  [Post. 2, Prop. 1.3]. -/
theorem rfold_exists : ∀ (xs : List P) {X : P}, Btw Ob Oo X → (∀ x ∈ xs, Btw Ob Oo x) →
    ∃ Z : P, RFold Ob Oo X xs Z
  | [], X, hX, _ => ⟨X, hX, rfl⟩
  | y :: ys, X, hX, h => by
      obtain ⟨W, hW⟩ := radd_exists hX (h y (List.mem_cons_self ..))
      obtain ⟨Z, hZ⟩ := rfold_exists ys (radd_rpt hW) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      exact ⟨Z, W, hW, hZ⟩

/-- The sum of any non-empty list of ruler points exists. -/
theorem rsum_exists {xs : List P} (hne : xs ≠ []) (h : ∀ x ∈ xs, Btw Ob Oo x) :
    ∃ Z : P, RSum Ob Oo xs Z := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs' =>
    exact rfold_exists xs' (h x (List.mem_cons_self ..))
      (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The sum of three ruler points exists. -/
theorem rsum_exists₃ {x₁ x₂ x₃ : P} (h₁ : Btw Ob Oo x₁) (h₂ : Btw Ob Oo x₂) (h₃ : Btw Ob Oo x₃) :
    ∃ Z : P, RSum Ob Oo [x₁, x₂, x₃] Z := by
  obtain ⟨W₂, hW₂⟩ := radd_exists h₁ h₂
  obtain ⟨W₃, hW₃⟩ := radd_exists (radd_rpt hW₂) h₃
  exact ⟨W₃, W₂, hW₂, W₃, hW₃, radd_rpt hW₃, rfl⟩

/-- `SegList Oo xs pcs` — the pieces `pcs` are equal, in order, to the ruler straight-lines
`Oo x` for `x ∈ xs`. -/
def SegList (Oo : P) : List P → List (P × P) → Prop
  | [], [] => True
  | x :: xs, pc :: pcs => SegCong pc.1 pc.2 Oo x ∧ SegList Oo xs pcs
  | _, _ => False

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- **A fold is a cut.**  Producing `X` by the magnitudes `y :: ys` in turn cuts the
straight-line `X Z` at the partial sums, and the pieces are the magnitudes in order. -/
theorem rfold_cutInto : ∀ (ys : List P) {X y Z : P}, RFold Ob Oo X (y :: ys) Z →
    ∃ cs : List P, CutInto X Z cs ∧ SegList Oo (y :: ys) (cutPieces X Z cs)
  | [], X, y, Z, h => by
      obtain ⟨W, hW, -, hZ⟩ := h
      subst hZ
      exact ⟨[], ne₂₃_of_btw hW.2.2.1, hW.2.2.2, trivial⟩
  | y' :: ys', X, y, Z, h => by
      obtain ⟨W, hW, hrest⟩ := h
      obtain ⟨cs, hcs, hseg⟩ := rfold_cutInto ys' hrest
      have hWZ : Btw Oo W Z := rfold_btw (y' :: ys') (by simp) hrest
      exact ⟨W :: cs, ⟨btw_inner hW.2.2.1 hWZ, hcs⟩, hW.2.2.2, hseg⟩

omit [ElemCircleRay P] [ElemCircleCircle P] in
/-- **A sum is a cut of the ruler from its origin.**  The sum `Z` of `xs` cuts `Oo Z` at the
partial sums, and the pieces are equal, in order, to the straight-lines `Oo x`. -/
theorem rsum_cutInto {xs : List P} {Z : P} (h : RSum Ob Oo xs Z) :
    ∃ cs : List P, CutInto Oo Z cs ∧ SegList Oo xs (cutPieces Oo Z cs) := by
  cases xs with
  | nil => exact h.elim
  | cons x xs' =>
    cases xs' with
    | nil =>
      obtain ⟨hx, hZ⟩ := h
      subst hZ
      exact ⟨[], (rpt_ne hx).symm, segCong_refl _ _, trivial⟩
    | cons y ys =>
      obtain ⟨cs, hcs, hseg⟩ := rfold_cutInto ys h
      exact ⟨x :: cs, ⟨rfold_btw (y :: ys) (by simp) h, hcs⟩, segCong_refl _ _, hseg⟩

end Ruler

/-! ## §2  Lists of measures -/

section Measures

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]

variable {U V Ob Oo : P}

/-- `MeasList U V Oo ps xs` — on the base `UV`, the figures `ps` measure, in order, the
ruler straight-lines `Oo x` for `x ∈ xs`. -/
def MeasList (U V Oo : P) : List (Fig P) → List P → Prop
  | [], [] => True
  | p :: ps, x :: xs => Meas U V p Oo x ∧ MeasList U V Oo ps xs
  | _, _ => False

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] in
/-- A measured list is empty exactly when its list of figures is. -/
theorem measList_ne_nil : ∀ {ps : List (Fig P)} {xs : List P},
    MeasList U V Oo ps xs → ps ≠ [] → xs ≠ []
  | [], _, _, hne => absurd rfl hne
  | _ :: _, [], h, _ => h.elim
  | _ :: _, _ :: _, _, _ => by simp

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] in
/-- **The rectangles on the pieces.**  From the measures of `ps` and a cut whose pieces are
the measured straight-lines, the rectangles on the pieces — each contained by the base and its
piece, each equal to its figure — in the form `prop_II_1_construction` consumes. -/
theorem exists_rects_of_measList : ∀ (ps : List (Fig P)) (xs : List P) (pcs : List (P × P)),
    MeasList U V Oo ps xs → SegList Oo xs pcs →
    ∃ Rs : List (Fig P), Rs.length = pcs.length ∧
      (∀ q ∈ List.zip Rs pcs, RectOn q.1 U V q.2.1 q.2.2) ∧ Forall2 FigEq Rs ps := by
  intro ps
  induction ps with
  | nil =>
    intro xs pcs hm hs
    cases xs with
    | nil =>
      cases pcs with
      | nil => exact ⟨[], rfl, fun q hq => by simp at hq, trivial⟩
      | cons _ _ => exact hs.elim
    | cons _ _ => exact hm.elim
  | cons p ps ih =>
    intro xs pcs hm hs
    cases xs with
    | nil => exact hm.elim
    | cons x xs =>
      cases pcs with
      | nil => exact hs.elim
      | cons pc pcs =>
        obtain ⟨hmp, hms⟩ := hm
        obtain ⟨hsp, hss⟩ := hs
        obtain ⟨Rs, hlen, hRs, hf⟩ := ih xs pcs hms hss
        obtain ⟨R, hR, hRp⟩ := meas_rectOn hmp (segCong_symm hsp)
        refine ⟨R :: Rs, by simp [hlen], ?_, hRp, hf⟩
        intro q hq
        rw [List.zip_cons_cons] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hR
        · exact hRs q hq

/-- **Transport by measure — the dissection.**  If the rectangle `Ω` is contained by the base
`UV` and the straight-line `Oo Z`, and `Z` is the sum of the measures of `ps` laid off from
`Oo`, then `Ω` is a sum of `ps`: Prop. II.1 on the supplied rectangle, cut at the partial
sums.  Every `Dissect` produced is of `Ω` itself, by chords across `Ω`'s own side. -/
theorem sumOf_of_rsum (hUV : U ≠ V) {xs : List P} {Z : P} (hs : RSum Ob Oo xs Z)
    {Ω : Fig P} (hΩ : RectOn Ω U V Oo Z) {ps : List (Fig P)} (hm : MeasList U V Oo ps xs) :
    SumOf Ω ps := by
  obtain ⟨cs, hcut, hseg⟩ := rsum_cutInto hs
  obtain ⟨Rs, hlen, hRs, hf⟩ := exists_rects_of_measList ps xs _ hm hseg
  exact sumOf_congr_parts (prop_II_1_construction U V Oo Z cs hUV hcut Ω hΩ Rs hlen hRs) hf

/-- **A sum of magnitudes is measured by the sum of their measures**, at any number of
summands — `meas_of_sumOf₂` and `meas_of_sumOf₄` (`CommonBase.lean`) generalised. -/
theorem meas_of_rsum (hUV : U ≠ V) {xs : List P} {Z : P} (hs : RSum Ob Oo xs Z)
    {F : Fig P} {ps : List (Fig P)} (hm : MeasList U V Oo ps xs) (hF : SumOf F ps) :
    Meas U V F Oo Z := by
  have hOoZ : Oo ≠ Z := (rpt_ne (rsum_rpt hs)).symm
  obtain ⟨Ω, hΩ⟩ := exists_rectOn hUV hOoZ
  exact meas_congr_fig (meas_of_rectOn hΩ hOoZ)
    (figEq_of_sumOf_sumOf (sumOf_of_rsum hUV hs hΩ hm) hF)

omit [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] in
/-- **Every measurable figure has a ruler point** — `mr_exists` (`CommonBase.lean`) for a
list: the measures of `ps`, each laid off from the ruler's origin. -/
theorem measList_exists {Of : P} (hray : Btw Ob Oo Of) : ∀ (ps : List (Fig P)),
    (∀ p ∈ ps, ∃ X Y : P, Meas U V p X Y) →
    ∃ xs : List P, (∀ x ∈ xs, Btw Ob Oo x) ∧ MeasList U V Oo ps xs
  | [], _ => ⟨[], fun x hx => by simp at hx, trivial⟩
  | p :: ps, h => by
      obtain ⟨X, Y, hm⟩ := h p (List.mem_cons_self ..)
      obtain ⟨x, hx⟩ := rlen_exists hray hm.1
      obtain ⟨xs, hxs, hms⟩ :=
        measList_exists hray ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
      refine ⟨x :: xs, ?_, meas_congr_seg hm (segCong_symm hx.2) (Ne.symm (rpt_ne hx.1)), hms⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx.1
      · exact hxs y hy

end Measures

/-! ## §3  Every convex figure measures a straight-line — Prop. 1.45 in a right angle

`meas_exists_tri` (`CommonBase.lean`) is Prop. 1.44 for a triangle and `meas_exists_rectOn`
its extension to a rectangle.  Transport needs the measure of an **arbitrary** part of a
dissection, and parts are convex (`dissect_parts_convex`); a convex figure is a simple
rectilinear figure (`simpleRectilinearFig_of_convexFig`, `BookI_45_simple.lean`), and
Prop. 1.45 (`prop_I_45_unconditional`, `BookI_45_final.lean`) applies to it a parallelogram in
a given angle.  Taken right, the parallelogram is a rectangle
(`rect_of_parallelogram_right`), and a rectangle measures a straight-line on any base.
-/

section Convex

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaHalves P]

variable {U V : P}

/-- **Application of areas to a convex figure.**  Every convex figure measures some
straight-line on the base `UV`  [Prop. 1.45, in a right angle; Props. 1.29, 1.34]. -/
theorem meas_exists_convex (hUV : U ≠ V) {F : Fig P} (hF : ConvexFig F) :
    ∃ X Y : P, Meas U V F X Y := by
  obtain ⟨g₀, hUg, hVg⟩ := ElemPlane.post_1 hUV
  obtain ⟨D₀, -, -, -, -, hrD₀, -, -, -⟩ := exists_perp_pair hUV hUg hVg
  obtain ⟨g, h, k, l, A, B, C, D, hgh, hkl, hAg, hBg, hCh, hDh, hAk, hCk, hBl, hDl, hfig,
    hang⟩ := prop_I_45_unconditional (simpleRectilinearFig_of_convexFig hF) hrD₀.1
  -- the angle at `D` is right, so the applied parallelogram is a rectangle
  have hDC : D ≠ C := ne_of_parallel (parallel_symm hkl) hDl hCk
  have hBh : ¬ On B h := fun hB => hgh.2 ⟨B, hBg, hB⟩
  have hncDCB : ¬ Collinear D C B := not_collinear_of_off_line hDC hDh hCh hBh
  have hncBDC : ¬ Collinear B D C := fun ⟨n, hBn, hDn, hCn⟩ => hncDCB ⟨n, hDn, hCn, hBn⟩
  have hr : IsRight B D C := isRight_congr hrD₀ hncBDC hang
  have hrect : Rect D C A B :=
    rect_of_parallelogram_right (parallel_symm hgh) (parallel_symm hkl)
      hDh hCh hBg hAg hDl hBl hCk hAk hr
  -- `F` is equal to it, listed from `A`; the rectangle listed from `D` is a rotation
  have hFR : FigEq F ([D, C, A, B] : Fig P) :=
    figEq_trans hfig (figEq_symm (figEq_rot ⟨[D, C], [A, B], rfl, rfl⟩))
  obtain ⟨X, Y, hm⟩ :=
    meas_exists_rectOn hUV (F := ([D, C, A, B] : Fig P)) (Z := D) (W := C) (Z' := C) (W' := A)
      ⟨D, C, A, B, rfl, hrect, segCong_refl D C, segCong_refl C A⟩
  exact ⟨X, Y, meas_congr_fig hm (figEq_symm hFR)⟩

end Convex

/-! ## §4  Structural facts — a dissection has a part, a sum has a summand -/

section Structure

/-- A certified triangulation has a triangle. -/
theorem certifiedTriangulation_ne_nil {F : Fig P} {ts : List (P × P × P)}
    (h : I45Research.CertifiedTriangulation F ts) : ts ≠ [] := by
  induction h with
  | triangle _ _ => simp
  | split _ _ _ _ _ _ _ ih₁ _ =>
    intro h
    exact ih₁ (List.append_eq_nil_iff.1 h).1

/-- **A dissection has a part.**  Every constructor of `Dissect` produces a non-empty list. -/
theorem dissect_ne_nil {F : Fig P} {ps : List (Fig P)} (h : Dissect F ps) : ps ≠ [] := by
  induction h with
  | refl _ => simp
  | cut _ _ _ => simp
  | glue _ _ _ ih₁ _ =>
    intro h
    exact ih₁ (List.append_eq_nil_iff.1 h).1
  | refine _ _ _ ih₂ =>
    intro h
    exact ih₂ (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).2
  | triangulated hct =>
    intro h
    exact certifiedTriangulation_ne_nil hct (List.map_eq_nil_iff.1 h)

/-- Corresponding lists are together empty or together not. -/
theorem forall2_ne_nil {α : Type u} {R : α → α → Prop} : ∀ {as bs : List α},
    Forall2 R as bs → as ≠ [] → bs ≠ []
  | [], _, _, hne => absurd rfl hne
  | _ :: _, [], h, _ => h.elim
  | _ :: _, _ :: _, _, _ => by simp

/-- Every member of the second list corresponds to some member of the first. -/
theorem forall2_exists_left {α : Type u} {R : α → α → Prop} : ∀ {as bs : List α},
    Forall2 R as bs → ∀ b ∈ bs, ∃ a ∈ as, R a b
  | [], [], _, _, hb => absurd hb (by simp)
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | a :: as, b' :: bs, ⟨hab, hrest⟩, b, hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨a, List.mem_cons_self .., hab⟩
      · obtain ⟨a', ha', hR⟩ := forall2_exists_left hrest b hb
        exact ⟨a', List.mem_cons_of_mem _ ha', hR⟩

variable [ElemArea P]

/-- A sum has a summand. -/
theorem sumOf_ne_nil {F : Fig P} {ps : List (Fig P)} (h : SumOf F ps) : ps ≠ [] := by
  obtain ⟨qs, hd, hf⟩ := h
  exact forall2_ne_nil hf (dissect_ne_nil hd)

/-- **Every summand of a sum is equal to a convex figure** — a part of the dissection. -/
theorem sumOf_summand_convex {F : Fig P} {ps : List (Fig P)} (h : SumOf F ps) :
    ∀ p ∈ ps, ∃ q : Fig P, ConvexFig q ∧ FigEq q p := by
  intro p hp
  obtain ⟨qs, hd, hf⟩ := h
  obtain ⟨q, hq, hqp⟩ := forall2_exists_left hf p hp
  exact ⟨q, dissect_parts_convex hd q hq, hqp⟩

end Structure

/-! ## §5  The principle: transport onto a rectangle -/

section Transport

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaHalves P] [ElemAreaCN5 P]

/--
**Dissection transport onto a rectangle.**  A rectangle equal to a sum is that sum: if `Ω` is
the rectangle contained by `UV` and `BC`, `Ω ≡ Z`, and `Z` is a sum of `ps`, then `Ω` is a
sum of `ps` — the same list, in the same order.

This is `TransportConvex` (`DissectTransport.lean`) with the target restricted to a rectangle
and the parts arbitrary, at the base where the countermodel cannot live: `[ElemAreaCN5]` is
consumed at `meas_unique` (two equal rectangles on one base stand on equal straight-lines) and
`[ElemAreaHalves]` at `meas_exists_convex` (Prop. 1.44/1.45).  The dissection produced is of
`Ω` itself, by chords across `Ω`'s side `BC` at the points the measures lay off.
-/
theorem sumOf_rectOn_of_figEq {Ω Z : Fig P} {U V B C : P} (hUV : U ≠ V) (hBC : B ≠ C)
    (hΩ : RectOn Ω U V B C) (hΩZ : FigEq Ω Z) {ps : List (Fig P)} (hZ : SumOf Z ps) :
    SumOf Ω ps := by
  -- the ruler: `BC` produced beyond `B`, read from `B` towards `C`
  obtain ⟨Ob, hOb⟩ := ElemPlane.btw_extend (Ne.symm hBC)
  have hray : Btw Ob B C := ElemPlane.btw_symm hOb
  -- every summand is equal to a convex part, hence measures a straight-line on `UV`
  have hmeas : ∀ p ∈ ps, ∃ X Y : P, Meas U V p X Y := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := sumOf_summand_convex hZ p hp
    obtain ⟨X, Y, hm⟩ := meas_exists_convex hUV hq
    exact ⟨X, Y, meas_congr_fig hm hqp⟩
  obtain ⟨xs, hxs, hml⟩ := measList_exists hray ps hmeas
  obtain ⟨Z', hZ'⟩ := rsum_exists (measList_ne_nil hml (sumOf_ne_nil hZ)) hxs
  -- the sum of the measures is the measure of `Z`, hence of `Ω`, hence `C` itself
  have hmZ : Meas U V Z B Z' := meas_of_rsum hUV hZ' hml hZ
  have hmΩ : Meas U V Ω B C := meas_of_rectOn hΩ hBC
  have hCZ' : C = Z' := rpt_unique hray (rsum_rpt hZ') (meas_unique hmΩ hmZ hΩZ)
  subst hCZ'
  exact sumOf_of_rsum hUV hZ' hΩ hml

/-- The same for the square on a straight-line, through `rectOn_of_sqOn` (V4). -/
theorem sumOf_sqOn_of_figEq {S Z : Fig P} {X Y : P} (hXY : X ≠ Y)
    (hS : SqOn S X Y) (hSZ : FigEq S Z) {ps : List (Fig P)} (hZ : SumOf Z ps) :
    SumOf S ps :=
  sumOf_rectOn_of_figEq hXY hXY (rectOn_of_sqOn hS) hSZ hZ

/-- **`TransportConvex`, for rectangles.**  Stated in the shape of `DissectTransport.lean`'s
principle, so the two can be read against each other: the parts are carried across `FigEq`
onto a rectangle as a `Dissect` of the rectangle with pairwise-equal parts. -/
theorem transport_rectOn {q T : Fig P} {U V B C : P} (hUV : U ≠ V) (hBC : B ≠ C)
    (hq : RectOn q U V B C) {ts : List (Fig P)} (hqT : FigEq q T) (hT : Dissect T ts) :
    ∃ qs : List (Fig P), Dissect q qs ∧ Forall2 FigEq qs ts :=
  sumOf_rectOn_of_figEq hUV hBC hq hqT ⟨ts, hT, forall2_figEq_refl ts⟩

end Transport

/-! ## §6  The base, measured — two pinned instance-synthesis controls

`sumOf_rectOn_of_figEq` is stated at `prop_II_12`'s binder list.  The two `#guard_msgs` below
are the theorem stated at `prop_II_4 … prop_II_8`'s list plus exactly one of the two missing
classes, and each fails to synthesize the other, by name — synthesis, not a broken build.
This is the measurement `RR02_BOUND_BASES.tsv` rows II.4–II.8 cite for the widening
`ComposedSums.lean` obliges. -/

section ControlCN5

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaHalves P]

/-- error: failed to synthesize instance of type class
  ElemAreaCN5 P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example {Ω Z : Fig P} {U V B C : P} (hUV : U ≠ V) (hBC : B ≠ C)
    (hΩ : RectOn Ω U V B C) (hΩZ : FigEq Ω Z) {ps : List (Fig P)} (hZ : SumOf Z ps) :
    SumOf Ω ps :=
  sumOf_rectOn_of_figEq hUV hBC hΩ hΩZ hZ

end ControlCN5

section ControlHalves

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaCN5 P]

/-- error: failed to synthesize instance of type class
  ElemAreaHalves P

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example {Ω Z : Fig P} {U V B C : P} (hUV : U ≠ V) (hBC : B ≠ C)
    (hΩ : RectOn Ω U V B C) (hΩZ : FigEq Ω Z) {ps : List (Fig P)} (hZ : SumOf Z ps) :
    SumOf Ω ps :=
  sumOf_rectOn_of_figEq hUV hBC hΩ hΩZ hZ

end ControlHalves

/-! ## §7  Audit — every theorem above closes over the allowed axiom closure, no `sorryAx` -/

section Audit

/-- info: 'Elements.BookII.rsum_cutInto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsum_cutInto

/-- info: 'Elements.BookII.sumOf_of_rsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumOf_of_rsum

/-- info: 'Elements.BookII.meas_of_rsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms meas_of_rsum

/-- info: 'Elements.BookII.meas_exists_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms meas_exists_convex

/-- info: 'Elements.BookII.dissect_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dissect_ne_nil

/-- info: 'Elements.BookII.sumOf_rectOn_of_figEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumOf_rectOn_of_figEq

/-- info: 'Elements.BookII.transport_rectOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transport_rectOn

end Audit

end BookII

end Elements
