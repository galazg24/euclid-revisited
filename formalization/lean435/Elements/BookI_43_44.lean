module

public import Elements.BookI_43_45

@[expose] public section


/-!
# Book I, Propositions 1.43 and 1.44 — the complements about the diagonal

Stage E28.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

## Summary

* **Prop. 1.43** — `prop_I_43_of_medians`, **PROVED**.  In a parallelogram, the two
  complements about the diagonal are equal to one another, given the meet `M` of the
  diagonals and its two Prop.-1.38 median instances.  **This is no longer the canonical**
  `Elements.prop_I_43`: WS-B4 (`docs/PLAN-V6.md`) moved that name to `Elements/BookI_38_median.lean`,
  where it is proved from source inputs only, with `M` and the two median instances
  constructed rather than threaded, and the second diagonal's line produced by a
  Postulate-1 join.  This theorem is retained, under this name, as the family variant that
  still receives all three.
* **Prop. 1.44** — `prop_I_44`, **PROVED** (thin composition): `prop_I_44_of_I43` of stage
  E26 with its `hI43` discharged by `prop_I_43_of_medians`.

## §1 — how the subtraction was done

Stage E26 (`docs/REPORT-E26.md`, `Elements/BookI_43_45.lean` §1) established that **Euclid's
own subtraction is not transcribable here**: it takes the complement away from the
half-triangle cut off by the diagonal, and every dissection that leaves the complement as a
*single piece* of that triangle must begin with a chord joining interior points of two
**adjacent** sides of a triangle — refuted for the present `Cut` by
`no_edge_to_edge_chord_of_triangle`.  Nothing in that analysis is retracted here.

What this file does instead is subtract **one step earlier**, along the *other* diagonal.
Write the parallelogram `ABCD`, the diagonal `AC`, and `K` the point of `AC` about which the
two parallelograms stand; let `M` be the meet of the two diagonals.  Then

1. the straight-line `BK` cuts the triangle `KBA` into the triangle `KBE` — half the
   complement — and the triangle `EAK` — half the parallelogram `AEKH` about the diagonal.
   That cut is a **cevian**, from the vertex `K` to a point of the opposite side `AB`, and
   cevians *are* chords of a triangle here (`dissect_cevian`);
2. so C.N. 3 (`cn3_fig`) delivers the half-complement as soon as `FigEq (KBA) (KDA)` is
   known — the two triangles into which the diagonal `AC`, stopped at `K`, divides the
   figure `ABD` about the *other* diagonal;
3. and `FigEq (KBA) (KDA)` is itself a C.N. 3 (or, in the other order of `K` and `M`, a
   C.N. 2) against the two triangles `BAM`, `DAM` — cut by the cevian from `B`, resp. `D`,
   to `K` on the side `AM`.  Both of those cuts are cevians as well.

So the whole proof runs on cevians, which the present `Cut` supplies, and never asks for the
edge-to-edge chord of a triangle, which it does not.  The subtraction step itself is
`ElemArea.cn3_fig` throughout — Euclid's Common Notion 3 for figures, in the shape the
`Area` layer gives it (both wholes dissected, a distinguished part, the rest equal in pairs);
its dual `ElemArea.cn2_fig` closes the last step and the second case of §3.  There is no
arithmetic anywhere: the only "sum" is a `Dissect`, and the only "difference" is `cn3_fig`.

## §2 — DISCLOSED: what is threaded, and why

The diagram is **given**, as at `prop_I_41`, `prop_I_42`, `prop_I_45` and `prop_I_47`, and it
now includes the meet `M` of the two diagonals.  Two further hypotheses are threaded:

* `hmed₁ : FigEq [B,A,M] [D,A,M]`;
* `hmed₂ : FigEq [K,M,B] [K,M,D]`.

Both are **Prop. 1.38 in its median form** — a straight-line from a vertex to the mid-point
of the opposite side divides the triangle into two equal triangles — for the triangles `ABD`
and `KBD`, whose common side `BD` is bisected at `M` by the diagonals of a parallelogram.
They are threaded and not derived for a precise reason: `prop_I_38` as formalised here
demands `Btw G A D` for its two apexes, so it **cannot be instantiated at a common apex**,
which is the median case.  `prop_I_42` threads exactly this shape of fact, under exactly this
name (`hI38`), for exactly this reason; this file follows that discipline.  What is *not*
assumed is any statement about the complements, about their halves, or about any figure of
the diagram other than these two Prop.-1.38 instances.

`SSSHyp` is threaded because Prop. 1.34 needs it; it is permanent (`docs/REPORT-E18.md`).
`EquidistOffLineHyp` was threaded beside it until stage V4, when WS-E2 discharged it in place
(`Elements/BookI_Equidist.lean` §0); REPORT-E18's "permanent" verdict on that one is
superseded.

## §3 — Post. 5

`prop_I_43_of_medians` carries `[ElemParallel P]`, and so does `prop_I_44`.  At Prop. 1.44 that matches
Euclid, who cites Post. 5 there (one of only two places in Book I).  At Prop. 1.43 it is a
**divergence from Euclid's ledger**, and an honest one: Post. 5 enters not through this proof
but through `prop_I_34`, which this repository proves via Prop. 1.29, and Prop. 1.29 is
Euclid's other Post.-5 citation.  Every area proposition of this repository from Prop. 1.34
on carries `[ElemParallel P]` for the same reason, so nothing new is spent here.

At Prop. 1.44 the meet that Euclid manufactures with Post. 5 is, in addition, **given** —
`prop_I_44` inherits stage E26's given diagram unchanged.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §0 — small tools

Two non-collinearity readings of "two points of a line and a point off it", and the
permutations of a triangle's vertex list.  All derived. -/

section Tools

/-- AUXILIARY.  The point off the line, read **first**. -/
theorem ncol_first {i : Line P} {X Y Z : P} (hXY : X ≠ Y)
    (hX : On X i) (hY : On Y i) (hZ : ¬ On Z i) : ¬ Collinear Z X Y :=
  fun ⟨_, hZm, hXm, hYm⟩ => hZ (ElemPlane.line_unique hXY hXm hYm hX hY ▸ hZm)

/-- AUXILIARY.  The point off the line, read **second**. -/
theorem ncol_mid {i : Line P} {X Y Z : P} (hXY : X ≠ Y)
    (hX : On X i) (hY : On Y i) (hZ : ¬ On Z i) : ¬ Collinear X Z Y :=
  fun ⟨_, hXm, hZm, hYm⟩ => hZ (ElemPlane.line_unique hXY hXm hYm hX hY ▸ hZm)

variable [ElemArea P]

/-- AUXILIARY.  A triangle named from the next vertex round. -/
theorem tri_rot {X Y Z : P} : FigEq ([X, Y, Z] : Fig P) [Y, Z, X] :=
  figEq_rot ⟨[X], [Y, Z], rfl, rfl⟩

/-- AUXILIARY.  A triangle named from the vertex after that. -/
theorem tri_rot2 {X Y Z : P} : FigEq ([X, Y, Z] : Fig P) [Z, X, Y] :=
  figEq_trans tri_rot tri_rot

/-- AUXILIARY.  A triangle named the other way round. -/
theorem tri_rev {X Y Z : P} : FigEq ([X, Y, Z] : Fig P) [Z, Y, X] :=
  figEq_reverse _

/-- AUXILIARY.  A triangle with its first two vertices exchanged. -/
theorem tri_swap12 {X Y Z : P} : FigEq ([X, Y, Z] : Fig P) [Y, X, Z] :=
  figEq_trans tri_rev tri_rot

/-- AUXILIARY.  A triangle with its last two vertices exchanged. -/
theorem tri_swap23 {X Y Z : P} : FigEq ([X, Y, Z] : Fig P) [X, Z, Y] :=
  figEq_trans tri_rev tri_rot2

/-- AUXILIARY.  Rename both sides of a figure equality.  (C.N. 1, twice.) -/
theorem figEq_relabel {A₁ A₂ B₁ B₂ : Fig P} (h : FigEq A₁ B₁)
    (ha : FigEq A₁ A₂) (hb : FigEq B₁ B₂) : FigEq A₂ B₂ :=
  figEq_trans (figEq_symm ha) (figEq_trans h hb)

end Tools

/-! ## §1 — the two triangles of a parallelogram, as an equality of figures

`prop_I_34_diagonal_halves` packages the same content as a `Double`, which hides the two
pieces behind an existential; the three uses below need them by name, so the `FigCong`
argument of Prop. 1.34 is run again here, unchanged. -/

/--
AUXILIARY.  **The diagonal of a parallelogram cuts it into two equal triangles**
[Prop. 1.34, last clause], stated as an equality of the two named triangles.

The parallelogram is given as at `prop_I_34`: `A`, `B` on `g` and `C`, `D` on the parallel
`h`; `A`, `C` on `k` and `B`, `D` on the parallel `l`; the diagonal `BC` on `i`.
-/
theorem para_halves [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    {g h k l i : Line P} {A B C D : P}
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hCk : On C k) (hBl : On B l) (hDl : On D l)
    (hBi : On B i) (hCi : On C i) :
    FigEq ([B, D, C] : Fig P) [C, A, B] := by
  obtain ⟨hABCD, hACBD, -⟩ :=
    prop_I_34 hpar₁ hpar₂ hAg hBg hCh hDh hAk hCk hBl hDl hBi hCi
  refine ElemArea.cn4_fig ⟨[B, D, C], Or.inl (rot_refl _), rfl, ?_⟩
  intro a b ha hb _ _ hab
  match a, b, ha, hb, hab with
  | 0, 0, _, _, hab => exact absurd rfl hab
  | 1, 1, _, _, hab => exact absurd rfl hab
  | 2, 2, _, _, hab => exact absurd rfl hab
  | 0, 1, _, _, _ => exact segCong_flip_right (segCong_symm hACBD)
  | 1, 0, _, _, _ => exact segCong_flip_left (segCong_symm hACBD)
  | 0, 2, _, _, _ => exact ElemPlane.segCong_rev B C
  | 2, 0, _, _, _ => exact ElemPlane.segCong_rev C B
  | 1, 2, _, _, _ => exact segCong_flip_left (segCong_symm hABCD)
  | 2, 1, _, _, _ => exact segCong_flip_right (segCong_symm hABCD)
  | _ + 3, _, ha, _, _ => exact absurd ha (by simp)
  | _, _ + 3, _, hb, _ => exact absurd hb (by simp)

/-! ## §2 — Proposition 1.43 -/

/--
**Proposition 1.43, with the meet of the diagonals and its two median instances threaded.**

> In a parallelogram, the two complements about the diagonal are equal to one another.

The parallelogram is `ABCD` (`A`, `B` on `g`; `B`, `C` on `l`; `C`, `D` on `h`; `D`, `A` on
`k`; `g ∥ h`, `k ∥ l`), the diagonal `AC` lies on `i`, and `K` is a point of it.  Through `K`
run the straight-line `p` — meeting `AD` at `H` and `BC` at `G`, parallel to `g` and to `h` —
and the straight-line `q` — meeting `AB` at `E` and `DC` at `F`, parallel to `k` and to `l`.
The two parallelograms *about* the diagonal are then `AEKH` and `KGCF`, and the two
**complements** are `EBGK` and `HKFD`.  The conclusion is that they are equal figures.

**NOT the canonical `Elements.prop_I_43`.**  WS-B4 (`docs/PLAN-V6.md`) moved the canonical
name to `Elements/BookI_38_median.lean`: the canonical theorem constructs `M` and both median
instances from source inputs alone (the second diagonal's line by a Postulate-1 join,
everything else by `exists_diagonal_medians`) instead of threading them.  This theorem is
that canonical proof's inner step, kept under this name as the family variant for callers
that already hold `M`, `hmed₁`, `hmed₂`.

**DISCLOSED — given diagram, and two threaded instances of Prop. 1.38.**  See §2 of the file
header.  `M` is the meet of the two diagonals, given; `hmed₁` and `hmed₂` are Prop. 1.38 for
the medians `AM` of the triangle `ABD` and `KM` of the triangle `KBD`.  Nothing about the
complements, or about any dissection, is assumed: all six dissections used below are
`dissect_cevian` or `dissect_parallelogram_diagonal`, both theorems of `Elements/Area.lean`.

**The route is not Euclid's**, and §1 of the file header says exactly where it departs and
why it must: Euclid subtracts inside the half-triangle `ABC`, which would need a chord of a
triangle joining interior points of two adjacent sides — refuted here by stage E22's
`no_edge_to_edge_chord_of_triangle`.  This proof subtracts along the other diagonal instead,
where every chord it needs is a cevian.
-/
theorem prop_I_43_of_medians [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    {g h k l p q i : Line P} {A B C D E F G H K M : P}
    -- the parallelogram `ABCD`
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hDk : On D k) (hBl : On B l) (hCl : On C l)
    -- the diagonal `AC`, and the point `K` of it
    (hAi : On A i) (hCi : On C i) (hAKC : Btw A K C)
    -- the two straight-lines through `K`
    (hgp : Parallel g p) (hph : Parallel p h) (hkq : Parallel k q) (hql : Parallel q l)
    (hHp : On H p) (hKp : On K p) (hGp : On G p)
    (hEq : On E q) (hKq : On K q) (hFq : On F q)
    (hAEB : Btw A E B) (hAHD : Btw A H D) (hBGC : Btw B G C) (hDFC : Btw D F C)
    -- the meet of the two diagonals, given
    (hAMC : Btw A M C)
    -- Prop. 1.38 for the medians `AM` of `ABD` and `KM` of `KBD` — see the header
    (hmed₁ : FigEq ([B, A, M] : Fig P) [D, A, M])
    (hmed₂ : FigEq ([K, M, B] : Fig P) [K, M, D]) :
    FigEq ([E, B, G, K] : Fig P) [H, K, F, D] := by
  -- ## the diagram, read off
  have hAB : A ≠ B := fun he => hpar₂.2 ⟨A, hAk, he ▸ hBl⟩
  have hAD : A ≠ D := fun he => hpar₁.2 ⟨A, hAg, he ▸ hDh⟩
  have hEg : On E g := onMid_of_btw hAEB hAg hBg
  have hHk : On H k := onMid_of_btw hAHD hAk hDk
  have hGl : On G l := onMid_of_btw hBGC hBl hCl
  have hFh : On F h := onMid_of_btw hDFC hDh hCh
  have hKi : On K i := onMid_of_btw hAKC hAi hCi
  have hMi : On M i := onMid_of_btw hAMC hAi hCi
  -- the two vertices off the diagonal
  have hBi : ¬ On B i := fun hb =>
    hpar₁.2 ⟨C, ElemPlane.line_unique hAB hAi hb hAg hBg ▸ hCi, hCh⟩
  have hDi : ¬ On D i := fun hd =>
    hpar₂.2 ⟨C, ElemPlane.line_unique hAD hAi hd hAk hDk ▸ hCi, hCl⟩
  -- the distinctness the triangles need
  have hAK : A ≠ K := ne₁₂_of_btw hAKC
  have hKC : K ≠ C := ne₂₃_of_btw hAKC
  have hAC : A ≠ C := ne₁₃_of_btw hAKC
  have hAM : A ≠ M := ne₁₂_of_btw hAMC
  have hKA : K ≠ A := Ne.symm' hAK
  have hCA : C ≠ A := Ne.symm' hAC
  -- ## the non-collinearity of the eight triangles
  have ncBAM : ¬ Collinear B A M := ncol_first hAM hAi hMi hBi
  have ncDAM : ¬ Collinear D A M := ncol_first hAM hAi hMi hDi
  have ncBAK : ¬ Collinear B A K := ncol_first hAK hAi hKi hBi
  have ncDAK : ¬ Collinear D A K := ncol_first hAK hAi hKi hDi
  have ncBCA : ¬ Collinear B C A := ncol_first hCA hCi hAi hBi
  have ncDCA : ¬ Collinear D C A := ncol_first hCA hCi hAi hDi
  have ncKBA : ¬ Collinear K B A := ncol_mid hKA hKi hAi hBi
  have ncKDA : ¬ Collinear K D A := ncol_mid hKA hKi hAi hDi
  have ncKBC : ¬ Collinear K B C := ncol_mid hKC hKi hCi hBi
  have ncKDC : ¬ Collinear K D C := ncol_mid hKC hKi hCi hDi
  -- ## step 1 — the diagonal `AC` divides `ABD` at `K` into two equal triangles
  -- (this is the step that replaces Euclid's subtraction inside the half-triangle)
  have crux : FigEq ([B, A, K] : Fig P) [D, A, K] := by
    by_cases hKM : K = M
    · rw [hKM]; exact hmed₁
    · rcases btw_or_btw_of_onRay hAC (onRay_of_btw_mid hAKC) (onRay_of_btw_mid hAMC)
        hKA (Ne.symm' hAM) hKM with hb | hb
      · -- `K` between `A` and `M`: take the triangles `KMB`, `KMD` away  [C.N. 3]
        exact ElemArea.cn3_fig (dissect_cevian ncBAM hb) (dissect_cevian ncDAM hb)
          hmed₁ ⟨hmed₂, trivial⟩
      · -- `M` between `A` and `K`: add them on instead  [C.N. 2]
        exact ElemArea.cn2_fig (dissect_cevian ncBAK hb) (dissect_cevian ncDAK hb)
          ⟨hmed₁, figEq_relabel hmed₂ tri_swap12 tri_swap12, trivial⟩
  -- ## step 2 — half of each complement, by C.N. 3 against the parallelogram `AEKH`
  have hAEKH : FigEq ([E, A, K] : Fig P) [H, A, K] :=
    figEq_symm (figEq_relabel
      (para_halves hgp (parallel_symm hkq)
        hEg hAg hKp hHp hEq hKq hAk hHk hAi hKi)
      tri_swap12 tri_rot)
  have step1 : FigEq ([K, B, E] : Fig P) [K, D, H] :=
    ElemArea.cn3_fig (dissect_cevian ncKBA (ElemPlane.btw_symm hAEB))
      (dissect_cevian ncKDA (ElemPlane.btw_symm hAHD))
      (figEq_relabel crux tri_rot2 tri_rot2) ⟨hAEKH, trivial⟩
  -- ## step 3 — the other half, by C.N. 3 against the parallelogram `KGCF`
  have h34whole : FigEq ([B, C, A] : Fig P) [D, C, A] :=
    figEq_symm (figEq_relabel
      (para_halves hpar₁ (parallel_symm hpar₂)
        hBg hAg hCh hDh hBl hCl hAk hDk hAi hCi)
      tri_rot tri_swap12)
  have step2 : FigEq ([B, C, K] : Fig P) [D, C, K] :=
    ElemArea.cn3_fig (dissect_cevian ncBCA (ElemPlane.btw_symm hAKC))
      (dissect_cevian ncDCA (ElemPlane.btw_symm hAKC))
      h34whole ⟨figEq_relabel crux tri_rev tri_rev, trivial⟩
  have hKGCF : FigEq ([G, C, K] : Fig P) [F, C, K] :=
    figEq_symm (figEq_relabel
      (para_halves hph (parallel_symm hql)
        hGp hKp hCh hFh hGl hCl hKq hFq hKi hCi)
      tri_rot tri_swap12)
  have step3 : FigEq ([K, B, G] : Fig P) [K, D, F] :=
    ElemArea.cn3_fig (dissect_cevian ncKBC hBGC) (dissect_cevian ncKDC hDFC)
      (figEq_relabel step2 tri_rot2 tri_rot2) ⟨hKGCF, trivial⟩
  -- ## step 4 — the two halves of each complement are put back together  [C.N. 2]
  exact ElemArea.cn2_fig
    (dissect_parallelogram_diagonal hgp hql hEg hBg hKp hGp hEq hKq hBl hGl)
    (dissect_parallelogram_diagonal hph hkq hHp hKp hDh hFh hHk hDk hKq hFq)
    ⟨figEq_relabel step3 tri_rot tri_swap23,
      figEq_relabel step1 tri_swap23 tri_rot, trivial⟩

/-! ## §3 — Proposition 1.44 -/

/--
**Proposition 1.44.**

> To apply to a given straight-line a parallelogram equal to a given triangle, in a given
> rectilinear angle.

Stage E26 proved everything of this proposition except its appeal to Prop. 1.43, and named
the result `prop_I_44_of_I43` so that the debt would be visible.  The debt is now paid: this
is that theorem with its `hI43` discharged by `prop_I_43_of_medians`, and nothing else.  (WS-B4
renamed the discharging theorem; see its own docstring.  This `prop_I_44` still threads `M`,
`hmed₁`, `hmed₂` unchanged — it is untouched by WS-B4, which is an I.43-only repair.)

The two complements about the diagonal of the completed parallelogram are `Q₁ = EBGK` — the
one applied to the given straight-line — and `Q₂ = HKFD`, the one Prop. 1.42 has already made
equal to the given triangle `T`; `K` is the point of the diagonal, and it is the point Euclid
calls `B`, the end of the given straight-line.

**SUPERSEDED AS THE PRIMARY at V6**: `prop_I_44_exists` (`Elements/BookI_44_exists.lean`,
work stream WS-A3) constructs Euclid's whole figure from the given straight-line, the triangle
and the angle alone, so it is the selected primary for Prop. 1.44 and this theorem is a family
variant (`docs/STAGE-DESIGNATION.md` §8).  The disclosure below describes *this* theorem,
which is unchanged.

**DISCLOSED — the diagram is given, at both propositions.**  In particular the meet that
Euclid manufactures with Post. 5 is a hypothesis here, as it was at stage E26; and the
completed parallelogram now carries, in addition, the two threaded Prop. 1.38 instances that
`prop_I_43_of_medians` consumes (file header §2).  `[ElemParallel P]` is present, matching Euclid's own
citation of Post. 5 at this proposition — though, as §3 of the header records, it enters
through Prop. 1.34 rather than through the meet.
-/
theorem prop_I_44 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    {T : Fig P} {g h k l p q i : Line P} {A B C D E F G H K M : P} {d₁ d₂ d₃ : P}
    -- the completed parallelogram, exactly the diagram of `prop_I_43_of_medians`
    (hpar₁ : Parallel g h) (hpar₂ : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hDk : On D k) (hBl : On B l) (hCl : On C l)
    (hAi : On A i) (hCi : On C i) (hAKC : Btw A K C)
    (hgp : Parallel g p) (hph : Parallel p h) (hkq : Parallel k q) (hql : Parallel q l)
    (hHp : On H p) (hKp : On K p) (hGp : On G p)
    (hEq : On E q) (hKq : On K q) (hFq : On F q)
    (hAEB : Btw A E B) (hAHD : Btw A H D) (hBGC : Btw B G C) (hDFC : Btw D F C)
    (hAMC : Btw A M C)
    (hmed₁ : FigEq ([B, A, M] : Fig P) [D, A, M])
    (hmed₂ : FigEq ([K, M, B] : Fig P) [K, M, D])
    -- Prop. 1.42: the second complement is equal to the given triangle, in the given angle
    (hI42 : FigEq T ([H, K, F, D] : Fig P)) (hang : AngCong G K E d₁ d₂ d₃)
    -- the given straight-line `XK` produced to `E`, and the side `MK` crossing it at `K`
    {X Y : P} (hXKE : Btw X K E) (hYKG : Btw Y K G) (hnc : ¬ Collinear X K Y) :
    FigEq T ([E, B, G, K] : Fig P) ∧ AngCong X K Y d₁ d₂ d₃ :=
  prop_I_44_of_I43 hI42 hang
    (prop_I_43_of_medians hpar₁ hpar₂ hAg hBg hCh hDh hAk hDk hBl hCl hAi hCi hAKC
      hgp hph hkq hql hHp hKp hGp hEq hKq hFq hAEB hAHD hBGC hDFC hAMC hmed₁ hmed₂)
    hXKE hYKG hnc

/-! ## What is NOT here

* **Prop. 1.43 by Euclid's own route** — still out of reach, and stage E26's diagnosis of why
  stands unaltered.  What is proved here is Prop. 1.43's *statement*, by a different
  subtraction; the file header §1 says which one and why.
* **The two Prop. 1.38 instances** (`hmed₁`, `hmed₂`) — threaded, not derived, because
  `prop_I_38` cannot be instantiated at a common apex.  Deriving them is the natural next
  request: a median form of Prop. 1.38, which would also discharge `prop_I_42`'s `hI38`.
* **The construction at Prop. 1.44** — the diagram is given *here*, as at stage E26.  It is
  built at V6 by `prop_I_44_exists` (`Elements/BookI_44_exists.lean`, work stream WS-A3),
  which proves all six of Euclid's betweennesses and constructs his Post.-5 meet from
  Def. 1.23 through Prop. 1.30.

## Audit -/

/-- info: 'Elements.prop_I_43_of_medians' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_43_of_medians

/-- info: 'Elements.prop_I_44' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_44

end Elements
