module

public import Elements.BookII.CellForms
public import Elements.BookII.PerpFoot
public import Elements.BookI_47_assembly

@[expose] public section


/-!
# Book II — II.12's cell-granular conclusion, realized by the cited figures  (`B2-RR05`/`B2-RR03`)

Companion to `Elements/BookII/CellForms.lean`, which does the same job for II.4 and II.7.
This file is the kernel-checked half of the reason II.12's equality row can be stated at the
granularity of the figures Euclid's own proof cites, with **no dissection carried across
`FigEq`** and **no strip applied to a side**.

## Why II.12 needed this at all

II.12's equality row used to read `SumOf S [S₁, S₂, T]` — the square on the subtending side
`BC` dissected into three parts respectively equal to the square on `BA`, the square on `AC`,
and a carrier `T` that is twice the rectangle.  Its stated justification
(`books/book-ii/DISCLOSED_DEVIATIONS.md`, entry 2) was that `S` is "Euclid's own exhibited
square, not a hypothesis carrier".  **Euclid exhibits no square at II.12**: the setting-out
draws the perpendicular `BD` and nothing else (`vendor/fitzpatrick/Book02/Book2.tex:983-985`),
and the proof cites Prop. 2.4 once and Prop. 1.47 twice as identities between magnitudes.  So
the old row demanded a three-part dissection of a figure no chord of the figure divides, with
not one of its three parts a cell of anything drawn — the `B2-RR05` mechanism, in its sharpest
form.

## What is proved

`ii12_cells_realize` — from the obtuse triangle and its exterior foot alone, the three
dissections Euclid's three citations supply, on the three squares those citations construct:

* `SumOf S [S_CD, S_DB]` — Prop. 1.47 on the right-angled triangle `BDC`: the square on `BC`
  falls into two parts, respectively equal to the squares on `CD` and on `DB`.  This is
  Euclid's *"the (square) on `CB` is equal to the (sum of the squares) on `CD` and `DB`.  For
  the angle at `D` (is) a right-angle"* (`Book2.tex:995-997`).
* `SumOf S_CD [S₂, R, R, S_AD]` — Prop. 2.4 on `CD` cut at `A`, in the drawn cell order
  `ii4_cells_realize` establishes: Euclid's *"the (square) on `DC` is thus equal to the (sum
  of the) squares on `CA` and `AD`, and twice the rectangle contained by `CA` and `AD`"*
  (`Book2.tex:987-990`).
* `SumOf S₁ [S_AD, S_DB]` — Prop. 1.47 on the right-angled triangle `BDA`: Euclid's *"the
  (square) on `AB` (is) equal to the (sum of the squares) on `AD` and `DB`"* (`:997-998`).

The enunciation's equation is the identity of the two cell multisets — `{S₂, R, R, S_AD}`
together with `S_DB` against `{S₂, R, R}` together with `{S_AD, S_DB}` — and is **not**
additionally stated as a `FigEq` between carriers; that comparison is exactly what would need
dissection transport (`Elements/BookII/DissectTransport.lean`,
`books/book-ii/repair-v2/DISSECT_TRANSPORT.md`).

## The orders, and why they are these

`Dissect` (`Axioms.lean:1276`) is order-rigid — a part list is the in-order leaf sequence of a
chord tree — so a cell order is a claim and has to be realized, not chosen.  All three orders
here are read off the theorems that produce them and are not permuted anywhere:

* `prop_I_47_full` (`Elements/BookI_47_assembly.lean`) concludes
  `Dissect [B,D,E,C] [[M,E,C,L],[L,B,D,M]]` with the **first** part equal to the square on the
  leg `AC` and the second to the square on the leg `AB`.  Instantiated at the right angle
  `∠BDC` (legs `DC`, `DB`) that is `[≡ sq CD, ≡ sq DB]`; instantiated at `∠BDA` (legs `DA`,
  `DB`) it is `[≡ sq AD, ≡ sq DB]`.  Both are the statement's orders, verbatim.
* `ii4_cells_realize` (`Elements/BookII/CellForms.lean`) concludes `[S₁, R, R, S₂]` on the
  square of the cut line, with `S₁` the square on the *first* piece; `CD` is cut at `A` with
  first piece `CA`, so the order is `[sq CA, R, R, sq AD]`.  The ruling's naming order for
  II.4 (both squares first) is unrealizable, as `CellForms.lean` records; nothing here
  re-opens that.

## What is deliberately not proved here

`prop_II_12` itself.  Its `S`, `S₁`, `S_CD`, `S_AD`, `S_DB` are *any* designated squares on
those straight-lines, so each construction has to be re-drawn on the designated figure with
the cut transferred (Prop. 1.3) — that is `B2-RR08`'s, exactly as for `prop_II_4`.  Nothing
here touches a `PII_*.lean` file's `sorry`, and this file is not a proof of any proposition.

**A reportable base finding, not acted on here.**  This realization consumes
`prop_I_47_full`'s class list, which includes `[ElemParallel P]` and `[ElemAreaHalves P]`;
`prop_II_12` binds neither.  Under ruling S5 (per-proposition minimal base) that gap is the
same one entry 5 closed for II.4–II.8 by amending their bases, and it is *reported* for the
author rather than decided here — see `books/book-ii/repair-v2/RR03_II12_ROW4.md` §5.  The old
row-4 shape did not escape it either: the only route the analysis finds for it is application
of areas (`DISSECT_TRANSPORT.md` §4.4, §5.2), which binds `[ElemParallel]` as well.

No class, no field, no axiom is added; nothing under `elements/Elements/BookI*` is touched.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

section ObtuseCells

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
  [ElemAreaHalves P]

/--
**II.12's equality row holds of the figures Euclid's own citations construct, in the stated
orders, by the drawn chords.**

From the triangle `ABC` obtuse at `A` and the exterior foot `D` (`PerpFootOutside A C D B`,
V15 — `Btw C A D` and `∠BDC` right) there are a square `S` on `BC`, a square `S₁` on `BA` and
a square `S_CD` on `CD` such that, for *any* designated square `S₂` on `AC`, rectangle `R`
contained by `CA` and `AD`, square `S_AD` on `AD` and square `S_DB` on `DB`, the three
dissections of the conclusion hold.  `S`, `S₁`, `S_CD` are the ones Props. 1.47 and 1.46
build; `S₂`, `R`, `S_AD`, `S_DB` are free, since they occur only as the *targets* of `FigEq`.
-/
theorem ii12_cells_realize {A B C D : P} (hnc : ¬ Collinear A B C)
    (hpf : PerpFootOutside A C D B) :
    ∃ S S₁ S_CD : Fig P,
      SqOn S B C ∧ SqOn S₁ B A ∧ SqOn S_CD C D ∧
      ∀ S₂ R S_AD S_DB : Fig P, SqOn S₂ A C → RectOn R C A A D →
        SqOn S_AD A D → SqOn S_DB D B →
        SumOf S [S_CD, S_DB] ∧ SumOf S_CD [S₂, R, R, S_AD] ∧ SumOf S₁ [S_AD, S_DB] := by
  obtain ⟨hCAD, hrBDC⟩ := hpf
  -- the line `CA` produced, and `B` off it
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hCA : C ≠ A := Ne.symm' hAC
  obtain ⟨l, hCl, hAl⟩ := ElemPlane.post_1 hCA
  have hBl : ¬ On B l := fun hB => hnc ⟨l, hAl, hB, hCl⟩
  have hDl : On D l := on₃_of_btw hCAD hCl hAl
  have hAD : A ≠ D := ne₂₃_of_btw hCAD
  have hCD : C ≠ D := ne₁₃_of_btw hCAD
  have hDA : D ≠ A := Ne.symm' hAD
  have hDC : D ≠ C := Ne.symm' hCD
  have hncDBC : ¬ Collinear D B C := fun h =>
    not_collinear_of_off_line hDC hDl hCl hBl h.perm₂₃
  have hncDBA : ¬ Collinear D B A := fun h =>
    not_collinear_of_off_line hDA hDl hAl hBl h.perm₂₃
  have hncADB : ¬ Collinear A D B := not_collinear_of_off_line hAD hAl hDl hBl
  -- `∠BDA` is right too: `A` is on the arm `D → C`  [arm-invariance]
  have harm : AngCong C D B A D B :=
    ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hCAD)) hAD
  have hrBDA : IsRight B D A :=
    isRight_flip (isRight_congr (isRight_flip hrBDC) hncADB (angCong_symm harm))
  -- Prop. 1.47 on `BDC`: the square on `BC` into `[≡ sq CD, ≡ sq DB]`
  obtain ⟨D₁, E₁, F₁, G₁, H₁, K₁, L₁, M₁, hsqBC, hsqDB, hsqDC, -, -, -, hdis₁, hfe₁a, hfe₁b⟩ :=
    prop_I_47_full hncDBC hrBDC
  -- Prop. 1.47 on `BDA`: the square on `BA` into `[≡ sq AD, ≡ sq DB]`
  obtain ⟨D₂, E₂, F₂, G₂, H₂, K₂, L₂, M₂, hsqBA, hsqDB', hsqDA, -, -, -, hdis₂, hfe₂a, hfe₂b⟩ :=
    prop_I_47_full hncDBA hrBDA
  refine ⟨[B, D₁, E₁, C], [B, D₂, E₂, A], [D, C, K₁, H₁], ?_, ?_, ?_, ?_⟩
  · obtain ⟨s₁, s₂, s₃, -, -, -, -⟩ := id hsqBC
    exact ⟨B, D₁, E₁, C, rfl, hsqBC, segCong_flip_right (segCong_trans' s₁ (segCong_trans' s₂ s₃))⟩
  · obtain ⟨s₁, s₂, s₃, -, -, -, -⟩ := id hsqBA
    exact ⟨B, D₂, E₂, A, rfl, hsqBA, segCong_flip_right (segCong_trans' s₁ (segCong_trans' s₂ s₃))⟩
  · exact ⟨D, C, K₁, H₁, rfl, hsqDC, segCong_flip_right (segCong_refl D C)⟩
  · intro S₂ R S_AD S_DB hS₂ hR hS_AD hS_DB
    obtain ⟨a₂, b₂, c₂, d₂, rfl, sq₂, hs₂⟩ := hS_AD
    obtain ⟨a₃, b₃, c₃, d₃, rfl, sq₃, hs₃⟩ := hS_DB
    refine ⟨⟨_, hdis₁, hfe₁a, ?_, trivial⟩, ?_, ⟨_, hdis₂, ?_, ?_, trivial⟩⟩
    · -- `[L₁,B,D₁,M₁] ≡ sq DB ≡ S_DB`
      exact figEq_trans hfe₁b
        (figEq_square hsqDB sq₃ (segCong_symm hs₃))
    · -- Prop. 2.4's grid on the square on `CD`, cut at `A`
      refine ii4_cells_realize hCAD (hsqDC.rev.rot.rot) ?_ hR ⟨a₂, b₂, c₂, d₂, rfl, sq₂, hs₂⟩
      obtain ⟨e₂, f₂, g₂, h₂, rfl, sqS₂, hsS₂⟩ := hS₂
      exact ⟨e₂, f₂, g₂, h₂, rfl, sqS₂, segCong_flip_right hsS₂⟩
    · -- `[M₂,E₂,A,L₂] ≡ sq AD ≡ S_AD`
      exact figEq_trans hfe₂a
        (figEq_square hsqDA sq₂ (segCong_flip_left (segCong_symm hs₂)))
    · -- `[L₂,B,D₂,M₂] ≡ sq DB ≡ S_DB`
      exact figEq_trans hfe₂b
        (figEq_square hsqDB' sq₃ (segCong_symm hs₃))

end ObtuseCells

/-! ## Audit — closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.ii12_cells_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ii12_cells_realize

end Elements
