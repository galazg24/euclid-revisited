module

public import Elements.EuclidOrderI8.TriangleSum

@[expose] public section


/-!
# Euclid-order I.8 — T13, the two-circle cut and the mirror apex

`ElemCircleCircle.circle_circle` does **not** say that two circles meet.  It says that they
meet *provided an explicit point of the second circle inside the first, and an explicit
point of the second circle outside the first, are supplied*.  Producing those two witnesses
is precisely where the three side-sum inequalities of T12 enter, and it is the reason the
spine needs T11 and T12 at all.

Nothing below assumes that circles "obviously intersect".
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/--
**T13a — two circles cut, given the three side-sum inequalities.**

`K` is the circle with centre `A` through `p`, `K'` the circle with centre `B` through `q`
(both radii emanate from their own centres: the collapsing compass of Post. 3, so both
radii are nonzero by `Circle.ne`, which is discharged from `hp`, `hq`).  Given

* `AB` and `Bq` together greater than `Ap`,
* `Bq` and `Ap` together greater than `AB`,
* `AB` and `Ap` together greater than `Bq`,

the two circles meet in two points, one on each side of the line of centres, with the
crossing point `M` of their join with that line.

**The two witnesses, explicitly.**  The *outside* point is `K'` swung onto the production of
`AB` beyond `B`: `A-B-V` with `BV ≅ Bq`, so `AV ≅ XZ` by segment C.N. 2, and the first
inequality gives `Ap < AV`, i.e. `V` outside `K`.  The *inside* point is `K'` swung onto the
ray `B→A`, landing at `U`; ray order gives three cases, and all three are discharged:
`U = A` is the centre of `K`, hence inside trivially; `B-U-A` uses the second inequality and
the subtraction lemma to give `UA < Ap`; `B-A-U` uses the third and the same lemma.

Blueprint: `Elements.two_circles_cut` (`Elements/BookI_12_22_23.lean`), whose own closure
was already free of I.9+ — reproduced because its home module also carries I.12, I.22 and
I.23. -/
theorem two_circles_cut [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B p q : P} {l : Line P} (hAB : A ≠ B) (hAl : On A l) (hBl : On B l)
    (hp : p ≠ A) (hq : q ≠ B)
    (h₁ : SumSegGt A B B q A p) (h₂ : SumSegGt B q A p A B) (h₃ : SumSegGt A B A p B q) :
    ∃ C D M : P, ¬ On C l ∧ ¬ On D l ∧ On M l ∧ Btw C M D ∧
      SegCong A C A p ∧ SegCong B C B q ∧ SegCong A D A p ∧ SegCong B D B q := by
  let K : Circle P := ⟨A, p, hp⟩
  let K' : Circle P := ⟨B, q, hq⟩
  have hAp : A ≠ p := Ne.symm' hp
  have hout : ∃ Y : P, K'.Mem Y ∧ K.Outside Y := by
    obtain ⟨W, hW⟩ := ElemPlane.btw_extend hAB
    obtain ⟨V, hVray, hVB, hVmem⟩ :=
      ElemCircleRay.circle_ray (P := P) K' (Ne.symm' (ne₂₃_of_btw hW))
    have hABV : Btw A B V := btw_of_onRay_extend hW hVray hVB
    obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := h₁
    have hsum : SegCong X Z A V :=
      ElemPlane.cn2_seg hXYZ hABV hXY (segCong_comp hYZ (segCong_symm hVmem))
    exact ⟨V, hVmem, segLt_congr_greater hlt hsum (ne₁₃_of_btw hABV)⟩
  have hin : ∃ X : P, K'.Mem X ∧ K.Inside X := by
    obtain ⟨U, hUray, hUB, hUmem⟩ :=
      ElemCircleRay.circle_ray (P := P) K' hAB
    refine ⟨U, hUmem, ?_⟩
    rcases hUray with rfl | rfl | hbtw | hbtw
    · exact absurd rfl hUB
    · exact Or.inl rfl
    · refine Or.inr (segLt_flip_left (diff_lt_of_sum_gt hAp hbtw ?_))
      obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := h₂
      exact ⟨X, Y, Z, hXYZ, segCong_comp hXY (segCong_symm hUmem), hYZ,
        segLt_congr_left (ElemPlane.segCong_rev A B) hlt⟩
    · refine Or.inr (diff_lt_of_sum_gt hAp hbtw ?_)
      obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := h₃
      exact ⟨X, Y, Z, hXYZ, segCong_flip_right hXY, hYZ,
        segLt_congr_left (segCong_symm hUmem) hlt⟩
  obtain ⟨C, D, M, hCK, hCK', hDK, hDK', hCl, hDl, hMl, hCMD⟩ :=
    ElemCircleCircle.circle_circle (P := P) K K' hAB hAl hBl hin hout
  exact ⟨C, D, M, hCl, hDl, hMl, hCMD, hCK, hCK', hDK, hDK'⟩

/--
**T13b — the mirror apex across a line.**

Let `A ≠ B` lie on `l` and let `C` be off `l`.  There is `D`, off `l` and **separated from
`C` by `l`**, with `AC ≅ AD` and `BC ≅ BD`.

Every obligation of the circle-circle interface is discharged explicitly:

* **radii nonzero** — `C` is off `l` while `A`, `B` are on it, so `C ≠ A` and `C ≠ B`; the
  two circles are `⟨A, C⟩` and `⟨B, C⟩`;
* **the three side-sum inequalities** — T12c applied to the triangle `ABC` with cyclic
  relabelling, the relabelling handled by `sumSegGt_congr`;
* **inside and outside witnesses** — inside T13a, as described there;
* **line separation** — `circle_circle` returns the two intersections `C'`, `D'` together
  with `M` on `l` and `Btw C' M D'`, so `l` separates them;
* **selecting the apex opposite `C`** — `sameSide_or_sep` splits on which side `C'` lies.
  If `l` separates `C` from `C'`, take `D := C'`.  Otherwise `C` and `C'` are on the same
  side, and since `l` separates `C'` from `D'`, it separates `C` from `D'`; take `D := D'`.
  This is `sep_of_sep_of_sameSide`, not a diagram.

Blueprint: the corresponding passage inside `I8Derivation.prop_I_12'`, factored out as a
lemma of its own so that the selection argument can be inspected in isolation. -/
theorem mirror_apex [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {l : Line P} {A B C : P} (hAB : A ≠ B) (hAl : On A l) (hBl : On B l)
    (hCl : ¬ On C l) :
    ∃ D : P, ¬ On D l ∧ SegCong A C A D ∧ SegCong B C B D ∧ Sep l C D := by
  have hCA : C ≠ A := fun h => hCl (by rw [h]; exact hAl)
  have hCB : C ≠ B := fun h => hCl (by rw [h]; exact hBl)
  have nABC : ¬ Collinear A B C := not_collinear_of_off_line hAB hAl hBl hCl
  have nBAC : ¬ Collinear B A C := fun ⟨m, h₁, h₂, h₃⟩ => nABC ⟨m, h₂, h₁, h₃⟩
  have nCBA : ¬ Collinear C B A := fun ⟨m, h₁, h₂, h₃⟩ => nABC ⟨m, h₃, h₂, h₁⟩
  have h₁ : SumSegGt A B B C A C := sumSegGt_of_triangle nBAC
  have h₂ : SumSegGt B C A C A B :=
    sumSegGt_congr (sumSegGt_of_triangle nCBA) (segCong_refl B C)
      (ElemPlane.segCong_rev C A) (ElemPlane.segCong_rev B A)
  have h₃ : SumSegGt A B A C B C :=
    sumSegGt_congr (sumSegGt_of_triangle nABC) (ElemPlane.segCong_rev B A)
      (segCong_refl A C) (segCong_refl B C)
  obtain ⟨C', D', M, hC'l, hD'l, hMl, hC'MD', hAC', hBC', hAD', hBD'⟩ :=
    two_circles_cut hAB hAl hBl hCA hCB h₁ h₂ h₃
  rcases sameSide_or_sep hCl hC'l with hs | hsp
  · have hsep : Sep l D' C := sep_of_sep_of_sameSide
      (sep_of_btw hMl hD'l hC'l (ElemPlane.btw_symm hC'MD')) (sameSide_symm hs)
    obtain ⟨-, -, X, hXl, hbtw⟩ := hsep
    exact ⟨D', hD'l, segCong_symm hAD', segCong_symm hBD',
      ⟨hCl, hD'l, X, hXl, ElemPlane.btw_symm hbtw⟩⟩
  · exact ⟨C', hC'l, segCong_symm hAC', segCong_symm hBC', hsp⟩

end EuclidOrderI8
