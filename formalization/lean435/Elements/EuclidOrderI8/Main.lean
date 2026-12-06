module

public import Elements.EuclidOrderI8.Perpendicular

@[expose] public section


/-!
# Euclid-order I.8 — the specialised angle copy, and Proposition 1.8

This module lands the research theorem

```
EuclidOrderI8.prop_I_8_euclid_order
```

whose type matches canonical V4 `Elements.prop_I_8` in substance: the same eight neutral
foundational interfaces, the same two noncollinearity premises, the same three side
congruences, the same angle-congruence conclusion, and no added hypothesis.

## The two steps

1. **The specialised angle copy** (`angle_copy_for_I8`, `private`).  Copy the *particular*
   angle `∠EDF` onto the ray `A→B`, with the copied arm on `C`'s side of the line `AB`.
2. **The collapse** (`prop_I_8_euclid_order`).  Transfer `DF` along the copied arm, apply
   SAS, observe that the constructed apex and `C` are equidistant from both `A` and `B` and
   on one side of `AB`, and let **I.7** identify them.

Step 2 is the body of `Elements.prop_I_8_of_angle_transfer`, **inlined** rather than called:
calling it would put that declaration — and `Elements.AngleTransferHyp` with it — into the
closure.

## Disclosure: the angle copy is generic in content

`angle_copy_for_I8` is stated for the I.8 configuration, and it is `private`, so nothing can
consume it as a library black box.  Its *mathematical content* is nevertheless
side-controlled angle transfer in general — the construction never inspects the three side
congruences of I.8 — and this must be said plainly rather than hidden behind the
specialisation.  V4 proves that generic side-controlled angle transfer and SSS are
interderivable over this base (`Elements/BookI_08.lean`), so a reader is entitled to ask
whether the present proof has smuggled SSS in.

It has not, and the reason is the direction of the derivation.  The research protocol forbids
*assuming* such a transfer principle, or exporting one and consuming it as an unexplained
black box.  Here it is **derived**, from T14/T15, whose own closure is `{I.1, I.2, I.3, I.5,
I.7}` and contains neither SSS nor any I.8 declaration.  The full argument, including the
hostile check that no helper silently encodes SSS, is in `research/CIRCULARITY_REPORT.md`
§2.  The abbrev `Elements.AngleTransferHyp` is never mentioned, and the dependency audit
tests for its absence.
-/

universe u

namespace EuclidOrderI8

open Elements

variable {P : Type u} [ElemPlane P]

/--
**The specialised angle copy for I.8.**

Given `A ≠ B`, a genuine angle `∠EDF`, and `C` off the line `AB`, construct `G` on `C`'s
side of `AB` with `∠EDF ≅ ∠BAG`.

The construction is the dropped-perpendicular one, and it splits into exactly three cases.

**Case 0 — `∠EDF` is already right.**  Erect a perpendicular at `A` on `C`'s side (T15a) and
let **Postulate 4** identify the two right angles.  No transfer is needed.

**Case 1 — not right, and the foot lies on the ray `D→E`.**  Drop a perpendicular from `F`
to the line `DE` (T14); let `H` be the foot.  `H ≠ D`: if the foot were the vertex, then
rightness would propagate along the line `DE` (T15's `isRight_of_onLine`) and `∠EDF` would
be right, contrary to the case assumption.  So `DHF` is a genuine right triangle, and T15b
copies its base angle `∠HDF` onto the ray `A→B` on `C`'s side; arm-invariance along `D→E`
renames `∠HDF` to `∠EDF`.

**Case 2 — not right, and the foot is off the ray `D→E`.**  Line trichotomy on the three
distinct collinear points `D`, `E`, `H` gives three placements; two of them put `H` on the
ray `D→E` and are discharged into Case 1, leaving only `E-D-H`.  Then `∠EDF` is the
*supplement* of `∠HDF`.  Copy `∠HDF` by T15b onto the ray `A→B` but on the side **opposite**
`C` — obtained by producing `CA` through `A` to `C₂` — giving `G₁`; then produce `G₁A`
through `A` to `G`.  T1's supplement transport applied across `Btw H D E` and `Btw G₁ A G`
gives `∠FDE ≅ ∠BAG`, hence `∠EDF ≅ ∠BAG`.

**Side control in Case 2 is proved, not drawn.**  `G₁` is on `C₂`'s side of `AB`; `AB`
separates `C` from `C₂` (since `C-A-C₂`); so `AB` separates `G₁` from `C`.  `AB` also
separates `G₁` from `G` (since `G₁-A-G`).  A line has at most two sides — the field
`ElemPlane.two_sides` — so `G` and `C` are on the same side.  That is the last conjunct of
the conclusion.

Blueprint: `I8Derivation.angleTransferNeutral`, restated for the I.8 configuration (so that
`Elements.AngleTransferHyp` is not mentioned), with `I8Derivation.prop_I_12'` → T14,
`Elements.exists_perp` / `Elements.transfer_of_right_leg` / `Elements.isRight_of_onLine` →
their research copies, and `Elements.supplements_cong` → T1. -/
private theorem angle_copy_for_I8 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D E F : P} (hAB : A ≠ B) (hEDF : ¬ Collinear E D F)
    (hABC : ¬ Collinear A B C) :
    ∃ G : P, ¬ Collinear A B G ∧ AngCong E D F B A G ∧
      ∀ l : Line P, On A l → On B l → SameSide l G C := by
  obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
  have hCl : ¬ On C l := fun h => hABC ⟨l, hAl, hBl, h⟩
  by_cases hRt : IsRight E D F
  · -- Case 0: the source angle is already right; Postulate 4 does it.
    obtain ⟨U, hUl, hUC, hperp⟩ := exists_perp hAl hCl
    refine ⟨U, not_collinear_of_off_line hAB hAl hBl hUl,
      ElemAngles.post_4 hRt (hperp hBl (Ne.symm' hAB)), ?_⟩
    intro l' hAl' hBl'
    rw [ElemPlane.line_unique hAB hAl' hBl' hAl hBl]
    exact hUC
  · -- Cases 1 and 2: drop the perpendicular from `F` onto the line `DE`.
    have hED : E ≠ D := ne₁₂_of_not_collinear hEDF
    have hDE : D ≠ E := Ne.symm' hED
    obtain ⟨l₀, hDl₀, hEl₀⟩ := ElemPlane.post_1 hDE
    have hFl₀ : ¬ On F l₀ := fun h => hEDF ⟨l₀, hEl₀, hDl₀, h⟩
    obtain ⟨H, W, hHl₀, hWl₀, hWH, hrWHF⟩ := dropped_perpendicular hFl₀
    -- the foot is not the vertex: otherwise rightness propagates and `∠EDF` is right
    have hHD : H ≠ D := by
      intro he
      have hWD : W ≠ D := he ▸ hWH
      exact hRt (isRight_of_onLine hWl₀ hDl₀ hEl₀ hWD hED hFl₀ (he ▸ hrWHF))
    have hDH : D ≠ H := Ne.symm' hHD
    have hrDHF : IsRight D H F := isRight_of_onLine hWl₀ hHl₀ hDl₀ hWH hDH hFl₀ hrWHF
    have hncHDF : ¬ Collinear H D F := by
      rintro ⟨n, hHn, hDn, hFn⟩
      have hnl₀ : n = l₀ := ElemPlane.line_unique hHD hHn hDn hHl₀ hDl₀
      exact hFl₀ (hnl₀ ▸ hFn)
    by_cases hHray : OnRay D E H
    · -- Case 1: transfer `∠HDF` directly and rename `H → E` by arm-invariance
      obtain ⟨G, hGnc, hGang, hGside⟩ :=
        transfer_of_right_leg hAB hABC hncHDF hrDHF
      exact ⟨G, hGnc, angCong_trans' (ElemAngleArm.arm hHray hHD) hGang, hGside⟩
    · -- Case 2: the supplement configuration
      have hEH : E ≠ H := fun he => hHray (he ▸ onRay_self D E : OnRay D E H)
      rcases ElemPlane.btw_total hDl₀ hEl₀ hHl₀ hDE hEH hDH with hb | hb | hb
      · exact absurd (onRay_of_btw hb) hHray
      · -- `Btw E D H`
        have hCA : C ≠ A := fun he => hCl (he ▸ hAl)
        obtain ⟨C₂, hCC₂⟩ := ElemPlane.btw_extend hCA
        have hC₂l : ¬ On C₂ l := not_on_extend hCC₂ hAl hCl
        obtain ⟨G₁, hG₁nc, hG₁ang, hG₁side⟩ :=
          transfer_of_right_leg hAB (not_collinear_of_off_line hAB hAl hBl hC₂l)
            hncHDF hrDHF
        have hG₁l : ¬ On G₁ l := fun h => hG₁nc ⟨l, hAl, hBl, h⟩
        have hG₁A : G₁ ≠ A := fun he => hG₁l (he ▸ hAl)
        obtain ⟨G, hG₁AG⟩ := ElemPlane.btw_extend hG₁A
        have hGl : ¬ On G l := not_on_extend hG₁AG hAl hG₁l
        have hncG₁AB : ¬ Collinear G₁ A B := fun ⟨n, h1, h2, h3⟩ => hG₁nc ⟨n, h2, h3, h1⟩
        have hc : AngCong H D F G₁ A B :=
          angCong_trans' hG₁ang (ElemPlane.angCong_rev B A G₁)
        have hsupp : AngCong F D E B A G :=
          supplements_cong (ElemPlane.btw_symm hb) hG₁AG hncHDF hncG₁AB hc
        refine ⟨G, not_collinear_of_off_line hAB hAl hBl hGl,
          angCong_trans' (ElemPlane.angCong_rev E D F) hsupp, ?_⟩
        intro l' hAl' hBl'
        rw [ElemPlane.line_unique hAB hAl' hBl' hAl hBl]
        have hsG₁C₂ : SameSide l G₁ C₂ := hG₁side l hAl hBl
        have hsepCC₂ : Sep l C C₂ := ⟨hCl, hC₂l, A, hAl, hCC₂⟩
        have hsepG₁G : Sep l G₁ G := ⟨hG₁l, hGl, A, hAl, hG₁AG⟩
        have hsepG₁C : Sep l G₁ C :=
          sep_symm (sep_of_sep_of_sameSide hsepCC₂ (sameSide_symm hsG₁C₂))
        exact ⟨hGl, hCl, ElemPlane.two_sides hG₁l hGl hCl hsepG₁G.2.2 hsepG₁C.2.2⟩
      · exact absurd (onRay_of_btw_mid hb) hHray

/--
**Proposition 1.8 (SSS), in Euclid order.**

> "If two triangles have two sides equal to two sides, respectively, and also have the base
> equal to the base, then they will also have equal the angles encompassed by the equal
> straight-lines."

This is the research theorem of `research/FORMALISATION_REPORT.md`.  Its type matches
canonical V4 `Elements.prop_I_8` in substance — same eight neutral interfaces, same two
noncollinearity premises, same three side congruences, same conclusion, no added
hypothesis — and its **complete compiled dependency closure contains no numbered Book I
proposition later than I.7**.  The measured numbered set is recorded in
`research/NUMBERED_PROPOSITION_CERTIFICATE.json`.

The proof: transfer `∠EDF` onto the ray `A→B` on `C`'s side (the specialised copy above),
cut off `AC* ≅ DF` along the copied arm, and observe

1. `∠BAC* ≅ ∠EDF` by construction and arm-invariance, so SAS on `ABC*` versus `DEF` gives
   `BC* ≅ EF`;
2. hence `AC* ≅ AC` and `BC* ≅ BC`, by C.N. 1 through the given congruences;
3. `C*` lies on a non-origin point of the ray `A→G`, hence off `AB` and on `G`'s side of it,
   hence — by transitivity of same-sidedness — on `C`'s side; so **I.7** gives `C* = C`;
4. and the conclusion is (1) with `C*` rewritten to `C`.

Step 3 is the step Euclid performs by superposition, and I.7 is what he cites there.

Neither `Elements.prop_I_8` nor `Elements.prop_I_8_of_angle_transfer` nor
`Elements.prop_I_8_parallel` nor `I8Derivation.prop_I_8_neutral` nor any `SSSHyp`-carrying
declaration is called: step 2's body is inlined from `Elements.prop_I_8_of_angle_transfer`
rather than applied, because applying it would drag `Elements.AngleTransferHyp` into the
closure. -/
theorem prop_I_8_euclid_order [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D E F : P} (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hAB : SegCong A B D E) (hAC : SegCong A C D F) (hBC : SegCong B C E F) :
    AngCong B A C E D F := by
  have hAneB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hEDF : ¬ Collinear E D F := fun ⟨m, h₁, h₂, h₃⟩ => hDEF ⟨m, h₂, h₁, h₃⟩
  have hDF : D ≠ F := ne₁₃_of_not_collinear hDEF
  -- the copied angle, on `C`'s side of `AB`
  obtain ⟨G, hABG, hang, hside⟩ := angle_copy_for_I8 hAneB hEDF hABC
  have hAneG : A ≠ G := ne₁₃_of_not_collinear hABG
  -- cut off `AC* ≅ DF` along the copied arm
  obtain ⟨C', hC'ray, hC'A, hAC'⟩ := segment_transfer (P := P) hAneG hDF
  obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAneB
  have hGl : ¬ On G l := fun h => hABG ⟨l, hAl, hBl, h⟩
  have hCl : ¬ On C l := fun h => hABC ⟨l, hAl, hBl, h⟩
  have hC'l : ¬ On C' l := not_on_of_onRay_of_not_on hC'ray hC'A hAl hGl
  have hnABC' : ¬ Collinear A B C' := not_collinear_of_off_line hAneB hAl hBl hC'l
  -- (1) the angle at `A` of the constructed triangle is the given angle at `D`
  have harm : AngCong G A B C' A B := ElemAngleArm.arm hC'ray hC'A
  have hBAG : AngCong B A G B A C' :=
    angCong_trans' (ElemPlane.angCong_rev B A G)
      (angCong_trans' harm (ElemPlane.angCong_rev C' A B))
  have hangC' : AngCong B A C' E D F := angCong_symm (angCong_trans' hang hBAG)
  -- (2) SAS on `ABC' ↔ DEF`
  obtain ⟨hBC', -, -⟩ := ElemSAS.sas hnABC' hDEF hAB hAC' hangC'
  -- (3) `C'` and `C` are equidistant from both ends of `AB`, and on one side of it
  have hAeq : SegCong A C' A C := segCong_trans' hAC' (segCong_symm hAC)
  have hBeq : SegCong B C' B C := segCong_trans' hBC' (segCong_symm hBC)
  have hss : SameSide l C' C :=
    sameSide_trans (sameSide_of_onRay hAl hC'ray hC'A hGl hC'l) (hside l hAl hBl)
  -- (4) I.7 collapses the two apexes, and (1) is the conclusion
  have hC'C : C' = C := prop_I_7 hAneB hAl hBl hss hAeq hBeq
  exact hC'C ▸ hangC'

/-! ## Audit

`#print axioms` detects `axiom`/`sorry` reaching a declaration and **nothing else**; in
particular it is blind to a surviving named-hypothesis binder and to proposition order.  The
`#check` below is the guard that matters for the theorem's *type*: it prints the fully
elaborated signature, so a smuggled `[ElemParallel P]` or a surviving hypothesis parameter
would change the guarded string and fail the build.

Proposition order is a property of the *proof term*, which no `#print`/`#check` can see.  It
is established separately and mechanically by `tools/lean/DepAudit.lean`, whose output is
`research/DEPENDENCY_CLOSURE.json` and
`research/NUMBERED_PROPOSITION_CERTIFICATE.json`. -/

/-- info: 'EuclidOrderI8.prop_I_8_euclid_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_8_euclid_order

/--
info: @prop_I_8_euclid_order : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C D E F : P},
  ¬Collinear A B C → ¬Collinear D E F → SegCong A B D E → SegCong A C D F → SegCong B C E F → AngCong B A C E D F
-/
#guard_msgs in
#check @prop_I_8_euclid_order

end EuclidOrderI8
