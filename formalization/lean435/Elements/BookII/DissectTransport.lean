module

public import Elements.BookII.Vocabulary

@[expose] public section


/-!
# Book II — dissection transport: what the area layer can and cannot carry across `FigEq`

**Investigation module** (`books/book-ii/repair-v2/DISSECT_TRANSPORT.md`).  Nothing here is
consumed by a proposition; the file names two principles, proves what is provable about them
at the class base, and leaves their refutation to the model
(`books/book-ii/repair-v2/DissectTransportCountermodel.lean`, kernel-checked over ℂ).

## The question

`cn2_fig` (`Axioms.lean:1382`) compares two dissected wholes through part lists of equal length
that are pairwise `FigEq`.  Nothing in `ElemArea` lets `FigEq q T` carry a dissection of `T`
over to `q`: the class speaks of `FigEq` between figures and of `Dissect` of figures, and has
no axiom whose conclusion is a `Dissect` of a figure that was not already dissected.  The
principle that would close the gap is named here:

* `TransportAll P` — `FigEq q T → Dissect T ts → ∃ qs, Dissect q qs ∧ Forall2 FigEq qs ts`;
* `TransportConvex P` — the same, for a convex `q`.

`TransportAll` is the naive reading and fails for a reason that has nothing to do with area:
`FigEq` relates arbitrary vertex lists, `Dissect` only accepted figures
(`dissect_allDistinct` below), and the model has non-simple lists of any prescribed area.
`TransportConvex` is the form that matters, because every figure a Book II proof would want
to refine is a *part* of some dissection, and parts are convex (`dissect_parts_convex`).

## What is proved here

* `dissect_parts_convex`, `dissect_allDistinct` — structural facts about `Dissect`, over
  `ElemPlane` alone.  The first says the only figures that ever need transport are convex;
  the second is what refutes `TransportAll` in any model with a non-simple list.
* `sumOf_refine` — **refinement of an actual sub-dissection is available** (it is the
  `Dissect.refine` constructor read through `SumOf`).  Transport is *not* the same thing: it
  asks to refine a part that is merely `FigEq` to a dissected figure.
* `figEq_of_common_carrier`, `eqSum_of_double_carrier`, `exceedsBy_of_carrier`,
  `fallsShortBy_of_carrier` — **the Route β comparisons need no transport.**  What they need
  is one figure `Z`, equal to the compared figure, carrying *two actual dissections*, one
  per grouping.  For II.9 and II.10 such a `Z` is Euclid's own square on `AF` with the two
  Prop.-1.47 dissections it already has (details in `DISSECT_TRANSPORT.md` §4).

## What is not here, and why

No proof of `TransportConvex`.  It is **false at `[ElemArea P]`** — refuted in the model file
by an `ElemArea ℂ` instance on the shipped plane whose `FigEq` is equality of doubled area
modulo the integers — and its status at the full Book I base is (c) of the investigation:
derivable, as far as the analysis goes, only through the application-of-areas apparatus
(`applied_parallelogram_list`, `prop_I_44_exists`) under class binders II.4–II.10 do not
carry.  No class, no field, no axiom is added; nothing under `elements/Elements/BookI*`,
`Vocabulary.lean` or `PII_*.lean` is touched.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  The two transport principles, named -/

/-- **Dissection transport, unrestricted.**  Whatever is equal to a dissected figure is
dissected into parts equal to its parts.  Refuted in the shipped ℂ model for a non-simple
`q` (`dissect_allDistinct` + any list of the right area), independently of the area layer. -/
def TransportAll (P : Type u) [ElemPlane P] [ElemArea P] : Prop :=
  ∀ (q T : Fig P) (ts : List (Fig P)), FigEq q T → Dissect T ts →
    ∃ qs : List (Fig P), Dissect q qs ∧ Forall2 FigEq qs ts

/-- **Dissection transport, for a convex figure.**  The form every Book II refinement would
need: the figure to be refined is always a part of a dissection, hence convex. -/
def TransportConvex (P : Type u) [ElemPlane P] [ElemArea P] : Prop :=
  ∀ (q T : Fig P) (ts : List (Fig P)), ConvexFig q → FigEq q T → Dissect T ts →
    ∃ qs : List (Fig P), Dissect q qs ∧ Forall2 FigEq qs ts

theorem transportConvex_of_transportAll [ElemArea P] (h : TransportAll P) :
    TransportConvex P :=
  fun q T ts _ hq hT => h q T ts hq hT

/-! ## §2  Structural facts about `Dissect` — no area class -/

/-- Every triangle of a certified triangulation is a convex figure: the leaves carry
convexity, and a split only concatenates leaves. -/
theorem certifiedTriangulation_convex {F : Fig P} {ts : List (P × P × P)}
    (h : I45Research.CertifiedTriangulation F ts) :
    ∀ t ∈ ts, ConvexFig (I45Research.triFig t) := by
  induction h with
  | triangle _ hcv =>
    intro t ht
    rcases List.mem_singleton.1 ht with rfl
    exact hcv
  | split _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact ih₁ t h
    · exact ih₂ t h

/-- **Parts of a dissection are convex.**  `refl` demands it of the whole, `cut` and `glue` of
the two pieces (the V6 widening relaxes only the figure being cut), `refine` inherits it, and
`triangulated` has convex leaves.  This is `ElementsModel.dissect_parts` stated once for
every model: it is what makes `TransportConvex` the relevant principle. -/
theorem dissect_parts_convex {F : Fig P} {ps : List (Fig P)} (h : Dissect F ps) :
    ∀ Q ∈ ps, ConvexFig Q := by
  induction h with
  | refl hc =>
    intro Q hQ
    rcases List.mem_singleton.1 hQ with rfl
    exact hc
  | cut _ hcut ih =>
    intro Q hQ
    rcases List.mem_append.1 hQ with h | h
    · exact ih Q (List.mem_append.2 (Or.inl h))
    · rcases List.mem_cons.1 h with rfl | h
      · exact hcut.2.1
      · rcases List.mem_cons.1 h with rfl | h
        · exact hcut.2.2.1
        · exact ih Q (List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inr h))))
  | glue _ _ _ ih₁ ih₂ =>
    intro Q hQ
    rcases List.mem_append.1 hQ with h | h
    · exact ih₁ Q h
    · exact ih₂ Q h
  | refine _ _ ih₁ ih₂ =>
    intro Q hQ
    rcases List.mem_append.1 hQ with h | h
    · rcases List.mem_append.1 h with h | h
      · exact ih₁ Q (List.mem_append.2 (Or.inl h))
      · exact ih₂ Q h
    · exact ih₁ Q (List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inr h))))
  | triangulated hct =>
    intro Q hQ
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hQ
    exact certifiedTriangulation_convex hct t ht

/-- The figure of a certified triangulation has no repeated vertex. -/
theorem certifiedTriangulation_allDistinct {F : Fig P} {ts : List (P × P × P)}
    (h : I45Research.CertifiedTriangulation F ts) : AllDistinct F := by
  cases h with
  | triangle _ hcv => exact hcv.2.1
  | split hs _ _ _ _ _ _ => exact hs.2.1

/-- **Only accepted figures are ever dissected.**  Every constructor demands, of the whole,
either convexity (`refl`), the `CutWhole` disjunction (`glue`), a certificate
(`triangulated`), or a prior dissection (`cut`, `refine`) — and each of these carries
`AllDistinct`.  So a list with a repeated vertex has no dissection at all, whatever
`FigEq` says about it.  This is the whole content of the refutation of `TransportAll`. -/
theorem dissect_allDistinct {F : Fig P} {ps : List (Fig P)} (h : Dissect F ps) :
    AllDistinct F := by
  induction h with
  | refl hc => exact hc.2.1
  | cut _ _ ih => exact ih
  | glue hcut _ _ _ _ =>
    rcases hcut.1 with hc | ⟨hs, _⟩
    · exact hc.2.1
    · exact hs.2.1
  | refine _ _ ih _ => exact ih
  | triangulated hct => exact certifiedTriangulation_allDistinct hct

/-! ## §3  What *is* available: refinement of actual sub-dissections, and common carriers -/

section Carriers

variable [ElemArea P]

/-- AUXILIARY.  `Forall2 FigEq` is reflexive (C.N. 4 through `figEq_refl`). -/
theorem forall2_figEq_refl : ∀ l : List (Fig P), Forall2 FigEq l l
  | [] => trivial
  | F :: l => ⟨figEq_refl F, forall2_figEq_refl l⟩

/-- AUXILIARY.  `Forall2 FigEq` is compatible with concatenation. -/
theorem forall2_figEq_append {as bs cs ds : List (Fig P)}
    (h₁ : Forall2 FigEq as bs) (h₂ : Forall2 FigEq cs ds) :
    Forall2 FigEq (as ++ cs) (bs ++ ds) := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact h₂
    | cons _ _ => exact False.elim h₁
  | cons _ as ih =>
    cases bs with
    | nil => exact False.elim h₁
    | cons _ bs => exact ⟨h₁.1, ih h₁.2⟩

/-- AUXILIARY.  `Forall2 FigEq` is transitive (C.N. 1). -/
theorem forall2_figEq_trans {ps qs rs : List (Fig P)}
    (h₁ : Forall2 FigEq ps qs) (h₂ : Forall2 FigEq qs rs) : Forall2 FigEq ps rs := by
  induction ps generalizing qs rs with
  | nil =>
    cases qs with
    | nil =>
      cases rs with
      | nil => trivial
      | cons _ _ => exact False.elim h₂
    | cons _ _ => exact False.elim h₁
  | cons _ ps ih =>
    cases qs with
    | nil => exact False.elim h₁
    | cons _ qs =>
      cases rs with
      | nil => exact False.elim h₂
      | cons _ rs => exact ⟨figEq_trans h₁.1 h₂.1, ih h₁.2 h₂.2⟩

/-- A sum of `ps` is a sum of any list entrywise equal to `ps`. -/
theorem sumOf_congr_parts {U : Fig P} {ps qs : List (Fig P)} (hU : SumOf U ps)
    (h : Forall2 FigEq ps qs) : SumOf U qs := by
  obtain ⟨us, hd, hus⟩ := hU
  exact ⟨us, hd, forall2_figEq_trans hus h⟩

/-- **Refinement of an actual sub-dissection.**  If a *part* `G` of a dissection of `U` is
itself a sum of `qs`, then `U` is a sum of the list with `G` replaced by `qs`.  This is the
`Dissect.refine` constructor (`Axioms.lean`) read through `SumOf`, and it is exactly what
transport would extend: here `G` is dissected, there `G` would only be `FigEq` to something
dissected.  The gap between this theorem and `TransportConvex` is the whole finding. -/
theorem sumOf_refine {U G : Fig P} {pre post qs : List (Fig P)}
    (hU : Dissect U (pre ++ G :: post)) (hG : SumOf G qs) :
    SumOf U (pre ++ qs ++ post) := by
  obtain ⟨gs, hdG, hgs⟩ := hG
  refine ⟨pre ++ gs ++ post, Dissect.refine hU hdG, ?_⟩
  exact forall2_figEq_append (forall2_figEq_append (forall2_figEq_refl pre) hgs)
    (forall2_figEq_refl post)

/-- **The common-carrier principle.**  Two sums are equal when some one figure is a sum in
both groupings.  This is two applications of C.N. 2 through the parts and one of C.N. 1; it
is the shape every Route β comparison reduces to, and it asks for *two actual dissections of
one figure*, never for a dissection to be carried across `FigEq`. -/
theorem figEq_of_common_carrier {U Z W : Fig P} {ps qs : List (Fig P)}
    (hU : SumOf U ps) (hZ₁ : SumOf Z ps) (hZ₂ : SumOf Z qs) (hW : SumOf W qs) : FigEq U W :=
  figEq_trans (figEq_of_sumOf_sumOf hU hZ₁) (figEq_of_sumOf_sumOf hZ₂ hW)

/-- **II.9's and II.10's conclusion from a doubled carrier.**  If `U` is equal to a figure
`Z` divided into two parts, each of which is equal to *some* realized sum of `ps`, then `U`
is equal to every figure composed of two copies of any sum `V` of `ps`.  The two parts need
not be dissected themselves — only equal to dissected figures — because they are compared
to `V` as magnitudes (`figEq_of_sumOf_sumOf`) and to `W`'s two parts by C.N. 2. -/
theorem eqSum_of_double_carrier {U Z z₁ z₂ V : Fig P} {ps : List (Fig P)}
    (hU : FigEq U Z) (hZ : Dissect Z [z₁, z₂])
    (h₁ : ∃ Z₁ : Fig P, FigEq z₁ Z₁ ∧ SumOf Z₁ ps)
    (h₂ : ∃ Z₂ : Fig P, FigEq z₂ Z₂ ∧ SumOf Z₂ ps)
    (hV : SumOf V ps) :
    ∀ W : Fig P, SumOf W [V, V] → FigEq U W := by
  intro W hW
  obtain ⟨Z₁, hz₁, hZ₁⟩ := h₁
  obtain ⟨Z₂, hz₂, hZ₂⟩ := h₂
  obtain ⟨ws, hdW, hws⟩ := hW
  match ws, hws with
  | [w₁, w₂], ⟨hw₁, hw₂, _⟩ =>
    have e₁ : FigEq z₁ w₁ :=
      figEq_trans hz₁ (figEq_trans (figEq_of_sumOf_sumOf hZ₁ hV) (figEq_symm hw₁))
    have e₂ : FigEq z₂ w₂ :=
      figEq_trans hz₂ (figEq_trans (figEq_of_sumOf_sumOf hZ₂ hV) (figEq_symm hw₂))
    exact figEq_trans hU (ElemArea.cn2_fig hZ hdW ⟨e₁, e₂, trivial⟩)

/-- **II.12's `ExceedsBy` from a carrier.**  If `S` is equal to a figure `Z` divided into a
part equal to some realized sum of `ps` and a part equal to `T`, then `S` exceeds every sum
`Q` of `ps` by `T`.  The comparison conjunct is `figLt_of_sumOf_pair`, as in Route β. -/
theorem exceedsBy_of_carrier {S Z z₁ z₂ Q T : Fig P} {ps : List (Fig P)}
    (hS : FigEq S Z) (hZ : Dissect Z [z₁, z₂])
    (h₁ : ∃ Z₁ : Fig P, FigEq z₁ Z₁ ∧ SumOf Z₁ ps) (h₂ : FigEq z₂ T)
    (hQ : SumOf Q ps) : ExceedsBy Q T S := by
  refine ⟨fun W hW => ?_, fun W hW => figLt_of_sumOf_pair hW⟩
  obtain ⟨Z₁, hz₁, hZ₁⟩ := h₁
  obtain ⟨ws, hdW, hws⟩ := hW
  match ws, hws with
  | [w₁, w₂], ⟨hw₁, hw₂, _⟩ =>
    have e₁ : FigEq z₁ w₁ :=
      figEq_trans hz₁ (figEq_trans (figEq_of_sumOf_sumOf hZ₁ hQ) (figEq_symm hw₁))
    have e₂ : FigEq z₂ w₂ := figEq_trans h₂ (figEq_symm hw₂)
    exact figEq_trans hS (ElemArea.cn2_fig hZ hdW ⟨e₁, e₂, trivial⟩)

/-- **II.13's `FallsShortBy` from a carrier** — the mirror, through
`fallsShortBy_iff_exceedsBy`. -/
theorem fallsShortBy_of_carrier {Q Z z₁ z₂ F T : Fig P} {ps : List (Fig P)}
    (hQ : FigEq Q Z) (hZ : Dissect Z [z₁, z₂])
    (h₁ : ∃ Z₁ : Fig P, FigEq z₁ Z₁ ∧ SumOf Z₁ ps) (h₂ : FigEq z₂ T)
    (hF : SumOf F ps) : FallsShortBy Q T F :=
  fallsShortBy_iff_exceedsBy.2 (exceedsBy_of_carrier hQ hZ h₁ h₂ hF)

end Carriers

end Elements
