/-
Version-independent transport certificate for the Lean 4.31 -> 4.35 `Decidable` change.
Written for the independent review, outside both protected source trees.
The SAME BYTES are compiled against the frozen 4.31 package and against the 4.35 port.

The audit's CoreSemantics.lean proves generic facts about `ite`/`dite`/`Bool.and` but mentions no
project constant and has no lemma about `decide`.  Its `Decidable`-dependent project entry points are
exactly `Elements.I45Research.crossings` (via `decide`, `Classical.propDecidable`, `List.countP`)
and `Elements.Forall2` (via `_sparseCasesOn_*`, `Nat.hasNotBit`, `Nat.land`).  This file gives
each one a characterisation that does not mention `Decidable` at all, proved separately in each
version.  The characterising definitions below are compared across versions, with their complete
transitive closures, by scripts/certificate_compare.py.
-/
import Elements
import Elements.BookII
import Lean

namespace ReviewCert

universe u v

open Elements Elements.I45Research

/-! ## A. Laws of `Decidable`, for an ARBITRARY instance -/

theorem decide_true_iff {p : Prop} (d : Decidable p) : (@decide p d = true) ↔ p :=
  ⟨fun h => @of_decide_eq_true p d h, fun h => @decide_eq_true p d h⟩

theorem decide_false_iff {p : Prop} (d : Decidable p) : (@decide p d = false) ↔ ¬p :=
  ⟨fun h => @of_decide_eq_false p d h, fun h => @decide_eq_false p d h⟩

theorem decision_unique {p : Prop} (d e : Decidable p) : d = e := Subsingleton.elim d e

theorem ite_of_true {α : Sort u} {c : Prop} (d : Decidable c) (h : c) (t e : α) :
    @ite α c d t e = t := by
  have : d = isTrue h := Subsingleton.elim _ _
  subst this; rfl

theorem ite_of_false {α : Sort u} {c : Prop} (d : Decidable c) (h : ¬c) (t e : α) :
    @ite α c d t e = e := by
  have : d = isFalse h := Subsingleton.elim _ _
  subst this; rfl

theorem dite_of_true {α : Sort u} {c : Prop} (d : Decidable c) (h : c) (t : c → α) (e : ¬c → α) :
    @dite α c d t e = t h := by
  have : d = isTrue h := Subsingleton.elim _ _
  subst this; rfl

theorem dite_of_false {α : Sort u} {c : Prop} (d : Decidable c) (h : ¬c) (t : c → α) (e : ¬c → α) :
    @dite α c d t e = e h := by
  have : d = isFalse h := Subsingleton.elim _ _
  subst this; rfl

/-- `Bool.and`: the full truth table; four kernel `rfl`s. -/
theorem and_table :
    Bool.and false false = false ∧ Bool.and false true = false ∧
    Bool.and true false = false ∧ Bool.and true true = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## B. `List.countP` by its recursion equations (the `cond` vs `if` change) -/

theorem countP_nil_eq {α : Type u} (p : α → Bool) : List.countP p [] = 0 := rfl

theorem countP_cons_true {α : Type u} (p : α → Bool) (a : α) (l : List α) (h : p a = true) :
    List.countP p (a :: l) = List.countP p l + 1 := by
  rw [List.countP_cons_of_pos h]

theorem countP_cons_false {α : Type u} (p : α → Bool) (a : α) (l : List α) (h : ¬ p a = true) :
    List.countP p (a :: l) = List.countP p l := by
  rw [List.countP_cons_of_neg h]

/-! ## C. A Decidable-free counting relation -/

/-- `CountIs p l n`: exactly `n` entries of `l` satisfy `p`.  No `Decidable` occurs here. -/
inductive CountIs {α : Type u} (p : α → Prop) : List α → Nat → Prop where
  | nil : CountIs p [] 0
  | hit {a : α} {l : List α} {n : Nat} : p a → CountIs p l n → CountIs p (a :: l) (n + 1)
  | miss {a : α} {l : List α} {n : Nat} : ¬ p a → CountIs p l n → CountIs p (a :: l) n

theorem countIs_functional {α : Type u} {p : α → Prop} {l : List α} {n m : Nat}
    (h₁ : CountIs p l n) (h₂ : CountIs p l m) : n = m := by
  induction h₁ generalizing m with
  | nil => cases h₂; rfl
  | hit ha _ ih =>
    cases h₂ with
    | hit _ h => rw [ih h]
    | miss hn _ => exact absurd ha hn
  | miss hn _ ih =>
    cases h₂ with
    | hit ha _ => exact absurd ha hn
    | miss _ h => exact ih h

/-- Any `Bool`-valued function reflecting `p` counts `p`. -/
theorem countP_countIs {α : Type u} (p : α → Prop) (b : α → Bool)
    (hb : ∀ a, b a = true ↔ p a) (l : List α) : CountIs p l (List.countP b l) := by
  induction l with
  | nil => exact CountIs.nil
  | cons a t ih =>
    by_cases h : b a = true
    · rw [countP_cons_true b a t h]; exact CountIs.hit ((hb a).1 h) ih
    · rw [countP_cons_false b a t h]; exact CountIs.miss (fun hp => h ((hb a).2 hp)) ih

/-! ## D. The geometric entry point: `crossings`, `Inside` -/

section Geometry
variable {P : Type u} [ElemPlane P]

/-- `crossings` is THE number of boundary edges met, for every toolchain's `Decidable`. -/
theorem crossings_spec (F : Fig P) (Z W : P) :
    CountIs (RayMeetsEdge Z W) (figEdges F) (crossings F Z W) := by
  unfold crossings
  exact countP_countIs _ _ (fun e => decide_true_iff _) _

/-- Oddness with no `%` and no `Decidable`. -/
def OddBy {P : Type u} [ElemPlane P] (F : Fig P) (Z W : P) : Prop :=
  ∃ n k : Nat, CountIs (RayMeetsEdge Z W) (figEdges F) n ∧ n = k + k + 1

/-- The Decidable-free twin of `Inside`. -/
def InsideFree {P : Type u} [ElemPlane P] (F : Fig P) (Z : P) : Prop :=
  ¬ OnBoundary F Z ∧ ∃ W : P, Z ≠ W ∧ RayGeneric F Z W ∧ OddBy F Z W

theorem odd_iff (F : Fig P) (Z W : P) : crossings F Z W % 2 = 1 ↔ OddBy F Z W := by
  constructor
  · intro h
    refine ⟨crossings F Z W, crossings F Z W / 2, crossings_spec F Z W, ?_⟩
    omega
  · rintro ⟨n, k, hn, hk⟩
    have : crossings F Z W = n := countIs_functional (crossings_spec F Z W) hn
    omega

/-- **`Inside` is the same relation in both toolchains.** -/
theorem inside_iff_free (F : Fig P) (Z : P) : Inside F Z ↔ InsideFree F Z := by
  unfold Inside InsideFree
  constructor
  · rintro ⟨hb, W, hne, hg, ho⟩
    exact ⟨hb, W, hne, hg, (odd_iff F Z W).1 ho⟩
  · rintro ⟨hb, W, hne, hg, ho⟩
    exact ⟨hb, W, hne, hg, (odd_iff F Z W).2 ho⟩

/-- The list arguments of `crossings`: for concrete data the value is forced. -/
theorem crossings_eq_of_count {F : Fig P} {Z W : P} {n : Nat}
    (h : CountIs (RayMeetsEdge Z W) (figEdges F) n) : crossings F Z W = n :=
  countIs_functional (crossings_spec F Z W) h

end Geometry

/-! ## E. The sparse-matcher entry point: `Forall2` -/

/-- Decidable- and bit-free twin of `Forall2`. -/
inductive Forall2I {α : Type u} (R : α → α → Prop) : List α → List α → Prop where
  | nil : Forall2I R [] []
  | cons {a b : α} {as bs : List α} : R a b → Forall2I R as bs → Forall2I R (a :: as) (b :: bs)

theorem forall2_nil_nil {α : Type u} (R : α → α → Prop) : Forall2 R [] [] ↔ True :=
  Iff.of_eq (by unfold Forall2; rfl)

theorem forall2_cons_cons {α : Type u} (R : α → α → Prop) (a b : α) (as bs : List α) :
    Forall2 R (a :: as) (b :: bs) ↔ (R a b ∧ Forall2 R as bs) :=
  Iff.of_eq (by simp only [Forall2])

theorem forall2_nil_cons {α : Type u} (R : α → α → Prop) (b : α) (bs : List α) :
    Forall2 R [] (b :: bs) ↔ False :=
  Iff.of_eq (by simp only [Forall2])

theorem forall2_cons_nil {α : Type u} (R : α → α → Prop) (a : α) (as : List α) :
    Forall2 R (a :: as) [] ↔ False :=
  Iff.of_eq (by simp only [Forall2])

theorem forall2_iff_free {α : Type u} (R : α → α → Prop) (as bs : List α) :
    Forall2 R as bs ↔ Forall2I R as bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨fun _ => Forall2I.nil, fun _ => (forall2_nil_nil R).2 trivial⟩
    | cons b bs =>
      exact ⟨fun h => ((forall2_nil_cons R b bs).1 h).elim, fun h => by cases h⟩
  | cons a as ih =>
    cases bs with
    | nil => exact ⟨fun h => ((forall2_cons_nil R a as).1 h).elim, fun h => by cases h⟩
    | cons b bs =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨hr, ht⟩ := (forall2_cons_cons R a b as bs).1 h
        exact Forall2I.cons hr ((ih bs).1 ht)
      · cases h with
        | cons hr ht => exact (forall2_cons_cons R a b as bs).2 ⟨hr, (ih bs).2 ht⟩

/-! ## F. Natural number operations, for completeness of the record -/

theorem mod_spec (n m : Nat) (hm : 0 < m) : n % m < m ∧ m * (n / m) + n % m = n :=
  ⟨Nat.mod_lt n hm, Nat.div_add_mod n m⟩

/-! ## H. The complete twin of the affected cone

Exactly 25 of the 132 project constants in the union of the 62 statement closures reach `Inside`
or `Forall2`.  Six of those are inductive types or classes, where substitution alone is not available, so
each receives a twin declaration and a two-way map.  None of the twins below mentions `Decidable`. -/

section Twins

variable {P : Type u} [ElemPlane P]

def ChordInsideFree {P : Type u} [ElemPlane P] (F : Fig P) (A B : P) : Prop :=
  ∀ Z : P, Btw A Z B → InsideFree F Z

theorem chordInside_iff_free (F : Fig P) (A B : P) : ChordInside F A B ↔ ChordInsideFree F A B :=
  ⟨fun h Z hz => (inside_iff_free F Z).1 (h Z hz), fun h Z hz => (inside_iff_free F Z).2 (h Z hz)⟩

structure GIDFree {P : Type u} [ElemPlane P] (F : Fig P) (A B : P) : Prop where
  memA : A ∈ F
  memB : B ∈ F
  ne : A ≠ B
  nonadj : ¬ VertAdj F A B
  visible : BoundaryVisible F A B
  inside : ChordInsideFree F A B

theorem gid_iff_free (F : Fig P) (A B : P) : GeometricInternalDiagonal F A B ↔ GIDFree F A B :=
  ⟨fun h => ⟨h.memA, h.memB, h.ne, h.nonadj, h.visible, (chordInside_iff_free F A B).1 h.inside⟩,
   fun h => ⟨h.memA, h.memB, h.ne, h.nonadj, h.visible, (chordInside_iff_free F A B).2 h.inside⟩⟩

inductive CertTriFree {P : Type u} [ElemPlane P] : Fig P → List (P × P × P) → Prop where
  | triangle {A B C : P} :
      ¬ Collinear A B C → ConvexFig ([A, B, C] : Fig P) →
      CertTriFree ([A, B, C] : Fig P) [(A, B, C)]
  | split {F G₁ G₂ : Fig P} {A B : P} {α β : List P} {ts₁ ts₂ : List (P × P × P)} :
      SimpleRectilinearFig F →
      ArcSplit F A α B β →
      GIDFree F A B →
      NormalizedArcChild F A α B G₁ →
      NormalizedArcChild F B β A G₂ →
      CertTriFree G₁ ts₁ →
      CertTriFree G₂ ts₂ →
      CertTriFree F (ts₁ ++ ts₂)

theorem certTri_iff_free (F : Fig P) (ts : List (P × P × P)) :
    CertifiedTriangulation F ts ↔ CertTriFree F ts := by
  constructor
  · intro h
    induction h with
    | triangle a b => exact CertTriFree.triangle a b
    | split s a g n₁ n₂ _ _ i₁ i₂ =>
      exact CertTriFree.split s a ((gid_iff_free _ _ _).1 g) n₁ n₂ i₁ i₂
  · intro h
    induction h with
    | triangle a b => exact CertifiedTriangulation.triangle a b
    | split s a g n₁ n₂ _ _ i₁ i₂ =>
      exact CertifiedTriangulation.split s a ((gid_iff_free _ _ _).2 g) n₁ n₂ i₁ i₂

inductive DissectFree {P : Type u} [ElemPlane P] : Fig P → List (Fig P) → Prop where
  | refl {F : Fig P} : ConvexFig F → DissectFree F [F]
  | cut {F G G₁ G₂ : Fig P} {X Y : P} {pre post : List (Fig P)} :
      DissectFree F (pre ++ G :: post) → Cut G X Y G₁ G₂ →
      DissectFree F (pre ++ G₁ :: G₂ :: post)
  | glue {F F₁ F₂ : Fig P} {X Y : P} {ps qs : List (Fig P)} :
      Cut F X Y F₁ F₂ → DissectFree F₁ ps → DissectFree F₂ qs → DissectFree F (ps ++ qs)
  | refine {F G : Fig P} {pre post qs : List (Fig P)} :
      DissectFree F (pre ++ G :: post) → DissectFree G qs →
      DissectFree F (pre ++ qs ++ post)
  | triangulated {F : Fig P} {ts : List (P × P × P)} :
      CertTriFree F ts → DissectFree F (ts.map triFig)

theorem dissect_iff_free (F : Fig P) (ps : List (Fig P)) : Dissect F ps ↔ DissectFree F ps := by
  constructor
  · intro h
    induction h with
    | refl c => exact DissectFree.refl c
    | cut _ c i => exact DissectFree.cut i c
    | glue c _ _ i₁ i₂ => exact DissectFree.glue c i₁ i₂
    | refine _ _ i₁ i₂ => exact DissectFree.refine i₁ i₂
    | triangulated c => exact DissectFree.triangulated ((certTri_iff_free _ _).1 c)
  · intro h
    induction h with
    | refl c => exact Dissect.refl c
    | cut _ c i => exact Dissect.cut i c
    | glue c _ _ i₁ i₂ => exact Dissect.glue c i₁ i₂
    | refine _ _ i₁ i₂ => exact Dissect.refine i₁ i₂
    | triangulated c => exact Dissect.triangulated ((certTri_iff_free _ _).2 c)

/-- Decidable-free twin of the class `ElemArea`. -/
structure ElemAreaFree (P : Type u) [ElemPlane P] where
  FigEq : Fig P → Fig P → Prop
  cn1_fig : ∀ {F G H : Fig P}, FigEq F G → FigEq F H → FigEq G H
  cn2_fig : ∀ {F G : Fig P} {ps qs : List (Fig P)},
    DissectFree F ps → DissectFree G qs → Forall2I FigEq ps qs → FigEq F G
  cn3_fig : ∀ {F G p q : Fig P} {ps qs : List (Fig P)},
    DissectFree F (p :: ps) → DissectFree G (q :: qs) → FigEq F G → Forall2I FigEq ps qs → FigEq p q
  cn4_fig : ∀ {F G : Fig P}, FigCong F G → FigEq F G

/-- An `ElemArea` instance gives its twin. -/
def toFree (A : ElemArea P) : ElemAreaFree P where
  FigEq := A.1
  cn1_fig := @ElemArea.cn1_fig P _ A
  cn2_fig := fun h₁ h₂ h₃ =>
    @ElemArea.cn2_fig P _ A _ _ _ _ ((dissect_iff_free _ _).2 h₁) ((dissect_iff_free _ _).2 h₂)
      ((forall2_iff_free _ _ _).2 h₃)
  cn3_fig := fun h₁ h₂ h₃ h₄ =>
    @ElemArea.cn3_fig P _ A _ _ _ _ _ _ ((dissect_iff_free _ _).2 h₁) ((dissect_iff_free _ _).2 h₂)
      h₃ ((forall2_iff_free _ _ _).2 h₄)
  cn4_fig := @ElemArea.cn4_fig P _ A

/-- The twin gives back an `ElemArea` instance. -/
def ofFree (A : ElemAreaFree P) : ElemArea P where
  FigEq := A.FigEq
  cn1_fig := A.cn1_fig
  cn2_fig := fun h₁ h₂ h₃ =>
    A.cn2_fig ((dissect_iff_free _ _).1 h₁) ((dissect_iff_free _ _).1 h₂)
      ((forall2_iff_free _ _ _).1 h₃)
  cn3_fig := fun h₁ h₂ h₃ h₄ =>
    A.cn3_fig ((dissect_iff_free _ _).1 h₁) ((dissect_iff_free _ _).1 h₂) h₃
      ((forall2_iff_free _ _ _).1 h₄)
  cn4_fig := A.cn4_fig

theorem of_to (A : ElemArea P) : ofFree (toFree A) = A := by cases A; rfl
theorem to_of (A : ElemAreaFree P) : toFree (ofFree A) = A := by cases A; rfl

def CN5Free {P : Type u} [ElemPlane P] (A : ElemAreaFree P) : Prop :=
  ∀ {F : Fig P} {ps : List (Fig P)} {Q : Fig P},
    DissectFree F ps → 2 ≤ ps.length → Q ∈ ps → ¬ A.FigEq F Q

def HalvesFree {P : Type u} [ElemPlane P] (A : ElemAreaFree P) : Prop :=
  ∀ {F F₁ F₂ G G₁ G₂ : Fig P},
    DissectFree F [F₁, F₂] → DissectFree G [G₁, G₂] →
    A.FigEq F₁ F₂ → A.FigEq G₁ G₂ → A.FigEq F G → A.FigEq F₁ G₁

theorem cn5_iff_free [A : ElemArea P] : ElemAreaCN5 P ↔ CN5Free (toFree A) :=
  ⟨fun h _ _ _ d l q => h.cn5_fig ((dissect_iff_free _ _).2 d) l q,
   fun h => ⟨fun d l q => h ((dissect_iff_free _ _).1 d) l q⟩⟩

theorem halves_iff_free [A : ElemArea P] : ElemAreaHalves P ↔ HalvesFree (toFree A) :=
  ⟨fun h _ _ _ _ _ _ d₁ d₂ e₁ e₂ e₃ =>
      h.fig_halves ((dissect_iff_free _ _).2 d₁) ((dissect_iff_free _ _).2 d₂) e₁ e₂ e₃,
   fun h => ⟨fun d₁ d₂ e₁ e₂ e₃ =>
      h ((dissect_iff_free _ _).1 d₁) ((dissect_iff_free _ _).1 d₂) e₁ e₂ e₃⟩⟩

def FigLtFree {P : Type u} [ElemPlane P] (A : ElemAreaFree P) (F G : Fig P) : Prop :=
  ∃ ps : List (Fig P), DissectFree G ps ∧ 2 ≤ ps.length ∧ ∃ Q ∈ ps, A.FigEq F Q

def DoubleFree {P : Type u} [ElemPlane P] (A : ElemAreaFree P) (F G : Fig P) : Prop :=
  ∃ G₁ G₂ : Fig P, DissectFree F [G₁, G₂] ∧ A.FigEq G₁ G ∧ A.FigEq G₂ G

def SumOfFree {P : Type u} [ElemPlane P] (A : ElemAreaFree P) (S : Fig P) (ps : List (Fig P)) : Prop :=
  ∃ qs : List (Fig P), DissectFree S qs ∧ Forall2I A.FigEq qs ps

def NTimesFree {P : Type u} [ElemPlane P] (A : ElemAreaFree P) (n : Nat) (F G : Fig P) : Prop :=
  ∃ ps : List (Fig P), DissectFree F ps ∧ ps.length = n ∧ ∀ Q ∈ ps, A.FigEq Q G

def ExceedsByFree {P : Type u} [ElemPlane P] (A : ElemAreaFree P) (Q Z F : Fig P) : Prop :=
  (∀ W : Fig P, SumOfFree A W [Q, Z] → A.FigEq F W) ∧ (∀ W : Fig P, SumOfFree A W [Q, Z] → FigLtFree A Q W)

def FallsShortByFree {P : Type u} [ElemPlane P] (A : ElemAreaFree P) (Q Z F : Fig P) : Prop :=
  (∀ W : Fig P, SumOfFree A W [F, Z] → A.FigEq Q W) ∧ (∀ W : Fig P, SumOfFree A W [F, Z] → FigLtFree A F W)

section AreaInstance
variable [A : ElemArea P]

theorem figLt_iff_free (F G : Fig P) : FigLt F G ↔ FigLtFree (toFree A) F G :=
  ⟨fun ⟨ps, d, l, Q, q, e⟩ => ⟨ps, (dissect_iff_free _ _).1 d, l, Q, q, e⟩,
   fun ⟨ps, d, l, Q, q, e⟩ => ⟨ps, (dissect_iff_free _ _).2 d, l, Q, q, e⟩⟩

theorem double_iff_free (F G : Fig P) : Double F G ↔ DoubleFree (toFree A) F G :=
  ⟨fun ⟨G₁, G₂, d, a, b⟩ => ⟨G₁, G₂, (dissect_iff_free _ _).1 d, a, b⟩,
   fun ⟨G₁, G₂, d, a, b⟩ => ⟨G₁, G₂, (dissect_iff_free _ _).2 d, a, b⟩⟩

theorem sumOf_iff_free (S : Fig P) (ps : List (Fig P)) : SumOf S ps ↔ SumOfFree (toFree A) S ps :=
  ⟨fun ⟨qs, d, f⟩ => ⟨qs, (dissect_iff_free _ _).1 d, (forall2_iff_free _ _ _).1 f⟩,
   fun ⟨qs, d, f⟩ => ⟨qs, (dissect_iff_free _ _).2 d, (forall2_iff_free _ _ _).2 f⟩⟩

theorem nTimes_iff_free (n : Nat) (F G : Fig P) : NTimes n F G ↔ NTimesFree (toFree A) n F G :=
  ⟨fun ⟨ps, d, l, q⟩ => ⟨ps, (dissect_iff_free _ _).1 d, l, q⟩,
   fun ⟨ps, d, l, q⟩ => ⟨ps, (dissect_iff_free _ _).2 d, l, q⟩⟩

theorem exceedsBy_iff_free (Q Z F : Fig P) : ExceedsBy Q Z F ↔ ExceedsByFree (toFree A) Q Z F :=
  ⟨fun ⟨a, b⟩ => ⟨fun W s => a W ((sumOf_iff_free _ _).2 s),
                  fun W s => (figLt_iff_free _ _).1 (b W ((sumOf_iff_free _ _).2 s))⟩,
   fun ⟨a, b⟩ => ⟨fun W s => a W ((sumOf_iff_free _ _).1 s),
                  fun W s => (figLt_iff_free _ _).2 (b W ((sumOf_iff_free _ _).1 s))⟩⟩

theorem fallsShortBy_iff_free (Q Z F : Fig P) :
    FallsShortBy Q Z F ↔ FallsShortByFree (toFree A) Q Z F :=
  ⟨fun ⟨a, b⟩ => ⟨fun W s => a W ((sumOf_iff_free _ _).2 s),
                  fun W s => (figLt_iff_free _ _).1 (b W ((sumOf_iff_free _ _).2 s))⟩,
   fun ⟨a, b⟩ => ⟨fun W s => a W ((sumOf_iff_free _ _).1 s),
                  fun W s => (figLt_iff_free _ _).2 (b W ((sumOf_iff_free _ _).1 s))⟩⟩

end AreaInstance

end Twins

/-! ## G. Axiom report: the certificate is itself inspected -/

#print axioms decide_true_iff
#print axioms decide_false_iff
#print axioms decision_unique
#print axioms ite_of_true
#print axioms ite_of_false
#print axioms dite_of_true
#print axioms dite_of_false
#print axioms and_table
#print axioms countP_countIs
#print axioms countIs_functional
#print axioms crossings_spec
#print axioms odd_iff
#print axioms inside_iff_free
#print axioms crossings_eq_of_count
#print axioms forall2_iff_free
#print axioms mod_spec
#print axioms chordInside_iff_free
#print axioms gid_iff_free
#print axioms certTri_iff_free
#print axioms dissect_iff_free
#print axioms toFree
#print axioms ofFree
#print axioms of_to
#print axioms to_of
#print axioms cn5_iff_free
#print axioms halves_iff_free
#print axioms figLt_iff_free
#print axioms double_iff_free
#print axioms sumOf_iff_free
#print axioms nTimes_iff_free
#print axioms exceedsBy_iff_free
#print axioms fallsShortBy_iff_free

end ReviewCert

open Lean Elab Command

-- Dump the closures of the Decidable-free twins, to be compared across versions, and record
-- whether any Decidable-family constant is reachable from them.
partial def certLv : Level → String
  | .zero => "0"
  | .succ l => s!"(S {certLv l})"
  | .max a b => s!"(max {certLv a} {certLv b})"
  | .imax a b => s!"(imax {certLv a} {certLv b})"
  | .param n => s!"(p {n})"
  | .mvar _ => "(LMVAR)"

partial def certSx : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar _ => "(FVAR)"
  | .mvar _ => "(MVAR)"
  | .sort l => s!"(Sort {certLv l})"
  | .const n ls => s!"(C {n} [{" ".intercalate (ls.map certLv)}])"
  | .app f a => s!"(A {certSx f} {certSx a})"
  | .lam _ t b i => s!"(L{repr i} {certSx t} {certSx b})"
  | .forallE _ t b i => s!"(P{repr i} {certSx t} {certSx b})"
  | .letE _ t v b d => s!"(Z{d} {certSx t} {certSx v} {certSx b})"
  | .lit (.natVal k) => s!"(N {k})"
  | .lit (.strVal s) => s!"(T {s.quote})"
  | .mdata _ e => certSx e
  | .proj n i e => s!"(J {n} {i} {certSx e})"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let family : List Name := [`Decidable, `Decidable.decide, `Decidable.isTrue, `Decidable.isFalse,
    `Decidable.casesOn, `Decidable.rec, `ite, `dite, `cond, `Bool.and, `Bool.decEq, `Nat.decEq,
    `Nat.decLe, `Nat.decLt, `Classical.propDecidable, `Classical.choice, `Nat.land, `Nat.hasNotBit,
    `List.countP, `List.countP.go, `Nat.mod, `HMod.hMod, `instDecidableEqBool, `instDecidableEqNat,
    `Elements.I45Research.crossings, `Elements.I45Research.Inside, `Elements.Forall2,
    `Elements.I45Research.ChordInside, `Elements.I45Research.GeometricInternalDiagonal,
    `Elements.I45Research.CertifiedTriangulation, `Elements.Dissect, `Elements.ElemArea,
    `Elements.ElemAreaCN5, `Elements.ElemAreaHalves, `Elements.FigLt, `Elements.Double,
    `Elements.SumOf, `Elements.NTimes, `Elements.ExceedsBy, `Elements.FallsShortBy]
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[`ReviewCert.InsideFree, `ReviewCert.Forall2I, `ReviewCert.OddBy,
    `ReviewCert.CountIs, `ReviewCert.ChordInsideFree, `ReviewCert.GIDFree, `ReviewCert.CertTriFree,
    `ReviewCert.DissectFree, `ReviewCert.ElemAreaFree, `ReviewCert.CN5Free, `ReviewCert.HalvesFree,
    `ReviewCert.FigLtFree, `ReviewCert.DoubleFree, `ReviewCert.SumOfFree, `ReviewCert.NTimesFree,
    `ReviewCert.ExceedsByFree, `ReviewCert.FallsShortByFree]
  let mut order : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    order := order.push n
    let some ci := env.find? n | throwError s!"missing {n}"
    todo := todo ++ ci.type.getUsedConstants
    let isTheorem := match ci with | .thmInfo _ => true | _ => false
    if !isTheorem then
      if let some v := ci.value? true then todo := todo ++ v.getUsedConstants
    match ci with
    | .inductInfo d => todo := todo ++ d.ctors.toArray
    | .ctorInfo d => todo := todo.push d.induct
    | _ => pure ()
  let reached := family.filter seen.contains
  logInfo m!"TWIN_CLOSURE_SIZE {order.size}"
  logInfo m!"TWIN_REACHES_FAMILY {reached}"
  match ← IO.getEnv "REVIEW_TWIN_OUT" with
  | some path =>
    let sorted := order.qsort Name.quickLt
    let mut lines : Array String := #[]
    for n in sorted do
      let ci := (env.find? n).get!
      let k := match ci with
        | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm"
        | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "ind"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      let isTheorem := match ci with | .thmInfo _ => true | _ => false
      let vs := if isTheorem then "-" else match ci.value? true with | some v => certSx v | none => "-"
      lines := lines.push s!"{n}\t{k}\t{ci.levelParams}\t{certSx ci.type}\t{vs}"
    IO.FS.writeFile path ("\n".intercalate lines.toList ++ "\n")
  | none => pure ()
