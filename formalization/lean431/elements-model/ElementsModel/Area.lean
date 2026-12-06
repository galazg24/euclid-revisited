import ElementsModel.Plane
import ElementsModel.Parallel
import Elements
import EuclidModel.Area

/-!
# The area layer of `elements/` over ℂ

`ElemArea`, `ElemAreaCN5` and `ElemAreaHalves` instantiated over the Gaussian plane, with
`FigEq F G` read as **equality of the absolute shoelace area**.

The plan, and why it works:

* `chain` is the open-chain shoelace sum of a vertex list, `shoe` its cyclic closure.
  `shoe` is the *signed* doubled area; the interpretation of `FigEq` uses `|shoe|`.
* Signed additivity under a chord (`shoe_cut`) needs **no convexity**: the four cases of
  `Elements.CutChain` differ from the naive splitting by exactly one triangle
  `cross (U-X) (Y-X) + cross (Y-X) (V-X) - cross (U-X) (V-X)`, which vanishes because the
  cut point lies *on* the edge.
* Convexity enters only to fix the *orientation*: all the fan terms of a convex figure have
  one sign (`convex_orient`), so absolute values add rather than cancel, which is what
  `cn2_fig`, `cn3_fig`, `cn5_fig` and `fig_halves` need.
* `cn4_fig` is the Binet–Cauchy argument: pairwise distances determine every *product* of two
  cross products, hence the whole family up to one global sign, hence `|shoe|`.
-/

namespace ElementsModel

noncomputable section

open Complex EuclidModel
open scoped InnerProductSpace

/-! ## Part 1 — the shoelace functional on vertex lists -/

/-- The **open-chain** shoelace sum: `∑ cross aᵢ aᵢ₊₁` over consecutive pairs. -/
def chain : List ℂ → ℝ
  | a :: b :: t => cross a b + chain (b :: t)
  | _ => 0

@[simp] theorem chain_nil : chain [] = 0 := rfl

@[simp] theorem chain_one (a : ℂ) : chain [a] = 0 := rfl

@[simp] theorem chain_cons₂ (a b : ℂ) (t : List ℂ) :
    chain (a :: b :: t) = cross a b + chain (b :: t) := rfl

@[simp] theorem cross_zero_left (u : ℂ) : cross 0 u = 0 := by simp [cross]

@[simp] theorem cross_zero_right (u : ℂ) : cross u 0 = 0 := by simp [cross]

/-- Splitting an open chain at an interior vertex. -/
theorem chain_split (l : List ℂ) (a : ℂ) (t : List ℂ) :
    chain (l ++ a :: t) = chain (l ++ [a]) + chain (a :: t) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    cases l with
    | nil => simp
    | cons d l' =>
      simp only [List.cons_append, chain_cons₂] at *
      rw [ih]; ring

/-- Appending one vertex to an open chain. -/
theorem chain_snoc (l : List ℂ) (x : ℂ) :
    chain (l ++ [x]) = chain l + cross (l.getLastD x) x := by
  induction l with
  | nil => simp
  | cons c l ih =>
    cases l with
    | nil => simp
    | cons d l' =>
      simp only [List.cons_append, chain_cons₂, List.getLastD_cons] at *
      rw [ih]; ring

@[simp] theorem chain_append_zero (l : List ℂ) : chain (l ++ [(0 : ℂ)]) = chain l := by
  rw [chain_snoc]; simp

/-- The **shoelace sum** of a figure: twice its signed area. -/
def shoe (L : List ℂ) : ℝ := chain (L ++ L.take 1)

@[simp] theorem shoe_nil : shoe [] = 0 := rfl

theorem shoe_cons (a : ℂ) (t : List ℂ) : shoe (a :: t) = chain (a :: (t ++ [a])) := by
  simp [shoe]

theorem shoe_map (f : ℂ → ℂ) (L : List ℂ) :
    shoe (L.map f) = chain ((L ++ L.take 1).map f) := by
  simp [shoe, List.map_append, List.map_take]

/-! ### Relabelling invariance -/

theorem shoe_rot {F H : List ℂ} (h : Elements.Rot F H) : shoe F = shoe H := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  cases p with
  | nil => simp
  | cons a p' =>
    cases s with
    | nil => simp
    | cons b s' =>
      have h1 : shoe ((a :: p') ++ (b :: s')) = chain ((a :: p') ++ [b]) + chain (b :: (s' ++ [a])) := by
        rw [show (a :: p') ++ (b :: s') = a :: (p' ++ b :: s') by simp, shoe_cons,
          show a :: ((p' ++ b :: s') ++ [a]) = (a :: p') ++ b :: (s' ++ [a]) by simp]
        exact chain_split _ _ _
      have h2 : shoe ((b :: s') ++ (a :: p')) = chain ((b :: s') ++ [a]) + chain (a :: (p' ++ [b])) := by
        rw [show (b :: s') ++ (a :: p') = b :: (s' ++ a :: p') by simp, shoe_cons,
          show b :: ((s' ++ a :: p') ++ [b]) = (b :: s') ++ a :: (p' ++ [b]) by simp]
        exact chain_split _ _ _
      rw [h1, h2]
      have e1 : (a :: p') ++ [b] = a :: (p' ++ [b]) := by simp
      have e2 : (b :: s') ++ [a] = b :: (s' ++ [a]) := by simp
      rw [e1, e2]; ring

/-- AUXILIARY.  The reversal identity for open chains. -/
theorem chain_rev : ∀ (l : List ℂ) (a : ℂ), chain (a :: l) + chain (l.reverse ++ [a]) = 0 := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b t ih =>
    intro a
    have e : (b :: t).reverse ++ [a] = t.reverse ++ b :: [a] := by simp
    rw [chain_cons₂, e, chain_split]
    have := ih b
    have hba : cross a b + cross b a = 0 := by rw [cross_swap a b]; ring
    simp only [chain_cons₂, chain_one] at this ⊢
    linarith [this]

theorem shoe_reverse (L : List ℂ) : shoe L.reverse = - shoe L := by
  cases L with
  | nil => simp
  | cons a t =>
    have hr : (a :: t).reverse = t.reverse ++ [a] := by simp
    have hrot : Elements.Rot (t.reverse ++ [a]) ([a] ++ t.reverse) := ⟨t.reverse, [a], rfl, rfl⟩
    rw [hr, shoe_rot hrot]
    have e : ([a] ++ t.reverse) = a :: t.reverse := by simp
    rw [e, shoe_cons, shoe_cons]
    have := chain_rev (t ++ [a]) a
    have e2 : (t ++ [a]).reverse ++ [a] = a :: (t.reverse ++ [a]) := by simp
    rw [e2] at this
    linarith

/-! ### Behaviour under the affine maps of the plane -/

theorem chain_map_add : ∀ (t : List ℂ) (x b : ℂ),
    chain ((x :: t).map (fun z => z + b))
      = chain (x :: t) + cross x b + cross b (t.getLastD x) := by
  intro t
  induction t with
  | nil =>
    intro x b
    simp only [List.map_cons, List.map_nil, chain_one, List.getLastD_nil]
    rw [cross_swap x b]; ring
  | cons y t' ih =>
    intro x b
    have h1 := ih y b
    simp only [List.map_cons, chain_cons₂, List.getLastD_cons] at h1 ⊢
    have hxy : cross (x + b) (y + b) = cross x y + cross x b + cross b y := by
      simp [cross]; ring
    have hby : cross b y + cross y b = 0 := by rw [cross_swap b y]; ring
    rw [hxy, h1]; linarith

theorem getLastD_snoc (l : List ℂ) (x : ℂ) : ∀ d : ℂ, (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => intro d; simp
  | cons c l ih =>
    intro d
    rw [List.cons_append, List.getLastD_cons]
    exact ih c

theorem shoe_add (L : List ℂ) (b : ℂ) : shoe (L.map (fun z => z + b)) = shoe L := by
  cases L with
  | nil => simp
  | cons x t =>
    rw [shoe_map]
    have e : ((x :: t) ++ (x :: t).take 1) = x :: (t ++ [x]) := by simp
    rw [e, chain_map_add, getLastD_snoc]
    have : cross x b + cross b x = 0 := by rw [cross_swap x b]; ring
    rw [shoe_cons]; linarith

theorem cross_mul (c a b : ℂ) : cross (c * a) (c * b) = normSq c * cross a b := by
  simp [cross, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring

theorem cross_conj (a b : ℂ) :
    cross ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) = - cross a b := by
  simp [cross]; ring

theorem chain_map_mul (c : ℂ) : ∀ l : List ℂ,
    chain (l.map (fun z => c * z)) = normSq c * chain l := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.map_cons, chain_cons₂] at *
      rw [cross_mul, ih]; ring

theorem chain_map_conj : ∀ l : List ℂ,
    chain (l.map (starRingEnd ℂ)) = - chain l := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.map_cons, chain_cons₂] at *
      rw [cross_conj, ih]; ring

theorem shoe_mul (L : List ℂ) (c : ℂ) :
    shoe (L.map (fun z => c * z)) = normSq c * shoe L := by
  rw [shoe_map, chain_map_mul, shoe]

theorem shoe_conj (L : List ℂ) : shoe (L.map (starRingEnd ℂ)) = - shoe L := by
  rw [shoe_map, chain_map_conj, shoe]

/-- A direct similarity of modulus one preserves the shoelace sum. -/
theorem shoe_affine (L : List ℂ) {c : ℂ} (hc : normSq c = 1) (b : ℂ) :
    shoe (L.map (fun z => c * z + b)) = shoe L := by
  have e : L.map (fun z => c * z + b) = (L.map (fun z => c * z)).map (fun z => z + b) := by
    simp [List.map_map, Function.comp]
  rw [e, shoe_add, shoe_mul, hc, one_mul]

/-- An opposite similarity of modulus one negates the shoelace sum. -/
theorem shoe_antiaffine (L : List ℂ) {c : ℂ} (hc : normSq c = 1) (b : ℂ) :
    shoe (L.map (fun z => c * (starRingEnd ℂ) z + b)) = - shoe L := by
  have e : L.map (fun z => c * (starRingEnd ℂ) z + b)
      = ((L.map (starRingEnd ℂ)).map (fun z => c * z)).map (fun z => z + b) := by
    simp [List.map_map, Function.comp]
  rw [e, shoe_add, shoe_mul, shoe_conj, hc, one_mul]

/-! ## Part 2 — metric congruence preserves `|shoe|` (Common Notion 4) -/

/-- AUXILIARY.  The complex product `conj u * v` packages the inner product and the cross
product: its real part is `⟪u,v⟫` and its imaginary part is `cross u v`. -/
theorem conj_mul_re (u v : ℂ) : ((starRingEnd ℂ) u * v).re = ⟪u, v⟫_ℝ := by
  rw [real_inner_eq]; simp [Complex.mul_re]

theorem conj_mul_im (u v : ℂ) : ((starRingEnd ℂ) u * v).im = cross u v := by
  simp [Complex.mul_im, cross]; ring

/-- AUXILIARY.  Binet–Cauchy forces a family of cross products to be determined by the inner
products up to **one global sign**. -/
theorem exists_global_sign {n : ℕ} (u v : Fin n → ℂ)
    (h : ∀ i j p q : Fin n,
      cross (u i) (u j) * cross (u p) (u q) = cross (v i) (v j) * cross (v p) (v q)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ i j, cross (v i) (v j) = ε * cross (u i) (u j) := by
  by_cases hz : ∀ i j : Fin n, cross (u i) (u j) = 0
  · refine ⟨1, Or.inl rfl, fun i j => ?_⟩
    have := h i j i j
    rw [hz i j, zero_mul] at this
    have : cross (v i) (v j) = 0 := by
      have h2 : cross (v i) (v j) * cross (v i) (v j) = 0 := this.symm
      exact mul_self_eq_zero.mp h2
    rw [this, hz i j]; ring
  · push_neg at hz
    obtain ⟨p, q, hpq⟩ := hz
    have hsq := h p q p q
    have hB : cross (v p) (v q) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsq
      exact hpq (mul_self_eq_zero.mp hsq)
    refine ⟨cross (u p) (u q) / cross (v p) (v q), ?_, fun i j => ?_⟩
    · rcases mul_self_eq_mul_self_iff.mp hsq with he | he
      · left
        rw [he]
        field_simp
      · right
        rw [he]
        field_simp
    · have := h i j p q
      field_simp
      linarith [this]

/-- **Common Notion 4, in the model.**  Vertex lists all of whose corresponding pairwise
distances agree have the same absolute shoelace area.  No isometry of the plane is
constructed by hand: Binet–Cauchy does the work, and the global sign is then cashed as an
explicit direct or opposite similarity. -/
theorem shoe_abs_of_segCongAt {H G : List ℂ} (h : Elements.SegCongAt H G) :
    |shoe H| = |shoe G| := by
  obtain ⟨hlen, hcong⟩ := h
  have hGn : G.length = H.length := hlen.symm
  rcases Nat.eq_zero_or_pos H.length with h0 | hpos
  · have e1 : H = [] := List.length_eq_zero_iff.mp h0
    have e2 : G = [] := List.length_eq_zero_iff.mp (by omega)
    rw [e1, e2]
  · set n := H.length with hn
    -- pairwise distances, as a `Fin n`-indexed family
    have hdist : ∀ i j : Fin n, dist (H.get i) (H.get j)
        = dist (G.get (Fin.cast hGn.symm i)) (G.get (Fin.cast hGn.symm j)) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · exact hcong i.1 j.1 i.2 j.2 (by omega) (by omega) (fun hc => hij (Fin.ext hc))
    set z : Fin n := ⟨0, hpos⟩ with hzdef
    set h0 : ℂ := H.get z with hh0
    set g0 : ℂ := G.get (Fin.cast hGn.symm z) with hg0
    set u : Fin n → ℂ := fun i => H.get i - h0 with hu
    set v : Fin n → ℂ := fun i => G.get (Fin.cast hGn.symm i) - g0 with hv
    have hinner : ∀ i j : Fin n, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ := by
      intro i j
      rw [hu, hv]
      simp only []
      rw [inner_sub_dists, inner_sub_dists, hh0, hg0, ← hdist i j, ← hdist z i, ← hdist z j]
    have hprod : ∀ i j p q : Fin n,
        cross (u i) (u j) * cross (u p) (u q) = cross (v i) (v j) * cross (v p) (v q) := by
      intro i j p q
      rw [cross_mul_cross, cross_mul_cross, hinner i p, hinner j q, hinner i q, hinner j p]
    obtain ⟨ε, hε, hall⟩ := exists_global_sign u v hprod
    have hcplx : ∀ i j : Fin n, (starRingEnd ℂ) (v i) * v j
        = if ε = 1 then (starRingEnd ℂ) (u i) * u j else u i * (starRingEnd ℂ) (u j) := by
      intro i j
      rcases hε with h1 | h1
      · rw [if_pos h1]
        apply Complex.ext
        · rw [conj_mul_re, conj_mul_re, ← hinner i j]
        · rw [conj_mul_im, conj_mul_im, hall i j, h1, one_mul]
      · rw [if_neg (by rw [h1]; norm_num)]
        apply Complex.ext
        · rw [conj_mul_re]
          have : (u i * (starRingEnd ℂ) (u j)).re = ((starRingEnd ℂ) (u j) * u i).re := by ring_nf
          rw [this, conj_mul_re, ← hinner i j, real_inner_comm]
        · rw [conj_mul_im, hall i j, h1]
          have : (u i * (starRingEnd ℂ) (u j)).im = - ((starRingEnd ℂ) (u i) * u j).im := by
            simp [Complex.mul_im]; ring
          rw [this, conj_mul_im]; ring
    -- build the similarity
    have hnorm : ∀ i : Fin n, normSq (u i) = normSq (v i) := by
      intro i
      have := hinner i i
      rw [real_inner_eq, real_inner_eq] at this
      simp [Complex.normSq_apply]
      nlinarith [this]
    have hmap : ∃ (c b : ℂ), normSq c = 1 ∧
        ((∀ i : Fin n, G.get (Fin.cast hGn.symm i) = c * H.get i + b) ∨
         (∀ i : Fin n, G.get (Fin.cast hGn.symm i) = c * (starRingEnd ℂ) (H.get i) + b)) := by
      have hui : ∀ i : Fin n, u i = H.get i - h0 := fun _ => rfl
      have hvi : ∀ i : Fin n, v i = G.get (Fin.cast hGn.symm i) - g0 := fun _ => rfl
      by_cases hall0 : ∀ i : Fin n, u i = 0
      · refine ⟨1, g0 - h0, by simp, Or.inl (fun i => ?_)⟩
        have h1 : H.get i = h0 := by
          have h := hall0 i
          rw [hui] at h
          exact sub_eq_zero.mp h
        have h2 : v i = 0 := by
          have h := hnorm i
          rw [hall0 i] at h
          simpa using h.symm
        have h3 : G.get (Fin.cast hGn.symm i) = g0 := by
          rw [hvi] at h2
          exact sub_eq_zero.mp h2
        rw [h1, h3]; ring
      · push_neg at hall0
        obtain ⟨p, hp⟩ := hall0
        have hvp : v p ≠ 0 := by
          intro h0'
          apply hp
          have h2 := hnorm p
          rw [h0'] at h2
          simpa using h2
        have hcvp : (starRingEnd ℂ) (v p) ≠ 0 := by simpa using hvp
        have hnvp : normSq (v p) ≠ 0 := by simpa using hvp
        rcases hε with h1 | h1
        · refine ⟨(starRingEnd ℂ) (u p) / (starRingEnd ℂ) (v p),
            g0 - ((starRingEnd ℂ) (u p) / (starRingEnd ℂ) (v p)) * h0, ?_, Or.inl (fun i => ?_)⟩
          · rw [Complex.normSq_div, Complex.normSq_conj, Complex.normSq_conj, hnorm p,
              div_self hnvp]
          · have hk := hcplx p i
            rw [if_pos h1] at hk
            have key : v i = ((starRingEnd ℂ) (u p) / (starRingEnd ℂ) (v p)) * u i := by
              field_simp
              linear_combination hk
            rw [hui, hvi] at key
            linear_combination key
        · refine ⟨u p / (starRingEnd ℂ) (v p),
            g0 - (u p / (starRingEnd ℂ) (v p)) * (starRingEnd ℂ) h0, ?_, Or.inr (fun i => ?_)⟩
          · rw [Complex.normSq_div, Complex.normSq_conj, hnorm p, div_self hnvp]
          · have hk := hcplx p i
            rw [if_neg (by rw [h1]; norm_num)] at hk
            have key : v i = (u p / (starRingEnd ℂ) (v p)) * (starRingEnd ℂ) (u i) := by
              field_simp
              linear_combination hk
            have key2 : G.get (Fin.cast hGn.symm i) - g0
                = (u p / (starRingEnd ℂ) (v p)) *
                  ((starRingEnd ℂ) (H.get i) - (starRingEnd ℂ) h0) := by
              rw [← hvi i, key, hui i, map_sub (starRingEnd ℂ) (H.get i) h0]
            linear_combination key2
    obtain ⟨c, b, hc, hcase⟩ := hmap
    rcases hcase with hcase | hcase
    · have hG : G = H.map (fun z => c * z + b) := by
        apply List.ext_get
        · rw [List.length_map]; omega
        · intro m hm1 hm2
          have h3 : m < n := by rw [hn]; simpa using hm2
          have := hcase ⟨m, h3⟩
          simpa using this
      rw [hG, shoe_affine _ hc]
    · have hG : G = H.map (fun z => c * (starRingEnd ℂ) z + b) := by
        apply List.ext_get
        · rw [List.length_map]; omega
        · intro m hm1 hm2
          have h3 : m < n := by rw [hn]; simpa using hm2
          have := hcase ⟨m, h3⟩
          simpa using this
      rw [hG, shoe_antiaffine _ hc, abs_neg]

/-! ## Part 3 — the edge list of a figure

`edgesOpen` is to `Elements.figEdges` what `chain` is to `shoe`: the *open* companion of the
cyclic notion.  Writing `figEdges L = edgesOpen (L ++ L.take 1)` once (`figEdges_eq`) makes
the two facts we need about edges — invariance under rotation, and that the edges of a
contiguous sub-chain are edges of the whole — one-line consequences of list surgery that
mirrors `chain_split` exactly. -/

/-- The consecutive pairs of an **open** chain of vertices. -/
def edgesOpen : List ℂ → List (ℂ × ℂ)
  | a :: b :: t => (a, b) :: edgesOpen (b :: t)
  | _ => []

@[simp] theorem edgesOpen_nil : edgesOpen [] = [] := rfl

@[simp] theorem edgesOpen_one (a : ℂ) : edgesOpen [a] = [] := rfl

@[simp] theorem edgesOpen_cons₂ (a b : ℂ) (t : List ℂ) :
    edgesOpen (a :: b :: t) = (a, b) :: edgesOpen (b :: t) := rfl

/-- Splitting an open edge list at an interior vertex — the `chain_split` of edges. -/
theorem edgesOpen_split (l : List ℂ) (a : ℂ) (t : List ℂ) :
    edgesOpen (l ++ a :: t) = edgesOpen (l ++ [a]) ++ edgesOpen (a :: t) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    cases l with
    | nil => simp
    | cons d l' =>
      simp only [List.cons_append, edgesOpen_cons₂] at *
      rw [ih]

theorem mem_edgesOpen_mem : ∀ {l : List ℂ} {e : ℂ × ℂ}, e ∈ edgesOpen l → e.1 ∈ l ∧ e.2 ∈ l := by
  intro l
  induction l with
  | nil => intro e he; simp at he
  | cons a t ih =>
    intro e he
    cases t with
    | nil => simp at he
    | cons b t' =>
      rw [edgesOpen_cons₂] at he
      rcases List.mem_cons.mp he with h | h
      · subst h; simp
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem mem_edgesOpen_append_left : ∀ {l m : List ℂ} {e : ℂ × ℂ},
    e ∈ edgesOpen l → e ∈ edgesOpen (l ++ m) := by
  intro l
  induction l with
  | nil => intro m e he; simp at he
  | cons a t ih =>
    intro m e he
    cases t with
    | nil => simp at he
    | cons b t' =>
      rw [edgesOpen_cons₂] at he
      rcases List.mem_cons.mp he with h | h
      · subst h; simp
      · have h2 := ih (m := m) h
        show e ∈ edgesOpen (a :: b :: (t' ++ m))
        rw [edgesOpen_cons₂]
        exact List.mem_cons_of_mem _ h2

theorem mem_edgesOpen_append_right : ∀ {l m : List ℂ} {e : ℂ × ℂ},
    e ∈ edgesOpen m → e ∈ edgesOpen (l ++ m) := by
  intro l
  induction l with
  | nil => intro m e he; simpa using he
  | cons a t ih =>
    intro m e he
    have h2 := ih (m := m) he
    cases hlm : t ++ m with
    | nil => rw [hlm] at h2; simp at h2
    | cons d r =>
      show e ∈ edgesOpen (a :: (t ++ m))
      rw [hlm] at h2 ⊢
      rw [edgesOpen_cons₂]
      exact List.mem_cons_of_mem _ h2

/-- The edges of a contiguous sub-chain are edges of the whole chain. -/
theorem mem_edgesOpen_infix {l m : List ℂ} (pre post : List ℂ)
    (hm : m = pre ++ l ++ post) {e : ℂ × ℂ} (he : e ∈ edgesOpen l) : e ∈ edgesOpen m := by
  subst hm
  exact mem_edgesOpen_append_left (mem_edgesOpen_append_right he)

theorem figEdgesAux_eq (first : ℂ) : ∀ l : List ℂ,
    Elements.figEdgesAux first l = edgesOpen (l ++ [first]) := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      show (a, b) :: Elements.figEdgesAux first (b :: t') = _
      rw [ih]
      rfl

/-- **The bridge.**  The cyclic edge list is the open edge list of the closed-up chain —
verbatim the relation `shoe L = chain (L ++ L.take 1)`. -/
theorem figEdges_eq (L : List ℂ) : Elements.figEdges L = edgesOpen (L ++ L.take 1) := by
  cases L with
  | nil => rfl
  | cons a t =>
    show Elements.figEdgesAux a (a :: t) = _
    rw [figEdgesAux_eq]
    rfl

/-! ### Rotation invariance -/

theorem rot_perm {F H : List ℂ} (h : Elements.Rot F H) : F.Perm H := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  exact List.perm_append_comm

/-- The edges of a rotation of `F` are edges of `F`. -/
theorem figEdges_rot {F H : List ℂ} (h : Elements.Rot F H) {e : ℂ × ℂ}
    (he : e ∈ Elements.figEdges H) : e ∈ Elements.figEdges F := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  cases p with
  | nil => simpa using he
  | cons a p' =>
    cases s with
    | nil => simpa using he
    | cons b s' =>
      have hF : Elements.figEdges ((a :: p') ++ (b :: s'))
          = edgesOpen ((a :: p') ++ [b]) ++ edgesOpen (b :: (s' ++ [a])) := by
        rw [figEdges_eq]
        have e1 : ((a :: p') ++ (b :: s')) ++ ((a :: p') ++ (b :: s')).take 1
            = (a :: p') ++ b :: (s' ++ [a]) := by simp
        rw [e1, edgesOpen_split]
      have hH : Elements.figEdges ((b :: s') ++ (a :: p'))
          = edgesOpen ((b :: s') ++ [a]) ++ edgesOpen (a :: (p' ++ [b])) := by
        rw [figEdges_eq]
        have e1 : ((b :: s') ++ (a :: p')) ++ ((b :: s') ++ (a :: p')).take 1
            = (b :: s') ++ a :: (p' ++ [b]) := by simp
        rw [e1, edgesOpen_split]
      rw [hH] at he
      rw [hF]
      have e2 : (a :: p') ++ [b] = a :: (p' ++ [b]) := by simp
      have e3 : (b :: s') ++ [a] = b :: (s' ++ [a]) := by simp
      rw [e2]
      rw [e3] at he
      rcases List.mem_append.mp he with h | h
      · exact List.mem_append.mpr (Or.inr h)
      · exact List.mem_append.mpr (Or.inl h)

theorem allDistinct_iff : ∀ l : List ℂ, Elements.AllDistinct l ↔ l.Nodup := by
  intro l
  induction l with
  | nil => exact ⟨fun _ => List.nodup_nil, fun _ => trivial⟩
  | cons a t ih =>
    constructor
    · rintro ⟨h1, h2⟩
      exact List.nodup_cons.mpr ⟨fun hm => h1 a hm rfl, ih.mp h2⟩
    · intro h
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
      exact ⟨fun x hx he => h1 (he ▸ hx), ih.mpr h2⟩

/-- Convexity is invariant under relabelling the boundary cycle. -/
theorem convexFig_rot {F H : List ℂ} (hF : Elements.ConvexFig F) (h : Elements.Rot F H) :
    Elements.ConvexFig H := by
  obtain ⟨hlen, hdist, hedge⟩ := hF
  have hp := rot_perm h
  refine ⟨?_, ?_, ?_⟩
  · rw [← hp.length_eq]; exact hlen
  · rw [allDistinct_iff] at hdist ⊢
    exact hp.nodup_iff.mp hdist
  · intro e he
    obtain ⟨l, h1, h2, h3⟩ := hedge e (figEdges_rot h he)
    exact ⟨l, h1, h2, fun X hX Y hY => h3 X (hp.mem_iff.mpr hX) Y (hp.mem_iff.mpr hY)⟩

/-! ## Part 4 — orientation: a convex figure sees every edge from the same side

`tri p a b` is twice the signed area of the triangle `p a b`.  `Ori s F` says every vertex of
`F` sees every edge of `F` it is not on with one and the same sign `s`.  That is exactly what
`ConvexFig` gives (`convex_orient`), and it is what makes absolute areas *add* under a chord
rather than cancel. -/

/-- Twice the signed area of the triangle `p a b`. -/
def tri (p a b : ℂ) : ℝ := cross (a - p) (b - p)

theorem tri_cyc (p a b : ℂ) : tri p a b = tri a b p := by
  simp only [tri, cross, Complex.sub_re, Complex.sub_im]; ring

@[simp] theorem tri_self_left (p b : ℂ) : tri p p b = 0 := by simp [tri]

@[simp] theorem tri_self_right (p a : ℂ) : tri p a p = 0 := by simp [tri]

@[simp] theorem tri_self_mid (p a : ℂ) : tri p a a = 0 := by simp [tri]

theorem tri_interp_left (u v a b : ℂ) (t : ℝ) :
    tri (u + t • (v - u)) a b = (1 - t) * tri u a b + t * tri v a b := by
  simp only [tri, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem tri_interp_mid (p b u v : ℂ) (t : ℝ) :
    tri p (u + t • (v - u)) b = (1 - t) * tri p u b + t * tri p v b := by
  simp only [tri, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem tri_interp_right (p a u v : ℂ) (t : ℝ) :
    tri p a (u + t • (v - u)) = (1 - t) * tri p a u + t * tri p a v := by
  simp only [tri, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem btw_param {U X V : ℂ} (h : Elements.Btw U X V) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X = U + t • (V - U) := by
  have h' : Sbtw ℝ U X V := h
  obtain ⟨-, t, ht0, ht1, hX⟩ := sbtw_iff_param.mp h'
  exact ⟨t, ht0, ht1, hX⟩

/-- A point of a straight-line is on it: the degenerate triangle. -/
theorem tri_eq_zero_of_btw {U X V : ℂ} (h : Elements.Btw U X V) : tri X U V = 0 := by
  obtain ⟨t, -, -, rfl⟩ := btw_param h
  rw [tri_interp_left]
  simp

theorem ne_of_not_mem {p a : ℂ} {l : List ℂ} (h : p ∉ l) (ha : a ∈ l) : p ≠ a := by
  intro he; subst he; exact h ha

theorem sign_trans {s A B : ℝ} (h1 : 0 < s * A) (h2 : 0 < A * B) : 0 < s * B := by
  rcases lt_trichotomy A 0 with hA | hA | hA
  · have hs : s < 0 := by nlinarith
    have hB : B < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg hs hB
  · rw [hA, mul_zero] at h1; exact absurd h1 (lt_irrefl 0)
  · have hs : 0 < s := by nlinarith
    have hB : 0 < B := by nlinarith
    exact mul_pos hs hB

/-- **Consistent orientation.**  Every vertex of `F` sees every edge of `F` not through it
with the sign `s`. -/
def Ori (s : ℝ) (F : List ℂ) : Prop :=
  ∀ p a b : ℂ, p ∈ F → (a, b) ∈ Elements.figEdges F → p ≠ a → p ≠ b → 0 < s * tri p a b

theorem ori_rot {s : ℝ} {F H : List ℂ} (ho : Ori s F) (h : Elements.Rot F H) : Ori s H := by
  intro p a b hp he h1 h2
  exact ho p a b ((rot_perm h).mem_iff.mpr hp) (figEdges_rot h he) h1 h2

theorem ori_nonneg {s : ℝ} {H : List ℂ} (ho : Ori s H) {p a b : ℂ} (hp : p ∈ H)
    (he : (a, b) ∈ Elements.figEdges H) : 0 ≤ s * tri p a b := by
  by_cases h1 : p = a
  · subst h1; simp
  by_cases h2 : p = b
  · subst h2; simp
  exact le_of_lt (ho p a b hp he h1 h2)

/-- A point *of an edge* `UV` sees every other edge with the sign `s` too, provided the
endpoint `U` is off that edge — affinity of `tri` in its first argument. -/
theorem tri_pos_interp {s : ℝ} {H : List ℂ} (ho : Ori s H) {U V P a b : ℂ}
    (hU : U ∈ H) (hV : V ∈ H) (hbtw : Elements.Btw U P V)
    (he : (a, b) ∈ Elements.figEdges H) (h1 : U ≠ a) (h2 : U ≠ b) : 0 < s * tri P a b := by
  obtain ⟨t, ht0, ht1, rfl⟩ := btw_param hbtw
  rw [tri_interp_left]
  have hUp := ho U a b hU he h1 h2
  have hVp := ori_nonneg ho hV he
  nlinarith [mul_pos (show (0:ℝ) < 1 - t by linarith) hUp, mul_nonneg ht0.le hVp]

/-- Splitting an edge at an interior point splits the triangle it spans with any apex, and
both halves keep the sign. -/
theorem tri_pos_snd {s : ℝ} {p U V Q : ℂ} (hbtw : Elements.Btw U Q V) (h : 0 < s * tri p U V) :
    0 < s * tri p U Q ∧ 0 < s * tri p Q V := by
  obtain ⟨t, ht0, ht1, rfl⟩ := btw_param hbtw
  constructor
  · rw [tri_interp_right]
    have : s * ((1 - t) * tri p U U + t * tri p U V) = t * (s * tri p U V) := by
      simp [tri_self_mid]; ring
    rw [this]
    exact mul_pos ht0 h
  · rw [tri_interp_mid]
    have : s * ((1 - t) * tri p U V + t * tri p V V) = (1 - t) * (s * tri p U V) := by
      simp [tri_self_mid]; ring
    rw [this]
    exact mul_pos (by linarith) h

/-! ### The walk: from `ConvexFig` to `Ori` -/

/-- The bookkeeping the orientation walk consumes: adjacent and next-but-one entries of `M`
are distinct vertices of `G`. -/
def CycOK (G : List ℂ) : List ℂ → Prop
  | [] => True
  | [a] => a ∈ G
  | a :: b :: t => a ∈ G ∧ a ≠ b ∧ (∀ c ∈ t.take 1, a ≠ c) ∧ CycOK G (b :: t)

theorem cycOK_cons₂ (G : List ℂ) (a b : ℂ) (t : List ℂ) :
    CycOK G (a :: b :: t) ↔
      (a ∈ G ∧ a ≠ b ∧ (∀ c ∈ t.take 1, a ≠ c) ∧ CycOK G (b :: t)) := Iff.rfl

theorem cycOK_mem {G : List ℂ} : ∀ {M : List ℂ} {a : ℂ} {t : List ℂ},
    M = a :: t → CycOK G M → a ∈ G := by
  intro M a t hM h
  subst hM
  cases t with
  | nil => exact h
  | cons b t' => exact ((cycOK_cons₂ G a b t').mp h).1

theorem cycOK_snoc {G : List ℂ} {v : ℂ} (hv : v ∈ G) : ∀ l : List ℂ,
    l.Nodup → v ∉ l → (∀ x ∈ l, x ∈ G) → CycOK G (l ++ [v]) := by
  intro l
  induction l with
  | nil => intro _ _ _; exact hv
  | cons a t ih =>
    intro hnd hvn hmem
    cases t with
    | nil =>
      refine ⟨hmem a (by simp), fun he => hvn (by simp [he]), by simp, hv⟩
    | cons b t' =>
      have hnd' := List.nodup_cons.mp hnd
      refine ⟨hmem a (by simp), ?_, ?_, ?_⟩
      · exact fun he => hnd'.1 (by simp [he])
      · intro c hc
        have hcm : c ∈ t' ++ [v] := List.take_subset 1 _ hc
        rcases List.mem_append.mp hcm with h | h
        · exact fun he => hnd'.1 (by rw [he]; exact List.mem_cons_of_mem _ h)
        · have hcv : c = v := by simpa using h
          subst hcv
          exact fun he => hvn (by rw [← he]; simp)
      · exact ih hnd'.2 (fun hm => hvn (List.mem_cons_of_mem _ hm))
          (fun x hx => hmem x (List.mem_cons_of_mem _ hx))

/-- **The walk.**  Given the sign at the first edge of a chain, it propagates to every edge:
consecutive edges `(a,b)`, `(b,c)` are compared through the single triangle `a b c`, which is
`tri c a b` and `tri a b c` at once. -/
theorem sign_walk {G : List ℂ} {s : ℝ}
    (hside : ∀ a b : ℂ, (a, b) ∈ Elements.figEdges G → a ≠ b →
      ∀ X ∈ G, ∀ Y ∈ G, X ≠ a → X ≠ b → Y ≠ a → Y ≠ b → 0 < tri a b X * tri a b Y) :
    ∀ (t : List ℂ) (a b : ℂ), CycOK G (a :: b :: t) →
      (∀ e ∈ edgesOpen (a :: b :: t), e ∈ Elements.figEdges G) →
      (∀ p ∈ G, p ≠ a → p ≠ b → 0 < s * tri a b p) →
      ∀ e ∈ edgesOpen (a :: b :: t), ∀ p ∈ G, p ≠ e.1 → p ≠ e.2 → 0 < s * tri e.1 e.2 p := by
  intro t
  induction t with
  | nil =>
    intro a b _ _ hseed e he p hp h1 h2
    have : e = (a, b) := by simpa using he
    subst this
    exact hseed p hp h1 h2
  | cons c t' ih =>
    intro a b hcyc hedge hseed e he p hp h1 h2
    obtain ⟨haG, hab, hac, hcyc'⟩ := (cycOK_cons₂ G a b (c :: t')).mp hcyc
    have hac' : a ≠ c := hac c (by simp)
    obtain ⟨hbG, hbc, -, hcyc''⟩ := (cycOK_cons₂ G b c t').mp hcyc'
    have hcG : c ∈ G := cycOK_mem rfl hcyc''
    have hbcE : (b, c) ∈ Elements.figEdges G := hedge (b, c) (by simp)
    -- the seed for the next edge
    have hnext : ∀ q ∈ G, q ≠ b → q ≠ c → 0 < s * tri b c q := by
      intro q hq hq1 hq2
      have h3 : 0 < s * tri a b c := hseed c hcG (Ne.symm hac') (Ne.symm hbc)
      have h4 : 0 < s * tri b c a := by rw [← tri_cyc]; exact h3
      have h5 : 0 < tri b c a * tri b c q :=
        hside b c hbcE hbc a haG q hq hab hac' hq1 hq2
      exact sign_trans h4 h5
    rcases List.mem_cons.mp he with hh | hh
    · subst hh; exact hseed p hp h1 h2
    · exact ih b c hcyc' (fun e' he' => hedge e' (List.mem_cons_of_mem _ he')) hnext e hh p hp h1 h2

/-- **Convexity fixes an orientation.**  This is the geometric heart of the area layer: for a
convex figure all the fan triangles have one sign, so `|shoe|` is additive under a chord
instead of merely sub-additive. -/
theorem convex_orient {G : List ℂ} (h : Elements.ConvexFig G) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Ori s G := by
  obtain ⟨hlen, hdist, hedge⟩ := h
  have hnd : G.Nodup := (allDistinct_iff G).mp hdist
  -- the side condition, in cross-product form
  have hside : ∀ a b : ℂ, (a, b) ∈ Elements.figEdges G → a ≠ b →
      ∀ X ∈ G, ∀ Y ∈ G, X ≠ a → X ≠ b → Y ≠ a → Y ≠ b → 0 < tri a b X * tri a b Y := by
    intro a b he hab X hX Y hY h1 h2 h3 h4
    obtain ⟨l, hOn1, hOn2, hall⟩ := hedge (a, b) he
    have hss : Elements.SameSide l X Y := hall X hX Y hY h1 h2 h3 h4
    have hl : l.1 = line[ℝ, a, b] := by
      obtain ⟨sp, p, q, hpq, rfl⟩ := l
      exact line_eq_of_mem hpq hab hOn1 hOn2
    have hss' : Euclid.SameSide (P := ℂ) l X Y := hss
    exact (sameSide_iff' hab hl).mp hss'
  -- three vertices to seed with
  match G, hlen, hnd with
  | v₀ :: v₁ :: v₂ :: rest, _, hnd =>
    have hnd0 := List.nodup_cons.mp hnd
    have hnd1 := List.nodup_cons.mp hnd0.2
    have h01 : v₀ ≠ v₁ := fun he => hnd0.1 (by simp [he])
    have h02 : v₀ ≠ v₂ := fun he => hnd0.1 (by simp [he])
    have h12 : v₁ ≠ v₂ := fun he => hnd1.1 (by simp [he])
    have hv0 : v₀ ∈ v₀ :: v₁ :: v₂ :: rest := by simp
    have hv2 : v₂ ∈ v₀ :: v₁ :: v₂ :: rest := by simp
    have hMeq : (v₀ :: v₁ :: v₂ :: rest) ++ (v₀ :: v₁ :: v₂ :: rest).take 1
        = v₀ :: v₁ :: ((v₂ :: rest) ++ [v₀]) := by simp
    have hE : (v₀, v₁) ∈ Elements.figEdges (v₀ :: v₁ :: v₂ :: rest) := by
      rw [figEdges_eq, hMeq]; simp
    have hne : tri v₀ v₁ v₂ ≠ 0 := by
      have := hside v₀ v₁ hE h01 v₂ hv2 v₂ hv2 (Ne.symm h02) (Ne.symm h12) (Ne.symm h02)
        (Ne.symm h12)
      intro h0
      rw [h0, mul_zero] at this
      exact lt_irrefl 0 this
    refine ⟨if 0 < tri v₀ v₁ v₂ then 1 else -1, ?_, ?_⟩
    · by_cases hp : 0 < tri v₀ v₁ v₂
      · left; simp [hp]
      · right; simp [hp]
    · set s : ℝ := if 0 < tri v₀ v₁ v₂ then 1 else -1 with hs
      have hseed0 : 0 < s * tri v₀ v₁ v₂ := by
        by_cases hp : 0 < tri v₀ v₁ v₂
        · rw [hs, if_pos hp, one_mul]; exact hp
        · rw [hs, if_neg hp]
          have : tri v₀ v₁ v₂ < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
          nlinarith
      have hseed : ∀ p ∈ v₀ :: v₁ :: v₂ :: rest, p ≠ v₀ → p ≠ v₁ →
          0 < s * tri v₀ v₁ p := by
        intro p hp hp1 hp2
        exact sign_trans hseed0
          (hside v₀ v₁ hE h01 v₂ hv2 p hp (Ne.symm h02) (Ne.symm h12) hp1 hp2)
      have hcyc : CycOK (v₀ :: v₁ :: v₂ :: rest) (v₀ :: v₁ :: ((v₂ :: rest) ++ [v₀])) := by
        refine ⟨hv0, h01, ?_, ?_⟩
        · intro c hc
          have : c = v₂ := by simpa using hc
          rw [this]; exact h02
        · exact cycOK_snoc hv0 (v₁ :: v₂ :: rest) hnd0.2
            (fun hm => hnd0.1 hm) (fun x hx => List.mem_cons_of_mem _ hx)
      have hedges : ∀ e ∈ edgesOpen (v₀ :: v₁ :: ((v₂ :: rest) ++ [v₀])),
          e ∈ Elements.figEdges (v₀ :: v₁ :: v₂ :: rest) := by
        intro e he
        rw [figEdges_eq, hMeq]
        exact he
      have hwalk := sign_walk hside ((v₂ :: rest) ++ [v₀]) v₀ v₁ hcyc hedges hseed
      intro p a b hp he h1 h2
      rw [tri_cyc]
      refine hwalk (a, b) ?_ p hp h1 h2
      rw [figEdges_eq, hMeq] at he
      exact he

/-! ## Part 5 — the fan, and additivity under a chord -/

theorem shoe_zero_cons (L : List ℂ) : shoe ((0 : ℂ) :: L) = chain L := by
  rw [shoe_cons]
  cases L with
  | nil => simp
  | cons a t =>
    show cross 0 a + chain ((a :: t) ++ [0]) = chain (a :: t)
    rw [chain_append_zero, cross_zero_left, zero_add]

/-- **The fan formula.**  The shoelace sum of `p :: t` is the sum of the triangles from `p`. -/
theorem shoe_cons_fan (p : ℂ) (t : List ℂ) : shoe (p :: t) = chain (t.map (fun z => z - p)) := by
  have h := shoe_add (p :: t) (-p)
  rw [← h]
  have e : (p :: t).map (fun z => z + -p) = (0 : ℂ) :: t.map (fun z => z - p) := by
    simp [sub_eq_add_neg]
  rw [e, shoe_zero_cons]

theorem chain_map_sub_nonneg {s : ℝ} {p : ℂ} : ∀ t : List ℂ,
    (∀ e ∈ edgesOpen t, 0 ≤ s * tri p e.1 e.2) → 0 ≤ s * chain (t.map (fun z => z - p)) := by
  intro t
  induction t with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    cases t with
    | nil => simp
    | cons b t' =>
      have e2 : chain (((a :: b :: t').map (fun z => z - p)))
          = cross (a - p) (b - p) + chain ((b :: t').map (fun z => z - p)) := rfl
      rw [e2, mul_add]
      have h1 : 0 ≤ s * tri p a b := h (a, b) (by simp)
      have h2 : 0 ≤ s * chain ((b :: t').map (fun z => z - p)) :=
        ih (fun e he => h e (List.mem_cons_of_mem _ he))
      have h3 : tri p a b = cross (a - p) (b - p) := rfl
      rw [h3] at h1
      linarith

theorem chain_map_sub_pos {s : ℝ} {p : ℂ} {t : List ℂ}
    (h : ∀ e ∈ edgesOpen t, 0 < s * tri p e.1 e.2) (hlen : 2 ≤ t.length) :
    0 < s * chain (t.map (fun z => z - p)) := by
  cases t with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      have e2 : chain (((a :: b :: t').map (fun z => z - p)))
          = cross (a - p) (b - p) + chain ((b :: t').map (fun z => z - p)) := rfl
      rw [e2, mul_add]
      have h1 : 0 < s * tri p a b := h (a, b) (by simp)
      have h2 : 0 ≤ s * chain ((b :: t').map (fun z => z - p)) :=
        chain_map_sub_nonneg _ (fun e he => le_of_lt (h e (List.mem_cons_of_mem _ he)))
      have h3 : tri p a b = cross (a - p) (b - p) := rfl
      rw [h3] at h1
      linarith

theorem shoe_fan_pos {s : ℝ} {p : ℂ} {t : List ℂ}
    (h : ∀ e ∈ edgesOpen t, 0 < s * tri p e.1 e.2) (hlen : 2 ≤ t.length) :
    0 < s * shoe (p :: t) := by
  rw [shoe_cons_fan]; exact chain_map_sub_pos h hlen

/-- All the fan triangles from a vertex `p` of `H` over a contiguous sub-chain `l` avoiding
`p` carry the sign `s`. -/
theorem fan_of_infix {s : ℝ} {H : List ℂ} (ho : Ori s H) {p : ℂ} (hp : p ∈ H)
    {l : List ℂ} (pre post : List ℂ) (hH : H ++ H.take 1 = pre ++ l ++ post) (hnot : p ∉ l) :
    ∀ e ∈ edgesOpen l, 0 < s * tri p e.1 e.2 := by
  intro e he
  obtain ⟨h1, h2⟩ := mem_edgesOpen_mem he
  refine ho p e.1 e.2 hp ?_ (ne_of_not_mem hnot h1) (ne_of_not_mem hnot h2)
  rw [figEdges_eq, hH]
  exact mem_edgesOpen_append_left (mem_edgesOpen_append_right he)

/-- The same, for an apex lying *on* the edge `UV` of `H`. -/
theorem fan_of_infix_interp {s : ℝ} {H : List ℂ} (ho : Ori s H) {U V P : ℂ}
    (hU : U ∈ H) (hV : V ∈ H) (hbtw : Elements.Btw U P V)
    {l : List ℂ} (pre post : List ℂ) (hH : H ++ H.take 1 = pre ++ l ++ post) (hnot : U ∉ l) :
    ∀ e ∈ edgesOpen l, 0 < s * tri P e.1 e.2 := by
  intro e he
  obtain ⟨h1, h2⟩ := mem_edgesOpen_mem he
  refine tri_pos_interp ho hU hV hbtw ?_ (ne_of_not_mem hnot h1) (ne_of_not_mem hnot h2)
  rw [figEdges_eq, hH]
  exact mem_edgesOpen_append_left (mem_edgesOpen_append_right he)

/-- **The chord splits the shoelace sum.**  No convexity is used: the four cases of
`CutChain` differ from the naive splitting by exactly one degenerate triangle. -/
theorem shoe_split (X : ℂ) (α : List ℂ) (Y : ℂ) (β : List ℂ) :
    shoe (X :: (α ++ Y :: β)) = shoe (X :: (α ++ [Y])) + shoe (Y :: (β ++ [X])) := by
  have h1 : shoe (X :: (α ++ Y :: β)) = chain ((X :: α) ++ Y :: (β ++ [X])) := by
    rw [shoe_cons]
    congr 1
    simp
  have h2 : shoe (X :: (α ++ [Y])) = chain ((X :: α) ++ [Y]) + cross Y X := by
    rw [shoe_cons]
    have e : X :: ((α ++ [Y]) ++ [X]) = ((X :: α) ++ [Y]) ++ [X] := by simp
    rw [e, chain_snoc, getLastD_snoc]
  have h3 : shoe (Y :: (β ++ [X])) = chain ((Y :: β) ++ [X]) + cross X Y := by
    rw [shoe_cons]
    have e : Y :: ((β ++ [X]) ++ [Y]) = ((Y :: β) ++ [X]) ++ [Y] := by simp
    rw [e, chain_snoc, getLastD_snoc]
  have hc : cross Y X + cross X Y = 0 := by rw [cross_swap Y X]; ring
  rw [h1, h2, h3, chain_split]
  have e4 : chain (Y :: (β ++ [X])) = chain ((Y :: β) ++ [X]) := by simp
  rw [e4]
  linarith

/-- Inserting a point of an edge as a vertex changes nothing. -/
theorem chain_insert {U Q V : ℂ} (h : tri Q U V = 0) (l m : List ℂ) :
    chain (l ++ U :: V :: m) = chain (l ++ U :: Q :: V :: m) := by
  rw [chain_split l U (V :: m), chain_split l U (Q :: V :: m)]
  have e1 : chain (U :: V :: m) = cross U V + chain (V :: m) := rfl
  have e2 : chain (U :: Q :: V :: m) = cross U Q + (cross Q V + chain (V :: m)) := rfl
  have e3 : tri Q U V = cross U V - cross U Q - cross Q V := by
    simp only [tri, cross, Complex.sub_re, Complex.sub_im]; ring
  rw [e3] at h
  rw [e1, e2]
  linarith

theorem abs_add_of_sign {s a b : ℝ} (hs : s = 1 ∨ s = -1) (ha : 0 < s * a) (hb : 0 < s * b) :
    |a + b| = |a| + |b| := by
  rcases hs with rfl | rfl
  · rw [one_mul] at ha hb
    rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos (by linarith)]
  · have ha' : a < 0 := by nlinarith
    have hb' : b < 0 := by nlinarith
    rw [abs_of_neg ha', abs_of_neg hb', abs_of_neg (by linarith)]
    ring

theorem mem_figEdges_of {H : List ℂ} (pre post : List ℂ) {a b : ℂ}
    (hH : H ++ H.take 1 = pre ++ [a, b] ++ post) : (a, b) ∈ Elements.figEdges H := by
  rw [figEdges_eq, hH]
  exact mem_edgesOpen_append_left (mem_edgesOpen_append_right (by simp))

/-- **A convex figure has nonzero area**, with the sign of its orientation. -/
theorem shoe_orient_pos {s : ℝ} {G : List ℂ} (hc : Elements.ConvexFig G) (ho : Ori s G) :
    0 < s * shoe G := by
  obtain ⟨hlen, hdist, -⟩ := hc
  have hnd : G.Nodup := (allDistinct_iff G).mp hdist
  cases G with
  | nil => simp at hlen
  | cons v t =>
    have hv : v ∉ t := (List.nodup_cons.mp hnd).1
    have hclose : (v :: t) ++ (v :: t).take 1 = [v] ++ t ++ [v] := by simp
    refine shoe_fan_pos (fan_of_infix (p := v) ho (by simp) [v] [v] hclose hv) ?_
    simp only [List.length_cons] at hlen
    omega

/-! ## Part 6 — the chord: `|shoe|` is additive across a `Cut`

The argument falls into two halves, and the V6 widening of `Elements.Cut` (a chord of a
*simple* rectilinear figure, carrying the separation clause `Elements.ChordSides`) is exactly
why they are now separated.

* The **signed** splitting `shoe G = shoe G₁ + shoe G₂` (`cut_shoe`) uses nothing whatever
  about the figure being cut.  The four cases of `Elements.CutChain` are handled uniformly:
  whichever of `X`, `Y` is an interior point of an edge is first *inserted as a vertex*
  (`chain_insert`, which changes nothing because the inserted triangle is degenerate), after
  which the configuration is literally `X :: α ++ Y :: β` and `shoe_split` applies.
* The **signs** — that the two pieces carry one and the same orientation, so the two absolute
  values add rather than cancel — are what the whole figure is needed for, and there are two
  ways to get them.  For a *convex* whole (`cut_orient_of_convex`) `convex_orient` gives every
  fan triangle of either piece the one orientation `s`, as before.  For a *simple* whole
  (`cut_orient_of_chordSides`) convexity of the whole is unavailable, and the separation
  clause takes its place: each piece has a vertex off the chord, the closing edge of `G₁` is
  `YX` and that of `G₂` is `XY`, so the two orientations are read off against the *same*
  triangle `XY·`, and `Elements.ChordSides` says those two vertices lie on opposite sides of
  the chord.  The two sign reversals cancel and the orientations agree.

Without the separation clause the second half is false, and so is the theorem: the "wrong"
diagonal of a dart splits the shoelace sum with the two pieces oppositely oriented. -/

/-- **Separation, in cross-product form.**  A line through the two distinct points `X` and
`Y` separates `V` from `W` exactly when the triangles `XYV` and `XYW` have opposite signs.
The model's `sep_iff` says this for the affine span of `X` and `Y`, and `line_eq_of_mem`
identifies any line through both points with that span. -/
theorem sep_tri {m : Elements.Line ℂ} {X Y V W : ℂ} (hXY : X ≠ Y)
    (hX : Elements.On X m) (hY : Elements.On Y m) (h : Elements.Sep m V W) :
    tri X Y V * tri X Y W < 0 := by
  obtain ⟨hV, hW, Z, hZ, hbtw⟩ := h
  have hm : m.1 = line[ℝ, X, Y] := by
    obtain ⟨sp, p, q, hpq, rfl⟩ := m
    exact line_eq_of_mem hpq hXY hX hY
  have hVc : cross (Y - X) (V - X) ≠ 0 := fun hc =>
    hV (show V ∈ m.1 by rw [hm]; exact (mem_line_iff hXY).mpr hc)
  have hWc : cross (Y - X) (W - X) ≠ 0 := fun hc =>
    hW (show W ∈ m.1 by rw [hm]; exact (mem_line_iff hXY).mpr hc)
  have hZ' : Z ∈ line[ℝ, X, Y] := by rw [← hm]; exact hZ
  exact (sep_iff hXY hVc hWc).mp ⟨Z, hZ', (hbtw : Sbtw ℝ V Z W)⟩

/-- **A piece of a chord, seen from the chord.**  A piece `A :: γ ++ [B]` has at least one
vertex `V` other than its two chord ends — its boundary arc is not empty, because the piece
has three vertices — and its closing edge is `BA`, the chord traversed backwards.  So the
orientation `s` of the piece fixes the sign of the triangle `V B A`, and that is the datum by
which two pieces of one chord are compared. -/
theorem piece_chord_sign {F : List ℂ} {A B : ℂ} {γ : List ℂ}
    (hc : Elements.ConvexFig F) (hF : F = A :: γ ++ [B]) {s : ℝ} (ho : Ori s F) :
    ∃ V, V ∈ F ∧ V ≠ A ∧ V ≠ B ∧ 0 < s * tri V B A := by
  obtain ⟨hlen, hdist, -⟩ := hc
  have hnd : F.Nodup := (allDistinct_iff F).mp hdist
  subst hF
  have hE : (B, A) ∈ Elements.figEdges (A :: γ ++ [B]) := mem_figEdges_of (A :: γ) [] (by simp)
  have hAnot : A ∉ γ ++ [B] := (List.nodup_cons.mp hnd).1
  have hnd2 : (γ ++ [B]).Nodup := (List.nodup_cons.mp hnd).2
  cases γ with
  | nil => simp at hlen
  | cons V t =>
    have hVmem : V ∈ A :: (V :: t) ++ [B] := by simp
    have hVA : V ≠ A := fun he => hAnot (by simp [he])
    have hVB : V ≠ B := by
      have hnd3 : V ∉ t ++ [B] := (List.nodup_cons.mp (by simpa using hnd2)).1
      exact fun he => hnd3 (by simp [he])
    exact ⟨V, hVmem, hVA, hVB, ho V B A hVmem hE hVB hVA⟩

/-- **The chord splits the signed area**, whatever the figure being cut.  Neither disjunct of
`Elements.CutWhole` is looked at: the four cases of `Elements.CutChain` differ from the naive
splitting by exactly one degenerate triangle. -/
theorem cut_shoe {G G₁ G₂ : List ℂ} {X Y : ℂ} (h : Elements.Cut G X Y G₁ G₂) :
    shoe G = shoe G₁ + shoe G₂ := by
  obtain ⟨-, -, -, -, α, β, hG1, hG2, hchain⟩ := h
  rcases hchain with hrot |
    ⟨α₀, U, V, β₀, hrot, hα, hβ, hbtw⟩ |
    ⟨U, V, α₀, β₀, hrot, hα, hβ, hbtw⟩ |
    ⟨U, V, α₀, U', V', β₀, hrot, hα, hβ, hbtwX, hbtwY⟩
  · -- ## vertex to vertex
    have hrot' : Elements.Rot G (X :: (α ++ Y :: β)) := hrot
    rw [shoe_rot hrot', hG1, hG2]
    exact shoe_split X α Y β
  · -- ## a vertex to a point of the edge `UV`
    subst hα; subst hβ
    have hrot' : Elements.Rot G (X :: (α₀ ++ U :: V :: β₀)) := hrot
    have hins : shoe (X :: (α₀ ++ U :: V :: β₀)) = shoe (X :: (α₀ ++ U :: Y :: V :: β₀)) := by
      have hd1 : shoe (X :: (α₀ ++ U :: V :: β₀))
          = chain ((X :: α₀) ++ U :: V :: (β₀ ++ [X])) := by
        rw [shoe_cons]; congr 1; try simp
      have hd2 : shoe (X :: (α₀ ++ U :: Y :: V :: β₀))
          = chain ((X :: α₀) ++ U :: Y :: V :: (β₀ ++ [X])) := by
        rw [shoe_cons]; congr 1; try simp
      rw [hd1, hd2]
      exact chain_insert (tri_eq_zero_of_btw hbtw) (X :: α₀) (β₀ ++ [X])
    rw [shoe_rot hrot', hins, hG1, hG2]
    have e : X :: (α₀ ++ U :: Y :: V :: β₀) = X :: ((α₀ ++ [U]) ++ Y :: (V :: β₀)) := by simp
    rw [e]
    exact shoe_split X (α₀ ++ [U]) Y (V :: β₀)
  · -- ## a point of the edge `UV` to a vertex
    subst hα; subst hβ
    have hrot' : Elements.Rot G (U :: V :: (α₀ ++ Y :: β₀)) := hrot
    have hins : shoe (U :: V :: (α₀ ++ Y :: β₀)) = shoe (U :: X :: V :: (α₀ ++ Y :: β₀)) := by
      have hd1 : shoe (U :: V :: (α₀ ++ Y :: β₀))
          = chain ([] ++ U :: V :: ((α₀ ++ Y :: β₀) ++ [U])) := by
        rw [shoe_cons]; congr 1; try simp
      have hd2 : shoe (U :: X :: V :: (α₀ ++ Y :: β₀))
          = chain ([] ++ U :: X :: V :: ((α₀ ++ Y :: β₀) ++ [U])) := by
        rw [shoe_cons]; congr 1; try simp
      rw [hd1, hd2]
      exact chain_insert (tri_eq_zero_of_btw hbtw) [] ((α₀ ++ Y :: β₀) ++ [U])
    have hrot3 : Elements.Rot (U :: X :: V :: (α₀ ++ Y :: β₀))
        ((X :: V :: (α₀ ++ Y :: β₀)) ++ [U]) :=
      ⟨[U], X :: V :: (α₀ ++ Y :: β₀), by simp, by simp⟩
    rw [shoe_rot hrot', hins, shoe_rot hrot3, hG1, hG2]
    have e : (X :: V :: (α₀ ++ Y :: β₀)) ++ [U] = X :: ((V :: α₀) ++ Y :: (β₀ ++ [U])) := by
      simp
    rw [e]
    exact shoe_split X (V :: α₀) Y (β₀ ++ [U])
  · -- ## a point of the edge `UV` to a point of the edge `U'V'`
    subst hα; subst hβ
    have hrot' : Elements.Rot G (U :: V :: (α₀ ++ U' :: V' :: β₀)) := hrot
    have hins1 : shoe (U :: V :: (α₀ ++ U' :: V' :: β₀))
        = shoe (U :: X :: V :: (α₀ ++ U' :: V' :: β₀)) := by
      have hd1 : shoe (U :: V :: (α₀ ++ U' :: V' :: β₀))
          = chain ([] ++ U :: V :: ((α₀ ++ U' :: V' :: β₀) ++ [U])) := by
        rw [shoe_cons]; congr 1; try simp
      have hd2 : shoe (U :: X :: V :: (α₀ ++ U' :: V' :: β₀))
          = chain ([] ++ U :: X :: V :: ((α₀ ++ U' :: V' :: β₀) ++ [U])) := by
        rw [shoe_cons]; congr 1; try simp
      rw [hd1, hd2]
      exact chain_insert (tri_eq_zero_of_btw hbtwX) [] ((α₀ ++ U' :: V' :: β₀) ++ [U])
    have hins2 : shoe (U :: X :: V :: (α₀ ++ U' :: V' :: β₀))
        = shoe (U :: X :: V :: (α₀ ++ U' :: Y :: V' :: β₀)) := by
      have hd1 : shoe (U :: X :: V :: (α₀ ++ U' :: V' :: β₀))
          = chain ((U :: X :: V :: α₀) ++ U' :: V' :: (β₀ ++ [U])) := by
        rw [shoe_cons]; congr 1; try simp
      have hd2 : shoe (U :: X :: V :: (α₀ ++ U' :: Y :: V' :: β₀))
          = chain ((U :: X :: V :: α₀) ++ U' :: Y :: V' :: (β₀ ++ [U])) := by
        rw [shoe_cons]; congr 1; try simp
      rw [hd1, hd2]
      exact chain_insert (tri_eq_zero_of_btw hbtwY) (U :: X :: V :: α₀) (β₀ ++ [U])
    have hrot3 : Elements.Rot (U :: X :: V :: (α₀ ++ U' :: Y :: V' :: β₀))
        ((X :: V :: (α₀ ++ U' :: Y :: V' :: β₀)) ++ [U]) :=
      ⟨[U], X :: V :: (α₀ ++ U' :: Y :: V' :: β₀), by simp, by simp⟩
    rw [shoe_rot hrot', hins1, hins2, shoe_rot hrot3, hG1, hG2]
    have e : (X :: V :: (α₀ ++ U' :: Y :: V' :: β₀)) ++ [U]
        = X :: (((V :: α₀) ++ [U']) ++ Y :: ((V' :: β₀) ++ [U])) := by simp
    rw [e]
    exact shoe_split X ((V :: α₀) ++ [U']) Y ((V' :: β₀) ++ [U])

/-- **A convex whole orients both pieces.**  The original V5 argument, unchanged: every fan
triangle of either piece is a triangle of the convex whole, so all of them carry the one
orientation `s` of the whole. -/
theorem cut_orient_of_convex {G G₁ G₂ : List ℂ} {X Y : ℂ} (h : Elements.Cut G X Y G₁ G₂)
    (hcG : Elements.ConvexFig G) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * shoe G₁ ∧ 0 < s * shoe G₂ := by
  obtain ⟨-, hcG1, hcG2, hXY, α, β, hG1, hG2, hchain⟩ := h
  obtain ⟨s, hs, horiG⟩ := convex_orient hcG
  have hndG : G.Nodup := (allDistinct_iff G).mp hcG.2.1
  have hlen1 : 2 ≤ (α ++ [Y]).length := by
    have h3 : 3 ≤ G₁.length := hcG1.1
    rw [hG1] at h3
    simp only [List.length_cons, List.length_append] at h3 ⊢
    omega
  have hlen2 : 2 ≤ (β ++ [X]).length := by
    have h3 : 3 ≤ G₂.length := hcG2.1
    rw [hG2] at h3
    simp only [List.length_cons, List.length_append] at h3 ⊢
    omega
  refine ⟨s, hs, ?_⟩
  rcases hchain with hrot |
    ⟨α₀, U, V, β₀, hrot, hα, hβ, hbtw⟩ |
    ⟨U, V, α₀, β₀, hrot, hα, hβ, hbtw⟩ |
    ⟨U, V, α₀, U', V', β₀, hrot, hα, hβ, hbtwX, hbtwY⟩
  · -- ## vertex to vertex
    have hrot' : Elements.Rot G (X :: (α ++ Y :: β)) := hrot
    have hoH : Ori s (X :: (α ++ Y :: β)) := ori_rot horiG hrot'
    have hndH : (X :: (α ++ Y :: β)).Nodup := ((rot_perm hrot').nodup_iff).mp hndG
    have hXbig : X ∉ α ++ Y :: β := (List.nodup_cons.mp hndH).1
    have hnd2 : (α ++ Y :: β).Nodup := (List.nodup_cons.mp hndH).2
    have hYβ : Y ∉ β := (List.nodup_cons.mp ((List.nodup_append.mp hnd2).2.1)).1
    have hXnot : X ∉ α ++ [Y] := by
      intro hm; apply hXbig; simp at hm ⊢; tauto
    have hYnot : Y ∉ β ++ [X] := by
      intro hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h | h
      · exact hYβ h
      · exact hXbig (by simp [h])
    have hclose : (X :: (α ++ Y :: β)) ++ (X :: (α ++ Y :: β)).take 1
        = [X] ++ (α ++ [Y]) ++ (β ++ [X]) := by simp
    have hclose2 : (X :: (α ++ Y :: β)) ++ (X :: (α ++ Y :: β)).take 1
        = (X :: (α ++ [Y])) ++ (β ++ [X]) ++ [] := by simp
    refine ⟨?_, ?_⟩
    · rw [hG1]
      show 0 < s * shoe (X :: (α ++ [Y]))
      exact shoe_fan_pos (fan_of_infix (p := X) hoH (by simp) [X] (β ++ [X]) hclose hXnot) hlen1
    · rw [hG2]
      show 0 < s * shoe (Y :: (β ++ [X]))
      exact shoe_fan_pos
        (fan_of_infix (p := Y) hoH (by simp) (X :: (α ++ [Y])) [] hclose2 hYnot) hlen2
  · -- ## a vertex to a point of the edge `UV`
    subst hα; subst hβ
    have hrot' : Elements.Rot G (X :: (α₀ ++ U :: V :: β₀)) := hrot
    have hoH : Ori s (X :: (α₀ ++ U :: V :: β₀)) := ori_rot horiG hrot'
    have hndH : (X :: (α₀ ++ U :: V :: β₀)).Nodup := ((rot_perm hrot').nodup_iff).mp hndG
    have hXbig : X ∉ α₀ ++ U :: V :: β₀ := (List.nodup_cons.mp hndH).1
    have hXmem : X ∈ X :: (α₀ ++ U :: V :: β₀) := by simp
    have hXU : X ≠ U := fun he => hXbig (by simp [he])
    have hXV : X ≠ V := fun he => hXbig (by simp [he])
    have hXnot1 : X ∉ α₀ ++ [U] := by intro hm; apply hXbig; simp at hm ⊢; tauto
    have hXnot2 : X ∉ V :: β₀ := by intro hm; apply hXbig; simp at hm ⊢; tauto
    have hUVe : (U, V) ∈ Elements.figEdges (X :: (α₀ ++ U :: V :: β₀)) :=
      mem_figEdges_of (X :: α₀) (β₀ ++ [X]) (by simp)
    have hUV : 0 < s * tri X U V := hoH X U V hXmem hUVe hXU hXV
    have hc1 : (X :: (α₀ ++ U :: V :: β₀)) ++ (X :: (α₀ ++ U :: V :: β₀)).take 1
        = [X] ++ (α₀ ++ [U]) ++ (V :: β₀ ++ [X]) := by simp
    have hc2 : (X :: (α₀ ++ U :: V :: β₀)) ++ (X :: (α₀ ++ U :: V :: β₀)).take 1
        = (X :: (α₀ ++ [U])) ++ (V :: β₀) ++ [X] := by simp
    refine ⟨?_, ?_⟩
    · rw [hG1]
      show 0 < s * shoe (X :: ((α₀ ++ [U]) ++ [Y]))
      refine shoe_fan_pos (p := X) ?_ hlen1
      intro e he
      have he' : e ∈ edgesOpen (α₀ ++ [U]) ++ edgesOpen (U :: [Y]) := by
        rw [← edgesOpen_split]; simpa using he
      rcases List.mem_append.mp he' with h | h
      · exact fan_of_infix (p := X) hoH hXmem [X] (V :: β₀ ++ [X]) hc1 hXnot1 e h
      · have he2 : e = (U, Y) := by simpa using h
        subst he2
        exact (tri_pos_snd hbtw hUV).1
    · have hrot2 : Elements.Rot G₂ (X :: Y :: V :: β₀) :=
        ⟨Y :: V :: β₀, [X], by rw [hG2], by simp⟩
      rw [shoe_rot hrot2]
      refine shoe_fan_pos (p := X) ?_ (by simp)
      intro e he
      rw [edgesOpen_cons₂] at he
      rcases List.mem_cons.mp he with h | h
      · subst h; exact (tri_pos_snd hbtw hUV).2
      · exact fan_of_infix (p := X) hoH hXmem (X :: (α₀ ++ [U])) [X] hc2 hXnot2 e h
  · -- ## a point of the edge `UV` to a vertex
    subst hα; subst hβ
    have hrot' : Elements.Rot G (U :: V :: (α₀ ++ Y :: β₀)) := hrot
    have hoH : Ori s (U :: V :: (α₀ ++ Y :: β₀)) := ori_rot horiG hrot'
    have hndH : (U :: V :: (α₀ ++ Y :: β₀)).Nodup := ((rot_perm hrot').nodup_iff).mp hndG
    have hUbig : U ∉ V :: (α₀ ++ Y :: β₀) := (List.nodup_cons.mp hndH).1
    have hnd2 : (V :: (α₀ ++ Y :: β₀)).Nodup := (List.nodup_cons.mp hndH).2
    have hVbig : V ∉ α₀ ++ Y :: β₀ := (List.nodup_cons.mp hnd2).1
    have hnd3 : (α₀ ++ Y :: β₀).Nodup := (List.nodup_cons.mp hnd2).2
    have hYβ : Y ∉ β₀ := (List.nodup_cons.mp ((List.nodup_append.mp hnd3).2.1)).1
    have hYα : Y ∉ α₀ := by
      intro hm
      have hdis := (List.nodup_append.mp hnd3).2.2 Y hm
      simp at hdis
    have hYU : Y ≠ U := fun he => hUbig (by simp [← he])
    have hYV : Y ≠ V := fun he => hVbig (by simp [← he])
    have hYmem : Y ∈ U :: V :: (α₀ ++ Y :: β₀) := by simp
    have hYnot1 : Y ∉ V :: α₀ := by
      intro hm
      simp only [List.mem_cons] at hm
      rcases hm with h | h
      · exact hYV h
      · exact hYα h
    have hYnot2 : Y ∉ β₀ ++ [U] := by
      intro hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h | h
      · exact hYβ h
      · exact hYU h
    have hUVe : (U, V) ∈ Elements.figEdges (U :: V :: (α₀ ++ Y :: β₀)) :=
      mem_figEdges_of [] ((α₀ ++ Y :: β₀) ++ [U]) (by simp)
    have hYUV : 0 < s * tri Y U V := hoH Y U V hYmem hUVe hYU hYV
    have hc1 : (U :: V :: (α₀ ++ Y :: β₀)) ++ (U :: V :: (α₀ ++ Y :: β₀)).take 1
        = [U] ++ (V :: α₀) ++ (Y :: β₀ ++ [U]) := by simp
    have hc2 : (U :: V :: (α₀ ++ Y :: β₀)) ++ (U :: V :: (α₀ ++ Y :: β₀)).take 1
        = (U :: V :: α₀ ++ [Y]) ++ (β₀ ++ [U]) ++ [] := by simp
    refine ⟨?_, ?_⟩
    · have hrot4 : Elements.Rot G₁ (Y :: X :: V :: α₀) :=
        ⟨X :: V :: α₀, [Y], by rw [hG1], by simp⟩
      rw [shoe_rot hrot4]
      refine shoe_fan_pos (p := Y) ?_ (by simp)
      intro e he
      rw [edgesOpen_cons₂] at he
      rcases List.mem_cons.mp he with h | h
      · subst h; exact (tri_pos_snd hbtw hYUV).2
      · exact fan_of_infix (p := Y) hoH hYmem [U] (Y :: β₀ ++ [U]) hc1 hYnot1 e h
    · rw [hG2]
      show 0 < s * shoe (Y :: ((β₀ ++ [U]) ++ [X]))
      refine shoe_fan_pos (p := Y) ?_ hlen2
      intro e he
      have he' : e ∈ edgesOpen (β₀ ++ [U]) ++ edgesOpen (U :: [X]) := by
        rw [← edgesOpen_split]; simpa using he
      rcases List.mem_append.mp he' with h | h
      · exact fan_of_infix (p := Y) hoH hYmem (U :: V :: α₀ ++ [Y]) [] hc2 hYnot2 e h
      · have he2 : e = (U, X) := by simpa using h
        subst he2
        exact (tri_pos_snd hbtw hYUV).1
  · -- ## a point of the edge `UV` to a point of the edge `U'V'`
    subst hα; subst hβ
    have hrot' : Elements.Rot G (U :: V :: (α₀ ++ U' :: V' :: β₀)) := hrot
    have hoH : Ori s (U :: V :: (α₀ ++ U' :: V' :: β₀)) := ori_rot horiG hrot'
    have hndH : (U :: V :: (α₀ ++ U' :: V' :: β₀)).Nodup := ((rot_perm hrot').nodup_iff).mp hndG
    have hUbig : U ∉ V :: (α₀ ++ U' :: V' :: β₀) := (List.nodup_cons.mp hndH).1
    have hnd2 : (V :: (α₀ ++ U' :: V' :: β₀)).Nodup := (List.nodup_cons.mp hndH).2
    have hVbig : V ∉ α₀ ++ U' :: V' :: β₀ := (List.nodup_cons.mp hnd2).1
    have hnd3 : (α₀ ++ U' :: V' :: β₀).Nodup := (List.nodup_cons.mp hnd2).2
    have hU'big : U' ∉ V' :: β₀ := (List.nodup_cons.mp ((List.nodup_append.mp hnd3).2.1)).1
    have hUmem : U ∈ U :: V :: (α₀ ++ U' :: V' :: β₀) := by simp
    have hVmem : V ∈ U :: V :: (α₀ ++ U' :: V' :: β₀) := by simp
    have hU'mem : U' ∈ U :: V :: (α₀ ++ U' :: V' :: β₀) := by simp
    have hV'mem : V' ∈ U :: V :: (α₀ ++ U' :: V' :: β₀) := by simp
    have hUU' : U ≠ U' := fun he => hUbig (by simp [he])
    have hUV' : U ≠ V' := fun he => hUbig (by simp [he])
    have hU'U : U' ≠ U := Ne.symm hUU'
    have hU'V : U' ≠ V := fun he => hVbig (by simp [← he])
    have hUnot1 : U ∉ (V :: α₀) ++ [U'] := by
      intro hm; apply hUbig; simp at hm ⊢; tauto
    have hU'not : U' ∉ (V' :: β₀) ++ [U] := by
      intro hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h | h
      · exact hU'big h
      · exact hU'U h
    have hUVe : (U, V) ∈ Elements.figEdges (U :: V :: (α₀ ++ U' :: V' :: β₀)) :=
      mem_figEdges_of [] ((α₀ ++ U' :: V' :: β₀) ++ [U]) (by simp)
    have hU'V'e : (U', V') ∈ Elements.figEdges (U :: V :: (α₀ ++ U' :: V' :: β₀)) :=
      mem_figEdges_of (U :: V :: α₀) (β₀ ++ [U]) (by simp)
    have hXU'V' : 0 < s * tri X U' V' :=
      tri_pos_interp hoH hUmem hVmem hbtwX hU'V'e hUU' hUV'
    have hYUV : 0 < s * tri Y U V :=
      tri_pos_interp hoH hU'mem hV'mem hbtwY hUVe hU'U hU'V
    have hc1 : (U :: V :: (α₀ ++ U' :: V' :: β₀)) ++ (U :: V :: (α₀ ++ U' :: V' :: β₀)).take 1
        = [U] ++ ((V :: α₀) ++ [U']) ++ (V' :: β₀ ++ [U]) := by simp
    have hc2 : (U :: V :: (α₀ ++ U' :: V' :: β₀)) ++ (U :: V :: (α₀ ++ U' :: V' :: β₀)).take 1
        = (U :: V :: α₀ ++ [U']) ++ ((V' :: β₀) ++ [U]) ++ [] := by simp
    refine ⟨?_, ?_⟩
    · rw [hG1]
      show 0 < s * shoe (X :: (((V :: α₀) ++ [U']) ++ [Y]))
      refine shoe_fan_pos (p := X) ?_ hlen1
      intro e he
      have he' : e ∈ edgesOpen ((V :: α₀) ++ [U']) ++ edgesOpen (U' :: [Y]) := by
        rw [← edgesOpen_split]; simpa using he
      rcases List.mem_append.mp he' with h | h
      · exact fan_of_infix_interp (P := X) hoH hUmem hVmem hbtwX [U] (V' :: β₀ ++ [U])
          hc1 hUnot1 e h
      · have he2 : e = (U', Y) := by simpa using h
        subst he2
        exact (tri_pos_snd hbtwY hXU'V').1
    · rw [hG2]
      show 0 < s * shoe (Y :: (((V' :: β₀) ++ [U]) ++ [X]))
      refine shoe_fan_pos (p := Y) ?_ hlen2
      intro e he
      have he' : e ∈ edgesOpen ((V' :: β₀) ++ [U]) ++ edgesOpen (U :: [X]) := by
        rw [← edgesOpen_split]; simpa using he
      rcases List.mem_append.mp he' with h | h
      · exact fan_of_infix_interp (P := Y) hoH hU'mem hV'mem hbtwY (U :: V :: α₀ ++ [U']) []
          hc2 hU'not e h
      · have he2 : e = (U, X) := by simpa using h
        subst he2
        exact (tri_pos_snd hbtwX hYUV).1

/-- **The separation clause orients both pieces** — the V6 case, where the figure being cut
is simple but need not be convex, so that no orientation of the *whole* is available.

Each piece is convex, hence carries an orientation of its own: `s₁` for `G₁ = X :: α ++ [Y]`
and `s₂` for `G₂ = Y :: β ++ [X]`.  What has to be shown is that they are the *same* sign,
and the chord is what compares them.  Each piece has a vertex off the chord (`V` in the arc
`α`, `W` in the arc `β`), and the closing edge of a piece is the chord traversed backwards:
`YX` for `G₁`, `XY` for `G₂`.  So `Ori` reads the two orientations off against one and the
same triangle: `s₁` against `tri X Y V` *reversed*, `s₂` against `tri X Y W` directly.
`Elements.ChordSides` says `V` and `W` lie on opposite sides of the chord, i.e. those two
triangles have opposite signs (`sep_tri`); the two reversals cancel, and `s₁ = s₂`.

This is the step that would fail for the "wrong" diagonal of a dart, where the two pieces lie
on the *same* side of the chord — which is exactly why the widened `Elements.Cut` carries the
separation clause. -/
theorem cut_orient_of_chordSides {G G₁ G₂ : List ℂ} {X Y : ℂ} (h : Elements.Cut G X Y G₁ G₂)
    (hch : Elements.ChordSides X Y G₁ G₂) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * shoe G₁ ∧ 0 < s * shoe G₂ := by
  obtain ⟨-, hcG1, hcG2, hXY, α, β, hG1, hG2, -⟩ := h
  obtain ⟨s₁, hs₁, ho₁⟩ := convex_orient hcG1
  obtain ⟨s₂, hs₂, ho₂⟩ := convex_orient hcG2
  obtain ⟨V, hV, hVX, hVY, hV1⟩ := piece_chord_sign hcG1 hG1 ho₁
  obtain ⟨W, hW, hWY, hWX, hW2⟩ := piece_chord_sign hcG2 hG2 ho₂
  obtain ⟨m, hXm, hYm, hsep⟩ := hch
  -- the two vertices lie on opposite sides of the chord
  have hprod : tri X Y V * tri X Y W < 0 :=
    sep_tri hXY hXm hYm (hsep V hV W hW hVX hVY hWX hWY)
  -- both orientations, read against the one triangle `X Y ·`
  have e1 : tri V Y X = - tri X Y V := by
    simp only [tri, cross, Complex.sub_re, Complex.sub_im]; ring
  have e2 : tri W X Y = tri X Y W := tri_cyc W X Y
  rw [e1] at hV1
  rw [e2] at hW2
  have hs : s₁ = s₂ := by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> nlinarith
  refine ⟨s₁, hs₁, shoe_orient_pos hcG1 ho₁, ?_⟩
  rw [hs]
  exact shoe_orient_pos hcG2 ho₂

/-- **Common Notion 2 for the chord, in the model**: the absolute shoelace areas of the two
pieces add up to that of the whole.  Signed additivity (`cut_shoe`) holds outright; the two
disjuncts of `Elements.CutWhole` are exactly the two ways of showing that the two pieces are
consistently oriented, so that no cancellation occurs. -/
theorem cut_abs {G G₁ G₂ : List ℂ} {X Y : ℂ} (h : Elements.Cut G X Y G₁ G₂) :
    |shoe G| = |shoe G₁| + |shoe G₂| := by
  have hor : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * shoe G₁ ∧ 0 < s * shoe G₂ := by
    rcases h.1 with hcG | ⟨-, hch⟩
    · exact cut_orient_of_convex h hcG
    · exact cut_orient_of_chordSides h hch
  obtain ⟨s, hs, h1, h2⟩ := hor
  rw [cut_shoe h]
  exact abs_add_of_sign hs h1 h2

/-! ## Part 7 — dissections -/

/-- The model's area of a figure: the absolute shoelace sum, i.e. **twice** the Euclidean
area.  The factor two is irrelevant: `FigEq` compares two of them. -/
def farea (F : List ℂ) : ℝ := |shoe F|

theorem farea_cut {G G₁ G₂ : List ℂ} {X Y : ℂ} (h : Elements.Cut G X Y G₁ G₂) :
    farea G = farea G₁ + farea G₂ := cut_abs h

theorem farea_pos {F : List ℂ} (h : Elements.ConvexFig F) : 0 < farea F := by
  obtain ⟨s, -, ho⟩ := convex_orient h
  have hp := shoe_orient_pos h ho
  have hne : shoe F ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
  exact abs_pos.mpr hne

/-! ## Part 7a — the certified triangulation  (V7, work stream WS-V7-GH)

`Elements.Dissect` gained two constructors in V7 (`Elements/Axioms.lean`, WS-V7-F):

* `Dissect.refine` — refinement closure in an arbitrary list context;
* `Dissect.triangulated` — a figure carrying an `Elements.I45Research.CertifiedTriangulation`
  is dissected into its triangles.

The first costs the model nothing: the parts of the refined dissection are the parts of the
outer one with the refined part replaced by its own parts, and both `dissect_parts` and
`dissect_sum` go through by their two induction hypotheses.

The second is the mathematical content of this section: **absolute-area additivity over the
leaves of a certified triangulation**.  It is proved by one induction over the certificate
which carries three things at once —

1. the *signed* shoelace sum `shoe F = ∑ shoe (triFig t)` (§2, pure algebra: `shoe_rot`,
   `shoe_split` and the endpoint-normalisation invariance of §1 — no geometry at all);
2. a *common orientation* `s` with `0 < s * shoe F` and `0 < s * shoe (triFig t)` for every
   leaf (§4);
3. an **inward-normal witness** `InwardOri` (§3): at every boundary edge of `F`, points just
   off the edge on the `s`-side are `Elements.I45Research.Inside F`.

Clause 3 is what makes clause 2 provable.  The certificate stores no orientation datum — the
S8B root revision deliberately dropped the historical `CarrierFacing` field, and
`tools/v7/WSV7E_OBSTRUCTION.md` §2 requires the witness to be *derived from split and leaf
geometry*.  Clause 3 is that derivation: at a split, the chord `AB` is an oriented
sub-segment of a boundary edge of *each* normalized child, running `B → A` in the one and
`A → B` in the other, so the two children's inward normals at the chord point in *opposite*
directions.  If the two children's orientations disagreed, the two normals would coincide,
and a single point just off the chord would be inside both children at once — which the
theorem-produced `NormalizedInternalSplitSoundS8B.interiors_disjoint` forbids.  That is the
whole argument, and it consumes the source layer exactly where the source layer is strong
(ray parity) and the model exactly where the model is strong (linear algebra).

No Jordan curve theorem, no measure theory, and no polygonal winding number is used; the
only parity computation performed in the model is the single ray count of
`inside_centroid_triangle` (§3), for a triangle.
-/

section Certified

open Elements.I45Research

/-! ### §0  Cross-product toolkit -/

theorem cross_smul_left (r : ℝ) (u v : ℂ) : cross (r • u) v = r * cross u v := by
  simp only [cross, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem cross_smul_right (r : ℝ) (u v : ℂ) : cross u (r • v) = r * cross u v := by
  simp only [cross, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

@[simp] theorem cross_self (u : ℂ) : cross u u = 0 := by simp [cross]; ring

/-- `tri` is affine in its first argument, in the form used throughout this section. -/
theorem tri_eq (Z U V : ℂ) : tri Z U V = cross U V + cross Z (U - V) := by
  simp only [tri, cross, Complex.sub_re, Complex.sub_im]; ring

/-- Translating the apex by `w` changes `tri` by `cross w (U - V)`. -/
theorem tri_add_left (Z w U V : ℂ) : tri (Z + w) U V = tri Z U V + cross w (U - V) := by
  simp only [tri, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring

/-- The two ways of reading a degenerate triangle. -/
theorem tri_swap_outer (Z U V : ℂ) : tri Z V U = - tri Z U V := by
  simp only [tri, cross, Complex.sub_re, Complex.sub_im]; ring

/-- `tri Z U V` in difference form. -/
theorem tri_eq_cross (Z U V : ℂ) : tri Z U V = cross (U - Z) (V - Z) := rfl

/-! ### §1  Endpoint normalisation does not move the shoelace

`ArcEndpointNormalize` deletes a chord endpoint from the raw arc child exactly when that
endpoint is a straight point of the child's boundary.  Deleting a straight point does not
change the shoelace sum (`chain_insert`), and that is all §1 says.
-/

/-- Rotating one vertex from the front to the back. -/
theorem rot_cons (A : ℂ) (L : List ℂ) : Elements.Rot (A :: L) (L ++ [A]) :=
  ⟨[A], L, rfl, rfl⟩

/-- **Deleting the head**, when it is a straight point of the closing edge `E → C`. -/
theorem shoe_drop_head {A C E : ℂ} (t : List ℂ) (h : tri A E C = 0) :
    shoe (A :: C :: (t ++ [E])) = shoe (C :: (t ++ [E])) := by
  have hrot : shoe (A :: (C :: (t ++ [E]))) = shoe ((C :: (t ++ [E])) ++ [A]) :=
    shoe_rot (rot_cons A (C :: (t ++ [E])))
  rw [hrot]
  have e1 : ((C :: (t ++ [E])) ++ [A]) = C :: ((t ++ [E]) ++ [A]) := by simp
  rw [e1, shoe_cons, shoe_cons]
  have e2 : C :: (((t ++ [E]) ++ [A]) ++ [C]) = (C :: t) ++ E :: A :: C :: [] := by simp
  have e3 : C :: ((t ++ [E]) ++ [C]) = (C :: t) ++ E :: C :: [] := by simp
  rw [e2, e3]
  exact (chain_insert h (C :: t) []).symm

/-- **Deleting the last vertex**, when it is a straight point of the closing edge `D → X`. -/
theorem shoe_drop_last {X D B : ℂ} (t : List ℂ) (h : tri B D X = 0) :
    shoe (X :: (t ++ [D, B])) = shoe (X :: (t ++ [D])) := by
  rw [shoe_cons, shoe_cons]
  have e2 : X :: ((t ++ [D, B]) ++ [X]) = (X :: t) ++ D :: B :: X :: [] := by simp
  have e3 : X :: ((t ++ [D]) ++ [X]) = (X :: t) ++ D :: X :: [] := by simp
  rw [e2, e3]
  exact (chain_insert h (X :: t) []).symm

/-- `cross` is additive in each argument. -/
theorem cross_sub_right (u v w : ℂ) : cross u (v - w) = cross u v - cross u w := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

theorem cross_sub_left (u v w : ℂ) : cross (u - v) w = cross u w - cross v w := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

/-- The two collinearity facts the `dropBoth` case of `ArcEndpointNormalize` needs.  `Btw B A C`
and `Btw A B D` put `D`, `B`, `A`, `C` on one line, so every triangle among them is
degenerate. -/
theorem tri_zero_of_btw_btw {A B C D : ℂ} (h1 : Elements.Btw B A C) (h2 : Elements.Btw A B D) :
    tri B D C = 0 ∧ tri A D C = 0 := by
  have hcol : cross (B - A) (C - A) = 0 := tri_eq_zero_of_btw h1
  obtain ⟨u, hu0, hu1, hB⟩ := btw_param h2
  have eB : B - A = u • (D - A) := by rw [hB]; simp
  have hu : u ≠ 0 := ne_of_gt hu0
  have hDA : D - A = u⁻¹ • (B - A) := by
    rw [eB, smul_smul, inv_mul_cancel₀ hu, one_smul]
  have h1' : tri A D C = 0 := by
    show cross (D - A) (C - A) = 0
    rw [hDA, cross_smul_left, hcol, mul_zero]
  refine ⟨?_, h1'⟩
  show cross (D - B) (C - B) = 0
  have eDB : D - B = (u⁻¹ - 1) • (B - A) := by
    have e : D - B = (D - A) - (B - A) := by ring
    rw [e, hDA, sub_smul, one_smul]
  have eCB : C - B = (C - A) - (B - A) := by ring
  rw [eDB, eCB, cross_smul_left, cross_sub_right, hcol, cross_self]
  ring

/-- **§1's theorem.**  Normalising the endpoints of a raw arc child leaves the signed
shoelace area unchanged. -/
theorem shoe_arcEndpointNormalize {A B : ℂ} {α : List ℂ} {G : Elements.Fig ℂ}
    (h : ArcEndpointNormalize A B α G) : shoe (arcFig A α B) = shoe G := by
  cases h with
  | keep => rfl
  | @dropStart C γ hα hbtw =>
    subst hα
    show shoe (A :: (C :: γ) ++ [B]) = shoe (C :: γ ++ [B])
    have e : A :: (C :: γ) ++ [B] = A :: C :: (γ ++ [B]) := by simp
    have e' : (C :: γ) ++ [B] = C :: (γ ++ [B]) := by simp
    rw [e, e']
    exact shoe_drop_head γ (tri_eq_zero_of_btw hbtw)
  | @dropEnd γ D hα hbtw =>
    subst hα
    show shoe (A :: (γ ++ [D]) ++ [B]) = shoe (A :: γ ++ [D])
    have e : A :: (γ ++ [D]) ++ [B] = A :: (γ ++ [D, B]) := by simp
    have e' : A :: γ ++ [D] = A :: (γ ++ [D]) := by simp
    rw [e, e']
    refine shoe_drop_last γ ?_
    have h0 : tri B A D = 0 := tri_eq_zero_of_btw hbtw
    rw [tri_swap_outer] at h0
    linarith
  | @dropBoth C D γ δ hα hα' hbtw1 hbtw2 =>
    -- drop `A` first, then `B`
    obtain ⟨hBDC, -⟩ := tri_zero_of_btw_btw hbtw1 hbtw2
    have step1 : shoe (arcFig A α B) = shoe (α ++ [B]) := by
      show shoe (A :: α ++ [B]) = shoe (α ++ [B])
      rw [hα]
      have e : A :: (C :: γ) ++ [B] = A :: C :: (γ ++ [B]) := by simp
      have e' : (C :: γ) ++ [B] = C :: (γ ++ [B]) := by simp
      rw [e, e']
      exact shoe_drop_head γ (tri_eq_zero_of_btw hbtw1)
    rw [step1]
    -- now delete `B` from `α ++ [B]`
    cases γ with
    | nil =>
      -- `α = [C]`: both sides are the degenerate two-point cycle, of area zero
      have hC : α = [C] := by rw [hα]
      rw [hC]
      have e1 : ([C] : List ℂ) ++ [B] = [C, B] := rfl
      rw [e1]
      show chain ([C, B] ++ ([C, B] : List ℂ).take 1)
        = chain (([C] : List ℂ) ++ ([C] : List ℂ).take 1)
      norm_num [chain, cross_self]
      rw [cross_swap C B]
      ring
    | cons g γ' =>
      -- `α = C :: g :: γ'` also ends in `D`, so it has the shape `C :: (m ++ [D])`
      obtain ⟨m, x, hm⟩ : ∃ m x, (g :: γ' : List ℂ) = m ++ [x] := by
        rcases List.eq_nil_or_concat (g :: γ') with h | ⟨m, x, h⟩
        · simp at h
        · exact ⟨m, x, by simpa using h⟩
      have hαm : α = C :: (m ++ [x]) := by rw [hα, hm]
      have hcat : δ ++ [D] = (C :: m) ++ [x] := by rw [← hα', hαm]; simp
      have hDx : D = x := by simpa using (List.append_inj' hcat rfl).2
      have hαγ : α = C :: (m ++ [D]) := by rw [hαm, hDx]
      rw [hαγ]
      have e : C :: (m ++ [D]) ++ [B] = C :: (m ++ [D, B]) := by simp
      rw [e]
      exact shoe_drop_last m hBDC

/-! ### §2  The signed shoelace sum over a certified triangulation -/

/-- **Signed additivity over a certificate.**  No geometry: `shoe_rot` moves the arc split to
the front, `shoe_split` divides the cycle at the chord, and §1 absorbs the normalisation. -/
theorem certified_shoe_sum {F : Elements.Fig ℂ} {ts : List (ℂ × ℂ × ℂ)}
    (h : CertifiedTriangulation F ts) :
    shoe F = (ts.map (fun t => shoe (triFig t))).sum := by
  induction h with
  | triangle _ _ => simp [triFig]
  | @split F G₁ G₂ A B α β ts₁ ts₂ _ harc _ hn₁ hn₂ _ _ ih₁ ih₂ =>
    have hrot : shoe F = shoe (A :: α ++ B :: β) := shoe_rot harc
    have hsplit : shoe (A :: (α ++ B :: β)) = shoe (A :: (α ++ [B])) + shoe (B :: (β ++ [A])) :=
      shoe_split A α B β
    have e1 : A :: α ++ B :: β = A :: (α ++ B :: β) := by simp
    have e2 : arcFig A α B = A :: (α ++ [B]) := by simp [arcFig]
    have e3 : arcFig B β A = B :: (β ++ [A]) := by simp [arcFig]
    have h1 : shoe (arcFig A α B) = shoe G₁ := shoe_arcEndpointNormalize hn₁.normalize
    have h2 : shoe (arcFig B β A) = shoe G₂ := shoe_arcEndpointNormalize hn₂.normalize
    rw [e2] at h1
    rw [e3] at h2
    rw [hrot, e1, hsplit, h1, h2, ih₁, ih₂, List.map_append, List.sum_append]

/-! ### §3  Oriented sub-segments

The one piece of bookkeeping the induction needs: an edge of the parent figure, and the chord
itself, are *same-oriented sub-segments* of edges of the normalized children.  `OrientedSub U
V U' V'` says the directed segment `U → V` sits inside the directed segment `U' → V'`,
running the same way.
-/

/-- `U → V` is a same-oriented sub-segment of `U' → V'`. -/
def OrientedSub (U V U' V' : ℂ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ U = U' + a • (V' - U') ∧ V = U' + b • (V' - U')

theorem orientedSub_refl (U V : ℂ) : OrientedSub U V U V :=
  ⟨0, 1, le_refl _, zero_lt_one, le_refl _, by simp, by simp⟩

/-- The initial part of a segment. -/
theorem orientedSub_initial {U W V : ℂ} (h : Elements.Btw U W V) : OrientedSub U W U V := by
  obtain ⟨t, ht0, ht1, rfl⟩ := btw_param h
  exact ⟨0, t, le_refl _, ht0, ht1.le, by simp, rfl⟩

/-- The final part of a segment. -/
theorem orientedSub_final {U W V : ℂ} (h : Elements.Btw U W V) : OrientedSub W V U V := by
  obtain ⟨t, ht0, ht1, rfl⟩ := btw_param h
  exact ⟨t, 1, ht0.le, ht1, le_refl _, rfl, by simp⟩

theorem OrientedSub.trans {U V U' V' U'' V'' : ℂ} (h1 : OrientedSub U V U' V')
    (h2 : OrientedSub U' V' U'' V'') : OrientedSub U V U'' V'' := by
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hU, hV⟩ := h1
  obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hU', hV'⟩ := h2
  refine ⟨a₂ + a₁ * (b₂ - a₂), a₂ + b₁ * (b₂ - a₂), by nlinarith, by nlinarith, by nlinarith,
    ?_, ?_⟩
  · rw [hU, hU', hV']
    module
  · rw [hV, hU', hV']
    module

/-- The direction of a sub-segment is a positive multiple of the direction of its carrier. -/
theorem OrientedSub.dir {U V U' V' : ℂ} (h : OrientedSub U V U' V') :
    ∃ lam : ℝ, 0 < lam ∧ V - U = lam • (V' - U') := by
  obtain ⟨a, b, ha, hab, hb, hU, hV⟩ := h
  refine ⟨b - a, by linarith, ?_⟩
  rw [hU, hV]
  module

/-- The strict interior of a sub-segment is in the strict interior of its carrier. -/
theorem OrientedSub.btw {U V U' V' Q : ℂ} (h : OrientedSub U V U' V')
    (hQ : Elements.Btw U Q V) : Elements.Btw U' Q V' := by
  obtain ⟨a, b, ha, hab, hb, hU, hV⟩ := h
  obtain ⟨t, ht0, ht1, hQe⟩ := btw_param hQ
  have hUV : U ≠ V := (sbtw_iff_param.mp (show Sbtw ℝ U Q V from hQ)).1
  have hne : U' ≠ V' := by
    intro he
    apply hUV
    rw [hU, hV, he]
    simp
  refine sbtw_iff_param.mpr ⟨hne, a + t * (b - a), by nlinarith, by nlinarith, ?_⟩
  rw [hQe, hU, hV]
  module

/-- **Betweenness composition.**  `Btw B A C` and `Btw A B D` force the order `D, B, A, C` on
the common line; the consequence needed below is `Btw D A C`. -/
theorem btw_compose {A B C D : ℂ} (h1 : Elements.Btw B A C) (h2 : Elements.Btw A B D) :
    Elements.Btw D A C := by
  have hAC : A ≠ C := (show Sbtw ℝ B A C from h1).ne_right
  have hCA : (C : ℂ) - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAC)
  obtain ⟨t, ht0, ht1, hA⟩ := btw_param h1
  obtain ⟨u, hu0, hu1, hB⟩ := btw_param h2
  rw [Complex.real_smul] at hA hB
  have h1t : (0:ℝ) < 1 - t := by linarith
  have hne1 : ((1:ℂ) - (t:ℂ)) ≠ 0 := by
    intro he
    have : (t : ℝ) = 1 := by
      have := sub_eq_zero.mp he
      exact_mod_cast this.symm
    linarith
  have hne2 : ((u:ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hu0
  obtain ⟨k, hk0, hDA⟩ : ∃ k : ℝ, 0 < k ∧ D - A = -(k : ℂ) * (C - A) := by
    refine ⟨t / ((1 - t) * u), div_pos ht0 (mul_pos h1t hu0), ?_⟩
    have hAB : ((1:ℂ) - (t:ℂ)) * (A - B) = (t:ℂ) * (C - A) := by rw [hA]; ring
    have hD : ((u:ℝ):ℂ) * (D - A) = B - A := by rw [hB]; ring
    have hkey : ((1:ℂ) - (t:ℂ)) * ((u:ℝ):ℂ) * (D - A) = -(t:ℂ) * (C - A) := by
      linear_combination ((1:ℂ) - (t:ℂ)) * hD - hAB
    push_cast
    field_simp
    linear_combination hkey
  have h1k0 : (0:ℝ) < 1 + k := by linarith
  have hCD : C - D = ((1 + k : ℝ) : ℂ) * (C - A) := by
    push_cast
    linear_combination -hDA
  have hDC : D ≠ C := by
    intro he
    have hz : ((1 + k : ℝ) : ℂ) * (C - A) = 0 := by rw [← hCD, he, sub_self]
    rcases mul_eq_zero.mp hz with h | h
    · have : (1 + k : ℝ) = 0 := by exact_mod_cast h
      linarith
    · exact hCA h
  refine sbtw_iff_param.mpr ⟨hDC, k / (1 + k), div_pos hk0 h1k0, by
    rw [div_lt_one h1k0]; linarith, ?_⟩
  have h1kC : (1 : ℂ) + (k : ℂ) ≠ 0 := by
    have h : ((1 + k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h1k0
    push_cast at h
    exact h
  have hv : ((k / (1 + k) : ℝ) : ℂ) * ((1 + k : ℝ) : ℂ) = (k : ℂ) := by
    push_cast
    field_simp
  rw [Complex.real_smul, hCD]
  linear_combination (-1 : ℂ) * hDA - (C - A) * hv

/-! ### §3b  Every parent edge, and the chord, is carried by a child edge -/

theorem edgesOpen_snoc₂ (l : List ℂ) (a b : ℂ) :
    edgesOpen (l ++ [a, b]) = edgesOpen (l ++ [a]) ++ [(a, b)] := by
  have h : (l ++ [a, b]) = l ++ a :: [b] := rfl
  rw [h, edgesOpen_split]
  rfl

theorem edgesOpen_snoc₃ (l : List ℂ) (a b c : ℂ) :
    edgesOpen (l ++ [a, b, c]) = edgesOpen (l ++ [a]) ++ [(a, b), (b, c)] := by
  have h : (l ++ [a, b, c]) = l ++ a :: [b, c] := rfl
  rw [h, edgesOpen_split]
  rfl

theorem figEdges_cons (X : ℂ) (L : List ℂ) :
    Elements.figEdges (X :: L) = edgesOpen (X :: (L ++ [X])) := by
  rw [figEdges_eq]
  simp

theorem rot_symm {F H : List ℂ} (h : Elements.Rot F H) : Elements.Rot H F := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  exact ⟨s, p, rfl, rfl⟩

/-- The closing edge of a raw arc child is the chord, run from `B` to `A`. -/
theorem chord_mem_arcFig (A B : ℂ) (α : List ℂ) :
    (B, A) ∈ Elements.figEdges (arcFig A α B) := by
  show (B, A) ∈ Elements.figEdges (A :: (α ++ [B]))
  rw [figEdges_cons]
  have e : A :: ((α ++ [B]) ++ [A]) = (A :: α) ++ [B, A] := by simp
  rw [e, edgesOpen_snoc₂]
  exact List.mem_append_right _ (by simp)

/-- **Every cyclic edge of the raw arc child is carried, with its orientation, by a cyclic
edge of the normalized child.**  This is the whole content of endpoint normalisation as far
as the orientation invariant is concerned: nothing of the boundary is lost, and nothing is
reversed. -/
theorem normalize_edge_carrier {A B : ℂ} {α : List ℂ} {G : Elements.Fig ℂ}
    (h : ArcEndpointNormalize A B α G) (hlen : 3 ≤ G.length) :
    ∀ e ∈ Elements.figEdges (arcFig A α B),
      ∃ e' ∈ Elements.figEdges G, OrientedSub e.1 e.2 e'.1 e'.2 := by
  cases h with
  | keep => intro e he; exact ⟨e, he, orientedSub_refl _ _⟩
  | @dropStart C γ hα hbtw =>
    subst hα
    intro e he
    -- `figEdges raw = (A,C) :: (edgesOpen ((C::γ) ++ [B]) ++ [(B,A)])`
    have hraw : Elements.figEdges (arcFig A (C :: γ) B)
        = (A, C) :: (edgesOpen ((C :: γ) ++ [B]) ++ [(B, A)]) := by
      show Elements.figEdges (A :: ((C :: γ) ++ [B])) = _
      rw [figEdges_cons]
      have e1 : A :: (((C :: γ) ++ [B]) ++ [A]) = A :: C :: ((γ ++ [B]) ++ [A]) := by simp
      rw [e1, edgesOpen_cons₂]
      congr 1
      have e2 : C :: ((γ ++ [B]) ++ [A]) = (C :: γ) ++ [B, A] := by simp
      rw [e2, edgesOpen_snoc₂]
    have hG : Elements.figEdges (C :: γ ++ [B]) = edgesOpen ((C :: γ) ++ [B]) ++ [(B, C)] := by
      show Elements.figEdges (C :: (γ ++ [B])) = _
      rw [figEdges_cons]
      have e1 : C :: ((γ ++ [B]) ++ [C]) = (C :: γ) ++ [B, C] := by simp
      rw [e1, edgesOpen_snoc₂]
    have hBC : (B, C) ∈ Elements.figEdges (C :: γ ++ [B]) := by
      rw [hG]; exact List.mem_append_right _ (by simp)
    rw [hraw] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨(B, C), hBC, orientedSub_final hbtw⟩
    · rcases List.mem_append.mp he with he | he
      · refine ⟨e, ?_, orientedSub_refl _ _⟩
        rw [hG]; exact List.mem_append_left _ he
      · rw [List.mem_singleton.mp he]
        exact ⟨(B, C), hBC, orientedSub_initial hbtw⟩
  | @dropEnd γ D hα hbtw =>
    subst hα
    intro e he
    have hDBA : Elements.Btw D B A := (show Sbtw ℝ A B D from hbtw).symm
    have hraw : Elements.figEdges (arcFig A (γ ++ [D]) B)
        = edgesOpen ((A :: γ) ++ [D]) ++ [(D, B), (B, A)] := by
      show Elements.figEdges (A :: ((γ ++ [D]) ++ [B])) = _
      rw [figEdges_cons]
      have e1 : A :: ((((γ ++ [D]) ++ [B])) ++ [A]) = (A :: γ) ++ [D, B, A] := by simp
      rw [e1, edgesOpen_snoc₃]
    have hG : Elements.figEdges (A :: γ ++ [D]) = edgesOpen ((A :: γ) ++ [D]) ++ [(D, A)] := by
      show Elements.figEdges (A :: (γ ++ [D])) = _
      rw [figEdges_cons]
      have e1 : A :: ((γ ++ [D]) ++ [A]) = (A :: γ) ++ [D, A] := by simp
      rw [e1, edgesOpen_snoc₂]
    have hDA : (D, A) ∈ Elements.figEdges (A :: γ ++ [D]) := by
      rw [hG]; exact List.mem_append_right _ (by simp)
    rw [hraw] at he
    rcases List.mem_append.mp he with he | he
    · refine ⟨e, ?_, orientedSub_refl _ _⟩
      rw [hG]; exact List.mem_append_left _ he
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(D, A), hDA, orientedSub_initial hDBA⟩
      · rw [List.mem_singleton.mp he]
        exact ⟨(D, A), hDA, orientedSub_final hDBA⟩
  | @dropBoth C D γ δ hα hα' hbtw1 hbtw2 =>
    intro e he
    have hDBA : Elements.Btw D B A := (show Sbtw ℝ A B D from hbtw2).symm
    have hDAC : Elements.Btw D A C := btw_compose hbtw1 hbtw2
    -- `α` has the shape `C :: (m ++ [D])`
    obtain ⟨m, hαm⟩ : ∃ m : List ℂ, α = C :: (m ++ [D]) := by
      rcases γ with _ | ⟨g, γ'⟩
      · exfalso
        have : α = [C] := by rw [hα]
        rw [this] at hlen
        simp at hlen
      · obtain ⟨m, x, hm⟩ : ∃ m x, (g :: γ' : List ℂ) = m ++ [x] := by
          rcases List.eq_nil_or_concat (g :: γ') with h | ⟨m, x, h⟩
          · simp at h
          · exact ⟨m, x, by simpa using h⟩
        have hαm : α = C :: (m ++ [x]) := by rw [hα, hm]
        have hcat : δ ++ [D] = (C :: m) ++ [x] := by rw [← hα', hαm]; simp
        have hDx : D = x := by simpa using (List.append_inj' hcat rfl).2
        exact ⟨m, by rw [hαm, hDx]⟩
    have hraw : Elements.figEdges (arcFig A α B)
        = (A, C) :: (edgesOpen ((C :: m) ++ [D]) ++ [(D, B), (B, A)]) := by
      show Elements.figEdges (A :: (α ++ [B])) = _
      rw [hαm, figEdges_cons]
      have e1 : A :: (((C :: (m ++ [D])) ++ [B]) ++ [A])
          = A :: C :: (((m ++ [D]) ++ [B]) ++ [A]) := by simp
      rw [e1, edgesOpen_cons₂]
      congr 1
      have e2 : C :: (((m ++ [D]) ++ [B]) ++ [A]) = (C :: m) ++ [D, B, A] := by simp
      rw [e2, edgesOpen_snoc₃]
    have hG : Elements.figEdges α = edgesOpen ((C :: m) ++ [D]) ++ [(D, C)] := by
      rw [hαm, figEdges_cons]
      have e1 : C :: ((m ++ [D]) ++ [C]) = (C :: m) ++ [D, C] := by simp
      rw [e1, edgesOpen_snoc₂]
    have hDC : (D, C) ∈ Elements.figEdges α := by
      rw [hG]; exact List.mem_append_right _ (by simp)
    have hDADC : OrientedSub D A D C := orientedSub_initial hDAC
    rw [hraw] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨(D, C), hDC, orientedSub_final hDAC⟩
    · rcases List.mem_append.mp he with he | he
      · refine ⟨e, ?_, orientedSub_refl _ _⟩
        rw [hG]; exact List.mem_append_left _ he
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨(D, C), hDC, (orientedSub_initial hDBA).trans hDADC⟩
        · rw [List.mem_singleton.mp he]
          exact ⟨(D, C), hDC, (orientedSub_final hDBA).trans hDADC⟩

/-- **The edges of the parent are the non-closing edges of the two raw arc children.** -/
theorem arcSplit_edge_mem {F : Elements.Fig ℂ} {A B : ℂ} {α β : List ℂ}
    (harc : ArcSplit F A α B β) :
    ∀ e ∈ Elements.figEdges F,
      e ∈ Elements.figEdges (arcFig A α B) ∨ e ∈ Elements.figEdges (arcFig B β A) := by
  intro e he
  have heH : e ∈ Elements.figEdges (A :: α ++ B :: β) := figEdges_rot (rot_symm harc) he
  have hH : Elements.figEdges (A :: α ++ B :: β)
      = edgesOpen ((A :: α) ++ [B]) ++ edgesOpen (B :: (β ++ [A])) := by
    show Elements.figEdges (A :: (α ++ B :: β)) = _
    rw [figEdges_cons]
    have e1 : A :: ((α ++ B :: β) ++ [A]) = (A :: α) ++ B :: (β ++ [A]) := by simp
    rw [e1, edgesOpen_split]
  have h1 : Elements.figEdges (arcFig A α B) = edgesOpen ((A :: α) ++ [B]) ++ [(B, A)] := by
    show Elements.figEdges (A :: (α ++ [B])) = _
    rw [figEdges_cons]
    have e1 : A :: ((α ++ [B]) ++ [A]) = (A :: α) ++ [B, A] := by simp
    rw [e1, edgesOpen_snoc₂]
  have h2 : Elements.figEdges (arcFig B β A) = edgesOpen ((B :: β) ++ [A]) ++ [(A, B)] := by
    show Elements.figEdges (B :: (β ++ [A])) = _
    rw [figEdges_cons]
    have e1 : B :: ((β ++ [A]) ++ [B]) = (B :: β) ++ [A, B] := by simp
    rw [e1, edgesOpen_snoc₂]
  rw [hH] at heH
  rcases List.mem_append.mp heH with h | h
  · exact Or.inl (by rw [h1]; exact List.mem_append_left _ h)
  · refine Or.inr ?_
    rw [h2]
    exact List.mem_append_left _ h

/-! ### §3c  A triangle's interior, in the source's ray-parity sense

The single place where the model has to *compute* with `Elements.I45Research.Inside`, i.e.
with the source's ray-crossing parity.  It is done once, for a triangle, and by the cheapest
possible ray: from the centroid through the midpoint of `BC`.  In barycentric coordinates
relative to `A` every point of that forward ray has both non-`A` coordinates equal to some
`k > 1/3`, so the ray meets neither of the lines `AB` and `CA` at all — it crosses exactly
the one edge `BC`, at the midpoint, and passes through no vertex.  Everything else in this
sub-section is the transport of that one point to the whole open triangle, using the source's
own `LocalSegmentInsideTransport` (proved from `segmentTriangleCrossingParity`, WS-V7-A).
-/

/-- Barycentric placement in the triangle `A B C`: the point with coordinates
`(1 - x - y, x, y)`. -/
def bary (A B C : ℂ) (x y : ℝ) : ℂ := A + x • (B - A) + y • (C - A)

theorem tri_bary_ab (A B C : ℂ) (x y : ℝ) : tri (bary A B C x y) A B = y * tri A B C := by
  simp only [bary, tri, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem tri_bary_bc (A B C : ℂ) (x y : ℝ) :
    tri (bary A B C x y) B C = (1 - x - y) * tri A B C := by
  simp only [bary, tri, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem tri_bary_ca (A B C : ℂ) (x y : ℝ) : tri (bary A B C x y) C A = x * tri A B C := by
  simp only [bary, tri, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem bary_ray (A B C : ℂ) (x y x' y' u : ℝ) :
    bary A B C x y + u • (bary A B C x' y' - bary A B C x y)
      = bary A B C (x + u * (x' - x)) (y + u * (y' - y)) := by
  simp only [bary]
  module

/-- The shoelace of a triangle is the triangle's own doubled signed area. -/
theorem shoe_tri (A B C : ℂ) : shoe [A, B, C] = tri A B C := by
  show chain [A, B, C, A] = tri A B C
  simp only [chain_cons₂, chain_one, tri, cross, Complex.sub_re, Complex.sub_im]
  ring

theorem figEdges_triangle (A B C : ℂ) :
    Elements.figEdges ([A, B, C] : Elements.Fig ℂ) = [(A, B), (B, C), (C, A)] := by
  rw [figEdges_eq]
  rfl

/-- The strict interior of the triangle `A B C`, read off the three edge signs. -/
def InOpenTri (s : ℝ) (A B C Z : ℂ) : Prop :=
  0 < s * tri Z A B ∧ 0 < s * tri Z B C ∧ 0 < s * tri Z C A

theorem inOpenTri_bary {s : ℝ} {A B C : ℂ} {x y : ℝ} (hD : 0 < s * tri A B C)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1) : InOpenTri s A B C (bary A B C x y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tri_bary_ab]; nlinarith
  · rw [tri_bary_bc]; nlinarith
  · rw [tri_bary_ca]; nlinarith

theorem onSegment_tri_zero {U V X : ℂ} (h : Elements.OnSegment U V X) : tri X U V = 0 := by
  rcases h with rfl | rfl | h
  · exact tri_self_left _ _
  · exact tri_self_right _ _
  · exact tri_eq_zero_of_btw h

theorem not_onBoundary_of_tri_ne {A B C Z : ℂ} (h1 : tri Z A B ≠ 0) (h2 : tri Z B C ≠ 0)
    (h3 : tri Z C A ≠ 0) : ¬ OnBoundary ([A, B, C] : Elements.Fig ℂ) Z := by
  rintro ⟨e, he, hseg⟩
  rw [figEdges_triangle] at he
  have := onSegment_tri_zero hseg
  rcases List.mem_cons.mp he with rfl | he
  · exact h1 this
  · rcases List.mem_cons.mp he with rfl | he
    · exact h2 this
    · rw [List.mem_singleton.mp he] at this
      exact h3 this

theorem inOpenTri_ne {s : ℝ} {A B C Z : ℂ} (h : InOpenTri s A B C Z) :
    tri Z A B ≠ 0 ∧ tri Z B C ≠ 0 ∧ tri Z C A ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · rw [he, mul_zero] at h1; exact lt_irrefl 0 h1
  · rw [he, mul_zero] at h2; exact lt_irrefl 0 h2
  · rw [he, mul_zero] at h3; exact lt_irrefl 0 h3

/-- The open triangle is convex: it is cut out by three strict affine inequalities. -/
theorem inOpenTri_btw {s : ℝ} {A B C J Z Q : ℂ} (hJ : InOpenTri s A B C J)
    (hZ : InOpenTri s A B C Z) (h : Elements.Btw J Q Z) : InOpenTri s A B C Q := by
  obtain ⟨t, ht0, ht1, rfl⟩ := btw_param h
  obtain ⟨j1, j2, j3⟩ := hJ
  obtain ⟨z1, z2, z3⟩ := hZ
  refine ⟨?_, ?_, ?_⟩ <;> rw [tri_interp_left] <;> nlinarith

/-- Points of the forward ray, parametrised. -/
theorem onRayFwd_param {J M X : ℂ} (h : OnRayFwd J M X) :
    ∃ u : ℝ, 0 < u ∧ X = J + u • (M - J) := by
  obtain ⟨hne, hray⟩ := h
  rcases hray with rfl | rfl | hb | hb
  · exact absurd rfl hne
  · exact ⟨1, zero_lt_one, by simp⟩
  · obtain ⟨t, ht0, ht1, hX⟩ := btw_param hb
    exact ⟨t, ht0, hX⟩
  · obtain ⟨t, ht0, ht1, hM⟩ := btw_param hb
    refine ⟨t⁻¹, by positivity, ?_⟩
    have hMJ : M - J = t • (X - J) := by rw [hM]; simp
    rw [hMJ, smul_smul, inv_mul_cancel₀ (ne_of_gt ht0), one_smul]
    ring

/-- **The ray from the centroid through the midpoint of `BC`.**  Every point of it has equal,
strictly positive barycentric coordinates at `B` and `C`, hence lies on neither of the lines
`AB`, `CA`. -/
theorem ray_from_centroid {A B C X : ℂ}
    (h : OnRayFwd (bary A B C 3⁻¹ 3⁻¹) (bary A B C 2⁻¹ 2⁻¹) X) :
    ∃ k : ℝ, 0 < k ∧ tri X A B = k * tri A B C ∧ tri X C A = k * tri A B C := by
  obtain ⟨u, hu, hX⟩ := onRayFwd_param h
  rw [bary_ray] at hX
  refine ⟨3⁻¹ + u * (2⁻¹ - 3⁻¹), by nlinarith, ?_, ?_⟩
  · rw [hX, tri_bary_ab]
  · rw [hX, tri_bary_ca]

/-- **The one parity computation of the model.**  The centroid of a nondegenerate triangle is
`Inside` it in the source's ray-crossing sense. -/
theorem inside_centroid {A B C : ℂ} (hD : tri A B C ≠ 0) :
    Inside ([A, B, C] : Elements.Fig ℂ) (bary A B C 3⁻¹ 3⁻¹) := by
  set J : ℂ := bary A B C 3⁻¹ 3⁻¹ with hJdef
  set M : ℂ := bary A B C 2⁻¹ 2⁻¹ with hMdef
  have hBC : B ≠ C := by
    intro he
    apply hD
    show cross (B - A) (C - A) = 0
    rw [he, cross_self]
  -- the three barycentric readings of `J`
  have hJab : tri J A B = 3⁻¹ * tri A B C := tri_bary_ab _ _ _ _ _
  have hJbc : tri J B C = (1 - 3⁻¹ - 3⁻¹) * tri A B C := tri_bary_bc _ _ _ _ _
  have hJca : tri J C A = 3⁻¹ * tri A B C := tri_bary_ca _ _ _ _ _
  have hnb : ¬ OnBoundary ([A, B, C] : Elements.Fig ℂ) J := by
    refine not_onBoundary_of_tri_ne ?_ ?_ ?_
    · rw [hJab]; intro he; exact hD (by linarith)
    · rw [hJbc]; intro he; exact hD (by linarith)
    · rw [hJca]; intro he; exact hD (by linarith)
  have hJM : J ≠ M := by
    intro he
    have h1 : tri J B C = tri M B C := by rw [he]
    rw [hJbc, tri_bary_bc] at h1
    norm_num at h1
    exact hD h1
  -- the ray misses the two lines `AB` and `CA` entirely
  have hmiss : ∀ X : ℂ, OnRayFwd J M X → tri X A B ≠ 0 ∧ tri X C A ≠ 0 := by
    intro X hX
    obtain ⟨k, hk, h1, h2⟩ := ray_from_centroid hX
    exact ⟨by rw [h1]; exact mul_ne_zero (ne_of_gt hk) hD,
           by rw [h2]; exact mul_ne_zero (ne_of_gt hk) hD⟩
  have hgen : RayGeneric ([A, B, C] : Elements.Fig ℂ) J M := by
    intro V hV hray
    obtain ⟨h1, h2⟩ := hmiss V hray
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
    rcases hV with rfl | rfl | rfl
    · exact h1 (tri_self_left _ _)
    · exact h1 (tri_self_right _ _)
    · exact h2 (tri_self_left _ _)
  have hmeet : RayMeetsEdge J M (B, C) := by
    refine ⟨M, ⟨Ne.symm hJM, Or.inr (Or.inl rfl)⟩, ?_⟩
    show Elements.Btw B M C
    refine sbtw_iff_param.mpr ⟨hBC, 2⁻¹, by norm_num, by norm_num, ?_⟩
    simp only [hMdef, bary]
    module
  have hnoAB : ¬ RayMeetsEdge J M (A, B) := by
    rintro ⟨X, hX, hbtw⟩
    exact (hmiss X hX).1 (tri_eq_zero_of_btw hbtw)
  have hnoCA : ¬ RayMeetsEdge J M (C, A) := by
    rintro ⟨X, hX, hbtw⟩
    exact (hmiss X hX).2 (tri_eq_zero_of_btw hbtw)
  have hcount : crossings ([A, B, C] : Elements.Fig ℂ) J M = 1 := by
    simp only [crossings, figEdges_triangle, List.countP_cons, List.countP_nil,
      decide_eq_true_eq]
    rw [if_neg (by simpa using hnoCA), if_pos (by simpa using hmeet),
      if_neg (by simpa using hnoAB)]
  exact ⟨hnb, M, hJM, hgen, by rw [hcount]⟩

/-- **The bridge.**  Every point of the open triangle is `Inside` it. -/
theorem inside_of_inOpenTri {s : ℝ} {A B C Z : ℂ} (hnc : ¬ Elements.Collinear A B C)
    (hD : 0 < s * tri A B C) (h : InOpenTri s A B C Z) :
    Inside ([A, B, C] : Elements.Fig ℂ) Z := by
  have hDne : tri A B C ≠ 0 := by
    intro he; rw [he, mul_zero] at hD; exact lt_irrefl 0 hD
  have hJ : InOpenTri s A B C (bary A B C 3⁻¹ 3⁻¹) :=
    inOpenTri_bary hD (by norm_num) (by norm_num) (by norm_num)
  have htrans : LocalSegmentInsideTransport ℂ :=
    localSegmentInsideTransport_of_local segmentTriangleCrossingParity
  obtain ⟨z1, z2, z3⟩ := inOpenTri_ne h
  refine htrans (simpleRectilinearFig_triFig hnc) (inside_centroid hDne)
    (not_onBoundary_of_tri_ne z1 z2 z3) ?_
  intro Q hQ
  obtain ⟨q1, q2, q3⟩ := inOpenTri_ne (inOpenTri_btw hJ h hQ)
  exact not_onBoundary_of_tri_ne q1 q2 q3

/-! ### §4  The common orientation of a certified triangulation

The induction.  `InwardOri s F` is the derived orientation witness prerequisite **P15** asks
for — *"produced from split and leaf geometry; never caller data"*.  It says which side of
each boundary edge of `F` is the inside, in terms of the sign `s`, and it is exactly strong
enough to force the two children of a split to agree.
-/

/-- **The inward-normal witness.**  At every boundary edge of `F`, and at every point `Q` of
its strict interior, all points sufficiently near `Q` on the `s`-side of the edge are
`Inside F`. -/
def InwardOri (s : ℝ) (F : Elements.Fig ℂ) : Prop :=
  ∀ U V Q n : ℂ, (U, V) ∈ Elements.figEdges F → Elements.Btw U Q V →
    0 < s * cross (V - U) n →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → Inside F (Q + ε • n)

theorem OrientedSub.cross_sign {s : ℝ} {U V U' V' n : ℂ} (h : OrientedSub U V U' V')
    (hn : 0 < s * cross (V - U) n) : 0 < s * cross (V' - U') n := by
  obtain ⟨lam, hlam, he⟩ := h.dir
  rw [he, cross_smul_left] at hn
  nlinarith [hn]

theorem tri_add_smul (Q n U V : ℂ) (ε : ℝ) :
    tri (Q + ε • n) U V = tri Q U V + ε * cross n (U - V) := by
  rw [tri_add_left, cross_smul_left]

/-- Two strict affine inequalities at `ε = 0` persist for all small `ε`. -/
theorem exists_eps_two {a₁ b₁ a₂ b₂ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → 0 < a₁ + ε * b₁ ∧ 0 < a₂ + ε * b₂ := by
  have hb1 : (0:ℝ) < |b₁| + 1 := by positivity
  have hb2 : (0:ℝ) < |b₂| + 1 := by positivity
  refine ⟨min (a₁ / (|b₁| + 1)) (a₂ / (|b₂| + 1)),
    lt_min (by positivity) (by positivity), ?_⟩
  intro ε hε hlt
  have e1 : ε < a₁ / (|b₁| + 1) := lt_of_lt_of_le hlt (min_le_left _ _)
  have e2 : ε < a₂ / (|b₂| + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
  rw [lt_div_iff₀ hb1] at e1
  rw [lt_div_iff₀ hb2] at e2
  constructor
  · nlinarith [neg_abs_le b₁, abs_nonneg b₁]
  · nlinarith [neg_abs_le b₂, abs_nonneg b₂]

/-- **The base case.**  A convex triangle with orientation `s` has the inward-normal witness
for `s`: just off any edge, on the `s`-side, one is in the open triangle, and the open
triangle is inside (§3c). -/
theorem inwardOri_triangle {s : ℝ} {A B C : ℂ} (hnc : ¬ Elements.Collinear A B C)
    (hD : 0 < s * tri A B C) : InwardOri s ([A, B, C] : Elements.Fig ℂ) := by
  intro U V Q n hUV hQ hn
  rw [figEdges_triangle] at hUV
  have main : ∀ (U' V' P₁ Q₁ P₂ Q₂ : ℂ), Elements.Btw U' Q V' →
      0 < s * cross (V' - U') n → 0 < s * tri Q P₁ Q₁ → 0 < s * tri Q P₂ Q₂ →
      (∀ Z : ℂ, 0 < s * tri Z U' V' → 0 < s * tri Z P₁ Q₁ → 0 < s * tri Z P₂ Q₂ →
        InOpenTri s A B C Z) →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        Inside ([A, B, C] : Elements.Fig ℂ) (Q + ε • n) := by
    intro U' V' P₁ Q₁ P₂ Q₂ hQ' hn' h1 h2 hpack
    obtain ⟨ε₀, hε₀, hall⟩ :=
      exists_eps_two (a₁ := s * tri Q P₁ Q₁) (b₁ := s * cross n (P₁ - Q₁))
        (a₂ := s * tri Q P₂ Q₂) (b₂ := s * cross n (P₂ - Q₂)) h1 h2
    refine ⟨ε₀, hε₀, ?_⟩
    intro ε hε hlt
    obtain ⟨k1, k2⟩ := hall ε hε hlt
    refine inside_of_inOpenTri hnc hD (hpack _ ?_ ?_ ?_)
    · have hUVzero : tri Q U' V' = 0 := tri_eq_zero_of_btw hQ'
      rw [tri_add_smul, hUVzero, zero_add]
      have hswap : cross n (U' - V') = cross (V' - U') n := by
        simp only [cross, Complex.sub_re, Complex.sub_im]
        ring
      rw [hswap]
      have hre : s * (ε * cross (V' - U') n) = ε * (s * cross (V' - U') n) := by ring
      rw [hre]
      exact mul_pos hε hn'
    · rw [tri_add_smul, mul_add]
      have hre : s * (ε * cross n (P₁ - Q₁)) = ε * (s * cross n (P₁ - Q₁)) := by ring
      rw [hre]
      linarith [k1]
    · rw [tri_add_smul, mul_add]
      have hre : s * (ε * cross n (P₂ - Q₂)) = ε * (s * cross n (P₂ - Q₂)) := by ring
      rw [hre]
      linarith [k2]
  obtain ⟨t, ht0, ht1, hQe⟩ := btw_param hQ
  have h1t : (0:ℝ) < 1 - t := by linarith
  rcases List.mem_cons.mp hUV with he | hUV
  · -- edge `A → B`; `Q = bary A B C t 0`
    have hU : U = A := congrArg Prod.fst he
    have hV : V = B := congrArg Prod.snd he
    rw [hU, hV] at hQ hn hQe
    have hQb : Q = bary A B C t 0 := by rw [hQe]; simp [bary]
    refine main A B B C C A hQ hn ?_ ?_ (fun Z h1 h2 h3 => ⟨h1, h2, h3⟩)
    · rw [hQb, tri_bary_bc]; nlinarith [mul_pos h1t hD]
    · rw [hQb, tri_bary_ca]; nlinarith [mul_pos ht0 hD]
  · rcases List.mem_cons.mp hUV with he | hUV
    · -- edge `B → C`; `Q = bary A B C (1 - t) t`
      have hU : U = B := congrArg Prod.fst he
      have hV : V = C := congrArg Prod.snd he
      rw [hU, hV] at hQ hn hQe
      have hQb : Q = bary A B C (1 - t) t := by
        rw [hQe]; simp only [bary]; module
      refine main B C C A A B hQ hn ?_ ?_ (fun Z h1 h2 h3 => ⟨h3, h1, h2⟩)
      · rw [hQb, tri_bary_ca]; nlinarith [mul_pos h1t hD]
      · rw [hQb, tri_bary_ab]; nlinarith [mul_pos ht0 hD]
    · -- edge `C → A`; `Q = bary A B C 0 (1 - t)`
      rw [List.mem_singleton] at hUV
      have hU : U = C := congrArg Prod.fst hUV
      have hV : V = A := congrArg Prod.snd hUV
      rw [hU, hV] at hQ hn hQe
      have hQb : Q = bary A B C 0 (1 - t) := by
        rw [hQe]; simp only [bary]; module
      refine main C A A B B C hQ hn ?_ ?_ (fun Z h1 h2 h3 => ⟨h2, h3, h1⟩)
      · rw [hQb, tri_bary_ab]; nlinarith [mul_pos h1t hD]
      · rw [hQb, tri_bary_bc]; nlinarith [mul_pos ht0 hD]

/-- The rotation by a right angle of a nonzero vector reads positively against it. -/
theorem cross_I_mul_pos {w : ℂ} (hw : w ≠ 0) : 0 < cross w (Complex.I * w) := by
  have he : cross w (Complex.I * w) = Complex.normSq w := by
    simp only [cross, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply]
    ring
  rw [he]
  exact Complex.normSq_pos.mpr hw

/-- **The signed shoelace of a split.** -/
theorem shoe_of_arcSplit {F G₁ G₂ : Elements.Fig ℂ} {A B : ℂ} {α β : List ℂ}
    (harc : ArcSplit F A α B β) (h1 : ArcEndpointNormalize A B α G₁)
    (h2 : ArcEndpointNormalize B A β G₂) : shoe F = shoe G₁ + shoe G₂ := by
  have hrot : shoe F = shoe (A :: α ++ B :: β) := shoe_rot harc
  have e1 : A :: α ++ B :: β = A :: (α ++ B :: β) := by simp
  have e2 : arcFig A α B = A :: (α ++ [B]) := by simp [arcFig]
  have e3 : arcFig B β A = B :: (β ++ [A]) := by simp [arcFig]
  have k1 : shoe (arcFig A α B) = shoe G₁ := shoe_arcEndpointNormalize h1
  have k2 : shoe (arcFig B β A) = shoe G₂ := shoe_arcEndpointNormalize h2
  rw [e2] at k1
  rw [e3] at k2
  rw [hrot, e1, shoe_split A α B β, k1, k2]

/-- **The common orientation of a certified triangulation.**

The three clauses travel together: the sign, the inward-normal witness, and the leaf signs.
At a split the witness is what forces the two children to agree — see the section header. -/
theorem certified_orient {F : Elements.Fig ℂ} {ts : List (ℂ × ℂ × ℂ)}
    (h : CertifiedTriangulation F ts) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * shoe F ∧ InwardOri s F ∧
      ∀ t ∈ ts, 0 < s * shoe (triFig t) := by
  induction h with
  | @triangle A B C hnc hcv =>
    obtain ⟨s, hs, ho⟩ := convex_orient hcv
    have hpos : 0 < s * shoe ([A, B, C] : Elements.Fig ℂ) := shoe_orient_pos hcv ho
    have hposD : 0 < s * tri A B C := by rwa [shoe_tri] at hpos
    refine ⟨s, hs, hpos, inwardOri_triangle hnc hposD, ?_⟩
    intro t ht
    rw [List.mem_singleton.mp ht]
    exact hpos
  | @split F G₁ G₂ A B α β ts₁ ts₂ hF harc hdiag hn₁ hn₂ _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁, hpos₁, hI₁, hL₁⟩ := ih₁
    obtain ⟨s₂, hs₂, hpos₂, hI₂, hL₂⟩ := ih₂
    have hlen₁ : 3 ≤ G₁.length := hn₁.simple.1
    have hlen₂ : 3 ≤ G₂.length := hn₂.simple.1
    have hsp : NormalizedInternalSplitSoundS8B F G₁ G₂ A B :=
      certifiedSplit_sound normalizedInternalSplitSourceSoundS8B hF harc hdiag hn₁ hn₂
    -- the chord, carried by one boundary edge of each child, with opposite orientations
    obtain ⟨e₁, he₁, hsub₁⟩ :=
      normalize_edge_carrier hn₁.normalize hlen₁ (B, A) (chord_mem_arcFig A B α)
    obtain ⟨e₂, he₂, hsub₂⟩ :=
      normalize_edge_carrier hn₂.normalize hlen₂ (A, B) (chord_mem_arcFig B A β)
    have hAB : A ≠ B := hdiag.ne
    obtain ⟨Q, hQdef⟩ : ∃ Q : ℂ, Q = A + (2⁻¹ : ℝ) • (B - A) := ⟨_, rfl⟩
    have hQAB : Elements.Btw A Q B :=
      sbtw_iff_param.mpr ⟨hAB, 2⁻¹, by norm_num, by norm_num, hQdef⟩
    have hQBA : Elements.Btw B Q A := (show Sbtw ℝ A Q B from hQAB).symm
    have hQ₁ : Elements.Btw e₁.1 Q e₁.2 := hsub₁.btw hQBA
    have hQ₂ : Elements.Btw e₂.1 Q e₂.2 := hsub₂.btw hQAB
    -- **the two children carry the same orientation**
    have hs : s₁ = s₂ := by
      by_contra hne
      have hs1sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have hs21 : s₂ = -s₁ := by
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp_all <;> norm_num
      obtain ⟨lam₁, hlam₁, hd₁⟩ := hsub₁.dir
      obtain ⟨lam₂, hlam₂, hd₂⟩ := hsub₂.dir
      have hABne : (A : ℂ) - B ≠ 0 := sub_ne_zero.mpr hAB
      obtain ⟨W, hW, hWdef⟩ : ∃ W : ℝ, 0 < W ∧ cross (A - B) (Complex.I * (A - B)) = W :=
        ⟨_, cross_I_mul_pos hABne, rfl⟩
      obtain ⟨n, hndef⟩ : ∃ n : ℂ, n = s₁ • (Complex.I * (A - B)) := ⟨_, rfl⟩
      have hAn : cross (A - B) n = s₁ * W := by rw [hndef, cross_smul_right, hWdef]
      have hBn : cross (B - A) n = -(s₁ * W) := by
        have e : (B : ℂ) - A = -(A - B) := by ring
        rw [e]
        simp only [cross, Complex.neg_re, Complex.neg_im]
        rw [← hAn]
        simp only [cross]
        ring
      -- child 1: the carrier runs `B → A`
      have hsign₁ : 0 < s₁ * cross (e₁.2 - e₁.1) n := by
        have hd : cross (A - B) n = lam₁ * cross (e₁.2 - e₁.1) n := by
          rw [hd₁, cross_smul_left]
        have key : lam₁ * (s₁ * cross (e₁.2 - e₁.1) n) = W := by
          rw [hAn] at hd
          linear_combination (-s₁) * hd + W * hs1sq
        by_contra hcon
        push_neg at hcon
        nlinarith [mul_le_mul_of_nonneg_left hcon hlam₁.le]
      -- child 2: the carrier runs `A → B`, so the same normal is inward for `-s₁`
      have hsign₂ : 0 < s₂ * cross (e₂.2 - e₂.1) n := by
        have hd : cross (B - A) n = lam₂ * cross (e₂.2 - e₂.1) n := by
          rw [hd₂, cross_smul_left]
        have key : lam₂ * (s₂ * cross (e₂.2 - e₂.1) n) = W := by
          rw [hBn] at hd
          rw [hs21]
          linear_combination (s₁) * hd + W * hs1sq
        by_contra hcon
        push_neg at hcon
        nlinarith [mul_le_mul_of_nonneg_left hcon hlam₂.le]
      obtain ⟨ε₁, hε₁, hall₁⟩ := hI₁ e₁.1 e₁.2 Q n he₁ hQ₁ hsign₁
      obtain ⟨ε₂, hε₂, hall₂⟩ := hI₂ e₂.1 e₂.2 Q n he₂ hQ₂ hsign₂
      refine hsp.interiors_disjoint (Q + (min ε₁ ε₂ / 2) • n) ⟨?_, ?_⟩
      · exact hall₁ _ (by positivity) (by
          have := min_le_left ε₁ ε₂
          have h2 : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
          linarith)
      · exact hall₂ _ (by positivity) (by
          have := min_le_right ε₁ ε₂
          have h2 : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
          linarith)
    subst hs
    refine ⟨s₁, hs₁, ?_, ?_, ?_⟩
    · rw [shoe_of_arcSplit harc hn₁.normalize hn₂.normalize, mul_add]
      linarith
    · intro U V Q' n' hUV hQ' hn'
      rcases arcSplit_edge_mem harc (U, V) hUV with hmem | hmem
      · obtain ⟨e, he, hsub⟩ := normalize_edge_carrier hn₁.normalize hlen₁ (U, V) hmem
        obtain ⟨ε₀, hε₀, hall⟩ :=
          hI₁ e.1 e.2 Q' n' he (hsub.btw hQ') (hsub.cross_sign hn')
        exact ⟨ε₀, hε₀, fun ε hε hlt => hsp.left_contained _ (hall ε hε hlt)⟩
      · obtain ⟨e, he, hsub⟩ := normalize_edge_carrier hn₂.normalize hlen₂ (U, V) hmem
        obtain ⟨ε₀, hε₀, hall⟩ :=
          hI₂ e.1 e.2 Q' n' he (hsub.btw hQ') (hsub.cross_sign hn')
        exact ⟨ε₀, hε₀, fun ε hε hlt => hsp.right_contained _ (hall ε hε hlt)⟩
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hL₁ t h
      · exact hL₂ t h

/-- **§4's theorem — absolute-area additivity over a certified triangulation.**  This is the
fact the `Dissect.triangulated` case of `dissect_sum` consumes. -/
theorem certified_farea_sum {F : Elements.Fig ℂ} {ts : List (ℂ × ℂ × ℂ)}
    (h : CertifiedTriangulation F ts) :
    farea F = ((ts.map triFig).map farea).sum := by
  obtain ⟨s, hs, hF, -, hL⟩ := certified_orient h
  have hsum := certified_shoe_sum h
  have key : ∀ l : List (ℂ × ℂ × ℂ), (∀ t ∈ l, 0 < s * shoe (triFig t)) →
      |(l.map (fun t => shoe (triFig t))).sum| = ((l.map triFig).map farea).sum := by
    intro l
    induction l with
    | nil => simp [farea]
    | cons a t ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons]
      have ha : 0 < s * shoe (triFig a) := hall a (by simp)
      have ht : ∀ t' ∈ t, 0 < s * shoe (triFig t') := fun t' h => hall t' (List.mem_cons_of_mem _ h)
      rcases t with _ | ⟨b, t'⟩
      · simp [farea]
      · have hrest : 0 < s * (List.map (fun t => shoe (triFig t)) (b :: t')).sum := by
          clear ih hall
          induction t' generalizing b with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            exact ht b (by simp)
          | cons c t'' ihh =>
            simp only [List.map_cons, List.sum_cons] at *
            have h1 : 0 < s * shoe (triFig b) := ht b (by simp)
            have h2 : 0 < s * ((shoe (triFig c)) +
                (List.map (fun t => shoe (triFig t)) t'').sum) := by
              refine ihh c ?_
              intro t3 h3
              rcases List.mem_cons.mp h3 with rfl | h4
              · exact ht t3 (by simp)
              · exact ht t3 (by simp [h4])
            nlinarith [h1, h2]
        rw [abs_add_of_sign hs ha hrest, ih ht]
        rfl
  rw [farea, hsum, key ts hL]

end Certified

theorem dissect_parts {F : List ℂ} {ps : List (Elements.Fig ℂ)} (h : Elements.Dissect F ps) :
    ∀ Q ∈ ps, Elements.ConvexFig Q := by
  induction h with
  | refl hc => intro Q hQ; rw [List.mem_singleton.mp hQ]; exact hc
  | @cut F G G₁ G₂ X Y pre post hd hcut ih =>
    intro Q hQ
    rcases List.mem_append.mp hQ with h | h
    · exact ih Q (List.mem_append.mpr (Or.inl h))
    · rcases List.mem_cons.mp h with h1 | h1
      · rw [h1]; exact hcut.2.1
      · rcases List.mem_cons.mp h1 with h2 | h2
        · rw [h2]; exact hcut.2.2.1
        · exact ih Q (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2)))
  | @glue G G₁ G₂ X Y ps qs hcut hd1 hd2 ih1 ih2 =>
    -- the parts of a glued dissection are the parts of the two pieces, and each of those is
    -- convex by its own induction hypothesis; the whole is never itself a part
    intro Q hQ
    rcases List.mem_append.mp hQ with h | h
    · exact ih1 Q h
    · exact ih2 Q h
  | @refine F G pre post qs hd hg ih1 ih2 =>
    -- **V7.**  Refinement replaces one part by the parts of that part; both lists are covered
    -- by the two induction hypotheses, and no intermediate node is ever a part.
    intro Q hQ
    rcases List.mem_append.mp hQ with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ih1 Q (List.mem_append.mpr (Or.inl h))
      · exact ih2 Q h
    · exact ih1 Q (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h)))
  | @triangulated F ts hct =>
    -- **V7.**  The required leaves of the certified route are its triangles, and the
    -- certificate's `triangle` case stores their convexity: `CertifiedTriangulation.convex`
    -- is a theorem about the certificate's own geometry, not a supplied datum.  Nothing is
    -- claimed here about intermediate nodes of the recursion — the statement characterises
    -- the leaves only, exactly as the Design T+ contract requires.
    intro Q hQ
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hQ
    exact hct.convex t ht

/-- **Additivity.**  The areas of the parts of a dissection sum to the area of the whole. -/
theorem dissect_sum {F : List ℂ} {ps : List (Elements.Fig ℂ)} (h : Elements.Dissect F ps) :
    farea F = (ps.map farea).sum := by
  induction h with
  | refl hc => simp
  | @cut F G G₁ G₂ X Y pre post hd hcut ih =>
    rw [ih]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    linarith [farea_cut hcut]
  | @glue G G₁ G₂ X Y ps qs hcut hd1 hd2 ih1 ih2 =>
    -- the chord adds (`farea_cut`), and each piece is the sum of its own parts
    rw [List.map_append, List.sum_append, ← ih1, ← ih2]
    exact farea_cut hcut
  | @refine F G pre post qs hd hg ih1 ih2 =>
    -- **V7.**  Splicing the parts of `G` into the place of `G` adds nothing and loses
    -- nothing: the outer sum already had `farea G` in that slot.
    rw [ih1]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih2]
    ring
  | @triangulated F ts hct =>
    -- **V7.**  Absolute-area additivity over the leaves of a certified triangulation (§4).
    exact certified_farea_sum hct

theorem sum_farea_nonneg : ∀ {l : List (Elements.Fig ℂ)},
    (∀ Q ∈ l, Elements.ConvexFig Q) → 0 ≤ (l.map farea).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    have h1 : 0 < farea a := farea_pos (h a (by simp))
    have h2 : 0 ≤ (t.map farea).sum := ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
    linarith

theorem sum_farea_pos : ∀ {l : List (Elements.Fig ℂ)},
    (∀ Q ∈ l, Elements.ConvexFig Q) → l ≠ [] → 0 < (l.map farea).sum := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons a t ih =>
    intro h _
    simp only [List.map_cons, List.sum_cons]
    have h1 : 0 < farea a := farea_pos (h a (by simp))
    have h2 : 0 ≤ (t.map farea).sum :=
      sum_farea_nonneg (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
    linarith

/-! ## Part 8 — the three area classes -/

/-- **`FigEq` in the model**: two figures are equal when their absolute shoelace areas
agree.  Not `True`, not constant: see `model_figEq_nontrivial`. -/
def figEqM (F G : Elements.Fig ℂ) : Prop := farea F = farea G

theorem cn1_thm {F G H : Elements.Fig ℂ} (h1 : figEqM F G) (h2 : figEqM F H) : figEqM G H := by
  show farea G = farea H
  rw [← h1, h2]

theorem forall2_farea : ∀ {ps qs : List (Elements.Fig ℂ)}, Elements.Forall2 figEqM ps qs →
    (ps.map farea).sum = (qs.map farea).sum := by
  intro ps
  induction ps with
  | nil =>
    intro qs h
    cases qs with
    | nil => simp
    | cons b bs => exact False.elim h
  | cons a as ih =>
    intro qs h
    cases qs with
    | nil => exact False.elim h
    | cons b bs =>
      obtain ⟨h1, h2⟩ := h
      simp only [List.map_cons, List.sum_cons]
      rw [show farea a = farea b from h1, ih h2]

theorem cn2_thm {F G : Elements.Fig ℂ} {ps qs : List (Elements.Fig ℂ)}
    (hF : Elements.Dissect F ps) (hG : Elements.Dissect G qs)
    (hall : Elements.Forall2 figEqM ps qs) : figEqM F G := by
  show farea F = farea G
  rw [dissect_sum hF, dissect_sum hG]
  exact forall2_farea hall

theorem cn3_thm {F G p q : Elements.Fig ℂ} {ps qs : List (Elements.Fig ℂ)}
    (hF : Elements.Dissect F (p :: ps)) (hG : Elements.Dissect G (q :: qs))
    (hFG : figEqM F G) (hall : Elements.Forall2 figEqM ps qs) : figEqM p q := by
  show farea p = farea q
  have e1 := dissect_sum hF
  have e2 := dissect_sum hG
  have e3 : farea F = farea G := hFG
  have e4 := forall2_farea hall
  simp only [List.map_cons, List.sum_cons] at e1 e2
  linarith

theorem cn4_thm {F G : Elements.Fig ℂ} (h : Elements.FigCong F G) : figEqM F G := by
  show |shoe F| = |shoe G|
  obtain ⟨H, hdih, hseg⟩ := h
  have h1 : |shoe H| = |shoe G| := shoe_abs_of_segCongAt hseg
  rcases hdih with hr | hr
  · rw [shoe_rot hr]; exact h1
  · have h2 : shoe F.reverse = shoe H := shoe_rot hr
    rw [shoe_reverse] at h2
    rw [← h1, ← h2, abs_neg]

theorem cn5_thm {F : Elements.Fig ℂ} {ps : List (Elements.Fig ℂ)} {Q : Elements.Fig ℂ}
    (hd : Elements.Dissect F ps) (hlen : 2 ≤ ps.length) (hQ : Q ∈ ps) : ¬ figEqM F Q := by
  intro he
  have hFQ : farea F = farea Q := he
  have hconv := dissect_parts hd
  have hsum := dissect_sum hd
  obtain ⟨l₁, l₂, hps⟩ := List.append_of_mem hQ
  subst hps
  rw [hsum] at hFQ
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hFQ
  have hc1 : ∀ R ∈ l₁, Elements.ConvexFig R :=
    fun R hR => hconv R (List.mem_append.mpr (Or.inl hR))
  have hc2 : ∀ R ∈ l₂, Elements.ConvexFig R :=
    fun R hR => hconv R (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hR)))
  have hn1 : 0 ≤ (l₁.map farea).sum := sum_farea_nonneg hc1
  have hn2 : 0 ≤ (l₂.map farea).sum := sum_farea_nonneg hc2
  simp only [List.length_append, List.length_cons] at hlen
  rcases Nat.eq_zero_or_pos l₁.length with h0 | h0
  · have hl2 : l₂ ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    have := sum_farea_pos hc2 hl2
    linarith
  · have hl1 : l₁ ≠ [] := fun hnil => by rw [hnil] at h0; simp at h0
    have := sum_farea_pos hc1 hl1
    linarith

theorem halves_thm {F F₁ F₂ G G₁ G₂ : Elements.Fig ℂ}
    (hF : Elements.Dissect F [F₁, F₂]) (hG : Elements.Dissect G [G₁, G₂])
    (h1 : figEqM F₁ F₂) (h2 : figEqM G₁ G₂) (h3 : figEqM F G) : figEqM F₁ G₁ := by
  show farea F₁ = farea G₁
  have e1 := dissect_sum hF
  have e2 := dissect_sum hG
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2
  have h1' : farea F₁ = farea F₂ := h1
  have h2' : farea G₁ = farea G₂ := h2
  have h3' : farea F = farea G := h3
  linarith

/-- **The `ElemArea` instance over ℂ.**  `FigEq` is equality of absolute shoelace areas. -/
instance instElemArea : Elements.ElemArea ℂ where
  FigEq := figEqM
  cn1_fig := cn1_thm
  cn2_fig := cn2_thm
  cn3_fig := cn3_thm
  cn4_fig := cn4_thm

/-- **The `ElemAreaCN5` instance over ℂ** — the whole is greater than the part, because a
convex figure has strictly positive area (`farea_pos`) and areas add (`dissect_sum`). -/
instance instElemAreaCN5 : Elements.ElemAreaCN5 ℂ where
  cn5_fig := cn5_thm

/-- **The `ElemAreaHalves` instance over ℂ.** -/
instance instElemAreaHalves : Elements.ElemAreaHalves ℂ where
  fig_halves := halves_thm

/-! ## Part 9 — the interpretation is not degenerate -/

theorem shoe_triangle_one : shoe [0, 1, Complex.I] = 1 := by
  show chain ([0, 1, Complex.I] ++ [0]) = 1
  simp [cross]

theorem shoe_triangle_four : shoe [0, 2, 2 * Complex.I] = 4 := by
  show chain ([0, 2, 2 * Complex.I] ++ [0]) = 4
  simp [cross]
  norm_num

/-- **`FigEq` is not the all-true relation**: two genuine triangles of different area. -/
theorem model_figEq_nontrivial : ¬ figEqM [0, 1, Complex.I] [0, 2, 2 * Complex.I] := by
  show ¬ (|shoe [0, 1, Complex.I]| = |shoe [0, 2, 2 * Complex.I]|)
  rw [shoe_triangle_one, shoe_triangle_four]
  norm_num

/-- Convexity, reduced to cross-product signs — the working form for concrete figures. -/
theorem convexFig_of_cross {L : List ℂ} (hlen : 3 ≤ L.length) (hnd : L.Nodup)
    (h : ∀ e ∈ Elements.figEdges L, e.1 ≠ e.2 ∧
      ∀ X ∈ L, ∀ Y ∈ L, X ≠ e.1 → X ≠ e.2 → Y ≠ e.1 → Y ≠ e.2 →
        0 < cross (e.2 - e.1) (X - e.1) * cross (e.2 - e.1) (Y - e.1)) :
    Elements.ConvexFig L := by
  refine ⟨hlen, (allDistinct_iff L).mpr hnd, ?_⟩
  intro e he
  obtain ⟨hne, hsign⟩ := h e he
  exact ⟨mkLine e.1 e.2 hne, left_mem_affineSpan_pair ℝ e.1 e.2,
    right_mem_affineSpan_pair ℝ e.1 e.2,
    fun X hX Y hY h1 h2 h3 h4 => (sameSide_iff hne).mpr (hsign X hX Y hY h1 h2 h3 h4)⟩

theorem convexFig_square : Elements.ConvexFig [(0 : ℂ), 1, 1 + Complex.I, Complex.I] := by
  have hE : Elements.figEdges [(0 : ℂ), 1, 1 + Complex.I, Complex.I]
      = [((0 : ℂ), (1 : ℂ)), (1, 1 + Complex.I), (1 + Complex.I, Complex.I), (Complex.I, 0)] :=
    rfl
  refine convexFig_of_cross (by simp) (by norm_num [Complex.ext_iff]) ?_
  intro e he
  rw [hE] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num [Complex.ext_iff], ?_⟩ <;>
    · intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3
          | exact absurd rfl h4
          | norm_num [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]

theorem convexFig_tri1 : Elements.ConvexFig [(0 : ℂ), 1, 1 + Complex.I] := by
  have hE : Elements.figEdges [(0 : ℂ), 1, 1 + Complex.I]
      = [((0 : ℂ), (1 : ℂ)), (1, 1 + Complex.I), (1 + Complex.I, 0)] := rfl
  refine convexFig_of_cross (by simp) (by norm_num [Complex.ext_iff]) ?_
  intro e he
  rw [hE] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨by norm_num [Complex.ext_iff], ?_⟩ <;>
    · intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3
          | exact absurd rfl h4
          | norm_num [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]

theorem convexFig_tri2 : Elements.ConvexFig [(1 : ℂ) + Complex.I, Complex.I, 0] := by
  have hE : Elements.figEdges [(1 : ℂ) + Complex.I, Complex.I, 0]
      = [((1 : ℂ) + Complex.I, Complex.I), (Complex.I, 0), ((0 : ℂ), 1 + Complex.I)] := rfl
  refine convexFig_of_cross (by simp) (by norm_num [Complex.ext_iff]) ?_
  intro e he
  rw [hE] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨by norm_num [Complex.ext_iff], ?_⟩ <;>
    · intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3
          | exact absurd rfl h4
          | norm_num [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]

/-- **A genuine chord in the model**: the unit square, cut by the diagonal from `0` to
`1+i`.  `Cut` — hence `Dissect` — is therefore *not* empty over ℂ, which is what gives
`cn5_fig` its teeth (`PLAN-AREA` §0, defect D1). -/
theorem model_cut_witness :
    Elements.Cut [(0 : ℂ), 1, 1 + Complex.I, Complex.I] 0 (1 + Complex.I)
      [(0 : ℂ), 1, 1 + Complex.I] [(1 : ℂ) + Complex.I, Complex.I, 0] := by
  refine ⟨Or.inl convexFig_square, convexFig_tri1, convexFig_tri2, ?_, [1], [Complex.I],
    rfl, rfl, ?_⟩
  · norm_num [Complex.ext_iff]
  · exact Or.inl ⟨[], [(0 : ℂ), 1, 1 + Complex.I, Complex.I], rfl, by simp⟩

/-- The square is dissected into the two triangles. -/
theorem model_dissect_witness :
    Elements.Dissect [(0 : ℂ), 1, 1 + Complex.I, Complex.I]
      [[(0 : ℂ), 1, 1 + Complex.I], [(1 : ℂ) + Complex.I, Complex.I, 0]] := by
  have h := Elements.Dissect.cut (pre := []) (post := [])
    (Elements.Dissect.refl convexFig_square) model_cut_witness
  simpa using h

/-- **C.N. 5 is not vacuous in the model**: the square really is unequal to its half. -/
theorem model_cn5_witness :
    ¬ figEqM [(0 : ℂ), 1, 1 + Complex.I, Complex.I] [(0 : ℂ), 1, 1 + Complex.I] :=
  cn5_thm model_dissect_witness (by simp) (by simp)

end

end ElementsModel
