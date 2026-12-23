module

public import DSTriviality.ReflLow
public import DSTriviality.DomState
public import DSTriviality.DCPCrit
public import DSTriviality.AddBonds

/-!
# A lower bound for the field on a part of the lattice

`low_state`: let `σ` be a state on `D` with couplings `k` below those of `ℤ⁴`, and let `D` contain the side `P` of a lattice plane with reflection `θ`.  For `x, y ∈ P`
`⟨φ_x φ_y⟩_σ ≥ S(x - y) - S(x - θy) - ∑_{u,v ∈ P} S(x - u) (J_{uv} - k_{uv}) S(v - y)`,
where `S` is the two-point function on `ℤ⁴`.  The second term comes from the reflection inequality, the third from the inequality for added bonds.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Dom

open Flat
open Current (Z4 zb sg)
open Phi4 (Cfg ext ext_in Loc loc_lin)
open Spin (Tm Law G ev gV)

variable {ρ : Measure ℝ}

/-- The inequality for added bonds. -/
def Add (ρ : Measure ℝ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}, (∀ x y, 0 ≤ A x y) → (∀ x y, A x y ≤ B x y) → (∀ x y, A x y = A y x) →
  (∀ x y, B x y = B y x) → ∀ x y, G ρ B x y ≤ G ρ A x y + ∑ u, ∑ v, G ρ A x u * (B u v - A u v) * G ρ B v y

/-- What the lower bound needs from the single-spin law. -/
structure Nadd (ρ : Measure ℝ) : Prop where
  law : Law ρ
  shift : ∀ U : ℝ, 0 ≤ U → ∃ ρ', Law ρ' ∧ Add ρ' ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ}, Measurable f →
    ev ρ A f = ev ρ' (A + U • (1 : Matrix ι ι ℝ)) f

lemma add_ising : Add (Spin.ising 1) := by
  intro ι _ _ A B h0 h sA sB x y
  have hB := fun x y => (h0 x y).trans (h x y)
  set K₁ := edg A sA with h1
  obtain ⟨C, hC⟩ : ∃ C : Matrix ι ι ℝ, ∀ x y, C x y = B x y - A x y := ⟨fun x y => B x y - A x y, fun _ _ => rfl⟩
  have c0 : ∀ x y, 0 ≤ C x y := fun x y => by rw [hC]; exact sub_nonneg.2 (h x y)
  set K₂ := edg C (fun x y => by rw [hC, hC, sA, sB]) with h2
  have d1 : ∀ p, K₁ s(p, p) = 0 := fun p => by simp [h1, edg_mk]
  have d2 : ∀ p, K₂ s(p, p) = 0 := fun p => by simp [h2, edg_mk]
  have e1 : ∀ x y, G (Spin.ising 1) (fun p q => (K₁ s(p, q) : ℝ)) x y = G (Spin.ising 1) A x y := fun x y =>
    ising_diag (fun u v k => by rw [h1, edg_mk, ite_eq_right k, Real.coe_toNNReal _ (h0 u v)]) (by fun_prop)
  have e2 : ∀ x y, G (Spin.ising 1) (fun p q => (K₁ s(p, q) : ℝ) + K₂ s(p, q)) x y = G (Spin.ising 1) B x y := fun x y =>
    ising_diag (fun u v k => by rw [h1, h2, edg_mk, edg_mk, ite_eq_right k, ite_eq_right k, Real.coe_toNNReal _ (h0 u v), Real.coe_toNNReal _ (c0 u v), hC]; ring) (by fun_prop)
  have key := GS.add_ising K₁ K₂ d1 d2 x y
  simp only [e1, e2] at key
  refine key.trans (add_le_add_right (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) _)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Spin.G_nonneg (Spin.ising_law 1) h0 _ _)) (Spin.G_nonneg (Spin.ising_law 1) hB _ _)
  rw [h2, edg_mk, ← hC]
  split_ifs
  · exact c0 u v
  · rw [Real.coe_toNNReal _ (c0 u v)]

lemma add_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : Add (GS.nphi l mu) := by
  intro ι _ _ A B h0 h sA sB x y
  obtain ⟨J₁, h1⟩ : ∃ J₁ : ι → ι → ℝ≥0, ∀ x y, (J₁ x y : ℝ) = A x y := ⟨fun x y => ⟨A x y, h0 x y⟩, fun _ _ => rfl⟩
  obtain ⟨J₂, h2⟩ : ∃ J₂ : ι → ι → ℝ≥0, ∀ x y, (J₂ x y : ℝ) = B x y - A x y := ⟨fun x y => ⟨B x y - A x y, sub_nonneg.2 (h x y)⟩, fun _ _ => rfl⟩
  have key := GS.add_phi hl mu J₁ J₂ (fun u v => NNReal.eq (by rw [h1, h1, sA])) (fun u v => NNReal.eq (by rw [h2, h2, sA, sB])) x y
  have e1 : (fun u v => (J₁ u v : ℝ)) = A := funext fun u => funext fun v => h1 u v
  have e2 : (fun u v => ((J₁ u v + J₂ u v : ℝ≥0) : ℝ)) = B := funext fun u => funext fun v => by rw [NNReal.coe_add, h1, h2]; ring
  rw [e1, e2] at key
  simpa only [h2] using key

theorem nadd_ising : Nadd (Spin.ising 1) := ⟨Spin.ising_law 1, fun _ _ => ⟨Spin.ising 1, Spin.ising_law 1, add_ising, fun _ _ hf => ising_diag (fun x y h => by simp [h]) hf⟩⟩

/-- A site term as a change of the single-spin law. -/
lemma phi_shift {l : ℝ} (hl : 0 < l) (mu U : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) :
    ev (GS.nphi l mu) A f = ev (GS.nphi l (mu + U)) (A + U • (1 : Matrix ι ι ℝ)) f := by
  rw [GS.ev_avg hl, GS.ev_avg hl]
  have e : ∀ φ : ι → ℝ, PhiFour.weight (fun _ => 4 * l) (fun _ => mu) A φ = PhiFour.weight (fun _ => 4 * l) (fun _ => mu + U) (A + U • (1 : Matrix ι ι ℝ)) φ := fun φ => by
    have p : PhiFour.pair (A + U • (1 : Matrix ι ι ℝ)) φ = PhiFour.pair A φ + ∑ x, 1 / 2 * U * φ x ^ 2 := by
      have k : ∀ x y, (A + U • (1 : Matrix ι ι ℝ)) x y * φ x * φ y = A x y * φ x * φ y + if x = y then U * φ x ^ 2 else 0 := fun x y => by
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases k : x = y
        · subst k; simp only [ite_true]; ring
        · simp only [k, ite_false]; ring
      unfold PhiFour.pair
      simp only [k, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
      rw [mul_add, mul_sum (f := fun x => U * φ x ^ 2)]
      congr 1
      exact sum_congr rfl fun x _ => by ring
    rw [GS.weight_eq, GS.weight_eq, p, Real.exp_add, Real.exp_sum, mul_comm (Real.exp (PhiFour.pair A φ)), ← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun x _ => ?_
    unfold GS.dens
    rw [← Real.exp_add]; congr 1; ring
  unfold PhiFour.avg
  simp only [e]

theorem nadd_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : Nadd (GS.nphi l mu) :=
  ⟨GS.nphi_law hl, fun U _ => ⟨GS.nphi l (mu + U), GS.nphi_law hl, add_phi hl _, fun A f _ => phi_shift hl mu U A f⟩⟩

/-! ### Couplings with a negative diagonal -/

section fin
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma sh_apply (C : Matrix ι ι ℝ) (U : ℝ) (x y : ι) : (C + U • (1 : Matrix ι ι ℝ)) x y = C x y + if x = y then U else 0 := by
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp

lemma sh_nonneg {A : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ A x y) (x y : ι) : 0 ≤ (A + (∑ x, |A x x|) • (1 : Matrix ι ι ℝ)) x y := by
  rw [sh_apply]
  by_cases k : x = y
  · subst k
    rw [ite_eq_left rfl]
    have := single_le_sum (f := fun x => |A x x|) (fun _ _ => abs_nonneg _) (mem_univ x)
    have := neg_abs_le (A x x)
    linarith
  · rw [ite_eq_right k, add_zero]; exact h0 x y k

/-- Griffiths' inequality and the inequality for added bonds. -/
lemma two_fin' (N : Nadd ρ) {A B : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ A x y) (h : ∀ x y, A x y ≤ B x y) (sA : ∀ x y, A x y = A y x) (sB : ∀ x y, B x y = B y x) (x y : ι) :
    0 ≤ G ρ A x y ∧ G ρ A x y ≤ G ρ B x y ∧ G ρ B x y ≤ G ρ A x y + ∑ u, ∑ v, G ρ A x u * (B u v - A u v) * G ρ B v y := by
  obtain ⟨ρ', L, ad, e⟩ := N.shift (∑ x, |A x x|) (sum_nonneg fun _ _ => abs_nonneg _)
  set U := ∑ x, |A x x|
  have a0 := sh_nonneg h0
  have ab : ∀ x y, (A + U • (1 : Matrix ι ι ℝ)) x y ≤ (B + U • (1 : Matrix ι ι ℝ)) x y := fun x y => by rw [sh_apply, sh_apply]; linarith [h x y]
  have s1 : ∀ (C : Matrix ι ι ℝ), (∀ x y, C x y = C y x) → ∀ x y, (C + U • (1 : Matrix ι ι ℝ)) x y = (C + U • (1 : Matrix ι ι ℝ)) y x := fun C hC x y => by
    rw [sh_apply, sh_apply, hC x y]; simp only [eq_comm]
  have g : ∀ (C : Matrix ι ι ℝ) x y, G ρ C x y = G ρ' (C + U • (1 : Matrix ι ι ℝ)) x y := fun C x y => e C (f := fun φ => φ x * φ y) (by fun_prop)
  have d : ∀ u v, B u v - A u v = (B + U • (1 : Matrix ι ι ℝ)) u v - (A + U • (1 : Matrix ι ι ℝ)) u v := fun u v => by rw [sh_apply, sh_apply]; ring
  simp only [g, d]
  exact ⟨Spin.G_nonneg L a0 x y, Spin.griffiths2 L a0 ab x y, ad a0 ab (s1 A sA) (s1 B sB) x y⟩

end fin

/-! ### Volumes -/

variable {k : Z4 → Z4 → ℝ} {D : Z4 → Prop} {J : ℝ≥0}

lemma gV_in {V : Finset Z4} {x y : Z4} (hx : x ∈ V) (hy : y ∈ V) : gV ρ k V x y = G ρ (res k V) ⟨x, hx⟩ ⟨y, hy⟩ := by unfold gV; rw [dite_eq_left ⟨hx, hy⟩]; rfl

/-- The two-point function increases with the volume, also with masses. -/
lemma vol_mono (N : Nadd ρ) (H : Below J k D) {V W : Finset Z4} (VW : V ⊆ W) (hW : ∀ x ∈ W, D x) {x y : Z4} (hx : x ∈ V) (hy : y ∈ V) : gV ρ k V x y ≤ gV ρ k W x y := by
  have h0 : ∀ x y : W, x ≠ y → 0 ≤ res k W x y := fun x y h => H.off _ _ (hW x x.2) (hW y y.2) fun e => h (Subtype.ext e)
  obtain ⟨ρ', L, -, e⟩ := N.shift (∑ x : W, |res k W x x|) (sum_nonneg fun _ _ => abs_nonneg _)
  set U := ∑ x : W, |res k W x x|
  rw [gV_in hx hy, gV_in (VW hx) (VW hy)]
  unfold G
  rw [e (res k V) (by fun_prop), e (res k W) (by fun_prop)]
  have := Spin.G_embed L (Function.Embedding.mk (fun a : V => (⟨a, VW a.2⟩ : W)) fun a b h => Subtype.ext (by simpa using h)) (sh_nonneg h0) ⟨x, hx⟩ ⟨y, hy⟩
  refine (le_of_eq ?_).trans this
  unfold G; congr 1
  ext a b
  rw [sh_apply]
  change _ = (res k W + U • (1 : Matrix W W ℝ)) ⟨a, VW a.2⟩ ⟨b, VW b.2⟩
  rw [sh_apply]
  simp only [Subtype.ext_iff]; rfl

/-- The second moment of a sum in finite volume. -/
lemma law_two (L : Law ρ) (V s : Finset Z4) (hs : s ⊆ V) (w : Z4 → ℝ) :
    ∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(law L k V : Measure Cfg) = ∑ x ∈ s, ∑ y ∈ s, w x * w y * gV ρ k V x y := by
  rw [law_ev L V (F := fun σ => (∑ x ∈ s, w x * σ x) ^ 2) (by fun_prop)]
  simp only [lin_ext]
  rw [ev_two L]
  have c : ∀ F : Z4 → ℝ, ∑ x : V, (if (x : Z4) ∈ s then F x else 0) = ∑ x ∈ s, F x := fun F => by
    rw [sum_coe_sort V fun x => if x ∈ s then F x else 0, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hs]
  rw [← c]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [← c]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [gV_in x.2 y.2]
    · simp
  · simp

/-- The boxes, made symmetric. -/
def sbox (n : ℤ) (q : Fin 4 × Bool) (m : ℕ) : Finset Z4 := zb m ∪ (zb m).image (rth n q)

lemma sbox_sym {n : ℤ} {q : Fin 4 × Bool} {m : ℕ} {x : Z4} (h : x ∈ sbox n q m) : rth n q x ∈ sbox n q m := by
  rcases mem_union.1 h with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    rw [th_th]; exact mem_union_left _ hy

/-- **The lower bound.** -/
theorem low_state (N : Nice ρ) (N' : Nadd ρ) (R : ReflLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {ν : ProbabilityMeasure Cfg}
    (hν : IsLim N.law k D ν) {n : ℤ} {q : Fin 4 × Bool} (hD : ∀ x, 0 < ht n q x → D x) {Q s : Finset Z4} (hQ : ∀ x ∈ Q, 0 < ht n q x) (Qs : Q ⊆ s) (sD : ∀ x ∈ s, D x)
    {w : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) {c : ℝ} (c0 : 0 ≤ c) (wc : ∀ x ∈ Q, c ≤ w x) {E : ℝ}
    (hE : ∀ W : Finset Z4, (∀ x ∈ W, 0 < ht n q x) →
      ∑ x ∈ Q, ∑ y ∈ Q, ∑ u ∈ W, ∑ v ∈ W, (SS ρ J (x - u)).toReal * (fl J u v - k u v) * (SS ρ J (v - y)).toReal ≤ E) :
    c ^ 2 * (∑ x ∈ Q, ∑ y ∈ Q, (SS ρ J (x - y)).toReal - ∑ x ∈ Q, ∑ y ∈ Q, (SS ρ J (x - rth n q y)).toReal - E) ≤ ∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(ν : Measure Cfg) := by
  classical
  have Lr := N.law
  -- finite volume, for a symmetric box that contains `Q`
  have step : ∀ m, Q ⊆ zb m → c ^ 2 * (∑ x ∈ Q, ∑ y ∈ Q, gV ρ (fl J) (sbox n q m) x y - ∑ x ∈ Q, ∑ y ∈ Q, (SS ρ J (x - rth n q y)).toReal - E)
      ≤ ∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(ν : Measure Cfg) := fun m hm => by
    set W := side n q (sbox n q m) with hW
    have WD : ∀ x ∈ W, D x := fun x hx => hD x (mem_filter.1 hx).2
    have QW : Q ⊆ W := fun x hx => mem_filter.2 ⟨mem_union_left _ (hm hx), hQ x hx⟩
    have h0 : ∀ x y : W, x ≠ y → 0 ≤ res k W x y := fun x y h => H.off _ _ (WD x x.2) (WD y y.2) fun e => h (Subtype.ext e)
    have hl : ∀ x y : W, res k W x y ≤ res (fl J) W x y := fun x y => H.le _ _ (WD x x.2) (WD y y.2)
    have F := two_fin' N' h0 hl (fun x y => H.symm _ _ (WD x x.2) (WD y y.2)) (fun x y => fl_symm _ _)
    have up : ∀ x y : W, G ρ (res (fl J) W) x y ≤ (SS ρ J ((x : Z4) - y)).toReal := fun x y => by
      rw [← gV_in x.2 y.2]; exact gV_le_lim Lr fin W x y
    have S0 : ∀ v, 0 ≤ (SS ρ J v).toReal := fun _ => ENNReal.toReal_nonneg
    -- pointwise
    have pt : ∀ x ∈ Q, ∀ y ∈ Q, gV ρ (fl J) (sbox n q m) x y ≤ gV ρ k W x y + (SS ρ J (x - rth n q y)).toReal
        + ∑ u ∈ W, ∑ v ∈ W, (SS ρ J (x - u)).toReal * (fl J u v - k u v) * (SS ρ J (v - y)).toReal := fun x hx y hy => by
      have a := R n q J (sbox n q m) (fun x hx => sbox_sym hx) x (QW hx) y (QW hy)
      have b := gV_le_lim Lr fin (sbox n q m) x (rth n q y)
      have d := (F ⟨x, QW hx⟩ ⟨y, QW hy⟩).2.2
      rw [← gV_in (k := fl J) (QW hx) (QW hy), ← gV_in (k := k) (QW hx) (QW hy)] at d
      have e : ∑ u : W, ∑ v : W, G ρ (res k W) ⟨x, QW hx⟩ u * (res (fl J) W u v - res k W u v) * G ρ (res (fl J) W) v ⟨y, QW hy⟩
          ≤ ∑ u ∈ W, ∑ v ∈ W, (SS ρ J (x - u)).toReal * (fl J u v - k u v) * (SS ρ J (v - y)).toReal := by
        rw [← sum_coe_sort W]
        refine sum_le_sum fun u _ => ?_
        rw [← sum_coe_sort W]
        refine sum_le_sum fun v _ => ?_
        have dl0 : 0 ≤ res (fl J) W u v - res k W u v := sub_nonneg.2 (hl u v)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (((F _ u).2.1).trans (up _ u)) dl0) (up v _) (((F v _).1).trans (F v _).2.1) (mul_nonneg (S0 _) dl0)
      linarith
    have sm := sum_le_sum fun x hx => sum_le_sum fun y hy => pt x hx y hy
    simp only [sum_add_distrib] at sm
    have hE' := hE W fun x hx => (mem_filter.1 hx).2
    -- the state
    obtain ⟨V, hV, l⟩ := hν
    refine ge_of_tendsto (lim_loc N H hM hV l ((loc_lin s w).pow 2)).2 ?_
    filter_upwards [hV.sub WD, hV.sub sD] with i h1 h2
    rw [law_two Lr _ _ h2]
    have g0 : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ gV ρ k (V i) x y := fun x hx y hy => by
      rw [gV_in (h2 hx) (h2 hy)]
      exact (two_fin' N' (A := res k (V i)) (B := res k (V i)) (fun a b h => H.off _ _ (hV.1 i a a.2) (hV.1 i b b.2) fun e => h (Subtype.ext e)) (fun _ _ => le_rfl)
        (fun a b => H.symm _ _ (hV.1 i a a.2) (hV.1 i b b.2)) (fun a b => H.symm _ _ (hV.1 i a a.2) (hV.1 i b b.2)) _ _).1
    calc _ ≤ c ^ 2 * ∑ x ∈ Q, ∑ y ∈ Q, gV ρ k W x y := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c)
      _ = ∑ x ∈ Q, ∑ y ∈ Q, c * c * gV ρ k W x y := by simp only [mul_sum, sq]
      _ ≤ ∑ x ∈ Q, ∑ y ∈ Q, w x * w y * gV ρ k (V i) x y := sum_le_sum fun x hx => sum_le_sum fun y hy => by
        have a := vol_mono N' H h1 (hV.1 i) (QW hx) (QW hy)
        exact (mul_le_mul_of_nonneg_left a (mul_nonneg c0 c0)).trans (mul_le_mul_of_nonneg_right (mul_le_mul (wc x hx) (wc y hy) c0 (w0 x)) (g0 x (Qs hx) y (Qs hy)))
      _ ≤ _ := (sum_le_sum fun x hx => sum_le_sum_of_subset_of_nonneg Qs fun y hy _ => mul_nonneg (mul_nonneg (w0 x) (w0 y)) (g0 x (Qs hx) y hy)).trans
          (sum_le_sum_of_subset_of_nonneg Qs fun x hx _ => sum_nonneg fun y hy => mul_nonneg (mul_nonneg (w0 x) (w0 y)) (g0 x hx y hy))
  -- the limit of large boxes
  have T : Tendsto (fun m => c ^ 2 * (∑ x ∈ Q, ∑ y ∈ Q, gV ρ (fl J) (sbox n q m) x y - ∑ x ∈ Q, ∑ y ∈ Q, (SS ρ J (x - rth n q y)).toReal - E)) atTop
      (𝓝 (c ^ 2 * (∑ x ∈ Q, ∑ y ∈ Q, (SS ρ J (x - y)).toReal - ∑ x ∈ Q, ∑ y ∈ Q, (SS ρ J (x - rth n q y)).toReal - E))) :=
    (((tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => gV_lim Lr fin (fun m => subset_union_left) x y).sub_const _).sub_const _).const_mul _
  refine le_of_tendsto T ?_
  filter_upwards [eventually_ge_atTop (Q.sup Current.nrm)] with m hm
  exact step m fun x hx => Current.mem_zb.2 ((le_sup (f := Current.nrm) hx).trans hm)

end DSTriviality.Dom
