import DSTriviality.Slow

/-!
# Good origins on the sphere, and the tree bound with (R) inserted

* `good_at`: (H1), (H2) and the bound on the near sources (`GoodAt`) at an origin near which the response is nearly constant.
* `tree_R`: the improved tree bound if the response is at most `T Ω`.
-/

open Finset
open scoped ENNReal NNReal

namespace DSTriviality.Current

open Spin (Om Om_pos)

/-- The weight `Ω³`. -/
noncomputable def omw (a : ℝ) (x : Z4) : ℝ≥0 := ⟨Om a x ^ 3, by have := Om_pos a x; positivity⟩

lemma omw_coe (a : ℝ) (x : Z4) : ((omw a x : ℝ≥0) : ℝ) = Om a x ^ 3 := rfl

lemma omw_enn (a : ℝ) (x : Z4) : ((omw a x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Om a x ^ 3) := by
  rw [← omw_coe, ENNReal.ofReal_coe_nnreal]

lemma omw_le (a : ℝ) (x : Z4) : omw a x ≤ 8 := by
  have h := pow_le_pow_left₀ (Om_pos a x).le (Om_two a x) 3
  have : ((omw a x : ℝ≥0) : ℝ) ≤ 8 := by rw [omw_coe]; linarith
  exact_mod_cast this

lemma nrm_tri (x u : Z4) : nrm x ≤ nrm (x - u) + nrm u := nrm_le.2 fun i => by
  have h1 := le_nrm (x - u) i
  have h2 := le_nrm u i
  simp only [Pi.sub_apply] at h1; omega

variable {V : Finset Z4} {b : ℕ} {K : Sym2 (V × Fin b) → ℝ≥0} {Q J : ℝ≥0} {G₀ : Z4 → ℝ} {a : ℝ}

/-- The response in the finite system, in lattice units. -/
noncomputable def hV (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (a : ℝ) (x : V) : ℝ := (hh K Q univ (fun y : V => omw a y) x).toReal

lemma hh_top (w : V → ℝ≥0) (x : V) : hh K Q univ w x ≠ ∞ := hi_ne_top K Q (fun _ : Unit => w) () x

/-- **(H1), (H2) and the near sources at a good origin.** -/
theorem good_at {L N : ℕ} {η C₁ c₂ : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 2) (J0 : 0 < J) (C0 : 0 ≤ C₁) (c0 : 0 < c₂)
    (C1 : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2) (C1' : J * G₀ 0 ≤ C₁) (G0 : ∀ v, 0 < G₀ v)
    (C2 : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * G₀ v)
    (hbox : zb (N + L) ⊆ V) {u : V} (hu : nrm (u : Z4) ≤ N)
    (h1 : ∀ x y : V, nrm (x : Z4) ≤ N + L → nrm (y : Z4) ≤ N + L → nrm ((x : Z4) - y) ≤ 2 * L → |(GG K Q x y).toReal / G₀ (x - y) - 1| ≤ η)
    {f : Z4 → ℝ} (f0 : ∀ x, nrm x ≤ N + L → 0 < f x)
    (h2 : ∀ x : V, nrm (x : Z4) ≤ N + L → (1 - η / 8) * f x ≤ hV K Q a x ∧ hV K Q a x ≤ (1 + η / 8) * f x)
    (h3 : ∀ x : V, nrm (x : Z4) ≤ N + L → 16 * C₁ * (2 * L + 1) ^ 4 / J ≤ η / 8 * hV K Q a x)
    (h4 : ∀ x v : Z4, nrm (x - u) ≤ L → nrm (v - u) ≤ L → f x ≤ (1 + η / 8) * f v) :
    GoodAt K Q J (fun v : V => (v : Z4)) G₀ L η C₁ c₂ (fun y : V => omw a y) u := by
  classical
  have J0' : (0 : ℝ) < J := J0
  have near : ∀ {x : Z4} {r : ℕ}, nrm (x - u) ≤ r → nrm x ≤ N + r := fun {x r} h => by
    have := nrm_tri x u; omega
  -- the near sources
  have nr : ∀ x : V, 2 * nrm ((x : Z4) - u) ≤ L → (hh K Q univ (wN (fun v : V => (v : Z4)) L (fun y : V => omw a y) u) x).toReal ≤ η / 8 * hV K Q a x := fun x hx => by
    refine le_trans ?_ (h3 x (near (by omega)))
    have e : (hh K Q univ (wN (fun v : V => (v : Z4)) L (fun y : V => omw a y) u) x).toReal
        = ∑ y : V, (GG K Q x y).toReal * (wN (fun v : V => (v : Z4)) L (fun y : V => omw a y) u y : ℝ) := by
      unfold hh
      rw [ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (GG_ne_top K Q x y) ENNReal.coe_ne_top]
      exact sum_congr rfl fun y _ => by rw [ENNReal.toReal_mul]; rfl
    have t : ∀ y : V, (GG K Q x y).toReal * (wN (fun v : V => (v : Z4)) L (fun y : V => omw a y) u y : ℝ)
        ≤ if nrm ((y : Z4) - u) ≤ L then 16 * C₁ / J else 0 := fun y => by
      unfold wN
      split_ifs with k
      · have k : nrm ((y : Z4) - u) ≤ L := k
        have d : nrm ((x : Z4) - y) ≤ 2 * L := by
          have := nrm_sub_le ((x : Z4) - u) ((y : Z4) - u)
          rw [sub_sub_sub_cancel_right] at this; omega
        have g := (abs_le.1 (h1 x y (near (by omega)) (near k) d)).2
        have g0 := G0 ((x : Z4) - y)
        have g1 : (GG K Q x y).toReal ≤ 2 * G₀ (x - y) := by
          rw [sub_le_iff_le_add, div_le_iff₀ g0] at g; nlinarith
        have g2 : J * G₀ ((x : Z4) - y) ≤ C₁ := by
          by_cases z : (x : Z4) - y = 0
          · rw [z]; exact C1'
          · refine (C1 _ z).trans (div_le_self C0 (one_le_pow₀ ?_))
            exact_mod_cast nrm_pos z
        have w8 : ((omw a y : ℝ≥0) : ℝ) ≤ 8 := by exact_mod_cast omw_le a y
        calc _ ≤ 2 * G₀ (x - y) * 8 := mul_le_mul g1 w8 (omw a y).2 (by linarith)
          _ ≤ _ := by rw [le_div_iff₀ J0']; linarith
      · simp
    rw [e]
    refine (sum_le_sum fun y _ => t y).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have c : ((univ.filter fun y : V => nrm ((y : Z4) - u) ≤ L).card : ℝ) ≤ (2 * L + 1) ^ 4 := by
      have h : (univ.filter fun y : V => nrm ((y : Z4) - u) ≤ L).card ≤ (zb L).card :=
        card_le_card_of_injOn (fun y => (y : Z4) - u) (fun y hy => mem_coe.2 (mem_zb.2 (mem_filter.1 (mem_coe.1 hy)).2)) fun y _ z _ e => Subtype.ext (sub_left_injective e)
      rw [zb_card] at h
      exact_mod_cast h
    calc _ ≤ (2 * (L : ℝ) + 1) ^ 4 * (16 * C₁ / J) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = _ := by ring
  -- the far sources
  have split : ∀ x : V, hV K Q a x = (hh K Q univ (wN (fun v : V => (v : Z4)) L (fun y : V => omw a y) u) x).toReal
      + (hh K Q univ (wF (fun v : V => (v : Z4)) L (fun y : V => omw a y) u) x).toReal := fun x => by
    rw [← ENNReal.toReal_add (hh_top _ x) (hh_top _ x)]
    unfold hV hh
    rw [← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_add, ← ENNReal.coe_add]
    congr 2
    exact (congrFun (wNF (fun v : V => (v : Z4)) L (fun y : V => omw a y) u) y).symm
  have far : ∀ x : V, 2 * nrm ((x : Z4) - u) ≤ L → (1 - η / 8) ^ 2 * f x ≤ (hh K Q univ (wF (fun v : V => (v : Z4)) L (fun y : V => omw a y) u) x).toReal
      ∧ (hh K Q univ (wF (fun v : V => (v : Z4)) L (fun y : V => omw a y) u) x).toReal ≤ (1 + η / 8) * f x := fun x hx => by
    have s := split x
    have n := nr x hx
    have h := h2 x (near (by omega))
    have p : 0 ≤ (hh K Q univ (wN (fun v : V => (v : Z4)) L (fun y : V => omw a y) u) x).toReal := ENNReal.toReal_nonneg
    refine ⟨?_, by linarith [h.2]⟩
    have := mul_le_mul_of_nonneg_left h.1 (by linarith : (0 : ℝ) ≤ 1 - η / 8)
    nlinarith
  refine ⟨fun z hz => ?_, ⟨J0, C0, c0, η0.le, η1, fun x y hx hy => ?_, C1, C2⟩, fun x v hx hv => ?_, ?_⟩
  · have m : z + u ∈ zb (N + L) := mem_zb.2 (near (r := L) (by rw [add_sub_cancel_right]; omega))
    exact ⟨⟨z + u, hbox m⟩, add_sub_cancel_right _ _⟩
  · rw [sub_sub_sub_cancel_right]
    refine h1 x y (near (by omega)) (near (by omega)) ?_
    have := nrm_sub_le ((x : Z4) - u) ((y : Z4) - u)
    rw [sub_sub_sub_cancel_right] at this; omega
  · obtain ⟨a1, a2⟩ := far x hx
    obtain ⟨b1, b2⟩ := far v hv
    have r1 := h4 x v (by omega) (by omega)
    have r2 := h4 v x (by omega) (by omega)
    have fx := f0 x (near (r := L) (by omega))
    have fv := f0 v (near (r := L) (by omega))
    set A := (hh K Q univ (wF (fun v : V => (v : Z4)) L (fun y : V => omw a y) u) x).toReal
    set B := (hh K Q univ (wF (fun v : V => (v : Z4)) L (fun y : V => omw a y) u) v).toReal
    have q : 0 < 1 - η / 8 := by linarith
    have B0 : 0 < B := lt_of_lt_of_le (by positivity) b1
    have e1 : (1 + η / 8) * (1 + η / 8) ≤ (1 + η) * (1 - η / 8) ^ 2 := by nlinarith [sq_nonneg η, mul_nonneg η0.le (sq_nonneg η)]
    have e2 : (1 - η) * ((1 + η / 8) * (1 + η / 8)) ≤ (1 - η / 8) ^ 2 := by nlinarith [sq_nonneg η, mul_nonneg η0.le (sq_nonneg η)]
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ B0, div_le_iff₀ B0]
    constructor
    · -- lower bound
      have c1 : B ≤ (1 + η / 8) * ((1 + η / 8) * f x) := b2.trans (mul_le_mul_of_nonneg_left r2 (by linarith))
      have c2 := mul_le_mul_of_nonneg_left c1 (by linarith : (0 : ℝ) ≤ 1 - η)
      have c3 := mul_le_mul_of_nonneg_right e2 fx.le
      linarith
    · have c1 : A ≤ (1 + η / 8) * ((1 + η / 8) * f v) := a2.trans (mul_le_mul_of_nonneg_left r1 (by linarith))
      have c2 := mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ 1 + η)
      have c3 := mul_le_mul_of_nonneg_right e1 fv.le
      linarith
  · have n := nr u (by rw [sub_self, nrm_zero]; omega)
    have p : 0 ≤ hV K Q a u := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal (hh_top (K := K) (Q := Q) _ u), ← ENNReal.ofReal_toReal (hh_top (K := K) (Q := Q) (fun y : V => omw a y) u), ← ENNReal.ofReal_mul η0.le]
    refine ENNReal.ofReal_le_ofReal (n.trans ?_)
    change _ ≤ η * hV K Q a u
    nlinarith

lemma Om_nn (ha : 0 < a) (h1 : a ≤ 1) {u v : Z4} (h : v = u ∨ nn u v) : Om a v ≤ 3 * Om a u := by
  rcases h with rfl | ⟨i, e, rfl⟩
  · linarith [Om_pos a v]
  · unfold Om
    set s := ∑ l, (u l : ℝ) ^ 2 with hs
    set ε : ℤ := if e then 1 else -1 with hε
    have ε2 : (ε : ℝ) ^ 2 = 1 := by rw [hε]; split_ifs <;> norm_num
    have t : ∑ l, (Function.update u i (u i + ε) l : ℝ) ^ 2 = s - (u i : ℝ) ^ 2 + ((u i : ℝ) + ε) ^ 2 := by
      rw [hs, ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun l => (u l : ℝ) ^ 2) (mem_univ i), Function.update_self]
      have : ∑ l ∈ univ.erase i, ((Function.update u i (u i + ε) l : ℤ) : ℝ) ^ 2 = ∑ l ∈ univ.erase i, (u l : ℝ) ^ 2 :=
        sum_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
      rw [this]; push_cast; ring
    have b1 : (u i : ℝ) ^ 2 ≤ s := single_le_sum (f := fun l => (u l : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have b2 : s ≤ 2 * (s - (u i : ℝ) ^ 2 + ((u i : ℝ) + ε) ^ 2) + 2 := by nlinarith [sq_nonneg ((u i : ℝ) + 2 * ε)]
    rw [t]
    set r := s - (u i : ℝ) ^ 2 + ((u i : ℝ) + ε) ^ 2
    have r0 : 0 ≤ r := by have := sq_nonneg ((u i : ℝ) + ε); linarith
    have s0 : 0 ≤ s := (sq_nonneg _).trans b1
    have a2 : 0 ≤ a ^ 2 := by positivity
    have a3 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le h1
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left b2 a2, mul_nonneg a2 r0]

/-- Sums of `Ω⁴`, `Ω⁶`, `Ω⁸`. -/
lemma Om_pows (a : ℝ) (x : Z4) : Om a x ^ 4 ≤ 2 * Om a x ^ 3 ∧ Om a x ^ 6 ≤ 8 * Om a x ^ 3 ∧ Om a x ^ 8 ≤ 32 * Om a x ^ 3 := by
  have p := Om_pos a x
  have t := Om_two a x
  have q : 0 ≤ Om a x ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right t q; nlinarith
  · have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le t 3) q; nlinarith
  · have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le t 5) q; nlinarith

set_option maxHeartbeats 1000000 in
/-- **The tree bound with the response at most `T Ω`.** The first factor is `a¹² J²`, which is the scaling of `W`. -/
theorem tree_R (ha : 0 < a) (h1 : a ≤ 1) (J0 : 0 < J) {C E T : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hT : 0 ≤ T) (U : Finset V)
    (hR : ∀ x : V, a ^ 2 * J * hV K Q a x ≤ T * Om a (x : Z4))
    (tree : W4 K Q (fun y : V => omw a y) ≤ ENNReal.ofReal C * ((J : ℝ≥0∞) ^ 2 * ∑ u ∈ Uᶜ, Rb K Q (fun v : V => (v : Z4)) (fun y : V => omw a y) u ^ 4
        + ENNReal.ofReal E * ((J : ℝ≥0∞) ^ 2 * ∑ u ∈ U, Rb K Q (fun v : V => (v : Z4)) (fun y : V => omw a y) u ^ 4)
        + J * ∑ x : V, ((omw a x : ℝ≥0) : ℝ≥0∞) * Rb K Q (fun v : V => (v : Z4)) (fun y : V => omw a y) x ^ 3
        + ∑ x : V, ((omw a x : ℝ≥0) : ℝ≥0∞) ^ 2 * hh K Q univ (fun y : V => omw a y) x ^ 2)) :
    ENNReal.ofReal (a ^ 12 * J ^ 2) * W4 K Q (fun y : V => omw a y)
      ≤ ENNReal.ofReal (C * (81 * T ^ 4 * (a ^ 4 * ∑ u ∈ Uᶜ, Om a (u : Z4) ^ 4 + E * 80000) + 8640000 * a ^ 2 * T ^ 3 + 1280000 * a ^ 4 * T ^ 2)) := by
  classical
  have J0' : (0 : ℝ) < J := J0
  have Jc : (J : ℝ≥0∞) = ENNReal.ofReal J := (ENNReal.ofReal_coe_nnreal).symm
  set t := T / (a ^ 2 * J) with ht
  have t0 : 0 ≤ t := by positivity
  have tT : a ^ 2 * J * t = T := by rw [ht]; field_simp
  have O0 := fun x : Z4 => (Om_pos a x).le
  have H : ∀ x : V, hh K Q univ (fun y : V => omw a y) x ≤ ENNReal.ofReal (t * Om a (x : Z4)) := fun x => by
    rw [← ENNReal.ofReal_toReal (hh_top (K := K) (Q := Q) (fun y : V => omw a y) x)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hR x
    change hV K Q a x ≤ t * Om a (x : Z4)
    rw [ht, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have RB : ∀ u : V, Rb K Q (fun v : V => (v : Z4)) (fun y : V => omw a y) u ≤ ENNReal.ofReal (3 * t * Om a (u : Z4)) := fun u => by
    unfold Rb
    refine Finset.sup_le fun v _ => ?_
    split_ifs with k
    · refine (H v).trans (ENNReal.ofReal_le_ofReal ?_)
      have := Om_nn ha h1 (u := (u : Z4)) (v := (v : Z4)) (k.imp (fun e => congrArg Subtype.val e) id)
      nlinarith [mul_le_mul_of_nonneg_left this t0]
    · exact zero_le
  have S4 : ∀ s : Finset V, ∑ u ∈ s, Rb K Q (fun v : V => (v : Z4)) (fun y : V => omw a y) u ^ 4 ≤ ENNReal.ofReal (81 * t ^ 4 * ∑ u ∈ s, Om a (u : Z4) ^ 4) := fun s => by
    rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun u _ => by have := O0 u; positivity]
    refine sum_le_sum fun u _ => (pow_le_pow_left (RB u) 4).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by have := O0 u; positivity)]; congr 1; ring
  have S3 : ∑ x : V, ((omw a x : ℝ≥0) : ℝ≥0∞) * Rb K Q (fun v : V => (v : Z4)) (fun y : V => omw a y) x ^ 3 ≤ ENNReal.ofReal (27 * t ^ 3 * ∑ x : V, Om a (x : Z4) ^ 6) := by
    rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun u _ => by have := O0 u; positivity]
    refine sum_le_sum fun u _ => (mul_le_mul_right (pow_le_pow_left (RB u) 3) _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by have := O0 u; positivity), omw_enn, ← ENNReal.ofReal_mul (by have := O0 u; positivity)]; congr 1; ring
  have S2 : ∑ x : V, ((omw a x : ℝ≥0) : ℝ≥0∞) ^ 2 * hh K Q univ (fun y : V => omw a y) x ^ 2 ≤ ENNReal.ofReal (t ^ 2 * ∑ x : V, Om a (x : Z4) ^ 8) := by
    rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun u _ => by have := O0 u; positivity]
    refine sum_le_sum fun u _ => (mul_le_mul_right (pow_le_pow_left (H u) 2) _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by have := O0 u; positivity), omw_enn, ← ENNReal.ofReal_pow (by have := O0 u; positivity), ← ENNReal.ofReal_mul (by have := O0 u; positivity)]
    congr 1; ring
  -- sums of powers
  have base : ∀ s : Finset V, a ^ 4 * ∑ x ∈ s, Om a (x : Z4) ^ 3 ≤ 40000 := fun s => by
    have := sum_Om ha h1 (s.map (Function.Embedding.subtype _))
    rwa [sum_map] at this
  have P4 : a ^ 4 * ∑ u ∈ U, Om a (u : Z4) ^ 4 ≤ 80000 := by
    have := mul_le_mul_of_nonneg_left (sum_le_sum fun (u : V) (_ : u ∈ U) => (Om_pows a (u : Z4)).1) (by positivity : 0 ≤ a ^ 4)
    rw [← mul_sum] at this; linarith [base U]
  have P6 : a ^ 4 * ∑ u : V, Om a (u : Z4) ^ 6 ≤ 320000 := by
    have := mul_le_mul_of_nonneg_left (sum_le_sum fun (u : V) (_ : u ∈ univ) => (Om_pows a (u : Z4)).2.1) (by positivity : 0 ≤ a ^ 4)
    rw [← mul_sum] at this; linarith [base univ]
  have P8 : a ^ 4 * ∑ u : V, Om a (u : Z4) ^ 8 ≤ 1280000 := by
    have := mul_le_mul_of_nonneg_left (sum_le_sum fun (u : V) (_ : u ∈ univ) => (Om_pows a (u : Z4)).2.2) (by positivity : 0 ≤ a ^ 4)
    rw [← mul_sum] at this; linarith [base univ]
  have n1 : ∀ s : Finset V, 0 ≤ ∑ u ∈ s, Om a (u : Z4) ^ 4 := fun s => sum_nonneg fun u _ => pow_nonneg (O0 u) _
  have n2 : 0 ≤ ∑ u : V, Om a (u : Z4) ^ 6 := sum_nonneg fun u _ => pow_nonneg (O0 u) _
  have n3 : 0 ≤ ∑ u : V, Om a (u : Z4) ^ 8 := sum_nonneg fun u _ => pow_nonneg (O0 u) _
  set A := ∑ u ∈ Uᶜ, Om a (u : Z4) ^ 4
  set B := ∑ u ∈ U, Om a (u : Z4) ^ 4
  have A0 : 0 ≤ A := n1 _
  have B0 : 0 ≤ B := n1 _
  have key : W4 K Q (fun y : V => omw a y) ≤ ENNReal.ofReal (C * (J ^ 2 * (81 * t ^ 4 * A) + E * (J ^ 2 * (81 * t ^ 4 * B))
      + J * (27 * t ^ 3 * ∑ x : V, Om a (x : Z4) ^ 6) + t ^ 2 * ∑ x : V, Om a (x : Z4) ^ 8)) := by
    refine tree.trans ?_
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := (J : ℝ) ^ 2) (by positivity), ENNReal.ofReal_mul hE,
      ENNReal.ofReal_mul (p := (J : ℝ) ^ 2) (by positivity), ENNReal.ofReal_mul J0'.le, ENNReal.ofReal_pow J0'.le, ← Jc]
    exact mul_le_mul_right (add_le_add (add_le_add (add_le_add (mul_le_mul_right (S4 _) _) (mul_le_mul_right (mul_le_mul_right (S4 _) _) _)) (mul_le_mul_right S3 _)) S2) _
  refine (mul_le_mul_right key _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : a ^ 12 * (J : ℝ) ^ 2 * (C * (J ^ 2 * (81 * t ^ 4 * A) + E * (J ^ 2 * (81 * t ^ 4 * B)) + J * (27 * t ^ 3 * ∑ x : V, Om a (x : Z4) ^ 6) + t ^ 2 * ∑ x : V, Om a (x : Z4) ^ 8))
      = C * (81 * (a ^ 2 * J * t) ^ 4 * (a ^ 4 * A + E * (a ^ 4 * B)) + 27 * a ^ 2 * (a ^ 2 * J * t) ^ 3 * (a ^ 4 * ∑ x : V, Om a (x : Z4) ^ 6)
        + a ^ 4 * (a ^ 2 * J * t) ^ 2 * (a ^ 4 * ∑ x : V, Om a (x : Z4) ^ 8)) := by ring
  rw [e, tT]
  refine mul_le_mul_of_nonneg_left ?_ hC
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left P4 hE)) (by positivity)) ?_) ?_
  · calc _ ≤ 27 * a ^ 2 * T ^ 3 * 320000 := mul_le_mul_of_nonneg_left P6 (by positivity)
      _ = _ := by ring
  · calc _ ≤ a ^ 4 * T ^ 2 * 1280000 := mul_le_mul_of_nonneg_left P8 (by positivity)
      _ = _ := by ring

end DSTriviality.Current
