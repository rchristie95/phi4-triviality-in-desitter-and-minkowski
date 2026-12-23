import DSTriviality.SphereLimit
import Mathlib.Algebra.Order.Chebyshev

/-!
# The critical response, and the growth of the bubble (`lem:crit`)

`S₀ = a⁶ J ∑∑ Ω³ Ω³ G₀` is bounded, by (C1), and `J² B_L ≥ c S₀² log L` for `L a ≤ 1`, by (C3) and (C4).
-/

open Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Current

open Spin (Om Om_pos)

/-- (C3): monotonicity up to a factor 4 in the distance. -/
def Mono4 (G₀ : Z4 → ℝ) : Prop := ∀ v w, 4 * nrm v ≤ nrm w → G₀ w ≤ G₀ v

/-- (C4): the sliding-scale infrared bound. -/
def Slide (G₀ : Z4 → ℝ) (c₄ : ℝ) : Prop := ∀ ℓ ℓ' : ℕ, 1 ≤ ℓ → ℓ ≤ ℓ' → chiB G₀ ℓ' / (ℓ' : ℝ) ^ 2 ≤ c₄ * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2)

/-- `∑∑ Ω³ Ω³ G`. -/
noncomputable def SI (G : Z4 → Z4 → ℝ≥0∞) (a : ℝ) : ℝ≥0∞ := ∑' q : Z4 × Z4, (omw a q.1 : ℝ≥0∞) * omw a q.2 * G q.1 q.2

/-- The second moment `S = ∫∫ Ω³ Ω³ g` in physical units. -/
noncomputable def SP (J : ℝ≥0) (G : Z4 → Z4 → ℝ≥0∞) (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a ^ 6 * J) * SI G a

/-- The two-point function of the flat model as a kernel. -/
noncomputable def flat (G₀ : Z4 → ℝ) (x y : Z4) : ℝ≥0∞ := ENNReal.ofReal (G₀ (x - y))

variable {G₀ : Z4 → ℝ} {J : ℝ≥0} {a : ℝ}

lemma pair_fin (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 < G₀ v) {N : ℕ} {A₁ A₂ : ℝ} (_ : 0 ≤ A₁) (h3 : 0 ≤ A₂)
    (hn : a ^ 2 * (J * chiB G₀ N) ≤ A₁) (hf : ∀ v, N < nrm v → J * G₀ v ≤ A₂ * a ^ 2) (s : Finset (Z4 × Z4)) :
    a ^ 6 * J * ∑ q ∈ s, Om a q.1 ^ 3 * Om a q.2 ^ 3 * G₀ (q.1 - q.2) ≤ 320000 * A₁ + 1600000000 * A₂ := by
  classical
  have J0 : (0 : ℝ) ≤ J := J.2
  have O := fun x : Z4 => pow_pos (Om_pos a x) 3
  have O8 : ∀ x : Z4, Om a x ^ 3 ≤ 8 := fun x => (pow_le_pow_left₀ (Om_pos a x).le (Om_two a x) 3).trans_eq (by norm_num)
  set X := s.image Prod.fst with hX
  set Y := s.image Prod.snd with hY
  have sub : s ⊆ X ×ˢ Y := fun q hq => mem_product.2 ⟨mem_image_of_mem _ hq, mem_image_of_mem _ hq⟩
  have sX := sum_Om ha h1 X
  have sY := sum_Om ha h1 Y
  have row : ∀ x : Z4, J * ∑ y ∈ Y, Om a y ^ 3 * G₀ (x - y) ≤ 8 * (J * chiB G₀ N) + A₂ * a ^ 2 * ∑ y ∈ Y, Om a y ^ 3 := fun x => by
    have e : ∀ y ∈ Y, J * (Om a y ^ 3 * G₀ (x - y)) ≤ (if nrm (x - y) ≤ N then 8 * (J * G₀ (x - y)) else 0) + A₂ * a ^ 2 * Om a y ^ 3 := fun y _ => by
      have g := (G0 (x - y)).le
      split_ifs with k
      · have := mul_le_mul_of_nonneg_right (O8 y) (mul_nonneg J0 g)
        have : 0 ≤ A₂ * a ^ 2 * Om a y ^ 3 := mul_nonneg (by positivity) (O y).le
        linarith
      · have := mul_le_mul_of_nonneg_right (hf _ (not_le.1 k)) (O y).le
        linarith
    have c : ∑ y ∈ Y.filter (fun y => nrm (x - y) ≤ N), G₀ (x - y) ≤ chiB G₀ N := by
      rw [← sum_image (f := G₀) (g := fun y => x - y) fun _ _ _ _ h => sub_right_injective h]
      refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => (G0 v).le
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
      exact mem_zb.2 (mem_filter.1 hy).2
    rw [mul_sum]
    refine (sum_le_sum e).trans ?_
    rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum, ← mul_sum]
    have := mul_le_mul_of_nonneg_left c J0
    linarith
  have a6 : 0 ≤ a ^ 6 * J := by positivity
  calc _ ≤ a ^ 6 * J * ∑ x ∈ X, ∑ y ∈ Y, Om a x ^ 3 * Om a y ^ 3 * G₀ (x - y) := by
        rw [← sum_product (f := fun q : Z4 × Z4 => Om a q.1 ^ 3 * Om a q.2 ^ 3 * G₀ (q.1 - q.2))]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub fun q _ _ => mul_nonneg (mul_nonneg (O _).le (O _).le) (G0 _).le) a6
    _ = a ^ 6 * ∑ x ∈ X, Om a x ^ 3 * (J * ∑ y ∈ Y, Om a y ^ 3 * G₀ (x - y)) := by
        rw [mul_assoc, mul_sum X]; congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [mul_left_comm (Om a x ^ 3), mul_sum Y _ (Om a x ^ 3)]; congr 1
        exact sum_congr rfl fun y _ => by ring
    _ ≤ a ^ 6 * ∑ x ∈ X, Om a x ^ 3 * (8 * (J * chiB G₀ N) + A₂ * a ^ 2 * ∑ y ∈ Y, Om a y ^ 3) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (row x) (O x).le) (by positivity)
    _ = (a ^ 4 * ∑ x ∈ X, Om a x ^ 3) * (8 * (a ^ 2 * (J * chiB G₀ N)) + A₂ * (a ^ 4 * ∑ y ∈ Y, Om a y ^ 3)) := by rw [← sum_mul]; ring
    _ ≤ 40000 * (8 * A₁ + A₂ * 40000) := by
        have p : 0 ≤ a ^ 4 * ∑ y ∈ Y, Om a y ^ 3 := mul_nonneg (by positivity) (sum_nonneg fun y _ => (O y).le)
        have q : 0 ≤ chiB G₀ N := sum_nonneg fun v _ => (G0 v).le
        exact mul_le_mul sX (add_le_add (by linarith) (mul_le_mul_of_nonneg_left sY h3)) (by positivity) (by norm_num)
    _ = _ := by ring

lemma SP_flat_le (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 < G₀ v) {N : ℕ} {A₁ A₂ : ℝ} (h2 : 0 ≤ A₁) (h3 : 0 ≤ A₂)
    (hn : a ^ 2 * (J * chiB G₀ N) ≤ A₁) (hf : ∀ v, N < nrm v → J * G₀ v ≤ A₂ * a ^ 2) :
    SP J (flat G₀) a ≤ ENNReal.ofReal (320000 * A₁ + 1600000000 * A₂) := by
  have J0 : (0 : ℝ) ≤ J := J.2
  rw [SP, SI, ← ENNReal.tsum_mul_left, _root_.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (pair_fin ha h1 G0 h2 h3 hn hf s))
  have O := fun x : Z4 => (pow_pos (Om_pos a x) 3).le
  rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (O _) (O _)) (G0 _).le)]
  refine sum_congr rfl fun q _ => ?_
  rw [omw_enn, omw_enn, flat, ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ 6 * (J : ℝ)), ENNReal.ofReal_mul (mul_nonneg (O _) (O _)), ENNReal.ofReal_mul (O _)]

/-- The number of steps to distance about one. -/
lemma step_one (ha : 0 < a) (h1 : a ≤ 1) : 1 ≤ ⌈1 / a⌉₊ ∧ 1 / a ≤ ⌈1 / a⌉₊ ∧ a ^ 2 * (⌈1 / a⌉₊ : ℝ) ^ 2 ≤ 4 := by
  have h : 1 / a ≤ ⌈1 / a⌉₊ := Nat.le_ceil _
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), h, ?_⟩
  have h2 : (⌈1 / a⌉₊ : ℝ) < 1 / a + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : a * (⌈1 / a⌉₊ : ℝ) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left h2.le ha.le
    rw [mul_add, mul_one_div_cancel ha.ne'] at this; linarith
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (by norm_num)

lemma far_a (ha : 0 < a) {n : ℕ} (h : 1 / a ≤ (n : ℝ)) : 1 / (n : ℝ) ^ 2 ≤ a ^ 2 := by
  have p : 0 < 1 / a := by positivity
  have := one_div_le_one_div_of_le (pow_pos p 2) (pow_le_pow_left₀ p.le h 2)
  rwa [div_pow, one_pow, one_div_one_div] at this

/-- **`S₀ ≤ C`**, from (C1). -/
theorem S0_le {C₁ : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 < G₀ v) (C0 : 0 ≤ C₁)
    (C1 : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2) (C1' : J * G₀ 0 ≤ C₁) :
    SP J (flat G₀) a ≤ ENNReal.ofReal (2400000000 * C₁) := by
  obtain ⟨n1, n2, n3⟩ := step_one ha h1
  set N := ⌈1 / a⌉₊ with hN
  have e : ∀ v, J * G₀ v ≤ C₁ * (1 / (mx v : ℝ) ^ 2) := fun v => by
    by_cases h : v = 0
    · subst h
      have : mx 0 = 1 := by unfold mx; rw [nrm_zero]; rfl
      rw [this]; simpa using C1'
    · have : mx v = nrm v := max_eq_right (nrm_pos h)
      rw [this, mul_one_div]; exact C1 v h
  have near : J * chiB G₀ N ≤ C₁ * (625 * (N : ℝ) ^ 2) := by
    unfold chiB
    rw [mul_sum]
    refine (sum_le_sum fun v _ => e v).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv N n1) C0
  refine (SP_flat_le (N := N) (A₁ := 2500 * C₁) (A₂ := C₁) ha h1 G0 (by positivity) C0 ?_ fun v hv => ?_).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · calc a ^ 2 * (J * chiB G₀ N) ≤ a ^ 2 * (C₁ * (625 * (N : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left near (by positivity)
      _ = 625 * C₁ * (a ^ 2 * (N : ℝ) ^ 2) := by ring
      _ ≤ 625 * C₁ * 4 := mul_le_mul_of_nonneg_left n3 (by positivity)
      _ = _ := by ring
  · have v0 : v ≠ 0 := fun h => by rw [h, nrm_zero] at hv; omega
    refine (C1 v v0).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (far_a ha (n2.trans (by exact_mod_cast hv.le))) C0

/-- `S₀ ≤ C J χ_ℓ/ℓ²` for `ℓ a ≤ 1`, from (C3) and (C4). -/
theorem S0_le_chi {c₄ : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 < G₀ v) (h4 : 0 ≤ c₄) (C3 : Mono4 G₀) (C4 : Slide G₀ c₄)
    {ℓ : ℕ} (l1 : 1 ≤ ℓ) (l2 : ℓ * a ≤ 1) :
    SP J (flat G₀) a ≤ ENNReal.ofReal (500000000000 * c₄ * (J * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2))) := by
  obtain ⟨n1, n2, n3⟩ := step_one ha h1
  set N := ⌈1 / a⌉₊ with hN
  have J0 : (0 : ℝ) ≤ J := J.2
  have lN : ℓ ≤ N := by
    have : (ℓ : ℝ) ≤ N := ((le_div_iff₀ ha).2 l2).trans n2
    exact_mod_cast this
  have x0 : ∀ r, 0 ≤ chiB G₀ r := fun r => sum_nonneg fun v _ => (G0 v).le
  set σ := J * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2) with hσ
  have σ0 : 0 ≤ σ := mul_nonneg J0 (div_nonneg (x0 _) (by positivity))
  have ch : ∀ r : ℕ, ℓ ≤ r → J * chiB G₀ r ≤ c₄ * σ * (r : ℝ) ^ 2 := fun r hr => by
    have r0 : (0 : ℝ) < (r : ℝ) ^ 2 := by have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
                                          positivity
    have h := (div_le_iff₀ r0).1 (C4 ℓ r l1 hr)
    calc J * chiB G₀ r ≤ J * (c₄ * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2) * (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h J0
      _ = _ := by rw [hσ]; ring
  refine (SP_flat_le (N := N) (A₁ := 4 * (c₄ * σ)) (A₂ := 256 * (c₄ * σ)) ha h1 G0 (by positivity) (by positivity) ?_ fun v hv => ?_).trans
    (ENNReal.ofReal_le_ofReal (by have : 0 ≤ c₄ * σ := mul_nonneg h4 σ0
                                  linarith))
  · calc a ^ 2 * (J * chiB G₀ N) ≤ a ^ 2 * (c₄ * σ * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (ch N lN) (by positivity)
      _ = c₄ * σ * (a ^ 2 * (N : ℝ) ^ 2) := by ring
      _ ≤ c₄ * σ * 4 := mul_le_mul_of_nonneg_left n3 (by positivity)
      _ = _ := by ring
  · set n := nrm v with hn
    set m := n / 4 with hm
    have m4 : (n : ℝ) ≤ 4 * (2 * m + 1) := by exact_mod_cast (by omega : n ≤ 4 * (2 * m + 1))
    have npos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (2 * (m : ℝ) + 1) ^ 4 * G₀ v ≤ chiB G₀ n := by
      have h : (zb m).card • G₀ v ≤ chiB G₀ m := card_nsmul_le_sum _ _ _ fun w hw => C3 w v (by have := mem_zb.1 hw; omega)
      rw [zb_card, nsmul_eq_mul] at h
      push_cast at h
      exact h.trans (sum_le_sum_of_subset_of_nonneg (fun w hw => mem_zb.2 ((mem_zb.1 hw).trans (by omega))) fun w _ _ => (G0 w).le)
    have c2 : (n : ℝ) ^ 4 ≤ 256 * (2 * (m : ℝ) + 1) ^ 4 := (pow_le_pow_left₀ npos.le m4 4).trans_eq (by ring)
    have c3 : (n : ℝ) ^ 4 * (J * G₀ v) ≤ 256 * (c₄ * σ * (n : ℝ) ^ 2) := by
      calc _ ≤ 256 * (2 * (m : ℝ) + 1) ^ 4 * (J * G₀ v) := mul_le_mul_of_nonneg_right c2 (mul_nonneg J0 (G0 v).le)
        _ = 256 * (J * ((2 * (m : ℝ) + 1) ^ 4 * G₀ v)) := by ring
        _ ≤ 256 * (J * chiB G₀ n) := by have := mul_le_mul_of_nonneg_left c1 J0; linarith
        _ ≤ _ := by have := ch n (by omega); linarith
    have c4 : J * G₀ v ≤ 256 * (c₄ * σ) * (1 / (n : ℝ) ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)
      calc _ = (n : ℝ) ^ 4 * (J * G₀ v) := by ring
        _ ≤ _ := c3
        _ = _ := by ring
    exact c4.trans (mul_le_mul_of_nonneg_left (far_a ha (n2.trans (by exact_mod_cast hv.le))) (by positivity))

/-- The bubble grows if `J χ_ℓ/ℓ²` is bounded below for all `ℓ ≤ L`. -/
theorem bub_grow (G0 : ∀ v, 0 < G₀ v) {τ : ℝ} (hτ : 0 ≤ τ) {L : ℕ} (hL : 1 ≤ L) (h : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L → τ ≤ J * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2)) :
    τ ^ 2 * Real.log L ≤ 144 * (J ^ 2 * bub G₀ L) := by
  classical
  have J0 : (0 : ℝ) ≤ J := J.2
  set K := Nat.log 2 L with hK
  set s : ℕ → ℝ := fun k => J * (chiB G₀ (2 ^ k) / ((2 ^ k : ℕ) : ℝ) ^ 2) with hs
  have s1 : ∀ k ∈ range (K + 1), τ ≤ s k := fun k hk => h _ Nat.one_le_two_pow
    ((Nat.pow_le_pow_right (by norm_num) (by have := mem_range.1 hk; omega)).trans (Nat.pow_log_le_self 2 (by omega)))
  -- the shells
  set A : ℕ → Finset Z4 := fun k => if k = 0 then zb 1 else zb (2 ^ k) \ zb (2 ^ (k - 1)) with hA
  set q : ℕ → ℝ := fun k => J * (∑ v ∈ A k, G₀ v) / ((2 ^ k : ℕ) : ℝ) ^ 2 with hq
  have q0 : q 0 = s 0 := by simp [hq, hs, hA, chiB]
  have qs : ∀ k, q (k + 1) = s (k + 1) - s k / 4 := fun k => by
    have sub : zb (2 ^ k) ⊆ zb (2 ^ (k + 1)) := fun v hv => mem_zb.2 ((mem_zb.1 hv).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have e : ∑ v ∈ A (k + 1), G₀ v = chiB G₀ (2 ^ (k + 1)) - chiB G₀ (2 ^ k) := by
      simp only [hA, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [eq_sub_iff_add_eq]; exact sum_sdiff sub
    simp only [hq, hs, e]
    push_cast
    rw [pow_succ (2 : ℝ) k]
    field_simp
    ring
  have total : ∀ n, 3 / 4 * ∑ k ∈ range (n + 1), s k ≤ ∑ k ∈ range (n + 1), q k := fun n => by
    have sn : ∀ k, 0 ≤ s k := fun k => mul_nonneg J0 (div_nonneg (sum_nonneg fun v _ => (G0 v).le) (by positivity))
    have : ∑ k ∈ range (n + 1), q k = 3 / 4 * ∑ k ∈ range (n + 1), s k + s n / 4 := by
      induction n with
      | zero => rw [zero_add, sum_range_one, sum_range_one, q0]; ring
      | succ n ih => rw [sum_range_succ, ih, qs, sum_range_succ _ (n + 1)]; ring
    linarith [sn n]
  have tk : ∀ k : ℕ, 2 * 2 ^ k + 1 ≤ 3 * 2 ^ k := fun k => by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have sq : ∀ k, q k ^ 2 ≤ 81 * (J ^ 2 * ∑ v ∈ A k, G₀ v ^ 2) := fun k => by
    have c := sq_sum_le_card_mul_sum_sq (s := A k) (f := G₀)
    have sub : A k ⊆ zb (2 ^ k) := by
      simp only [hA]; split_ifs with hk
      · subst hk; simp
      · exact sdiff_subset
    have card : ((A k).card : ℝ) ≤ 81 * ((2 ^ k : ℕ) : ℝ) ^ 4 := by
      have h1 := card_le_card sub
      rw [zb_card] at h1
      have h2 : (2 * 2 ^ k + 1) ^ 4 ≤ (3 * 2 ^ k) ^ 4 := Nat.pow_le_pow_left (tk k) 4
      have h3 : (A k).card ≤ 81 * (2 ^ k) ^ 4 := (h1.trans h2).trans_eq (by ring)
      exact_mod_cast h3
    have t0 : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have b0 : 0 ≤ ∑ v ∈ A k, G₀ v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [hq]
    rw [div_pow, div_le_iff₀ (by positivity), mul_pow]
    calc _ ≤ (J : ℝ) ^ 2 * (81 * ((2 ^ k : ℕ) : ℝ) ^ 4 * ∑ v ∈ A k, G₀ v ^ 2) :=
          mul_le_mul_of_nonneg_left (c.trans (mul_le_mul_of_nonneg_right card b0)) (by positivity)
      _ = _ := by ring
  have shells : ∀ n, ∑ k ∈ range (n + 1), ∑ v ∈ A k, G₀ v ^ 2 = bub G₀ (2 ^ n) := fun n => by
    induction n with
    | zero => rw [zero_add, sum_range_one]; simp [hA, bub]
    | succ n ih =>
      have sub : zb (2 ^ n) ⊆ zb (2 ^ (n + 1)) := fun v hv => mem_zb.2 ((mem_zb.1 hv).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [sum_range_succ, ih]
      simp only [hA, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [add_comm]; exact sum_sdiff sub
  have m1 : ((K : ℝ) + 1) * τ ≤ ∑ k ∈ range (K + 1), s k := by
    have := card_nsmul_le_sum (range (K + 1)) s τ s1
    rw [card_range, nsmul_eq_mul] at this; push_cast at this; exact this
  have m2 : (∑ k ∈ range (K + 1), q k) ^ 2 ≤ ((K : ℝ) + 1) * (81 * (J ^ 2 * bub G₀ L)) := by
    have c := sq_sum_le_card_mul_sum_sq (s := range (K + 1)) (f := q)
    rw [card_range] at c; push_cast at c
    refine c.trans (mul_le_mul_of_nonneg_left ((sum_le_sum fun k _ => sq k).trans ?_) (by positivity))
    rw [← mul_sum, ← mul_sum, shells]
    have := bub_mono (G₀ := G₀) (Nat.pow_log_le_self 2 (by omega : L ≠ 0))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) (by norm_num)
  have k1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have m3 : (3 / 4 * (((K : ℝ) + 1) * τ)) ^ 2 ≤ ((K : ℝ) + 1) * (81 * (J ^ 2 * bub G₀ L)) :=
    (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left m1 (by norm_num)).trans (total K)) 2).trans m2
  have m4 : ((K : ℝ) + 1) * τ ^ 2 ≤ 144 * (J ^ 2 * bub G₀ L) := by
    refine le_of_mul_le_mul_left ?_ k1
    have e : (3 / 4 * (((K : ℝ) + 1) * τ)) ^ 2 = 9 / 16 * (((K : ℝ) + 1) * (((K : ℝ) + 1) * τ ^ 2)) := by ring
    rw [e] at m3
    linarith
  have lg : Real.log L ≤ (K : ℝ) + 1 := by
    have l1 : (L : ℝ) ≤ 2 ^ (K + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) L).le
    have l2 := Real.log_le_log (by exact_mod_cast hL) l1
    rw [Real.log_pow] at l2; push_cast at l2
    have : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    exact l2.trans (mul_le_of_le_one_right k1.le this)
  calc τ ^ 2 * Real.log L ≤ τ ^ 2 * ((K : ℝ) + 1) := mul_le_mul_of_nonneg_left lg (sq_nonneg _)
    _ ≤ _ := by linarith

/-- **The growth of the bubble**: `S₀² log L ≤ C J² B_L` for `L a ≤ 1`. -/
theorem S0_bub {c₄ : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 < G₀ v) (h4 : 0 < c₄) (C3 : Mono4 G₀) (C4 : Slide G₀ c₄)
    {L : ℕ} (l1 : 1 ≤ L) (l2 : L * a ≤ 1) :
    (SP J (flat G₀) a).toReal ^ 2 * Real.log L ≤ 144 * (500000000000 * c₄) ^ 2 * (J ^ 2 * bub G₀ L) := by
  set M := 500000000000 * c₄ with hM
  have M0 : 0 < M := by positivity
  have J0 : (0 : ℝ) ≤ J := J.2
  have g := bub_grow (J := J) G0 (τ := (SP J (flat G₀) a).toReal / M) (by positivity) l1 fun ℓ a1 a2 => by
    have p : 0 ≤ J * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2) := mul_nonneg J0 (div_nonneg (sum_nonneg fun v _ => (G0 v).le) (by positivity))
    have h := S0_le_chi (J := J) ha h1 G0 h4.le C3 C4 a1 ((mul_le_mul_of_nonneg_right (by exact_mod_cast a2) ha.le).trans l2)
    rw [div_le_iff₀ M0, mul_comm _ M]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at g
  linarith

end DSTriviality.Current
