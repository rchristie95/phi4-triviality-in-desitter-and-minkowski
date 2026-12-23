import DSTriviality.InterThm

/-!
# The scales `ℓ_k` and the counting of annuli

`ℓ_0 = 0` and `ℓ_{k+1} = min {ℓ : B_ℓ ≥ Δ B_{ℓ_k}}`; `T` is the largest `k` with `ℓ_k ≤ L/8`.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {G₀ : Z4 → ℝ}

/-- The scales of the section on intersections. -/
structure Scales (G₀ : Z4 → ℝ) (Δ : ℝ) (L : ℕ) (ℓ : ℕ → ℕ) (T : ℕ) : Prop where
  zero : ℓ 0 = 0
  next : ∀ k < T, IsLeast {r | Δ * bub G₀ (ℓ k) ≤ bub G₀ r} (ℓ (k + 1))
  le : ∀ k ≤ T, 8 * ℓ k ≤ L
  max : ∀ r, Δ * bub G₀ (ℓ T) ≤ bub G₀ r → L < 8 * r

lemma bub_zero : bub G₀ 0 = G₀ 0 ^ 2 := by
  have : zb 0 = {0} := by
    ext v
    rw [mem_zb, mem_singleton]
    refine ⟨fun h => ?_, fun h => by rw [h, nrm_zero]⟩
    by_contra k
    have := nrm_pos k; omega
  rw [bub, this, sum_singleton]

lemma bub_pos (h : G₀ 0 ≠ 0) (r : ℕ) : 0 < bub G₀ r :=
  (by rw [bub_zero]; positivity : 0 < bub G₀ 0).trans_le (bub_mono (Nat.zero_le r))

/-- The scales exist. -/
lemma scales_ex (h : G₀ 0 ≠ 0) {Δ : ℝ} (hΔ : 1 < Δ) (L : ℕ) : ∃ ℓ T, Scales G₀ Δ L ℓ T := by
  classical
  -- one step: as long as the next scale is at most `L / 8`
  have step : ∀ m : ℕ, (∃ ℓ T, Scales G₀ Δ L ℓ T) ∨ ∃ ℓ : ℕ → ℕ, ℓ 0 = 0 ∧ (∀ k < m, IsLeast {r | Δ * bub G₀ (ℓ k) ≤ bub G₀ r} (ℓ (k + 1))) ∧
      (∀ k ≤ m, 8 * ℓ k ≤ L) ∧ m ≤ ℓ m := by
    intro m
    induction m with
    | zero => exact Or.inr ⟨fun _ => 0, rfl, fun k hk => absurd hk (by omega), fun k _ => by simp, le_rfl⟩
    | succ m ih =>
      rcases ih with h' | ⟨ℓ, h0, h1, h2, h3⟩
      · exact Or.inl h'
      by_cases hr : ∃ r, Δ * bub G₀ (ℓ m) ≤ bub G₀ r ∧ 8 * r ≤ L
      · have hr' : ∃ r, Δ * bub G₀ (ℓ m) ≤ bub G₀ r := ⟨hr.choose, hr.choose_spec.1⟩
        have b := bub_pos h (ℓ m)
        have gt : ℓ m < Nat.find hr' := by
          by_contra k
          have := (Nat.find_spec hr').trans (bub_mono (not_lt.1 k))
          nlinarith
        refine Or.inr ⟨Function.update ℓ (m + 1) (Nat.find hr'), ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact h0
        · rw [Function.update_of_ne (by omega : k ≠ m + 1)]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with q | q
          · rw [Function.update_of_ne (by omega)]; exact h1 k q
          · subst q
            rw [Function.update_self]
            exact ⟨Nat.find_spec hr', fun r hr => Nat.find_min' hr' hr⟩
        · rcases Nat.le_succ_iff.1 hk with q | q
          · rw [Function.update_of_ne (by omega)]; exact h2 k q
          · rw [q, Function.update_self]
            have := Nat.find_min' hr' hr.choose_spec.1
            have := hr.choose_spec.2
            omega
        · rw [Function.update_self]; omega
      · push Not at hr
        exact Or.inl ⟨ℓ, m, h0, h1, h2, hr⟩
  rcases step (L + 1) with h' | ⟨ℓ, _, _, h2, h3⟩
  · exact h'
  · have := h2 (L + 1) le_rfl; omega

variable {Δ : ℝ} {L T : ℕ} {ℓ : ℕ → ℕ}

lemma Scales.lt (S : Scales G₀ Δ L ℓ T) (h : G₀ 0 ≠ 0) (hΔ : 1 < Δ) {k : ℕ} (hk : k < T) : ℓ k < ℓ (k + 1) := by
  have b := bub_pos h (ℓ k)
  by_contra q
  have := (S.next k hk).1.trans (bub_mono (not_lt.1 q))
  nlinarith

lemma Scales.mono (S : Scales G₀ Δ L ℓ T) (h : G₀ 0 ≠ 0) (hΔ : 1 < Δ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ T) : ℓ j ≤ ℓ k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (S.lt h hΔ (by omega)).le

/-- The first scale is at least 3. -/
lemma Scales.one (S : Scales G₀ Δ L ℓ T) {J C₁ : ℝ} (hJ : 0 < J) (h8 : 1 / 8 ≤ J * G₀ 0)
    (C1 : ∀ v, v ≠ 0 → 0 ≤ J * G₀ v ∧ J * G₀ v ≤ C₁) (hΔ : 1 + 625 * 64 * C₁ ^ 2 < Δ) (hT : 1 ≤ T) : 3 ≤ ℓ 1 := by
  by_contra k
  have g0 : 0 < G₀ 0 := pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 1 / 8).trans_le h8) hJ.le
  have h1 : Δ * bub G₀ 0 ≤ bub G₀ 2 := by
    have := (S.next 0 (by omega)).1
    rw [S.zero] at this
    exact le_trans this (bub_mono (by have k' : ¬ 3 ≤ ℓ (0 + 1) := k; omega))
  have h2 : bub G₀ 2 ≤ G₀ 0 ^ 2 + 625 * (C₁ / J) ^ 2 := by
    have m : (0 : Z4) ∈ zb 2 := mem_zb.2 (by rw [nrm_zero]; omega)
    rw [bub, ← add_sum_erase _ _ m]
    refine add_le_add le_rfl ((sum_le_card_nsmul _ _ ((C₁ / J) ^ 2) fun v hv => ?_).trans ?_)
    · obtain ⟨d1, d2⟩ := C1 v (mem_erase.1 hv).1
      refine pow_le_pow_left₀ (nonneg_of_mul_nonneg_right d1 hJ) ?_ 2
      rw [le_div_iff₀ hJ]; linarith
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := card_erase_le (s := zb 2) (a := (0 : Z4))
      rw [zb_card] at this
      exact_mod_cast this
  have h3 : (C₁ / J) ^ 2 ≤ 64 * C₁ ^ 2 * G₀ 0 ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : (1 / 8 : ℝ) ^ 2 ≤ (J * G₀ 0) ^ 2 := pow_le_pow_left₀ (by norm_num) h8 2
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 64 * C₁ ^ 2)
    calc C₁ ^ 2 = 64 * C₁ ^ 2 * (1 / 8) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  rw [bub_zero] at h1
  have g2 : (0 : ℝ) < G₀ 0 ^ 2 := by positivity
  have : Δ * G₀ 0 ^ 2 ≤ (1 + 625 * 64 * C₁ ^ 2) * G₀ 0 ^ 2 := by linarith
  exact absurd (le_of_mul_le_mul_right this g2) (not_le.2 hΔ)

/-- The scales grow like powers. -/
lemma Scales.pow (S : Scales G₀ Δ L ℓ T) (h : G₀ 0 ≠ 0) {c₆ : ℝ} (h6 : 0 ≤ c₆) (C6 : Grow G₀ c₆) (α : ℕ) (hΔ : 1 + c₆ * α < Δ)
    (h1 : 2 ≤ ℓ 1) {k : ℕ} (hk : 1 ≤ k) (hT : k < T) : ℓ k ^ α ≤ ℓ (k + 1) := by
  have hΔ1 : 1 < Δ := by have : 0 ≤ c₆ * α := by positivity
                         linarith
  by_contra q
  have l2 : 2 ≤ ℓ k := h1.trans (S.mono h hΔ1 hk hT.le)
  have := (S.next k hT).1.trans (C6.pow h6 α l2 (not_le.1 q).le)
  have b := bub_pos h (ℓ k)
  exact absurd (le_of_mul_le_mul_right this b) (not_le.2 (by linarith))

/-- `log ℓ_k ≥ α^{k-1} log 2`. -/
lemma Scales.log (S : Scales G₀ Δ L ℓ T) (h : G₀ 0 ≠ 0) {c₆ : ℝ} (h6 : 0 ≤ c₆) (C6 : Grow G₀ c₆) (α : ℕ) (hΔ : 1 + c₆ * α < Δ)
    (h1 : 2 ≤ ℓ 1) {k : ℕ} (hT : k + 1 ≤ T) : (α : ℝ) ^ k * Real.log 2 ≤ Real.log (ℓ (k + 1)) := by
  induction k with
  | zero => simpa using Real.log_le_log (by norm_num) (by exact_mod_cast h1 : (2 : ℝ) ≤ ℓ 1)
  | succ k ih =>
    have hΔ1 : 1 < Δ := by have : 0 ≤ c₆ * α := by positivity
                           linarith
    have g := S.pow h h6 C6 α hΔ h1 (k := k + 1) (by omega) (by omega)
    have l2 : 2 ≤ ℓ (k + 1) := h1.trans (S.mono h hΔ1 (by omega) (by omega))
    have l0 : (0 : ℝ) < ℓ (k + 1) := by exact_mod_cast (by omega : 0 < ℓ (k + 1))
    calc (α : ℝ) ^ (k + 1) * Real.log 2 = α * ((α : ℝ) ^ k * Real.log 2) := by ring
      _ ≤ α * Real.log (ℓ (k + 1)) := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      _ = Real.log ((ℓ (k + 1) : ℝ) ^ α) := by rw [Real.log_pow]
      _ ≤ _ := Real.log_le_log (by positivity) (by exact_mod_cast g)

/-- `T ≥ c log(B_L / B_0) - C`: the number of scales, in the form `B_L ≤ (A Δ)^{T+1} B_0`. -/
lemma Scales.count (S : Scales G₀ Δ L ℓ T) (h : G₀ 0 ≠ 0) {c₆ : ℝ} (h6 : 0 ≤ c₆) (C6 : Grow G₀ c₆) (hΔ1 : 1 < Δ)
    (h1 : 1 ≤ T → 3 ≤ ℓ 1) (hL : 32 ≤ L) : bub G₀ L ≤ ((1 + 8 * c₆) * Δ) ^ (T + 1) * bub G₀ 0 := by
  have c1 : 1 ≤ 1 + 8 * c₆ := by linarith
  -- one step back
  have back : ∀ r, 3 ≤ r → bub G₀ r ≤ (1 + 8 * c₆) * bub G₀ (r - 1) := fun r hr => by
    have e : r ≤ (r - 1) ^ 2 := by
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
      have : s + 3 - 1 = s + 2 := by omega
      rw [this]; nlinarith
    refine (C6.pow h6 2 (by omega) e).trans (mul_le_mul_of_nonneg_right ?_ (bub_nonneg _))
    push_cast; linarith
  have A0 : 0 < (1 + 8 * c₆) * Δ := by positivity
  have all : ∀ k ≤ T, bub G₀ (ℓ k) ≤ ((1 + 8 * c₆) * Δ) ^ k * bub G₀ 0 := by
    intro k
    induction k with
    | zero => intro _; rw [S.zero]; simp
    | succ k ih =>
      intro hk
      have l3 : 3 ≤ ℓ (k + 1) := (h1 (by omega)).trans (S.mono h hΔ1 (by omega) hk)
      have lt : bub G₀ (ℓ (k + 1) - 1) ≤ Δ * bub G₀ (ℓ k) := by
        by_contra q
        have := (S.next k (by omega)).2 (show ℓ (k + 1) - 1 ∈ {r | Δ * bub G₀ (ℓ k) ≤ bub G₀ r} from (not_le.1 q).le)
        omega
      calc _ ≤ (1 + 8 * c₆) * (Δ * bub G₀ (ℓ k)) := (back _ l3).trans (mul_le_mul_of_nonneg_left lt (by linarith))
        _ = (1 + 8 * c₆) * Δ * bub G₀ (ℓ k) := by ring
        _ ≤ (1 + 8 * c₆) * Δ * (((1 + 8 * c₆) * Δ) ^ k * bub G₀ 0) := mul_le_mul_of_nonneg_left (ih (by omega)) A0.le
        _ = _ := by ring
  have s4 : 4 ≤ L / 8 := by omega
  have e : L ≤ (L / 8) ^ 3 := by
    have : L ≤ 8 * (L / 8) + 7 := by omega
    generalize L / 8 = s at *
    have : 16 ≤ s ^ 2 := by nlinarith
    nlinarith [show s ^ 3 = s ^ 2 * s by ring]
  have last : bub G₀ (L / 8) ≤ Δ * bub G₀ (ℓ T) := by
    by_contra q
    have := S.max _ (not_le.1 q).le
    omega
  calc bub G₀ L ≤ (1 + 8 * c₆) * bub G₀ (L / 8) :=
        (C6.pow h6 3 (by omega) e).trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (bub_nonneg _))
    _ ≤ (1 + 8 * c₆) * (Δ * bub G₀ (ℓ T)) := mul_le_mul_of_nonneg_left last (by linarith)
    _ = (1 + 8 * c₆) * Δ * bub G₀ (ℓ T) := by ring
    _ ≤ (1 + 8 * c₆) * Δ * (((1 + 8 * c₆) * Δ) ^ T * bub G₀ 0) := mul_le_mul_of_nonneg_left (all T le_rfl) A0.le
    _ = _ := by ring

/-! ## Counting -/

open Classical in
/-- **The sum over the sets of annuli**, in the form of an exponential moment. -/
lemma count_le (s : Finset ℕ) (hit : ℕ → Prop) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {D : ℝ} (hD : ((s.filter hit).card : ℝ) < D) :
    (1 : ℝ) ≤ θ ^ (-D) * ∑ t ∈ s.powerset, (1 - θ) ^ t.card * θ ^ (s \ t).card * if ∀ k ∈ t, ¬ hit k then 1 else 0 := by
  have e : ∏ k ∈ s, ((1 - θ) * (if ¬ hit k then 1 else 0) + θ)
      = ∑ t ∈ s.powerset, (1 - θ) ^ t.card * θ ^ (s \ t).card * if ∀ k ∈ t, ¬ hit k then 1 else 0 := by
    rw [prod_add]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_mul_distrib, prod_const, prod_const, prod_ite_zero, prod_const_one]
    ring
  rw [← e]
  have e2 : ∏ k ∈ s, ((1 - θ) * (if ¬ hit k then 1 else 0) + θ) = θ ^ (s.filter hit).card := by
    rw [← prod_filter_mul_prod_filter_not s hit, prod_congr rfl (g := fun _ => θ), prod_const,
      prod_congr (s₁ := s.filter fun k => ¬ hit k) rfl (g := fun _ => (1 : ℝ)), prod_const_one, mul_one]
    · intro k hk; rw [ite_eq_left (mem_filter.1 hk).2]; ring
    · intro k hk; rw [ite_eq_right (not_not.2 (mem_filter.1 hk).2)]; ring
  rw [e2, ← Real.rpow_natCast, ← Real.rpow_add h0]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by linarith)

/-- The total weight in `count_le`. -/
lemma count_sum (s : Finset ℕ) (θ γ : ℝ) : ∑ t ∈ s.powerset, (1 - θ) ^ t.card * θ ^ (s \ t).card * γ ^ t.card = ((1 - θ) * γ + θ) ^ s.card := by
  rw [← prod_const, prod_add]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_const, prod_const, mul_pow]; ring

end DSTriviality.Current
