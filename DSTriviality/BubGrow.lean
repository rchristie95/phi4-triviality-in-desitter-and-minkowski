import DSTriviality.ManyReg

/-!
# The growth of the bubble (C6)

`grow_unif`: `B_{ℓ'} ≤ (1 + c log(ℓ'/ℓ)/log ℓ) B_ℓ` for `2 ≤ ℓ ≤ ℓ'` (Aizenman and Duminil-Copin, Lemma 6.3, with constants that do not depend on the function `G`).  Between `ℓ` and `ℓ'` the
bubble grows by at most `C X² log(ℓ'/ℓ)` with `X = χ_ℓ/ℓ²`, and every regular scale below `ℓ` contributes at least `c X²` to `B_ℓ`.
-/

open Finset

namespace DSTriviality.Flat

open Current

variable {G : Z4 → ℝ}

/-- The number of sites at distance `n + 1`. -/
lemma shell_card (n : ℕ) : (#(zb (n + 1) \ zb n) : ℝ) ≤ 216 * (n + 1) ^ 3 := by
  rw [card_sdiff_of_subset (zb_sub (Nat.le_succ n)), zb_card, zb_card, Nat.cast_sub (Nat.pow_le_pow_left (by omega) 4)]
  push_cast
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e : 216 * ((n : ℝ) + 1) ^ 3 - ((2 * (n + 1) + 1) ^ 4 - (2 * n + 1) ^ 4) = 152 * n ^ 3 + 456 * n ^ 2 + 440 * n + 136 := by ring
  have : 0 ≤ 152 * (n : ℝ) ^ 3 + 456 * n ^ 2 + 440 * n + 136 := by positivity
  linarith

/-- The upper bound. -/
lemma bub_up (nn : ∀ x, 0 ≤ G x) (m4 : Mono4 G) {c₄ : ℝ} (h4 : 1 ≤ c₄) (sl : Slide G c₄) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    bub G (ℓ + n) ≤ bub G ℓ + 216 * (256 * c₄ * (chiB G ℓ / ℓ ^ 2)) ^ 2 * Real.log ((ℓ + n : ℕ) / ℓ) * 2 := by
  set X := chiB G ℓ / (ℓ : ℝ) ^ 2 with hX
  have ℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have X0 : 0 ≤ X := div_nonneg (chiB_nonneg nn _) (by positivity)
  induction n with
  | zero => simp [div_self ℓ0.ne']
  | succ n ih =>
    set r := ℓ + n with hr
    have r1 : 1 ≤ r := by omega
    have r0 : (1 : ℝ) ≤ r := by exact_mod_cast r1
    have pt : ∀ v ∈ zb (r + 1) \ zb r, G v ^ 2 ≤ (256 * c₄ * X / (r + 1) ^ 2) ^ 2 := fun v hv => by
      have vr : nrm v = r + 1 := by
        have a := mem_sdiff.1 hv; rw [mem_zb, mem_zb] at a; omega
      refine pow_le_pow_left₀ (nn v) ?_ 2
      have a := chi_ge m4 (v := v) (r := (r + 1) / 4) (by rw [vr]; exact Nat.mul_div_le _ _)
      have b := chiB_mono nn (Nat.div_le_self (r + 1) 4)
      have c := sl ℓ (r + 1) hℓ (by omega)
      rw [div_le_iff₀ (by positivity), ← hX] at c
      have d : ((r : ℝ) + 1) / 4 ≤ 2 * ((r + 1) / 4 : ℕ) + 1 := by
        have : r + 1 ≤ 4 * (2 * ((r + 1) / 4) + 1) := by omega
        have : ((r + 1 : ℕ) : ℝ) ≤ ((4 * (2 * ((r + 1) / 4) + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this ⊢; linarith
      have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) d 4) (nn v)
      rw [le_div_iff₀ (by positivity)]
      push_cast at c
      have f : ((r : ℝ) + 1) ^ 2 * (G v * (r + 1) ^ 2) ≤ (r + 1) ^ 2 * (256 * c₄ * X) := by
        calc _ = 256 * (((r : ℝ) + 1) / 4) ^ 4 * G v := by ring
          _ ≤ 256 * (c₄ * X * (r + 1) ^ 2) := by linarith
          _ = _ := by ring
      exact le_of_mul_le_mul_left f (by positivity)
    have st : bub G (r + 1) ≤ bub G r + 216 * (256 * c₄ * X) ^ 2 * (1 / (r + 1)) := by
      unfold bub
      rw [← sum_sdiff (zb_sub (Nat.le_succ r)), add_comm]
      refine add_le_add le_rfl ((sum_le_card_nsmul _ _ _ pt).trans ?_)
      rw [nsmul_eq_mul]
      calc _ ≤ 216 * ((r : ℝ) + 1) ^ 3 * (256 * c₄ * X / (r + 1) ^ 2) ^ 2 := mul_le_mul_of_nonneg_right (shell_card r) (by positivity)
        _ = _ := by field_simp
    have lg : 1 / ((r : ℝ) + 1) ≤ (Real.log ((r + 1 : ℕ) / ℓ) - Real.log (r / ℓ)) * 2 := by
      push_cast
      rw [← Real.log_div (by positivity) (by positivity)]
      have : ((r : ℝ) + 1) / ℓ / (r / ℓ) = (r + 1) / r := by field_simp
      rw [this]
      have := Real.one_sub_inv_le_log_of_pos (x := ((r : ℝ) + 1) / r) (by positivity)
      have e : 1 - (((r : ℝ) + 1) / r)⁻¹ = 1 / (r + 1) := by field_simp; ring
      rw [e] at this
      have : 0 ≤ 1 / ((r : ℝ) + 1) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ 216 * (256 * c₄ * X) ^ 2)
    rw [← add_assoc]
    linarith

/-- The lower bound. -/
lemma bub_low (nn : ∀ x, 0 ≤ G x) {c₄ : ℝ} (h4 : 1 ≤ c₄) (sl : Slide G c₄) {P c₀ : ℝ} (hc : 0 < c₀) {ℓ : ℕ} (s : Finset ℕ)
    (hs : ∀ k ∈ s, 2 * 2 ^ k ≤ ℓ ∧ Reg G P c₀ k) : #s * (c₀ * (chiB G ℓ / ℓ ^ 2) / (25 * c₄)) ^ 2 ≤ bub G ℓ := by
  classical
  set X := chiB G ℓ / (ℓ : ℝ) ^ 2 with hX
  have one : ∀ k ∈ s, (c₀ * X / (25 * c₄)) ^ 2 ≤ ∑ v ∈ zb (2 * 2 ^ k) \ zb (2 ^ k), G v ^ 2 := fun k hk => by
    obtain ⟨h1, h2⟩ := hs k hk
    set m := 2 ^ k with hm
    have m1 : 1 ≤ m := Nat.one_le_two_pow
    have m0 : (1 : ℝ) ≤ m := by exact_mod_cast m1
    have ℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    have a := h2.P4
    rw [← hm] at a
    have d : c₀ * chiB G m ≤ ∑ v ∈ zb (2 * m) \ zb m, G v := by
      have : ∑ v ∈ zb (2 * m) \ zb m, G v = chiB G (2 * m) - chiB G m := by
        unfold chiB; rw [← sum_sdiff (zb_sub (by omega : m ≤ 2 * m)), add_sub_cancel_right]
      rw [this]; linarith
    have cs := sq_sum_le_card_mul_sum_sq (s := zb (2 * m) \ zb m) (f := G)
    have cd : (#(zb (2 * m) \ zb m) : ℝ) ≤ (5 * m) ^ 4 := by
      have : #(zb (2 * m) \ zb m) ≤ (5 * m) ^ 4 := (card_le_card sdiff_subset).trans (by rw [zb_card]; exact Nat.pow_le_pow_left (by omega) 4)
      exact_mod_cast this
    have sld := sl m ℓ m1 (by omega)
    rw [← hX] at sld
    have x0 := chiB_nonneg nn m
    have X0 : 0 ≤ X := div_nonneg (chiB_nonneg nn _) (by positivity)
    have q : c₀ * X / (25 * c₄) ≤ c₀ * chiB G m / (5 * m) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc c₀ * X ≤ c₀ * (c₄ * (chiB G m / m ^ 2)) := by gcongr
        _ = _ := by field_simp; norm_num
    calc _ ≤ (c₀ * chiB G m / (5 * m) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) q 2
      _ = (c₀ * chiB G m) ^ 2 / (5 * m) ^ 4 := by rw [div_pow, ← pow_mul]
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        refine (pow_le_pow_left₀ (by positivity) d 2).trans (cs.trans ?_)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left cd (sum_nonneg fun _ _ => sq_nonneg _)
  have dj : (s : Set ℕ).PairwiseDisjoint fun k => zb (2 * 2 ^ k) \ zb (2 ^ k) := by
    have : ∀ i j : ℕ, i < j → Disjoint (zb (2 * 2 ^ i) \ zb (2 ^ i)) (zb (2 * 2 ^ j) \ zb (2 ^ j)) := fun i j h => disjoint_left.2 fun v a b => by
      have a := (mem_sdiff.1 a).1
      have b := (mem_sdiff.1 b).2
      refine b (zb_sub ?_ a)
      calc 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right two_pos h
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact this i j h
    · exact (this j i h).symm
  calc _ = ∑ _k ∈ s, (c₀ * X / (25 * c₄)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ s, ∑ v ∈ zb (2 * 2 ^ k) \ zb (2 ^ k), G v ^ 2 := sum_le_sum one
    _ = ∑ v ∈ s.biUnion fun k => zb (2 * 2 ^ k) \ zb (2 ^ k), G v ^ 2 := (sum_biUnion dj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun v hv => by
        obtain ⟨k, hk, hv⟩ := mem_biUnion.1 hv
        exact zb_sub (hs k hk).1 (mem_sdiff.1 hv).1) fun _ _ _ => sq_nonneg _

/-- **(C6)**, with a constant that depends only on those in the hypotheses. -/
theorem grow_unif {c₄ : ℝ} (h4 : 1 ≤ c₄) {P c₀ c₅ : ℝ} (hc : 0 < c₀) (h5 : 0 < c₅) : ∃ c₆, 0 ≤ c₆ ∧
    ∀ {G : Z4 → ℝ}, (∀ x, 0 ≤ G x) → (∀ v, G v ≤ G 0) → Mono4 G → Slide G c₄ → Many G P c₀ c₅ → Grow G c₆ := by
  set Q : ℝ := (516 : ℝ) ^ 4 with hQd
  have Q0 : 0 < Q := by positivity
  set d := (c₀ / (25 * c₄)) ^ 2 with hd
  have d0 : 0 < d := by have : 0 < c₄ := zero_lt_one.trans_le h4
                        positivity
  set δ := min (c₅ / 4 * d) (1 / (8 * Q ^ 2)) with hδd
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨2 * 216 * (256 * c₄) ^ 2 / δ, by positivity, ?_⟩
  intro G nn h0 m4 sl C5
  have hQ : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ < 256 → chiB G ℓ / (ℓ : ℝ) ^ 2 ≤ Q * G 0 := by
    refine fun ℓ h1 h2 => ?_
    have ℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
    refine (div_le_self (chiB_nonneg nn _) (one_le_pow₀ ℓ1)).trans ((sum_le_card_nsmul _ _ (G 0) fun v _ => h0 v).trans ?_)
    rw [zb_card, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nn 0)
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    exact_mod_cast (by omega : 2 * ℓ + 1 ≤ 516)
  -- `B_ℓ` is at least of order `X² log ℓ`
  have hδ : ∀ ℓ : ℕ, 2 ≤ ℓ → δ * Real.log ℓ * (chiB G ℓ / ℓ ^ 2) ^ 2 ≤ bub G ℓ := by
    refine fun ℓ hℓ => ?_
    have ℓ1 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have ℓ0 : (0 : ℝ) < ℓ := by linarith
    have l0 : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    by_cases big : 256 ≤ ℓ
    · obtain ⟨s, hs, hc'⟩ := C5 2 (ℓ / 2) le_rfl (by omega)
      have a := bub_low (ℓ := ℓ) nn h4 sl hc s fun k hk => ⟨by have := (hs k hk).2.1; omega, (hs k hk).2.2⟩
      have lg : 1 / 4 * Real.log ℓ ≤ Real.log (((ℓ / 2 : ℕ) : ℝ) / (2 : ℕ)) := by
        have b : (ℓ : ℝ) / 8 ≤ ((ℓ / 2 : ℕ) : ℝ) / (2 : ℕ) := by
          have : (ℓ : ℝ) ≤ 4 * ((ℓ / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 4 * (ℓ / 2))
          push_cast at this ⊢; linarith
        refine le_trans ?_ (Real.log_le_log (by positivity) b)
        rw [Real.log_div (by positivity) (by norm_num)]
        have l8 : Real.log 256 ≤ Real.log ℓ := Real.log_le_log (by norm_num) (by exact_mod_cast big)
        have e1 : Real.log 256 = 8 * Real.log 2 := by rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
        have e2 : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have cn : c₅ / 4 * Real.log ℓ ≤ #s := by
        refine le_trans ?_ hc'
        have := mul_le_mul_of_nonneg_left lg h5.le
        linarith
      calc _ ≤ c₅ / 4 * d * Real.log ℓ * (chiB G ℓ / ℓ ^ 2) ^ 2 := by gcongr; exact min_le_left _ _
        _ = c₅ / 4 * Real.log ℓ * (c₀ * (chiB G ℓ / ℓ ^ 2) / (25 * c₄)) ^ 2 := by rw [hd]; ring
        _ ≤ #s * (c₀ * (chiB G ℓ / ℓ ^ 2) / (25 * c₄)) ^ 2 := by gcongr
        _ ≤ _ := a
    · -- a small box
      have b : G 0 ^ 2 ≤ bub G ℓ := single_le_sum (f := fun v => G v ^ 2) (fun _ _ => sq_nonneg _) (mem_zb.2 (by rw [nrm_zero]; omega))
      have x := hQ ℓ hℓ (by omega)
      have X0 : 0 ≤ chiB G ℓ / (ℓ : ℝ) ^ 2 := div_nonneg (chiB_nonneg nn _) (by positivity)
      have lb : Real.log ℓ ≤ 8 := by
        have l8 : Real.log ℓ ≤ Real.log 256 := Real.log_le_log ℓ0 (by exact_mod_cast (by omega : ℓ ≤ 256))
        have e1 : Real.log 256 = 8 * Real.log 2 := by rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      calc _ ≤ 1 / (8 * Q ^ 2) * 8 * (Q * G 0) ^ 2 := by gcongr; exact min_le_right _ _
        _ = G 0 ^ 2 := by field_simp
        _ ≤ _ := b
  refine fun ℓ ℓ' h2 hℓ => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  have u := bub_up nn m4 h4 sl (by omega : 1 ≤ ℓ) n
  have ℓ1 : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2
  have l0 : 0 < Real.log ℓ := Real.log_pos (by linarith)
  have L0 : 0 ≤ Real.log (((ℓ + n : ℕ) : ℝ) / ℓ) := Real.log_nonneg (by
    rw [le_div_iff₀ (by linarith), one_mul]; exact_mod_cast hℓ)
  refine u.trans ?_
  have w := hδ ℓ h2
  set X := chiB G ℓ / (ℓ : ℝ) ^ 2
  set Lg := Real.log (((ℓ + n : ℕ) : ℝ) / ℓ)
  rw [add_mul, one_mul]
  refine add_le_add le_rfl ?_
  calc _ = 2 * 216 * (256 * c₄) ^ 2 / δ * (Lg / Real.log ℓ) * (δ * Real.log ℓ * X ^ 2) := by field_simp
    _ ≤ _ := by gcongr

end DSTriviality.Flat
