import DSTriviality.RegScale

/-!
# The number of regular scales (C5)

`many_unif`: between `a` and `B ≥ a³` there are at least `c log(B/a)` regular scales (Aizenman and Duminil-Copin, Theorem 5.12, with constants that do not depend on the function `G`).
-/

open Finset

namespace DSTriviality.Flat

open Current

variable {G : Z4 → ℝ}

open Classical in
/-- If a sequence grows by at most `E` per block, and by at most `D` in the blocks that are not good, then there are many good blocks. -/
lemma pigeon {f : ℕ → ℝ} (f0 : ∀ k, 0 ≤ f k) {A ρ : ℕ} {E D : ℝ} (hE : 1 ≤ E) (hD : 1 ≤ D) (good : ℕ → Prop) (h1 : ∀ k, f (k + ρ) ≤ E * f k)
    (h2 : ∀ k, ¬ good k → f (k + ρ) ≤ D * f k) (M : ℕ) :
    f (A + ρ * M) ≤ E ^ #{i ∈ range M | good (A + ρ * i)} * D ^ M * f A := by
  induction M with
  | zero => simp
  | succ M ih =>
    have E0 : 0 < E := by linarith
    have D0 : 0 < D := by linarith
    rw [mul_add, mul_one, ← add_assoc, range_add_one, filter_insert]
    split_ifs with g
    · rw [card_insert_of_notMem (by simp)]
      calc _ ≤ E * f (A + ρ * M) := h1 _
        _ ≤ E * (E ^ #{i ∈ range M | good (A + ρ * i)} * D ^ M * f A) := by gcongr
        _ ≤ E * (E ^ #{i ∈ range M | good (A + ρ * i)} * D ^ M * f A) * D := le_mul_of_one_le_right (by have := f0 A; positivity) hD
        _ = _ := by ring
    · calc _ ≤ D * f (A + ρ * M) := h2 _ g
        _ ≤ D * (E ^ #{i ∈ range M | good (A + ρ * i)} * D ^ M * f A) := by gcongr
        _ = _ := by ring

/-- **(C5)**, with constants that depend only on those in the hypotheses. -/
theorem many_unif {c₄ C₁ c₂ : ℝ} (h4 : 1 ≤ c₄) (C0 : 0 < C₁) (c0 : 0 < c₂) : ∃ P c₀ c₅ : ℝ, 0 ≤ P ∧ 0 < c₀ ∧ 0 < c₅ ∧
    ∀ {G : Z4 → ℝ} {J : ℝ}, Mon G → Mono4 G → Slide G c₄ → Bds G J C₁ c₂ → Many G P c₀ c₅ := by
  classical
  -- the constants
  set D : ℝ := 2 * (c₄ * 4 ^ 6) with hD
  have D1 : 1 ≤ D := by rw [hD]; linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, D ^ 4 ≤ 2 ^ ρ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D ^ 4) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  have ρ1 : 1 ≤ ρ := by
    by_contra h
    have : ρ = 0 := by omega
    rw [this, pow_zero] at hρ
    have : 1 < D ^ 4 := one_lt_pow₀ (by rw [hD]; linarith) (by norm_num)
    linarith
  set E : ℝ := c₄ * 4 ^ ρ with hE
  have E1 : 1 ≤ E := by
    have : (1 : ℝ) ≤ 4 ^ ρ := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h4 this
  set κ : ℝ := Real.logb 2 (c₄ * 81 * C₁ / (c₂ / 64)) with hκ
  set e := Real.logb 2 E with he
  have e0 : 0 < e := Real.logb_pos (by norm_num) (by
    have : (1 : ℝ) < 4 ^ ρ := one_lt_pow₀ (by norm_num) (by omega)
    rw [hE]; nlinarith)
  -- large and small scales
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (12 * (κ + ρ + 20))
  obtain ⟨P', c', hP', hc', small⟩ := small_reg C0 c0 (2 ^ K₀)
  set P₁ := 1024 * cA ρ ^ 2 + 128 * c₄ * cA ρ + 32
  have cA0 : 0 < cA ρ := by unfold cA; positivity
  have P1 : 0 ≤ P₁ := by have : 0 < c₄ := zero_lt_one.trans_le h4; positivity
  refine ⟨max P₁ P', min (1 / cA ρ) c', min (1 / (K₀ + 1)) (1 / (24 * e)), P1.trans (le_max_left _ _), lt_min (by positivity) hc', lt_min (by positivity) (by positivity), ?_⟩
  intro G J M m4 sl Bd
  have nn := M.nonneg
  have h0 : ∀ v, G v ≤ G 0 := fun v => M.mono _ _ fun i => by simp
  have pos : ∀ v, 0 < G v := fun v => by
    have g : ∀ v : Z4, v ≠ 0 → 0 < G v := fun v h => pos_of_mul_pos_right (lt_of_lt_of_le (by
      have : (0 : ℝ) < nrm v := by exact_mod_cast nrm_pos h
      positivity) (Bd.lo v h)) Bd.J0.le
    by_cases h : v = 0
    · subst h; exact (g (fun _ => 1) (fun h => by have := congrFun h 0; simp at this)).trans_le (h0 _)
    · exact g v h
  obtain ⟨J0, -, up, up0, lo⟩ := id Bd
  set f : ℕ → ℝ := fun k => chiB G (2 ^ k) with hf
  have f0 : ∀ k, 0 ≤ f k := fun k => chiB_nonneg nn _
  have f1 : ∀ k, 0 < f k := fun k => sum_pos (fun _ _ => pos _) ⟨0, mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)⟩
  have two : ∀ k, ((2 ^ k : ℕ) : ℝ) = 2 ^ k := fun k => by push_cast; rfl
  have slk : ∀ k j, f (k + j) ≤ c₄ * 4 ^ j * f k := fun k j => by
    have := sl (2 ^ k) (2 ^ (k + j)) Nat.one_le_two_pow (Nat.pow_le_pow_right two_pos (by omega))
    rw [div_le_iff₀ (by positivity), two, two] at this
    refine this.trans_eq ?_
    simp only [hf]
    rw [pow_add, mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul 2 2 j, ← pow_mul 2 j 2, mul_comm 2 j]
    field_simp
  set good : ℕ → Prop := fun k => chiB G (64 * 2 ^ k) + chiB G (2 ^ k) ≤ chiB G (2 ^ (k + ρ)) with hgood
  have bad : ∀ k, ¬ good k → f (k + ρ) ≤ D * f k := fun k h => by
    have h := not_le.1 h
    have e : 64 * 2 ^ k = 2 ^ (k + 6) := by rw [pow_add]; ring
    rw [e] at h
    have s := slk k 6
    have m := chiB_mono nn (Nat.pow_le_pow_right two_pos (by omega : k ≤ k + 6))
    simp only [hf] at s ⊢
    rw [hD]; linarith
  -- upper and lower bound for `f`
  have fu : ∀ k, J * f k ≤ c₄ * 81 * C₁ * 4 ^ k := fun k => by
    have a := slk 0 k
    rw [zero_add] at a
    have b : J * f 0 ≤ 81 * C₁ := by
      simp only [hf, pow_zero]
      unfold chiB
      rw [mul_sum]
      refine (sum_le_card_nsmul _ _ C₁ fun v _ => (mul_le_mul_of_nonneg_left (h0 v) J0.le).trans up0).trans ?_
      rw [zb_card, nsmul_eq_mul]; norm_num
    calc J * f k ≤ J * (c₄ * 4 ^ k * f 0) := by gcongr
      _ = c₄ * 4 ^ k * (J * f 0) := by ring
      _ ≤ c₄ * 4 ^ k * (81 * C₁) := by gcongr
      _ = _ := by ring
  have fl : ∀ k, c₂ / 64 * 2 ^ k ≤ J * f k := fun k => by
    have e : nrm (ek (k + 2)) = 4 * 2 ^ k := by rw [nrm_ek, pow_add]; ring
    have a := chi_ge m4 (v := ek (k + 2)) (r := 2 ^ k) e.ge
    have b := lo (ek (k + 2)) fun h => by rw [h, nrm_zero] at e; have := Nat.two_pow_pos k; omega
    rw [e] at b
    have p : (0 : ℝ) < 2 ^ k := by positivity
    have q : ((2 : ℝ) ^ k) ^ 4 * G (ek (k + 2)) ≤ f k := by
      refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le ?_ 4) (nn _)) a
      rw [two]; linarith
    calc _ = ((2 : ℝ) ^ k) ^ 4 * (c₂ / ((4 * 2 ^ k : ℕ) : ℝ) ^ 3) := by push_cast; field_simp; norm_num
      _ ≤ ((2 : ℝ) ^ k) ^ 4 * (J * G (ek (k + 2))) := by gcongr
      _ = J * (((2 : ℝ) ^ k) ^ 4 * G (ek (k + 2))) := by ring
      _ ≤ _ := by gcongr
  -- the number of good scales
  have count : ∀ A N : ℕ, 3 / 4 * (ρ * N : ℝ) ≤ κ + A + e * #{i ∈ range N | good (A + ρ * i)} := fun A N => by
    have p := pigeon f0 (A := A) E1 D1 good (fun k => slk k ρ) bad N
    set g := #{i ∈ range N | good (A + ρ * i)}
    have a := fl (A + ρ * N)
    have b := fu A
    have E0 : 0 < E := by linarith
    have D0 : 0 < D := by linarith
    have c : c₂ / 64 * 2 ^ (A + ρ * N) ≤ c₄ * 81 * C₁ * 4 ^ A * (E ^ g * D ^ N) :=
      calc _ ≤ J * f (A + ρ * N) := a
        _ ≤ J * (E ^ g * D ^ N * f A) := by gcongr
        _ = J * f A * (E ^ g * D ^ N) := by ring
        _ ≤ _ := by gcongr
    have c4 : 0 < c₄ := by linarith
    have K0 : 0 < c₄ * 81 * C₁ / (c₂ / 64) := by positivity
    have c' : (2 : ℝ) ^ (A + ρ * N) ≤ c₄ * 81 * C₁ / (c₂ / 64) * 4 ^ A * (E ^ g * D ^ N) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have l := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) c'
    have l2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    have l4 : Real.logb 2 (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, l2]; norm_num
    rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, l2, l4, ← hκ, ← he] at l
    have d : 4 * Real.logb 2 D ≤ ρ := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hρ
      rw [Real.logb_pow, Real.logb_pow, l2] at this; push_cast at this; linarith
    have d' := mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α := ℝ) N)
    push_cast at l
    linarith
  refine fun a B ha hB => ?_
  have a0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have B1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  -- the scales of `a` and `B`
  set α := Nat.clog 2 a with hα
  set K := Nat.log 2 B with hK
  have a1 : a ≤ 2 ^ α := Nat.le_pow_clog (by norm_num) a
  have a2 : 2 ^ α < 2 * a := by
    have := Nat.pow_pred_clog_lt_self 2 (x := a) (by omega)
    have α1 : 0 < α := Nat.clog_pos (by norm_num) (by omega)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero α1.ne'
    rw [← hα, hj] at this
    rw [hj, pow_succ]; simp only [Nat.pred_succ] at this; omega
  have B2 : 2 ^ K ≤ B := Nat.pow_log_le_self 2 (by omega)
  have B3 : B < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
  have aK : 3 * α ≤ K + 3 := by
    have : 2 ^ (3 * α) < 2 ^ (K + 1 + 3) := by
      calc 2 ^ (3 * α) = (2 ^ α) ^ 3 := by rw [mul_comm, pow_mul]
        _ < (2 * a) ^ 3 := Nat.pow_lt_pow_left a2 (by norm_num)
        _ = 8 * a ^ 3 := by ring
        _ ≤ 8 * B := by omega
        _ < 8 * 2 ^ (K + 1) := by omega
        _ = _ := by rw [pow_add 2 (K + 1) 3]; ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  have lg : Real.log ((B : ℝ) / a) ≤ K + 1 := by
    have b0 : (0 : ℝ) < B := by exact_mod_cast B1
    have : (B : ℝ) / a ≤ 2 ^ (K + 1) := by
      rw [div_le_iff₀ a0]
      have : (B : ℝ) ≤ 2 ^ (K + 1) := by exact_mod_cast B3.le
      have : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
      exact ‹(B : ℝ) ≤ 2 ^ (K + 1)›.trans (le_mul_of_one_le_right (by positivity) this)
    have := Real.log_le_log (by positivity) this
    rw [Real.log_pow] at this
    push_cast at this
    have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have : (K + 1 : ℝ) * Real.log 2 ≤ (K + 1) * 1 := by gcongr
    linarith
  have lg0 : 0 ≤ Real.log ((B : ℝ) / a) := Real.log_nonneg (by
    rw [le_div_iff₀ a0, one_mul]; exact_mod_cast (Nat.le_self_pow (by norm_num : 3 ≠ 0) a).trans hB)
  rcases le_or_gt K₀ K with big | sml
  · -- many good scales
    set A := α + 6 with hA
    set N := (K - A) / ρ + 1 with hN
    have K6 : 240 ≤ K := by
      have : (240 : ℝ) ≤ K₀ := by
        have k0 : 0 ≤ κ := Real.logb_nonneg (by norm_num) (by
          rw [le_div_iff₀ (by positivity)]
          have := lo (fun _ => 1) (fun h => by have := congrFun h 0; simp at this)
          have n1 : nrm (fun _ => 1 : Z4) = 1 := rfl
          rw [n1] at this
          have := mul_le_mul_of_nonneg_left (h0 fun _ => 1) J0.le
          norm_num at *
          nlinarith)
        have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
        linarith
      have : 240 ≤ K₀ := by exact_mod_cast this
      omega
    have AK : A ≤ K := by omega
    have c := count A N
    set T := {i ∈ range N | good (A + ρ * i)} with hT
    refine ⟨T.image fun i => A + ρ * i, fun k hk => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
      obtain ⟨i1, i2⟩ := mem_filter.1 hi
      have i3 : i ≤ (K - A) / ρ := by have := mem_range.1 i1; omega
      have i4 : ρ * i ≤ K - A := (Nat.mul_le_mul_left ρ i3).trans (Nat.mul_div_le _ _)
      refine ⟨a1.trans (Nat.pow_le_pow_right two_pos (by omega)), (Nat.pow_le_pow_right two_pos (by omega)).trans B2, ?_⟩
      exact Reg.weaken (good_reg M m4 (by linarith) sl (by omega) i2 pos) nn (le_max_left _ _) (min_le_left _ _)
    · rw [card_image_of_injective _ fun i j h => Nat.eq_of_mul_eq_mul_left ρ1 (Nat.add_left_cancel h)]
      have n1 : K - A < ρ * N := by rw [hN]; exact Nat.lt_mul_div_succ _ ρ1
      have n2 : (K : ℝ) ≤ ρ * N + A := by exact_mod_cast (by omega : K ≤ ρ * N + A)
      have A3 : 3 * (A : ℝ) ≤ K + 21 := by exact_mod_cast (by omega : 3 * A ≤ K + 21)
      have KK : (K₀ : ℝ) ≤ K := by exact_mod_cast big
      have k1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
      have : (K : ℝ) / 12 ≤ e * #T := by
        have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
        linarith
      calc _ ≤ 1 / (24 * e) * (K + 1) := mul_le_mul (min_le_right _ _) lg lg0 (by positivity)
        _ ≤ 1 / (24 * e) * (2 * K) := by gcongr; linarith
        _ = K / 12 / e := by field_simp; norm_num
        _ ≤ _ := by rw [div_le_iff₀ e0]; linarith
  · -- one small scale
    refine ⟨{α}, fun k hk => ?_, ?_⟩
    · rw [mem_singleton] at hk; subst hk
      have aB : 2 ^ α ≤ B := by
        refine a2.le.trans (le_trans ?_ hB)
        have : 2 * a ≤ a * a := Nat.mul_le_mul_right a ha
        have : a * a * 1 ≤ a * a * a := Nat.mul_le_mul_left _ (by omega)
        calc _ ≤ a * a * a := by omega
          _ = _ := by ring
      refine ⟨a1, aB, Reg.weaken (small Bd nn h0 α (Nat.pow_le_pow_right two_pos ?_)) nn (le_max_right _ _) (min_le_right _ _)⟩
      have : α ≤ K := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 aB
      omega
    · rw [card_singleton, Nat.cast_one]
      have k1 : (K : ℝ) + 1 ≤ K₀ + 1 := by linarith [show (K : ℝ) ≤ K₀ by exact_mod_cast sml.le]
      calc _ ≤ 1 / ((K₀ : ℝ) + 1) * (K₀ + 1) := mul_le_mul (min_le_left _ _) (lg.trans k1) lg0 (by positivity)
        _ = 1 := by field_simp

end DSTriviality.Flat
