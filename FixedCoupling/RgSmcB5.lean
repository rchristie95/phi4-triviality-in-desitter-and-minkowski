import FixedCoupling.RgSmcB4
/-!
# Prop. S, part B5: the second moments of `X₁` and of weights on the shell
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- `⟨X₁²⟩ ≤ C (1 + S)`. -/
lemma smc_X1 (B : sm_Base F) (A : smb_At F a t k) (h8 : 4 * k * (a * smb_s F a) ≤ 1) :
    F.GGk a t (fun x => a ^ 3 * F.O3 a x) (fun x => a ^ 3 * F.O3 a x) ≤ (4 * (81 * k ^ 5 * 2049 ^ 3) ^ 2 + 81 * k ^ 5 * 8 * 40000) * (1 + F.S a t) := by
  have a0 := A.O.a0
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
  have S0 := sm_S_nn (F := F) a t
  have p0 : 0 ≤ a * smb_s F a := by positivity
  have O3p : ∀ x : F.Site a, 0 < F.O3 a x := fun x => pow_pos (smb_Om_pos x) 3
  have h1 : ∀ u, smc_sm F a (F.O3 a) u ≤ 81 * k ^ 5 * 2049 ^ 3 * F.O3 a u := fun u => by
    refine (smc_near A.K u (F.O3 a) (c := 2049 ^ 3 * F.O3 a u) fun x hx => ?_).trans (le_of_eq (by ring))
    rw [abs_of_pos (O3p x)]; unfold sm_Fam.O3
    rw [← mul_pow]
    exact pow_le_pow_left₀ (smb_Om_pos x).le (smb_Om_slow a0 (by push_cast; nlinarith) hx) 3
  have h2 := smc_GGk A.K B A.O h1 (m := 8) fun x => by
    rw [abs_of_pos (O3p x)]; unfold sm_Fam.O3
    calc _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (smb_Om_pos x).le (smc_O_le x) 3
      _ = 8 := by norm_num
  rw [smc_GG_smul] at h2
  have h3 := smb_S_GG (t := t) B A.O
  have G0 := sma_cGG_nn (F := F) (a := a) (t := t) B A.O (F.O3 a) (F.O3 a)
  have h4 : F.GG a t (F.O3 a) (F.O3 a) ≤ 4 * F.S a t := by rw [h3]; nlinarith [A.O.r1]
  have h5 : a ^ 4 * ∑ x : F.Site a, |F.O3 a x| ≤ 40000 := by
    have := smb_O3_sum (F := F) a0 A.a1
    simp only [abs_of_pos (O3p _)]
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have h6 : (a * smb_s F a) ^ 2 ≤ 1 := pow_le_one₀ p0 (by nlinarith)
  have t2 : 81 * (k : ℝ) ^ 5 * (a * smb_s F a) ^ 2 * 8 * (a ^ 4 * ∑ x, |F.O3 a x|) ≤ 81 * k ^ 5 * 1 * 8 * 40000 := by gcongr
  have t1 : (81 * (k : ℝ) ^ 5 * 2049 ^ 3) ^ 2 * F.GG a t (F.O3 a) (F.O3 a) ≤ (81 * k ^ 5 * 2049 ^ 3) ^ 2 * (4 * F.S a t) := by gcongr
  have w1 : 0 ≤ (81 * (k : ℝ) ^ 5 * 2049 ^ 3) ^ 2 := by positivity
  have w2 : 0 ≤ 81 * (k : ℝ) ^ 5 * 8 * 40000 * F.S a t := by positivity
  calc _ ≤ _ := h2.trans (add_le_add t1 t2)
    _ ≤ _ := by nlinarith

/-- Weights on the shell `4A ≤ |y| ≤ 16A`. -/
theorem smc_shell (B : sm_Base F) {K : ℝ} (K0 : 0 < K) (h53 : sm_53 F K) {k : ℕ} (hA : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → smb_At F a t k) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (c : ℝ), 0 ≤ c → ∀ f : F.Site a → ℝ,
      (∀ y, |f y| ≤ c * ((4 * sm_A a) ^ 4)⁻¹ ∧ (f y ≠ 0 → 4 * sm_A a ≤ F.nr a y ∧ F.nr a y ≤ 4 * (4 * sm_A a))) → F.GGk a t (fun x => a ^ 3 * f x) (fun x => a ^ 3 * f x) ≤ C * sm_pl a n * c ^ 2 := by
  classical
  obtain ⟨C5, n, h5⟩ := h53
  obtain ⟨cQ, cQ1, hQ⟩ := smc_Q_ev B
  set W0 := |C5| * (1 + cQ ^ 2 * (1 + K)) with hW0
  refine ⟨(4 * (81 * (k : ℝ) ^ 5) * 256) ^ 2 * W0 + 81 * (k : ℝ) ^ 5 * (81 * 8 ^ 4), n, by positivity, ?_⟩
  filter_upwards [h5, hA, smc_len_ev B (4 * k + 1), smc_pl1, hQ] with a h5 hA l1 pl Q t ht c c0 f hf
  have A := hA t ht.1
  have a0 : 0 < a := A.O.a0
  obtain ⟨R0, lk, lR, _, A1, _⟩ := l1
  have l1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have l0 : 0 < bx_LL a := by linarith
  have h5 := h5 t ht
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have as : a ≤ a * smb_s F a := le_mul_of_one_le_right a0.le s1
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have p0 : 0 ≤ a * smb_s F a := by positivity
  have ks : 4 * k * (a * smb_s F a) ≤ 1 := by nlinarith [mul_nonneg k0 R0.le]
  have as1 : a * smb_s F a ≤ 1 := by nlinarith [mul_nonneg k0 R0.le, mul_nonneg k0 p0]
  have pl0 : 1 ≤ sm_pl a n := smc_pl_one pl n
  have S0 := sm_S_nn (F := F) a t
  -- the size
  have z4 : F.zs a ^ 2 * (1 + F.S a t) * (sm_A a)⁻¹ ^ 4 ≤ cQ ^ 2 * (1 + K) := by
    have h1 : 1 + F.S a t ≤ (1 + K) * bx_LL a ^ (1 / 2 : ℝ) := by
      have := ht.2; rw [Real.sqrt_eq_rpow] at this
      have := Real.one_le_rpow l1 (show (0 : ℝ) ≤ 1 / 2 by norm_num); nlinarith
    have e : (sm_A a)⁻¹ ^ 4 = bx_LL a ^ (-(5 / 4) : ℝ) := by
      rw [smc_A_eq l1, ← Real.rpow_neg l0.le, ← Real.rpow_natCast, ← Real.rpow_mul l0.le]; norm_num
    have z0 : 0 ≤ F.zs a := by linarith [Q.z1]
    rw [e]
    calc _ ≤ (cQ * bx_LL a ^ (1 / 3 : ℝ)) ^ 2 * ((1 + K) * bx_LL a ^ (1 / 2 : ℝ)) * bx_LL a ^ (-(5 / 4) : ℝ) := by gcongr; exact Q.z2
      _ = cQ ^ 2 * (1 + K) * (bx_LL a ^ (1 / 3 : ℝ) * bx_LL a ^ (1 / 3 : ℝ) * bx_LL a ^ (1 / 2 : ℝ) * bx_LL a ^ (-(5 / 4) : ℝ)) := by ring
      _ = cQ ^ 2 * (1 + K) * bx_LL a ^ (-(1 / 12) : ℝ) := by rw [← Real.rpow_add l0, ← Real.rpow_add l0, ← Real.rpow_add l0]; norm_num
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos l1 (by norm_num))
  set Ab := sm_A a with hAb
  have Ab0 : 0 < Ab := by linarith
  set β := W0 * sm_pl a n with hβ
  have β0 : 0 ≤ β := by positivity
  set q : ℕ → F.Site a → ℝ := fun i y => if 2 ^ (i + 1) * Ab ≤ F.nr a y ∧ F.nr a y ≤ 2 * (2 ^ (i + 1) * Ab) then 1 else 0 with hq
  have hq2 : ∀ i ∈ range 4, F.GG a t (q i) (q i) ≤ ((16 * Ab) ^ 4 * √β) ^ 2 := fun i hi => by
    have hi' : i ≤ 3 := by have := mem_range.1 hi; omega
    have r1 : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ (by norm_num)
    have r2 : (2 : ℝ) ^ (i + 1) ≤ 16 := by calc _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
                                              _ = 16 := by norm_num
    set R := 2 ^ (i + 1) * Ab with hR
    have Rl : Ab ≤ R := le_mul_of_one_le_left Ab0.le r1
    have Ru : R ≤ 16 * Ab := mul_le_mul_of_nonneg_right r2 Ab0.le
    have R0 : 0 < R := by linarith
    have h := h5 R (fun y => R⁻¹ ^ 4 * q i y) Rl Ru fun y => by
      simp only [hq]; split_ifs with c
      · exact ⟨by rw [mul_one, abs_of_nonneg (by positivity)], fun _ => c⟩
      · exact ⟨by rw [mul_zero, abs_zero]; positivity, fun h => absurd (mul_zero _) h⟩
    rw [smc_GG_smul] at h
    have u : R⁻¹ ^ 2 + F.zs a ^ 2 * (1 + F.S a t) * R⁻¹ ^ 4 ≤ 1 + cQ ^ 2 * (1 + K) := by
      refine add_le_add (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))) (le_trans ?_ z4)
      gcongr
    have h' : (R⁻¹ ^ 4) ^ 2 * F.GG a t (q i) (q i) ≤ β := h.trans (by
      calc _ ≤ |C5| * sm_pl a n * (1 + cQ ^ 2 * (1 + K)) := by gcongr; exact le_abs_self _
        _ = β := by rw [hβ, hW0]; ring)
    calc F.GG a t (q i) (q i) = (R ^ 4) ^ 2 * ((R⁻¹ ^ 4) ^ 2 * F.GG a t (q i) (q i)) := by field_simp
      _ ≤ ((16 * Ab) ^ 4) ^ 2 * β := by
          have G0 := sma_cGG_nn (F := F) (a := a) (t := t) B A.O (q i) (q i)
          gcongr
      _ = _ := by rw [mul_pow _ (√β), Real.sq_sqrt β0]
  set m := 81 * (k : ℝ) ^ 5 * (c * ((4 * Ab) ^ 4)⁻¹) with hm
  have m0 : 0 ≤ m := by positivity
  have cov : ∀ y, |smc_sm F a f y| ≤ ∑ i ∈ range 4, m * q i y := fun y => by
    rw [abs_of_nonneg (smc_sm_nn f y)]
    by_cases h0 : smc_sm F a f y = 0
    · rw [h0]; exact sum_nonneg fun i _ => mul_nonneg m0 (by simp only [hq]; split_ifs <;> norm_num)
    have le := smc_near A.K y f (c := c * ((4 * Ab) ^ 4)⁻¹) fun x _ => (hf x).1
    obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero h0
    have z1 : f z ≠ 0 := fun h => hz (by rw [h, abs_zero, zero_mul])
    have z2 : F.kk a z y ≠ 0 := fun h => hz (by rw [h, abs_zero, mul_zero])
    have z3 := smb_nr_cu a0 (A.K.ks z y z2)
    have z4 := smb_nr_cu a0 (smb_cu_symm.1 (A.K.ks z y z2))
    push_cast at z3 z4
    obtain ⟨z5, z6⟩ := (hf z).2 z1
    have b1 : 2 * Ab ≤ F.nr a y := by nlinarith
    have b2 : F.nr a y ≤ 32 * Ab := by nlinarith
    have ex : ∃ i ∈ range 4, 2 ^ (i + 1) * Ab ≤ F.nr a y ∧ F.nr a y ≤ 2 * (2 ^ (i + 1) * Ab) := by
      by_cases c1 : F.nr a y ≤ 4 * Ab
      · exact ⟨0, by simp, by norm_num; linarith, by norm_num; linarith⟩
      by_cases c2 : F.nr a y ≤ 8 * Ab
      · exact ⟨1, by simp, by norm_num; linarith, by norm_num; linarith⟩
      by_cases c3 : F.nr a y ≤ 16 * Ab
      · exact ⟨2, by simp, by norm_num; linarith, by norm_num; linarith⟩
      · exact ⟨3, by simp, by norm_num; linarith, by norm_num; linarith⟩
    obtain ⟨i, hi, hiy⟩ := ex
    calc _ ≤ m * q i y := by simp only [hq]; rw [ite_eq_left hiy, mul_one]; exact le
      _ ≤ _ := single_le_sum (f := fun i => m * q i y) (fun j _ => mul_nonneg m0 (by simp only [hq]; split_ifs <;> norm_num)) hi
  have key := smc_super (F := F) (a := a) (t := t) B A.O (range 4) (p := fun _ => m) (b := fun _ => (16 * Ab) ^ 4 * √β) (q := q) (f := smc_sm F a f) (fun _ _ => m0) (fun i _ y => by simp only [hq]; split_ifs <;> norm_num) cov hq2 fun _ _ => by positivity
  have g := smc_GGk A.K B A.O (f := f) (ψ := smc_sm F a f) (fun _ => le_rfl) fun x => (hf x).1
  have e1 : (∑ i ∈ range 4, m * ((16 * Ab) ^ 4 * √β)) ^ 2 = (4 * (81 * (k : ℝ) ^ 5) * 256) ^ 2 * c ^ 2 * β := by
    have : ∑ i ∈ range 4, m * ((16 * Ab) ^ 4 * √β) = 4 * (81 * (k : ℝ) ^ 5) * 256 * c * √β := by rw [sum_const, card_range, hm]; simp only [nsmul_eq_mul]; push_cast; field_simp; ring
    rw [this, mul_pow, Real.sq_sqrt β0]; ring
  rw [e1] at key
  have i1 : a ^ 4 * ∑ y, |f y| ≤ c * (81 * 8 ^ 4) := by
    have hs : ∑ y, |f y| ≤ ∑ y ∈ univ.filter (fun y : F.Site a => smc_d a 0 y ≤ 8 * (4 * Ab)), c * ((4 * Ab) ^ 4)⁻¹ := by
      rw [sum_filter]
      refine sum_le_sum fun y _ => ?_
      split_ifs with h
      · exact (hf y).1
      · rw [abs_nonpos_iff]; by_contra h0
        have h1 := smc_d_le a0 0 y
        rw [smc_r_zero] at h1
        have h2 := ((hf y).2 h0).2
        change smc_r a y ≤ _ at h2
        exact h (by linarith)
    have hc := smc_cnt a0 (show a ≤ 8 * (4 * Ab) by nlinarith) (0 : F.Site a)
    calc _ ≤ a ^ 4 * ∑ y ∈ univ.filter (fun y : F.Site a => smc_d a 0 y ≤ 8 * (4 * Ab)), c * ((4 * Ab) ^ 4)⁻¹ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = c * ((4 * Ab) ^ 4)⁻¹ * (a ^ 4 * ((univ.filter (fun y : F.Site a => smc_d a 0 y ≤ 8 * (4 * Ab))).card : ℝ)) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ c * ((4 * Ab) ^ 4)⁻¹ * (81 * (8 * (4 * Ab)) ^ 4) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by field_simp
  have t2 : 81 * (k : ℝ) ^ 5 * (a * smb_s F a) ^ 2 * (c * ((4 * Ab) ^ 4)⁻¹) * (a ^ 4 * ∑ x, |f x|) ≤ 81 * (k : ℝ) ^ 5 * (81 * 8 ^ 4) * sm_pl a n * c ^ 2 := by
    have v : ((4 * Ab) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have w : (a * smb_s F a) ^ 2 ≤ 1 := pow_le_one₀ p0 as1
    calc _ ≤ 81 * (k : ℝ) ^ 5 * 1 * (c * 1) * (c * (81 * 8 ^ 4)) := by gcongr
      _ = 81 * (k : ℝ) ^ 5 * (81 * 8 ^ 4) * 1 * c ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine g.trans ((add_le_add key t2).trans (le_of_eq ?_))
  rw [hβ]; ring
end Rg
