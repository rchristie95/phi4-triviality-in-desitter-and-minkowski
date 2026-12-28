import FixedCoupling.RgSmcB12
/-!
# Prop. S, part B13: `smc_rem` : the remainder is at most `1`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smc_Kn_mono {k k' : ℕ} (h : k ≤ k') (K : smb_Kn F a k) : smb_Kn F a k' := by
  have hc : (k : ℝ) ≤ k' := by exact_mod_cast h
  have s0 : (0 : ℝ) < smb_s F a := by have := K.s1; exact_mod_cast this
  exact ⟨K.k1.trans h, K.s1, fun x y => (K.kb x y).trans (by gcongr), fun x y hh => smb_cu_mono (Nat.mul_le_mul_right _ h) (K.ks x y hh), fun x y => (K.db x y).trans (by gcongr), fun x y hh => smb_cu_mono (Nat.mul_le_mul_right _ h) (K.ds x y hh)⟩
lemma smc_At_ev (B : sm_Base F) (D : sm_Dict F) : ∃ k : ℕ, ∀ᶠ a : ℝ in 𝓝[>] 0, (∀ t, F.Rng a t → smb_At F a t k) ∧ smb_Kd F a k := by
  obtain ⟨k1, h1⟩ := smb_at_ev B D
  obtain ⟨k2, h2⟩ := smb_kd_ev D
  refine ⟨max k1 k2, ?_⟩
  filter_upwards [h1, h2, smb_sz B] with a h1 h2 Z
  refine ⟨fun t ht => ?_, fun n hn w x => ?_⟩
  · have A := h1 t ht
    exact ⟨A.O, smc_Kn_mono (le_max_left _ _) A.K, A.a1, A.sd, A.pr, A.mi, A.nm⟩
  · have hc : (k2 : ℝ) ≤ (max k1 k2 : ℕ) := by exact_mod_cast le_max_right k1 k2
    have H := h2 n hn w x
    exact ⟨fun u => (H.1 u).trans (by gcongr), H.2.trans (by gcongr)⟩

/-- The size `u` of the typical fields. -/
lemma smc_u_le (Z : smb_Sz F a) (lg : 1 ≤ Real.log (bx_LL a)) {M : ℝ} (M1 : 1 ≤ M) : sh_u M (F.g a) ≤ M * Real.log (bx_LL a) := by
  have g0 := Z.g0
  have h1 : Real.log (F.g a)⁻¹ ≤ Real.log (bx_LL a) := by
    refine Real.log_le_log (by positivity) ?_
    rw [inv_le_comm₀ g0 (by linarith [Z.l1]), ← one_div, div_le_iff₀ (by linarith [Z.l1])]; linarith [Z.g1]
  have h2 : 1 ≤ M * Real.log (bx_LL a) := one_le_mul_of_one_le_of_one_le M1 lg
  unfold sh_u
  calc _ ≤ √(M * Real.log (bx_LL a)) := Real.sqrt_le_sqrt (by gcongr)
    _ ≤ _ := Real.sqrt_le_iff.2 ⟨by linarith, le_self_pow₀ h2 (by norm_num)⟩

/-- The products of sizes. -/
lemma smc_sizes (B : sm_Base F) : ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, let y := a * smb_s F a; let l := bx_LL a ^ (-(1 / 10) : ℝ);
    0 < y ∧ y ≤ c * l ∧ y⁻¹ * bx_LL a ^ (-(5 / 8) : ℝ) ≤ c * l ∧ y⁻¹ * (bx_LL a ^ 3 / F.side a ^ 2 * sm_A a ^ 2) ≤ c * l ∧ y⁻¹ * F.g a ≤ c * l ∧ y⁻¹ * F.g a * sm_A a ^ 2 ≤ c * l ∧ y⁻¹ * √(F.g a) ≤ c * l ∧
    2 * ((bx_LL a ^ (2 * F.pw))⁻¹ + bx_LL a ^ 3 / F.side a ^ 2) * sm_A a ^ 2 ≤ 1 := by
  obtain ⟨c, c1, hQ⟩ := smc_Q_ev B
  refine ⟨9 * c, by linarith, ?_⟩
  filter_upwards [hQ] with a Q
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have L100 := Q.Z.l1
  have y0 : 0 < a * smb_s F a := by have := Q.Z.a0; have := Q.s1; positivity
  have g0 := Q.Z.g0
  have P0 : 0 < F.side a := lt_of_lt_of_le (by positivity) Q.P1
  have A2 : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
  have g1 : F.g a ≤ 9 * bx_LL a ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ L0]; exact Q.Z.g2
  have g2 : √(F.g a) ≤ 3 * bx_LL a ^ (-(1 / 2) : ℝ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, g1.trans (le_of_eq ?_)⟩
    rw [mul_pow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num
  have q : bx_LL a ^ 3 / F.side a ^ 2 ≤ (bx_LL a ^ 20)⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc _ = bx_LL a ^ 23 := by ring
      _ ≤ bx_LL a ^ 26 := pow_le_pow_right₀ L1 (by norm_num)
      _ = (bx_LL a ^ 13) ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Q.P1
  have q' : (bx_LL a ^ 20)⁻¹ ≤ bx_LL a ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg L0.le]; exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  have ex : ∀ {p r : ℝ}, p ≤ r → bx_LL a ^ p ≤ bx_LL a ^ r := fun h => Real.rpow_le_rpow_of_exponent_le L1 h
  have Y := Q.as2
  refine ⟨y0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Q.as1.trans (mul_le_mul (by linarith) (ex (by norm_num)) (by positivity) (by positivity))
  · calc _ ≤ c * bx_LL a ^ (51 / 200 : ℝ) * bx_LL a ^ (-(5 / 8) : ℝ) := by gcongr
      _ = c * bx_LL a ^ (-(37 / 100) : ℝ) := by rw [mul_assoc, ← Real.rpow_add L0]; norm_num
      _ ≤ _ := mul_le_mul (by linarith) (ex (by norm_num)) (by positivity) (by positivity)
  · rw [A2]
    calc _ ≤ c * bx_LL a ^ (51 / 200 : ℝ) * (bx_LL a ^ (-2 : ℝ) * bx_LL a ^ (5 / 8 : ℝ)) := by gcongr; exact q.trans q'
      _ = c * bx_LL a ^ (-(28 / 25) : ℝ) := by rw [mul_assoc, ← Real.rpow_add L0, ← Real.rpow_add L0]; norm_num
      _ ≤ _ := mul_le_mul (by linarith) (ex (by norm_num)) (by positivity) (by positivity)
  · calc _ ≤ c * bx_LL a ^ (51 / 200 : ℝ) * (9 * bx_LL a ^ (-1 : ℝ)) := by gcongr
      _ = 9 * c * (bx_LL a ^ (51 / 200 : ℝ) * bx_LL a ^ (-1 : ℝ)) := by ring
      _ = 9 * c * bx_LL a ^ (-(149 / 200) : ℝ) := by rw [← Real.rpow_add L0]; norm_num
      _ ≤ _ := mul_le_mul (by linarith) (ex (by norm_num)) (by positivity) (by positivity)
  · rw [A2]
    calc _ ≤ c * bx_LL a ^ (51 / 200 : ℝ) * (9 * bx_LL a ^ (-1 : ℝ)) * bx_LL a ^ (5 / 8 : ℝ) := by gcongr
      _ = 9 * c * (bx_LL a ^ (51 / 200 : ℝ) * bx_LL a ^ (-1 : ℝ) * bx_LL a ^ (5 / 8 : ℝ)) := by ring
      _ = 9 * c * bx_LL a ^ (-(3 / 25) : ℝ) := by rw [← Real.rpow_add L0, ← Real.rpow_add L0]; norm_num
      _ ≤ _ := mul_le_mul (by linarith) (ex (by norm_num)) (by positivity) (by positivity)
  · calc _ ≤ c * bx_LL a ^ (51 / 200 : ℝ) * (3 * bx_LL a ^ (-(1 / 2) : ℝ)) := by gcongr
      _ = 3 * c * (bx_LL a ^ (51 / 200 : ℝ) * bx_LL a ^ (-(1 / 2) : ℝ)) := by ring
      _ = 3 * c * bx_LL a ^ (-(49 / 200) : ℝ) := by rw [← Real.rpow_add L0]; norm_num
      _ ≤ _ := mul_le_mul (by linarith) (ex (by norm_num)) (by positivity) (by positivity)
  · have h1 : (bx_LL a ^ (2 * F.pw))⁻¹ ≤ (bx_LL a ^ 20)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ L1 (by have := B.pw; omega))
    have h2 : sm_A a ^ 2 ≤ bx_LL a := by rw [A2]; have := ex (show (5 / 8 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
    have h3 : (bx_LL a ^ 20)⁻¹ ≤ (bx_LL a ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ L1 (by norm_num))
    calc _ ≤ 2 * ((bx_LL a ^ 2)⁻¹ + (bx_LL a ^ 2)⁻¹) * bx_LL a := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (h1.trans h3) (q.trans h3)) (by norm_num)) h2 (by positivity) (by positivity)
      _ = 4 / bx_LL a := by field_simp; norm_num
      _ ≤ 1 := by rw [div_le_one L0]; linarith

theorem smc_rem (B : sm_Base F) (D : sm_Dict F) {k : ℕ} (hA : ∀ᶠ a : ℝ in 𝓝[>] 0, (∀ t, F.Rng a t → smb_At F a t k) ∧ smb_Kd F a k) {C M Cκ : ℝ} (C0 : 0 ≤ C) (M1 : 1 ≤ M) (Cκ0 : 0 ≤ Cκ) (c' n : ℕ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → ∀ {κ : ℝ} {x : F.Site a} {b g e : F.Site a → ℝ}, 0 ≤ κ → κ ≤ Cκ * sm_pl a n → smc_Dr F a κ (2 * F.tau a t) x b g e →
      ∀ {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ} {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ},
      sh_LastStep' (F.par a) (F.m a) C M (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY →
      sh_J (F.par a) (F.m a) C c' M (F.g a) (F.p a) (F.om a) (sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3) (sh_EE (F.par a) (F.m a) EY) ωQ Ker →
      sh_Coef (F.par a) (F.m a) a C (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) (F.fl a t).1 ϖ zb →
      ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a),
      |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ (smc_U F a g)
        + ∑ y, (a ^ 3 * (b y - smc_D a b * F.O3 a y) + a ^ 3 * e y - a * smc_H g y) * χ y + F.G a * ∑ y, (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * smc_U F a g y| ≤ 1 := by
  obtain ⟨Cθ, Cθ0, hθ⟩ := smc_tl B
  obtain ⟨Kw, Kw0, hW⟩ := smc_Wk B D
  obtain ⟨c, c1, hs⟩ := smc_sizes B
  have Ct0 := B.Ct.le
  have cH0 : 0 ≤ smc_cH k F.q.P := by unfold smc_cH; positivity
  have cE0 : 0 ≤ smc_cE := by unfold smc_cE; norm_num
  have cO0 : 0 ≤ smc_kO := by unfold smc_kO; norm_num
  have L0 : (0 : ℝ) ≤ F.L := Nat.cast_nonneg _
  have c0 : 0 ≤ c := by linarith
  set W1 := (c + 768000 * Kw * c + 81 * (k : ℝ) ^ 5 * (Cθ * c) + 162 * (k : ℝ) ^ 5 * C * c) + smc_cH k F.q.P * smc_cE * (8 * F.L ^ 3 * C * c) + C * (138 * c + 6 * F.Ct * c) * (F.Ct * (smc_cH k F.q.P * smc_cE * (smc_kO + 1))) with hW1
  have W0 : 0 ≤ W1 := by positivity
  set N := c' + 9 with hN
  filter_upwards [hA, hθ, hW, hs, smb_sz B, sma_ok B, smb_lump B, smb_pom B, smc_pl1, smc_len_ev B 1, smc_len_ev B (4 * k), smc_small (W1 * M ^ N * Cκ) (N + n) (show (0 : ℝ) < 1 / 10 by norm_num) one_pos]
    with a hA hθ hW hs Z ok lu pom lg l1 lk sml t ht κ x b g e κ0 κ1 R V₀ QW Q3 EY ωQ Ker ϖ zb L T Co χ hχ
  have A := hA.1 t ht
  have a0 := Z.a0; have g0 := Z.g0
  have lu := lu t ht
  obtain ⟨⟨τ0, τ3⟩, hθ⟩ := hθ t ht
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := hs
  have LL0 : 0 < bx_LL a := by linarith [Z.l1]
  have P0 : 0 < F.side a := by linarith [l1.2.2.2.2.2]
  have A1 := l1.2.2.2.2.1
  have u1 := smb_u1 Z M1
  have sU : ∀ y, smc_U F a g y ≠ 0 → F.nr a y ≤ 16 * sm_A a := fun y hy => by
    obtain ⟨z, hz, gz⟩ := smc_U_supp A.K g y hy
    have h1 := smb_nr_cu a0 (smb_cu_symm.1 hz)
    have h2 : F.nr a z < 12 * sm_A a := by by_contra h; exact gz (R.sg z (not_lt.1 h))
    push_cast at h1
    have := lk.2.1; have := lk.2.2.1
    have : sm_Rb a ≤ 1 := by linarith [l1.2.2.1]
    nlinarith
  have h1 := smc_alg B ok A.K hA.2 a0 L T Co C0 g0.le (w := 6 * F.Ct * a ^ 2) (fun x => (lu.2 x).1) (by linarith) (g := g) (e := e) (v := fun y => b y - smc_D a b * F.O3 a y) τ0 hθ sU hχ
  refine h1.trans ?_
  have LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a := by
    unfold smb_s; push_cast; exact pow_le_pow_right₀ (by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)) (by omega)
  have h2 := smc_rem1 (c' := c') (M := M) (Cw := 6 * F.Ct) (θ := Cθ * (bx_LL a ^ 3 / F.side a ^ 2)) (q := 2 * ((bx_LL a ^ (2 * F.pw))⁻¹ + bx_LL a ^ 3 / F.side a ^ 2)) A.K B ok Z R κ0 τ0 τ3 A1 (by linarith [l1.2.2.2.1]) C0 u1 Kw0 Ct0 (by positivity) (by positivity) (by positivity) rfl LS hW Co.zbb
    (fun y => (lu.2 y).1.1) (fun y => by
      rw [pom y]
      have r0 := smc_nr_nn y
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold sm_Fam.th
      have m0 : 0 ≤ min 1 (F.nr a y / bx_LL a ^ F.pw) := le_min zero_le_one (by positivity)
      have m1 : min 1 (F.nr a y / bx_LL a ^ F.pw) ^ 4 ≤ 1 := pow_le_one₀ m0 (min_le_left _ _)
      have m2 : (bx_LL a ^ (2 * F.pw))⁻¹ * min 1 (F.nr a y / bx_LL a ^ F.pw) ^ 4 ≤ (bx_LL a ^ (2 * F.pw))⁻¹ := mul_le_of_le_one_right (by positivity) m1
      have m3 : 0 ≤ (bx_LL a ^ (2 * F.pw))⁻¹ := by positivity
      have m4 : 0 ≤ bx_LL a ^ 3 / F.side a ^ 2 := by positivity
      linarith) y7 (by linarith [Z.g3])
  refine h2.trans ?_
  -- sizes
  set u := sh_u M (F.g a) with hu
  set l := bx_LL a ^ (-(1 / 10) : ℝ) with hl
  have l0 : 0 < l := by positivity
  set P := Real.log (bx_LL a) with hP
  have uP : u ≤ M * P := smc_u_le Z lg M1
  have MP : 1 ≤ M * P := one_le_mul_of_one_le_of_one_le M1 lg
  set U := (M * P) ^ N with hU
  have U1 : u ≤ U := uP.trans (le_self_pow₀ MP (by omega))
  have U3 : u ^ (c' + 3) ≤ U := (pow_le_pow_left₀ (by linarith) uP _).trans (pow_le_pow_right₀ MP (by omega))
  have U9 : u ^ N ≤ U := pow_le_pow_left₀ (by linarith) uP _
  have U0 : 0 < U := by positivity
  set y := a * (smb_s F a : ℝ) with hy
  have u0 : 0 < u := by linarith
  have k0 : (0 : ℝ) ≤ 81 * (k : ℝ) ^ 5 := by positivity
  have y3' : y⁻¹ * (Cθ * (bx_LL a ^ 3 / F.side a ^ 2) * sm_A a ^ 2) ≤ Cθ * (c * l) := by
    calc _ = Cθ * (y⁻¹ * (bx_LL a ^ 3 / F.side a ^ 2 * sm_A a ^ 2)) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ U * κ * (c * l + 768000 * Kw * (c * l) + 81 * k ^ 5 * (Cθ * (c * l)) + 162 * k ^ 5 * C * (c * l)) +
      smc_cH k F.q.P * smc_cE * κ * (8 * F.L ^ 3 * C * U * (c * l)) +
      C * U * (138 * (c * l) + 6 * F.Ct * (c * l)) * (F.Ct * (smc_cH k F.q.P * smc_cE * (smc_kO + 1) * κ)) := by gcongr
    _ = W1 * U * κ * l := by rw [hW1]; ring
    _ ≤ W1 * U * (Cκ * sm_pl a n) * l := by gcongr
    _ = W1 * M ^ N * Cκ * sm_pl a (N + n) * l := by rw [hU]; unfold sm_pl; ring
    _ ≤ 1 := sml
end Rg
