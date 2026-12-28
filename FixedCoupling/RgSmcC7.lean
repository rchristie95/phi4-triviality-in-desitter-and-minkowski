import FixedCoupling.RgSmcC6
/-!
# Prop. A, part C7: sums of the kernels `K(letter, X)` against the weights `Ω³`, `Ω ζ`, tails; `β`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The second part of the sizes. -/
structure smc_Yy (F : sm_Fam) (K0 : ℝ) (k Pl : ℕ) (a t : ℝ) : Prop extends smc_Y F K0 k Pl a t where
  P1 : 1 ≤ Pl
  O2 : a ^ 4 * ∑ x : F.Site a, F.Om a x ^ 2 ≤ K0 * smb_y a
  O1 : a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ bx_LL a then F.Om a x else 0) ≤ K0 * smb_y a ^ 401
  Gl : F.GG a t (fun u => if F.nr a u ≤ bx_LL a + 1 then F.Om a u else 0) (F.O3 a) ≤ K0 * smb_y a ^ 168

lemma smc_O2_all (a0 : 0 < a) (a1 : a ≤ 1) (P0 : 0 < F.side a) {j : ℕ} (hj : 1 + F.side a ≤ 2 ^ j) : a ^ 4 * ∑ x : F.Site a, F.Om a x ^ 2 ≤ 4096 * (j + 1) + 4 := by
  have h := smb_Om2_sum (F := F) a0 a1 hj
  have h2 : ∀ x : F.Site a, F.Om a x ^ 2 ≤ (if F.nr a x ≤ F.side a then F.Om a x ^ 2 else 0) + 4 / F.side a ^ 4 := fun x => by
    split_ifs with q
    · have : 0 ≤ 4 / F.side a ^ 4 := by positivity
      linarith
    · push Not at q
      rw [zero_add, smb_Om_eq, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      calc F.side a ^ 4 = (F.side a ^ 2) ^ 2 := by ring
        _ ≤ (1 + F.nr a x ^ 2) ^ 2 := by gcongr; nlinarith
  have c : a ^ 4 * ∑ x : F.Site a, 4 / F.side a ^ 4 = 4 := by
    have hc : (Fintype.card (F.Site a) : ℝ) = ((F.L : ℝ) ^ F.N a) ^ 4 := by
      change (Fintype.card (Fin 4 → ZMod (F.L ^ F.N a)) : ℝ) = _
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
    rw [sum_const, card_univ, nsmul_eq_mul, hc]
    have : F.side a = a * (F.L : ℝ) ^ F.N a := rfl
    rw [this]; rw [this] at P0
    have : 0 < (F.L : ℝ) ^ F.N a := pos_of_mul_pos_right P0 a0.le
    field_simp
  calc _ ≤ a ^ 4 * ∑ x : F.Site a, ((if F.nr a x ≤ F.side a then F.Om a x ^ 2 else 0) + 4 / F.side a ^ 4) := by gcongr with x _; exact h2 x
    _ = a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ F.side a then F.Om a x ^ 2 else 0) + 4 := by rw [sum_add_distrib, mul_add, c]
    _ ≤ _ := by linarith

theorem smc_Yy_ev (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (Hd : sm_dec F K) : ∃ (K0 : ℝ) (k : ℕ), 1 ≤ K0 ∧ ∀ Pl : ℕ, 1 ≤ Pl → ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → smc_Yy F K0 k Pl a t := by
  obtain ⟨K1, k, hK1, h⟩ := smc_Y_ev B D HD Hd
  obtain ⟨C, n, hd⟩ := Hd
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have lL : 0 ≤ Real.log (4 * F.L) := Real.log_nonneg (by linarith)
  set c1 : ℝ := 4096 * (3 * (Real.log (4 * F.L) + (F.pw + 3)) + 4) + 4 with hc1
  have c10 : 0 ≤ c1 := by positivity
  set c2 : ℝ := 2 ^ 31 * |C| * 7 * (1 + K1 * K1) with hc2
  have c20 : 0 ≤ c2 := by have : 0 ≤ K1 * K1 := by positivity
                          positivity
  refine ⟨K1 + c1 + 2 * 4096 * 7 + c2, k, by linarith, fun Pl hPl => ?_⟩
  set K0 := K1 + c1 + 2 * 4096 * 7 + c2 with hK0
  have q1 : K1 ≤ K0 := by linarith
  have q2 : c1 ≤ K0 := by linarith
  have q3 : 2 * 4096 * 7 ≤ K0 := by linarith
  have q4 : c2 ≤ K0 := by linarith
  clear_value K0
  filter_upwards [h (Pl + n + 1), hd, B.side, smb_y_top.eventually_ge_atTop K0] with a h hd sd yb t ht
  have Y := h t ht
  have Z := Y.Z
  have a0 := Z.a0; have l1 := Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have y1 := smb_y1 l1
  have y0 : 0 < smb_y a := by linarith
  have S0 := Y.S0
  have lg : 1 ≤ Real.log (bx_LL a) := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have p1 : ∀ i, 1 ≤ sm_pl a i := fun i => one_le_pow₀ lg
  have pl1 := Y.pl 1 (by omega)
  have pln := Y.pl (n + 1) (by omega)
  have P1 : 1 ≤ F.side a := le_trans (one_le_pow₀ (by linarith)) sd.1
  -- the dyadic index of `𝖫`
  obtain ⟨j, hj, hj'⟩ := smb_jj l1
  have q10 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have q22 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have j2 : bx_LL a + 3 ≤ 2 ^ (2 * j) := by
    rw [mul_comm, pow_mul]
    calc _ ≤ (4 * √(bx_LL a) + 4) ^ 2 := by nlinarith
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hj 2
  have j2' : ((2 * j : ℕ) + 1 : ℝ) ≤ 7 * sm_pl a 1 := by push_cast; have := p1 1; linarith
  have up : ∀ {x : ℝ} {m : ℕ}, x ≤ K1 * smb_y a ^ m → x ≤ K0 * smb_y a ^ m := fun h => h.trans (by gcongr)
  have ud : ∀ {x : ℝ} {m : ℕ}, x ≤ K1 / (smb_s F a : ℝ) ^ m → x ≤ K0 / (smb_s F a : ℝ) ^ m := fun h => h.trans (by gcongr)
  refine { B := Y.B, A := Y.A, Z := Z, ok := Y.ok, hD := Y.hD, N := Y.N, tr := Y.tr, sC := Y.sC, K1 := hK1.trans q1, S0 := S0, S1 := up Y.S1, c1 := ud Y.c1, li := up Y.li, hr := Y.hr, hr' := Y.hr', a4 := Y.a4, LS := Y.LS, gS := Y.gS, T0 := Y.T0, T := up Y.T, sd := Y.sd, pom := Y.pom, tau := Y.tau, z1 := Y.z1, z2 := up Y.z2, yb := yb, P1 := hPl
           pl := fun i hi => Y.pl i (by omega)
           kd := fun n hn n' hn' w w' x y => ⟨ud (Y.kd n hn n' hn' w w' x y).1, ud (Y.kd n hn n' hn' w w' x y).2⟩
           qs := Y.qs.trans (by gcongr), al := fun x => ud (Y.al x), hX := Y.hX.trans (mul_le_mul_of_nonneg_right q1 (by linarith))
           W := fun x y => (Y.W x y).trans (by split_ifs <;> gcongr)
           ls := Y.ls.trans (by gcongr)
           tl := fun y hy => (Y.tl y hy).trans (by gcongr)
           O2 := ?_, O1 := ?_, Gl := ?_ }
  · obtain ⟨i, hi, hi'⟩ : ∃ i : ℕ, 1 + F.side a ≤ 2 ^ i ∧ (i : ℝ) ≤ 3 * (Real.log (4 * F.L) + (F.pw + 3)) * sm_pl a 1 + 1 := by
      refine ⟨⌈Real.logb 2 (1 + F.side a)⌉₊, ?_, ?_⟩
      · rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]; exact Nat.le_ceil _
      · refine (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by linarith))).le.trans (add_le_add_left ?_ 1)
        have h1 : Real.log (1 + F.side a) ≤ (Real.log (4 * F.L) + (F.pw + 3)) * Real.log (bx_LL a) := by
          have h2 : 1 + F.side a ≤ (4 * F.L) * bx_LL a ^ (F.pw + 3) := by have := sd.2; nlinarith
          calc _ ≤ Real.log ((4 * F.L) * bx_LL a ^ (F.pw + 3)) := Real.log_le_log (by linarith) h2
            _ = Real.log (4 * F.L) * 1 + (F.pw + 3) * Real.log (bx_LL a) := by rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
            _ ≤ Real.log (4 * F.L) * Real.log (bx_LL a) + (F.pw + 3) * Real.log (bx_LL a) := by gcongr
            _ = _ := by ring
        have h3 : 0 ≤ Real.log (1 + F.side a) := Real.log_nonneg (by linarith)
        unfold Real.logb sm_pl
        rw [div_le_iff₀ (Real.log_pos (by norm_num)), pow_one]
        have := Real.log_two_gt_d9
        nlinarith [mul_nonneg (by positivity : 0 ≤ Real.log (4 * F.L) + (F.pw + 3)) (by linarith : 0 ≤ Real.log (bx_LL a))]
    refine (smc_O2_all a0 Z.a1 (by linarith) hi).trans ?_
    calc _ ≤ 4096 * ((3 * (Real.log (4 * F.L) + (F.pw + 3)) * sm_pl a 1 + 1) + 1) + 4 := by gcongr
      _ ≤ c1 * sm_pl a 1 := by rw [hc1]; nlinarith [p1 1]
      _ ≤ _ := by have := p1 1; exact mul_le_mul q2 pl1 (by linarith) (by linarith)
  · refine (smb_Om1_sum (F := F) a0 Z.a1 l0.le (j := 2 * j) (by linarith)).trans ?_
    calc _ ≤ (2 * bx_LL a ^ 2) * (4096 * (7 * smb_y a)) := by
          gcongr
          · nlinarith
          · exact j2'.trans (by gcongr)
      _ = 2 * 4096 * 7 * smb_y a ^ 401 := by rw [← smb_y200 l1]; ring
      _ ≤ _ := by gcongr
  · have sd' : bx_LL a + 1 + 1 ≤ F.side a / 4 := by
      have : bx_LL a ^ 2 ≤ F.side a := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) sd.1
      nlinarith
    have z0 : 0 ≤ F.zs a := by linarith [Y.z1]
    have pn := p1 n
    have h2 := smb_GGW B Y.A (Q := |C| * sm_pl a n * (1 + F.zs a * F.S a t)) (R := bx_LL a + 1) (j := 2 * j) (by positivity) sd' (by linarith) fun x f h h' => by
      refine (hd t ht x f h h').trans ?_
      rw [mul_div_assoc]
      have : 0 ≤ min (1 + F.S a t) ((1 + F.zs a * F.S a t) / (1 + F.nr a x ^ 2)) := le_min (by linarith) (by positivity)
      gcongr
      · exact le_abs_self C
      · exact min_le_right _ _
    have S1 : F.S a t ≤ K1 * smb_y a ^ 100 := by linarith [Y.S1]
    have y167 : 1 ≤ smb_y a ^ 167 := one_le_pow₀ y1
    have h3 : 1 + F.zs a * F.S a t ≤ (1 + K1 * K1) * smb_y a ^ 167 := by
      calc _ ≤ 1 + (K1 * smb_y a ^ 67) * (K1 * smb_y a ^ 100) := by gcongr; exact Y.z2
        _ = 1 + K1 * K1 * smb_y a ^ 167 := by rw [show (167 : ℕ) = 67 + 100 from rfl, pow_add]; ring
        _ ≤ _ := by linarith
    have e : sm_pl a (n + 1) = sm_pl a n * sm_pl a 1 := by unfold sm_pl; rw [pow_add]
    calc _ ≤ _ := h2
      _ ≤ 2 ^ 31 * (|C| * sm_pl a n * ((1 + K1 * K1) * smb_y a ^ 167)) * (7 * sm_pl a 1) := by gcongr
      _ = c2 * smb_y a ^ 167 * sm_pl a (n + 1) := by rw [e, hc2]; generalize smb_y a ^ 167 = Y1; ring
      _ ≤ K0 * smb_y a ^ 167 * smb_y a := mul_le_mul (mul_le_mul_of_nonneg_right q4 (zero_le_one.trans y167)) pln (zero_le_one.trans (p1 (n + 1))) (mul_nonneg (by linarith) (zero_le_one.trans y167))
      _ = _ := by rw [mul_assoc, ← pow_succ]
end Rg
