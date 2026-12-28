import FixedCoupling.RgSmbA14
/-!
# P4, part 15: the error of the force is `o(1)` in macroscopic units: `smb_err_ev`
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg

/-- The constant. -/
noncomputable def smb_c3 (L C Cw : ℝ) : ℝ := 48 * C * L ^ 3 + 16 * L ^ 5 * C + C * Cw * (2 * L + 8 * L ^ 3) + 216 * L ^ 3 * (2 + 5 * C * Cw + 2 * C) + C * (16 * L ^ 5 + 8 * L ^ 3 * Cw + Cw ^ 2 * L) + 4 * L ^ 4 * C

lemma smb_err_alg {a x y u g G ρ δ L C Cw : ℝ} (c' : ℕ) (a0 : 0 < a) (x0 : 0 < x) (x1 : x ≤ 1) (y0 : 0 < y) (y1 : y ≤ 1) (u1 : 1 ≤ u) (g0 : 0 < g) (g1 : g ≤ 1) (hG : |G| ≤ 2 * g) (ρ0 : 0 < ρ) (δ0 : 0 < δ) (L1 : 1 ≤ L)
    (C0 : 0 ≤ C) (Cw0 : 0 ≤ Cw) (e1 : g = δ * ρ ^ 3) (e2 : x ≤ δ * ρ) (e3 : ρ ≤ δ) (e4 : g ≤ δ) (hx : g ≤ 2 * L ^ 2 * x ^ 2) (hy : y ≤ L * ρ) (hy' : ρ ≤ 2 * L * y) :
    smb_err (x / a) (y / a) C c' u G g a (Cw * a ^ 2) ≤ smb_c3 L C Cw * u ^ (c' + 9) * δ * a ^ 3 := by
  set Y := y⁻¹ with hY
  have Y1 : 1 ≤ Y := (one_le_inv₀ y0).2 y1
  have Yy : Y * y = 1 := inv_mul_cancel₀ y0.ne'
  have Yρ : ρ * Y ≤ 2 * L := by
    calc _ ≤ 2 * L * y * Y := mul_le_mul_of_nonneg_right hy' (by linarith)
      _ = _ := by rw [mul_assoc, mul_comm y, Yy, mul_one]
  have f1 : g * Y ^ 3 ≤ 8 * L ^ 3 * δ := by
    calc _ = δ * (ρ * Y) ^ 3 := by rw [e1]; ring
      _ ≤ δ * (2 * L) ^ 3 := by gcongr
      _ = _ := by ring
  have f3 : g * Y ^ 2 ≤ 8 * L ^ 3 * δ := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Y1 (by norm_num)) g0.le) f1
  have f2 : g * Y ≤ 8 * L ^ 3 * δ := le_trans (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ Y1 (show 1 ≤ 3 by norm_num)) g0.le) f1
  have f4 : x * Y ≤ 2 * L * δ := by
    calc _ ≤ δ * ρ * Y := mul_le_mul_of_nonneg_right e2 (by linarith)
      _ = δ * (ρ * Y) := by ring
      _ ≤ δ * (2 * L) := by gcongr
      _ = _ := by ring
  have f5 : y ≤ L * δ := hy.trans (by gcongr)
  have f6 : g ^ 2 / x ^ 2 ≤ 2 * L ^ 2 * g := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have f7 : g ^ 3 / x ^ 3 ≤ 4 * L ^ 4 * g := by
    rw [div_le_iff₀ (by positivity)]
    calc g ^ 3 = g * g ^ 2 := by ring
      _ ≤ g * (2 * L ^ 2 * x ^ 2) ^ 2 := by gcongr
      _ = 4 * L ^ 4 * g * x ^ 3 * x := by ring
      _ ≤ 4 * L ^ 4 * g * x ^ 3 * 1 := by gcongr
      _ = _ := by ring
  have x2 : x ^ 2 ≤ 1 := pow_le_one₀ x0.le x1
  set N := c' + 9 with hN
  have U : ∀ n ≤ N, u ^ n ≤ u ^ N := fun n hn => pow_le_pow_right₀ u1 hn
  have U1 : u ≤ u ^ N := by simpa using U 1 (by omega)
  have U3 := U 3 (by omega)
  have U9 := U 9 (by omega)
  have Uc := U (c' + 1) (by omega)
  have P0 : 0 < u ^ N * δ := by positivity
  have T1 : u * Y * (3 * |G| * (C * Y ^ 2)) ≤ 48 * C * L ^ 3 * (u ^ N * δ) := by
    calc _ ≤ u * Y * (3 * (2 * g) * (C * Y ^ 2)) := by gcongr
      _ = 6 * C * u * (g * Y ^ 3) := by ring
      _ ≤ 6 * C * u ^ N * (8 * L ^ 3 * δ) := by gcongr
      _ = _ := by ring
  have T2 : u * Y * (C * (g ^ 2 / x ^ 2)) ≤ 16 * L ^ 5 * C * (u ^ N * δ) := by
    calc _ ≤ u * Y * (C * (2 * L ^ 2 * g)) := by gcongr
      _ = 2 * L ^ 2 * C * u * (g * Y) := by ring
      _ ≤ 2 * L ^ 2 * C * u ^ N * (8 * L ^ 3 * δ) := by gcongr
      _ = _ := by ring
  have T3 : u * Y * (C * (x + g) * Cw) ≤ C * Cw * (2 * L + 8 * L ^ 3) * (u ^ N * δ) := by
    calc _ = C * Cw * u * (x * Y + g * Y) := by ring
      _ ≤ C * Cw * u ^ N * (2 * L * δ + 8 * L ^ 3 * δ) := by gcongr
      _ = _ := by ring
  have T4 : u * Y * (27 * ((|G| + C * g * (x ^ 2 * Cw)) * (u * Y) ^ 2 + 2 * (C * g * (x * Cw)) * Y + 2 * (C * g + C * g * (x ^ 2 * Cw)) * Y ^ 2)) ≤ 216 * L ^ 3 * (2 + 5 * C * Cw + 2 * C) * (u ^ N * δ) := by
    have u3 : u ≤ u ^ 3 := by simpa using pow_le_pow_right₀ u1 (show 1 ≤ 3 by norm_num)
    calc _ ≤ u * Y * (27 * ((2 * g + C * g * (1 * Cw)) * (u * Y) ^ 2 + 2 * (C * g * (1 * Cw)) * Y + 2 * (C * g + C * g * (1 * Cw)) * Y ^ 2)) := by gcongr
      _ = 27 * (u ^ 3 * ((2 + C * Cw) * (g * Y ^ 3)) + u * (2 * (C * Cw) * (g * Y ^ 2) + 2 * (C + C * Cw) * (g * Y ^ 3))) := by ring
      _ ≤ 27 * (u ^ N * ((2 + C * Cw) * (8 * L ^ 3 * δ)) + u ^ N * (2 * (C * Cw) * (8 * L ^ 3 * δ) + 2 * (C + C * Cw) * (8 * L ^ 3 * δ))) := by gcongr
      _ = _ := by ring
  have T5 : u * Y * (C * u ^ c' * (g ^ 2 / x ^ 2 + g * Cw + y ^ 2 * Cw ^ 2)) ≤ C * (16 * L ^ 5 + 8 * L ^ 3 * Cw + Cw ^ 2 * L) * (u ^ N * δ) := by
    calc _ ≤ u * Y * (C * u ^ c' * (2 * L ^ 2 * g + g * Cw + y ^ 2 * Cw ^ 2)) := by gcongr
      _ = C * u ^ (c' + 1) * (2 * L ^ 2 * (g * Y) + Cw * (g * Y) + Cw ^ 2 * (Y * y) * y) := by rw [pow_succ]; ring
      _ ≤ C * u ^ N * (2 * L ^ 2 * (8 * L ^ 3 * δ) + Cw * (8 * L ^ 3 * δ) + Cw ^ 2 * 1 * (L * δ)) := by rw [Yy]; gcongr
      _ = _ := by ring
  have T6 : C * u ^ 9 * (g ^ 3 / x ^ 3) ≤ 4 * L ^ 4 * C * (u ^ N * δ) := by
    calc _ ≤ C * u ^ N * (4 * L ^ 4 * δ) := by
          refine mul_le_mul (by gcongr) (f7.trans (by gcongr)) (by positivity) (by positivity)
      _ = _ := by ring
  have key : smb_err (x / a) (y / a) C c' u G g a (Cw * a ^ 2) = a ^ 3 * (u * Y * (3 * |G| * (C * Y ^ 2)) + u * Y * (C * (g ^ 2 / x ^ 2)) + u * Y * (C * (x + g) * Cw)
      + u * Y * (27 * ((|G| + C * g * (x ^ 2 * Cw)) * (u * Y) ^ 2 + 2 * (C * g * (x * Cw)) * Y + 2 * (C * g + C * g * (x ^ 2 * Cw)) * Y ^ 2))
      + u * Y * (C * u ^ c' * (g ^ 2 / x ^ 2 + g * Cw + y ^ 2 * Cw ^ 2)) + C * u ^ 9 * (g ^ 3 / x ^ 3)) := by
    unfold smb_err smb_e1; rw [hY]; field_simp; ring
  rw [key]
  unfold smb_c3
  have a3 : 0 < a ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add T1 T2) T3) T4) T5) T6) a3.le]

variable {F : sm_Fam}

/-- Powers of `u` against powers of `g`. -/
lemma smb_u_ev (B : sm_Base F) (M : ℝ) (M1 : 1 ≤ M) (n : ℕ) (K : ℝ) (K0 : 0 ≤ K) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, K * sh_u M (F.g a) ^ n * F.g a ^ (0.235 : ℝ) ≤ ε := by
  have h1 : Tendsto (fun a => (F.g a)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (sm_LL.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 9))
    filter_upwards [smb_sz B] with a Z
    have g0 := Z.g0
    rw [← one_div, le_div_iff₀ g0]; nlinarith [Z.g2]
  have h2 := (isLittleO_log_rpow_rpow_atTop (n : ℝ) (by norm_num : (0 : ℝ) < 0.235)).bound (show 0 < ε / ((K + 1) * M ^ n) by positivity)
  filter_upwards [h1.eventually h2, smb_sz B] with a h Z
  have g0 := Z.g0
  have l1 : 1 ≤ Real.log (F.g a)⁻¹ := by
    have h3 := Z.logg; have : 2 ≤ Real.log (bx_LL a) := by
      rw [Real.le_log_iff_exp_le (by linarith [Z.l1])]
      have := Real.exp_one_lt_d9
      calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 2 := by have := Real.exp_pos 1; gcongr; linarith
        _ ≤ _ := by linarith [Z.l1]
    linarith
  have u1 : 1 ≤ sh_u M (F.g a) := by unfold sh_u; rw [Real.one_le_sqrt]; nlinarith
  have u2 : sh_u M (F.g a) ^ n ≤ M ^ n * Real.log (F.g a)⁻¹ ^ n := by
    calc _ ≤ (sh_u M (F.g a) ^ 2) ^ n := pow_le_pow_left₀ (by linarith) (by nlinarith) n
      _ = _ := by unfold sh_u; rw [Real.sq_sqrt (by nlinarith), mul_pow]
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  have gp : 0 < F.g a ^ (0.235 : ℝ) := by positivity
  have e : (F.g a)⁻¹ ^ (0.235 : ℝ) = (F.g a ^ (0.235 : ℝ))⁻¹ := Real.inv_rpow g0.le _
  rw [e] at h
  calc _ ≤ (K + 1) * (M ^ n * (ε / ((K + 1) * M ^ n) * (F.g a ^ (0.235 : ℝ))⁻¹)) * F.g a ^ (0.235 : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (u2.trans (mul_le_mul_of_nonneg_left h (by positivity))) (by positivity) (by linarith)) gp.le
    _ = ε := by field_simp

/-- **The error of the force.** -/
theorem smb_err_ev (B : sm_Base F) {C Cw M : ℝ} (C0 : 0 ≤ C) (Cw0 : 0 ≤ Cw) (M1 : 1 ≤ M) (c' : ℕ) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0,
    smb_err ((F.L : ℝ) ^ F.J a) (smb_s F a) C c' (sh_u M (F.g a)) (F.G a) (F.g a) a (Cw * a ^ 2) ≤ ε * a ^ 3 := by
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have K0 : 0 ≤ smb_c3 F.L C Cw := by unfold smb_c3; positivity
  filter_upwards [smb_sz B, smb_u_ev B M M1 (c' + 9) _ K0 ε0] with a Z h
  have a0 := Z.a0; have g0 := Z.g0; have g3 := Z.g3
  have s0 : (0 : ℝ) < smb_s F a := by unfold smb_s; push_cast; positivity
  have ek : 1 - sh_k = 0.51 := by unfold sh_k sh_e; norm_num
  set g := F.g a with hg
  have p : ∀ α β : ℝ, g ^ α * g ^ β = g ^ (α + β) := fun α β => (Real.rpow_add g0 α β).symm
  have an : ∀ {α β : ℝ}, β ≤ α → g ^ α ≤ g ^ β := fun h => Real.rpow_le_rpow_of_exponent_ge g0 (by linarith) h
  have r2 : (g ^ (0.255 : ℝ)) ^ 2 = g ^ (0.51 : ℝ) := by rw [sq, p]; norm_num
  have s1 := Z.s1; have s2 := Z.s2
  rw [ek, ← hg, ← r2] at s1 s2
  have J2 : (a * (F.L : ℝ) ^ F.J a) ^ 2 = a ^ 2 * (F.L : ℝ) ^ (2 * F.J a) := by rw [mul_pow, ← pow_mul, mul_comm (F.J a)]
  have u1 : 1 ≤ sh_u M g := by
    have : 1 ≤ Real.log g⁻¹ := by
      rw [Real.le_log_iff_exp_le (by positivity), ← one_div, le_div_iff₀ g0]; nlinarith [Real.exp_one_lt_d9]
    unfold sh_u; rw [Real.one_le_sqrt]; nlinarith
  have hG : |F.G a| ≤ 2 * g := by
    have l0 : 0 < bx_LL a := by linarith [Z.l1]
    have G0 : 0 < F.G a := by by_contra h; nlinarith [Z.G1, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) l0.le]
    rw [abs_of_pos G0]
    by_contra h; push Not at h
    nlinarith [Z.G2, Z.g1, mul_lt_mul_of_pos_right h l0]
  have key := smb_err_alg (a := a) (x := a * (F.L : ℝ) ^ F.J a) (y := a * smb_s F a) (u := sh_u M g) (g := g) (G := F.G a) (ρ := g ^ (0.255 : ℝ)) (δ := g ^ (0.235 : ℝ)) (L := F.L) (C := C) (Cw := Cw) c' a0 (by positivity)
    (by have h1 : (a * (F.L : ℝ) ^ F.J a) ^ 2 ≤ 1 := by rw [J2]; linarith [Z.J1]
        exact (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 h1) (by positivity) Z.hs u1 g0 (by linarith) hG (by positivity) (by positivity) L1 C0 Cw0
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul g0.le, p]; norm_num)
    (by refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [J2, mul_pow, r2, sq (g ^ (0.235 : ℝ)), p, p]
        refine Z.J1.trans ?_
        conv_lhs => rw [← hg, ← Real.rpow_one g]
        exact an (by norm_num))
    (an (by norm_num)) (by conv_lhs => rw [← Real.rpow_one g]
                           exact an (by norm_num))
    (by rw [J2]; exact Z.J2) (by refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2; rw [mul_pow (F.L : ℝ)]; exact s1)
    (by refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2; refine s2.trans ?_; rw [mul_pow, mul_pow]; nlinarith [sq_nonneg ((F.L : ℝ) * (a * smb_s F a))])
  rw [mul_div_cancel_left₀ _ a0.ne', mul_div_cancel_left₀ _ a0.ne'] at key
  exact key.trans (mul_le_mul_of_nonneg_right h (by positivity))
end Rg
