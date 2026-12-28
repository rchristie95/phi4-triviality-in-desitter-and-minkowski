import FixedCoupling.RgSmcB11
/-!
# Prop. S, part B12: the remainder of `smc_alg` tends to `0`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- `f0`, `f1` in powers of `a`. -/
lemma smc_f0_le {LJ S C g u L y : ℝ} {c' : ℕ} (a0 : 0 < a) (S0 : 0 < S) (LJ0 : 0 < LJ) (hy : y = a * S) (y1 : y ≤ 1) (C0 : 0 ≤ C) (g0 : 0 < g) (g1 : g ≤ 1) (u1 : 1 ≤ u) (L1 : 1 ≤ L) (J2 : g ≤ 2 * L ^ 2 * (a ^ 2 * LJ ^ 2)) :
    smc_f0 LJ (u / S) C c' u g ≤ a ^ 3 * (8 * L ^ 3 * C * u ^ (c' + 9) * (y⁻¹ * g)) := by
  have y0 : 0 < y := by rw [hy]; positivity
  have Y1 : 1 ≤ y⁻¹ := (one_le_inv₀ y0).2 y1
  have u0 : 0 < u := by linarith
  have h1 : g ^ 2 / LJ ^ 2 ≤ 2 * L ^ 2 * a ^ 2 * g := by
    rw [div_le_iff₀ (by positivity)]
    calc _ = g * g := by ring
      _ ≤ g * (2 * L ^ 2 * (a ^ 2 * LJ ^ 2)) := by gcongr
      _ = _ := by ring
  have h2 : g / LJ ≤ 2 * L * a := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [div_pow]; refine h1.trans ?_
    calc _ ≤ 2 * L ^ 2 * a ^ 2 * 1 := by gcongr
      _ ≤ _ := by rw [mul_pow, mul_pow]; nlinarith [show 0 ≤ L ^ 2 * a ^ 2 by positivity]
  have X : u / S = a * u * y⁻¹ := by rw [hy]; field_simp
  have uu : u ≤ u ^ (c' + 9) := le_self_pow₀ u1 (by omega)
  have uv : u * u ^ c' ≤ u ^ (c' + 9) := by rw [← pow_succ']; exact pow_le_pow_right₀ u1 (by omega)
  have u9 : u ^ 9 ≤ u ^ (c' + 9) := pow_le_pow_right₀ u1 (by omega)
  have L23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ L1 (by norm_num)
  have e3 : g ^ 3 / LJ ^ 3 = (g ^ 2 / LJ ^ 2) * (g / LJ) := by field_simp
  set U := u ^ (c' + 9) with hU
  have U0 : 0 < U := by positivity
  unfold smc_f0
  rw [mul_div_assoc C, mul_div_assoc _ (g ^ 3), e3, X]
  have p1 : a * u * y⁻¹ * (C * (g ^ 2 / LJ ^ 2)) ≤ a ^ 3 * (2 * L ^ 3 * C * U * (y⁻¹ * g)) := by
    calc _ ≤ a * U * y⁻¹ * (C * (2 * L ^ 3 * a ^ 2 * g)) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  have p2 : a * u * y⁻¹ * (C * u ^ c' * (g ^ 2 / LJ ^ 2)) ≤ a ^ 3 * (2 * L ^ 3 * C * U * (y⁻¹ * g)) := by
    calc _ = a * (u * u ^ c') * y⁻¹ * (C * (g ^ 2 / LJ ^ 2)) := by ring
      _ ≤ a * U * y⁻¹ * (C * (2 * L ^ 3 * a ^ 2 * g)) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  have p3 : C * u ^ 9 * (g ^ 2 / LJ ^ 2 * (g / LJ)) ≤ a ^ 3 * (4 * L ^ 3 * C * U * (y⁻¹ * g)) := by
    calc _ ≤ C * U * (2 * L ^ 2 * a ^ 2 * g * (2 * L * a)) := by gcongr
      _ = a ^ 3 * (4 * L ^ 3 * C * U * (1 * g)) := by ring
      _ ≤ _ := by gcongr
  linarith

lemma smc_f1_le {LJ S C g u y Cw r : ℝ} {c' : ℕ} (a0 : 0 < a) (S0 : 0 < S) (LJ0 : 0 < LJ) (hy : y = a * S) (C0 : 0 ≤ C) (g0 : 0 < g) (g1 : g ≤ 1) (u1 : 1 ≤ u) (J1 : a ^ 2 * LJ ^ 2 ≤ g) (LS : LJ ≤ S) (Cw0 : 0 ≤ Cw) (hr : r = √g) :
    smc_f1 LJ S (u / S) C c' u g a (Cw * a ^ 2) ≤ a * (C * u ^ (c' + 3) * (138 * (y⁻¹ * r) + Cw * y)) := by
  have y0 : 0 < y := by rw [hy]; positivity
  have u0 : 0 < u := by linarith
  have X : u / S = a * u * y⁻¹ := by rw [hy]; field_simp
  have r0 : 0 < r := by rw [hr]; positivity
  have r2 : r ^ 2 = g := by rw [hr]; exact Real.sq_sqrt g0.le
  have r1 : r ≤ 1 := by rw [hr]; exact Real.sqrt_le_one.2 g1
  have gr : g ≤ r := by rw [← r2]; nlinarith
  have aL : a * LJ ≤ r := by rw [hr]; exact Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact J1)
  have u2 : u ^ 2 ≤ u ^ (c' + 2) := pow_le_pow_right₀ u1 (by omega)
  have u3 : 1 ≤ u ^ (c' + 2) := one_le_pow₀ u1
  have u4 : u ^ c' ≤ u ^ (c' + 2) := pow_le_pow_right₀ u1 (by omega)
  have q : LJ ^ 2 * ((u / S) ^ 2 + 2 / (LJ * S) + 2 / S ^ 2) ≤ 5 * u ^ 2 := by
    have q0 : LJ / S ≤ 1 := (div_le_one S0).2 LS
    have q1 : 0 ≤ LJ / S := by positivity
    have q2 : (LJ / S) ^ 2 ≤ 1 := pow_le_one₀ q1 q0
    calc _ = (LJ / S) ^ 2 * u ^ 2 + 2 * (LJ / S) + 2 * (LJ / S) ^ 2 := by field_simp
      _ ≤ 1 * u ^ 2 + 2 * 1 + 2 * 1 := by gcongr
      _ ≤ _ := by nlinarith [one_le_pow₀ u1 (n := 2)]
  obtain ⟨W, hW⟩ : ∃ W, W = LJ ^ 2 * ((u / S) ^ 2 + 2 / (LJ * S) + 2 / S ^ 2) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have q' : W ≤ 5 * u ^ (c' + 2) := by rw [hW]; exact q.trans (by linarith)
  unfold smc_f1
  have V : C * (a * LJ + g) + 27 * (C * g * LJ ^ 2 * ((u / S) ^ 2 + 2 / (LJ * S) + 2 / S ^ 2)) + C * u ^ c' * (g + S ^ 2 * (Cw * a ^ 2)) ≤ C * u ^ (c' + 2) * (138 * r + Cw * y ^ 2) := by
    calc _ = C * (a * LJ + g) + 27 * (C * g * (LJ ^ 2 * ((u / S) ^ 2 + 2 / (LJ * S) + 2 / S ^ 2))) + C * u ^ c' * (g + Cw * y ^ 2) := by rw [hy]; ring
      _ = C * (a * LJ + g) + 27 * (C * g * W) + C * u ^ c' * (g + Cw * y ^ 2) := by rw [hW]
      _ ≤ C * ((r + r) * u ^ (c' + 2)) + 27 * (C * r * (5 * u ^ (c' + 2))) + C * u ^ (c' + 2) * (r + Cw * y ^ 2) := by
          gcongr
          · calc a * LJ + g ≤ (r + r) * 1 := by linarith
              _ ≤ _ := by gcongr
      _ = _ := by ring
  rw [X] at V ⊢
  calc _ ≤ a * u * y⁻¹ * (C * u ^ (c' + 2) * (138 * r + Cw * y ^ 2)) := mul_le_mul_of_nonneg_left V (by positivity)
    _ = _ := by field_simp; ring

/-- The right side of `smc_alg`, bounded by five products. -/
theorem smc_rem1 (K : smb_Kn F a k) (B : sm_Base F) (ok : sma_Ok F a) (Z : smb_Sz F a) {κ τ x} {b g e : F.Site a → ℝ} (R : smc_Dr F a κ τ x b g e) (κ0 : 0 ≤ κ) (τ0 : 0 ≤ τ) (τ3 : τ ≤ 3) (A1 : 1 ≤ sm_A a) (AP : sm_A a ≤ F.side a)
    {C M Kw Ct Cw θ q zb y : ℝ} {c' : ℕ} (C0 : 0 ≤ C) (u1 : 1 ≤ sh_u M (F.g a)) (Kw0 : 0 ≤ Kw) (Ct0 : 0 ≤ Ct) (Cw0 : 0 ≤ Cw) (θ0 : 0 ≤ θ) (q0 : 0 ≤ q) (hy : y = a * smb_s F a) (LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a)
    (hW : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then Kw * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0)
    (hz : |zb| ≤ C * F.g a) (hp0 : ∀ y : F.Site a, 0 ≤ F.p a * F.om a y) (hp : ∀ y, F.p a * F.om a y ≤ Ct * a ^ 2 * (F.Om a y ^ 2 + q)) (hq : q * sm_A a ^ 2 ≤ 1) (g1 : F.g a ≤ 1) :
    sh_u M (F.g a) / smb_s F a * (a ^ 3 * ∑ y, |smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - (b y - smc_D a b * F.O3 a y) - e y| + τ * a ^ 2 * ∑ y, F.Om a y ^ 2 * |smc_U F a g y - a * g y| + a ^ 2 * θ * ∑ y, |smc_U F a g y|
      + |zb| * ∑ y, |∑ μ, st_L μ (smc_U F a g) y|) +
    ∑ y, smc_Hm F a k g y * (smc_f0 ((F.L : ℝ) ^ F.J a) (sh_u M (F.g a) / smb_s F a) C c' (sh_u M (F.g a)) (F.g a) + smc_f1 ((F.L : ℝ) ^ F.J a) (smb_s F a) (sh_u M (F.g a) / smb_s F a) C c' (sh_u M (F.g a)) (F.g a) a (Cw * a ^ 2) * (F.p a * F.om a y)) ≤
    sh_u M (F.g a) * κ * (y⁻¹ * bx_LL a ^ (-(5 / 8) : ℝ) + 768000 * Kw * y + 81 * k ^ 5 * (y⁻¹ * (θ * sm_A a ^ 2)) + 162 * k ^ 5 * C * (y⁻¹ * F.g a)) +
      smc_cH k F.q.P * smc_cE * κ * (8 * F.L ^ 3 * C * sh_u M (F.g a) ^ (c' + 9) * (y⁻¹ * F.g a * sm_A a ^ 2)) +
      C * sh_u M (F.g a) ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y) * (Ct * (smc_cH k F.q.P * smc_cE * (smc_kO + 1) * κ)) := by
  have a0 := Z.a0; have g0 := Z.g0
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast K.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : y ≤ 1 := by rw [hy]; exact Z.hs
  have cH0 : 0 ≤ smc_cH k F.q.P := by unfold smc_cH; positivity
  have cE0 : 0 ≤ smc_cE := by unfold smc_cE; norm_num
  have cO0 : 0 ≤ smc_kO := by unfold smc_kO; norm_num
  have J1 : a ^ 2 * ((F.L : ℝ) ^ F.J a) ^ 2 ≤ F.g a := by rw [← pow_mul, mul_comm (F.J a) 2]; exact Z.J1
  have J2 : F.g a ≤ 2 * F.L ^ 2 * (a ^ 2 * ((F.L : ℝ) ^ F.J a) ^ 2) := by rw [← pow_mul, mul_comm (F.J a) 2]; exact Z.J2
  have f0 := smc_f0_le (c' := c') a0 s0 (by positivity : 0 < (F.L : ℝ) ^ F.J a) hy y1 C0 g0 g1 u1 L1 J2
  have f1 := smc_f1_le (c' := c') a0 s0 (by positivity : 0 < (F.L : ℝ) ^ F.J a) hy C0 g0 g1 u1 J1 LS Cw0 rfl
  set u := sh_u M (F.g a) with hu
  have u0 : 0 < u := by linarith
  have X : u / smb_s F a = a * u * y⁻¹ := by rw [hy]; field_simp
  have a4 : 0 < a ^ 4 := by positivity
  have P0 : 0 < F.side a := by linarith
  -- sums of `g`
  have G1 : ∑ y, |g y| ≤ κ * sm_A a ^ 2 / a ^ 4 := by rw [le_div_iff₀ a4]; linarith [R.g1]
  have G2 : ∑ y, F.Om a y ^ 2 * |g y| ≤ κ / a ^ 4 := by rw [le_div_iff₀ a4]; linarith [R.g2]
  have G3 : ∑ y, |smc_H g y| ≤ κ / a ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith [R.Hg]
  have t1 : u / smb_s F a * (a ^ 3 * ∑ y, |smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - (b y - smc_D a b * F.O3 a y) - e y|) ≤ u * κ * (y⁻¹ * bx_LL a ^ (-(5 / 8) : ℝ)) := by
    rw [X]
    calc _ = u * y⁻¹ * (a ^ 4 * ∑ y, |smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - (b y - smc_D a b * F.O3 a y) - e y|) := by ring
      _ ≤ u * y⁻¹ * (κ * bx_LL a ^ (-(5 / 8) : ℝ)) := mul_le_mul_of_nonneg_left R.rem (by positivity)
      _ = _ := by ring
  have t2 : u / smb_s F a * (τ * a ^ 2 * ∑ y, F.Om a y ^ 2 * |smc_U F a g y - a * g y|) ≤ u * κ * (768000 * Kw * y) := by
    have h1 := smc_Ug_O2 a0 K.s1 Z.hs Kw0 hW g
    have h2 : ∑ z, F.Om a z ^ 2 * |smc_H g z| ≤ 4 * (κ / a ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left G3 (by norm_num)); rw [mul_sum]
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (smb_Om_pos z).le (smc_O_le z) 2
        _ = 4 := by norm_num
    calc _ ≤ u / smb_s F a * (3 * a ^ 2 * (a * (64000 * Kw * (smb_s F a : ℝ) ^ 2) * (4 * (κ / a ^ 2)))) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by rw [hy]; field_simp; ring
  have t3 : u / smb_s F a * (a ^ 2 * θ * ∑ y, |smc_U F a g y|) ≤ u * κ * (81 * k ^ 5 * (y⁻¹ * (θ * sm_A a ^ 2))) := by
    calc _ ≤ u / smb_s F a * (a ^ 2 * θ * (a * (81 * k ^ 5 * (κ * sm_A a ^ 2 / a ^ 4)))) := by gcongr; exact (smc_U_l1 K a0 g).trans (by gcongr)
      _ = _ := by rw [hy]; field_simp
  have t4 : u / smb_s F a * (|zb| * ∑ y, |∑ μ, st_L μ (smc_U F a g) y|) ≤ u * κ * (162 * k ^ 5 * C * (y⁻¹ * F.g a)) := by
    have h1 := smc_LU B ok K a0 g
    have h2 : (((F.L ^ F.N a : ℕ) : ℝ) ^ 2)⁻¹ * ∑ z, |g z| ≤ κ / a ^ 2 := by
      have e1 : (((F.L ^ F.N a : ℕ) : ℝ) ^ 2)⁻¹ = a ^ 2 / F.side a ^ 2 := by rw [smc_side_eq]; field_simp
      rw [e1]
      calc _ ≤ a ^ 2 / F.side a ^ 2 * (κ * F.side a ^ 2 / a ^ 4) := by gcongr; exact G1.trans (by gcongr)
        _ = _ := by field_simp
    calc _ ≤ u / smb_s F a * (C * F.g a * (a * (81 * k ^ 5) * (κ / a ^ 2 + κ / a ^ 2))) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by rw [hy]; field_simp; ring
  have H0 : ∀ y, 0 ≤ smc_Hm F a k g y := fun y => smc_Hm_nn a0.le g y
  have S1 : ∑ y, smc_Hm F a k g y ≤ smc_cH k F.q.P * smc_cE * κ * sm_A a ^ 2 / a ^ 3 := by
    refine (smc_Hm_sum K.s1 a0.le g).trans ?_
    calc _ ≤ smc_cH k F.q.P * smc_cE * a * (κ * sm_A a ^ 2 / a ^ 4) := by gcongr
      _ = _ := by field_simp
  have S2 : ∑ y, F.Om a y ^ 2 * smc_Hm F a k g y ≤ smc_cH k F.q.P * smc_cE * smc_kO * κ / a ^ 3 := by
    refine (smc_Hm_O2 K.s1 a0 Z.hs g).trans ?_
    calc _ ≤ smc_cH k F.q.P * smc_cE * smc_kO * a * (κ / a ^ 4) := by gcongr
      _ = _ := by field_simp
  have S3 : ∑ y, smc_Hm F a k g y * (F.p a * F.om a y) ≤ Ct * (smc_cH k F.q.P * smc_cE * (smc_kO + 1) * κ) / a := by
    calc _ ≤ ∑ y, Ct * a ^ 2 * (F.Om a y ^ 2 * smc_Hm F a k g y + q * smc_Hm F a k g y) := sum_le_sum fun y _ => by
          calc _ ≤ smc_Hm F a k g y * (Ct * a ^ 2 * (F.Om a y ^ 2 + q)) := mul_le_mul_of_nonneg_left (hp y) (H0 y)
            _ = _ := by ring
      _ = Ct * a ^ 2 * (∑ y, F.Om a y ^ 2 * smc_Hm F a k g y + q * ∑ y, smc_Hm F a k g y) := by rw [← mul_sum, sum_add_distrib, ← mul_sum]
      _ ≤ Ct * a ^ 2 * (smc_cH k F.q.P * smc_cE * smc_kO * κ / a ^ 3 + q * (smc_cH k F.q.P * smc_cE * κ * sm_A a ^ 2 / a ^ 3)) := by gcongr
      _ = Ct * (smc_cH k F.q.P * smc_cE * κ) * (smc_kO + q * sm_A a ^ 2) / a := by field_simp
      _ ≤ Ct * (smc_cH k F.q.P * smc_cE * κ) * (smc_kO + 1) / a := by gcongr
      _ = _ := by ring
  have r0 : 0 ≤ C * u ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y) := by positivity
  have t5 : ∑ y, smc_Hm F a k g y * (smc_f0 ((F.L : ℝ) ^ F.J a) (u / smb_s F a) C c' u (F.g a) + smc_f1 ((F.L : ℝ) ^ F.J a) (smb_s F a) (u / smb_s F a) C c' u (F.g a) a (Cw * a ^ 2) * (F.p a * F.om a y)) ≤
      smc_cH k F.q.P * smc_cE * κ * (8 * F.L ^ 3 * C * u ^ (c' + 9) * (y⁻¹ * F.g a * sm_A a ^ 2)) + C * u ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y) * (Ct * (smc_cH k F.q.P * smc_cE * (smc_kO + 1) * κ)) := by
    have po : ∀ y, 0 ≤ Ct * a ^ 2 * (F.Om a y ^ 2 + q) := fun y => by positivity
    calc _ ≤ ∑ z, (a ^ 3 * (8 * F.L ^ 3 * C * u ^ (c' + 9) * (y⁻¹ * F.g a)) * smc_Hm F a k g z + a * (C * u ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y)) * (smc_Hm F a k g z * (F.p a * F.om a z))) := sum_le_sum fun z _ => by
          have h1 := mul_le_mul_of_nonneg_left f0 (H0 z)
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f1 (hp0 z)) (H0 z)
          rw [mul_add]; linarith
      _ = a ^ 3 * (8 * F.L ^ 3 * C * u ^ (c' + 9) * (y⁻¹ * F.g a)) * ∑ y, smc_Hm F a k g y + a * (C * u ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y)) * ∑ y, smc_Hm F a k g y * (F.p a * F.om a y) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ a ^ 3 * (8 * F.L ^ 3 * C * u ^ (c' + 9) * (y⁻¹ * F.g a)) * (smc_cH k F.q.P * smc_cE * κ * sm_A a ^ 2 / a ^ 3) + a * (C * u ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y)) * (Ct * (smc_cH k F.q.P * smc_cE * (smc_kO + 1) * κ) / a) := by gcongr
      _ = _ := by field_simp
  rw [mul_add (u / _), mul_add (u / _), mul_add (u / _)]
  linarith
end Rg
