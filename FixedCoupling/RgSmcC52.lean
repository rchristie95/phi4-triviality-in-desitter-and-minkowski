import FixedCoupling.RgSmcC51
/-!
# The other modes, part C52: **the equation of motion for `Xⁿ` against a direction** : `smc_cen`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

set_option maxHeartbeats 2000000 in
theorem smc_cen (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) {K : ℝ} (K0 : 0 < K) (HD : sm_D F K) (HT : sm_Ty F K) (h52 : sm_52 F K) (HL : sm_L F K) (HS : sm_Sψ F K)
    {Cκ Cf Cv : ℝ} (Cκ1 : 1 ≤ Cκ) (Cf0 : 0 ≤ Cf) (Cv0 : 0 ≤ Cv) (i n : ℕ) (hn : n ≤ 2 * i + 1) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ (f v g : F.Site a → ℝ), (∀ y, |f y| ≤ Cf * F.O3 a y) → (∀ y, |v y| ≤ Cv * bx_LL a ^ 2 * F.O3 a y) → smc_Dq F a Cκ (2 * F.tau a t) v g →
      |∫ χ, F.lin a f χ ^ n * F.lin a v χ ∂F.law a t - n * (F.I a fun y => f y * g y) * ∫ χ, F.lin a f χ ^ (n - 1) ∂F.law a t| ≤ ε * smc_E F a t i (fun z => a ^ 3 * f z) := by
  obtain ⟨k, hA⟩ := smc_At_ev B D
  obtain ⟨CL, CL0, hLP⟩ := HLP
  obtain ⟨C2, C21, hU⟩ := smc_uq B D Cκ1
  have C20 : 0 ≤ C2 := by linarith
  have ε8 : 0 < ε / 8 := by positivity
  obtain ⟨c, c0, hcr⟩ := smc_crT B D K0 HD C20 Cf0 Cv0 n
  obtain ⟨M, M1, hTy⟩ := HT (2 * (2 * n + 14 + 3))
  obtain ⟨CΘ, CΘ0, hΘ⟩ := sh1_Typ_cut
  obtain ⟨C', c', C'0, hlast⟩ := B.last sh_k (4 * M) smb_k.1 smb_k.2 (by linarith)
  obtain ⟨cQ, cQ1, hQ⟩ := smc_Q_ev B
  obtain ⟨Kw, Kw0, hW⟩ := smc_Wk B D
  set W1 := CΘ * (k * Cκ * cQ ^ 3) with hW1
  filter_upwards [hLP, hU, hcr, hA, hTy, hlast, hQ, hW, smc_tl B |>.choose_spec.2, sma_ok B, smc_len_ev B 1, smc_remq B D hA (M := 4 * M) C'0.le (by linarith) (by linarith : 0 ≤ Cκ) ε8 c' 0,
      smc_small (3 * c + W1 * c) 0 (show (0 : ℝ) < 1 by norm_num) ε8, smc_small (n * (512000 * Cf * Kw * Cκ * cQ ^ 2)) 0 (show (0 : ℝ) < 1 / 2 by norm_num) ε8,
      smc_Lrown B D HL CL0 C20 Cf0 i n hn ε8, smc_Crown B D K0 h52 HS CL0 C20 i n hn ε8, D.c1.choose_spec]
    with a hLP hU hcr hA hTy last Q hW htl ok l1 hrem sml sml2 hLr hCr hc1 t ht f v g hf hv R
  have A := hA.1 t ht.1
  have a0 := A.O.a0
  have pr := A.pr
  have Us := hU t ht.1 v g _ R
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have g0 := Q.Z.g0
  have g1 : F.g a < 1 := by linarith [Q.Z.g3]
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Q.Z.G1]
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast Q.s1
  obtain ⟨R0, lk, lR, _, _, _⟩ := l1
  have as1 : a * smb_s F a ≤ 1 := by linarith
  obtain ⟨J, u, HJ⟩ := hLP (sm_Rb a) le_rfl (by linarith)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨⟨QW, Q3, EY, L, ωQ, Ker, T⟩, ϖ, zb, Co⟩ := last t ht.1
  obtain ⟨Θ, cΘ, oΘ, sΘ⟩ := hΘ (F.par a) (F.m a) M (F.g a) (by linarith) g0 g1
  have sC := hc1.2.1
  have hK : (F.C1 a)⁻¹.IsSymm := by unfold Matrix.IsSymm; rw [Matrix.transpose_nonsing_inv, sC]
  set h : F.Site a → ℝ := fun z => a ^ 3 * f z with hh
  set β : F.Site a → ℝ := fun z => a ^ 3 * v z with hβ
  set E := smc_E F a t i h with hE
  have E1 : 1 ≤ E := smc_E1 _ _
  have lf : ∀ (f : F.Site a → ℝ) (χ : F.Fld a), F.lin a f χ = ∑ z, a ^ 3 * f z * χ z := fun f χ => by unfold sm_Fam.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [lf]
  have pX := smc_Po.lin h
  have pP : smc_Po (smc_Pq F a g) := (smc_Po.sum univ fun y _ => (((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * F.C1 a 0 0))).mul (smc_Po.const (smc_U F a g y))).cmul (F.G a)
  have pD : smc_Po fun χ : F.Fld a => n * (∑ z, h z * χ z) ^ (n - 1) * ∑ y, h y * smc_U F a g y := ((pX.pow (n - 1)).cmul n).mul (smc_Po.const _)
  have sc := smc_scoreq B A hK (β := β) (h := fun y => a * smc_H g y) (U := smc_U F a g) L CΘ0.le cΘ oΘ sΘ (pX.pow n) (smc_cdn h n) pD (smc_Uinv B ok g) (fun χ => smc_fdn h _ n χ) ε8.le pP
    (fun χ hχ => by
      have := hrem t ht.1 (by linarith : 0 ≤ Cκ) (le_of_eq (by unfold sm_pl; simp)) R L T Co χ hχ
      simp only [mul_zero, add_zero] at this
      exact this)
  obtain ⟨r1, r2, r3, r4⟩ := hcr t ht f v g hf hv Us
  -- the atypical part
  set q := √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have q1 : q ≤ (bx_LL a ^ (2 * n + 14 + 3))⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (hTy t ht).trans (le_of_eq ?_)⟩
    rw [inv_pow, ← pow_mul, mul_comm]
  have A2 : sm_A a ^ 2 ≤ bx_LL a := by
    have : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    rw [this]; have := Real.rpow_le_rpow_of_exponent_le L1 (show (5 / 8 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
  have gs : ∑ y, |g y| ≤ Cκ * bx_LL a / a ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have := R.g1.trans (mul_le_mul_of_nonneg_left A2 (by linarith : 0 ≤ Cκ))
    linarith
  have u1 : 1 ≤ sh_u M (F.g a) := smb_u1 Q.Z M1
  set φ := sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) (smc_U F a g) with hφ
  have t1 : CΘ * φ ≤ W1 * bx_LL a ^ 2 := by
    have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
    have h1 := smc_U_ph A.K hA.2 a0 g (v := sh_u M (F.g a)) (by linarith)
    rw [hφ, es]
    have h2 : k * a / (sh_u M (F.g a) * (smb_s F a : ℝ) ^ 3) * ∑ z, |g z| ≤ k * Cκ * bx_LL a * (cQ ^ 3 * bx_LL a) := by
      have y3 : (a * smb_s F a : ℝ)⁻¹ ^ 3 ≤ cQ ^ 3 * bx_LL a := by
        calc _ ≤ (cQ * bx_LL a ^ (51 / 200 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) Q.as2 3
          _ = cQ ^ 3 * bx_LL a ^ (153 / 200 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num
          _ ≤ cQ ^ 3 * bx_LL a ^ (1 : ℝ) := by gcongr; norm_num
          _ = _ := by rw [Real.rpow_one]
      calc _ ≤ k * a / (1 * (smb_s F a : ℝ) ^ 3) * (Cκ * bx_LL a / a ^ 4) := by gcongr
        _ = k * Cκ * bx_LL a * (a * smb_s F a : ℝ)⁻¹ ^ 3 := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ CΘ * (k * Cκ * bx_LL a * (cQ ^ 3 * bx_LL a)) := mul_le_mul_of_nonneg_left (h1.trans h2) CΘ0.le
      _ = _ := by rw [hW1]; ring
  have φ0 : 0 ≤ CΘ * φ := mul_nonneg CΘ0.le (apply_nonneg _ _)
  have at1 := smc_at c0 L1 r1 r2 r3 r4 (Real.sqrt_nonneg _) q0 q1 φ0 t1
  have at2 := at1.trans (show _ ≤ ε / 8 by
    unfold sm_pl at sml; rw [pow_zero, mul_one, Real.rpow_neg_one] at sml; exact sml)
  -- the cubic term
  have cb := smc_splitX A a0 G0 J (pX.pow n) g
  have c1 := hLr t ht J u HJ f g hf Us
  have c2 := hCr t ht J u HJ h g Us
  -- the right side
  have iu := smc_IU a0 (by exact_mod_cast Q.s1) as1 Kw0 hW Cf0 hf R.Hg
  have x1 := smc_Xn A h (n := n) (i := i) (by omega)
  have x2 := smc_Xn A h (n := n - 1) (i := i) (by omega)
  have x3 : |∫ χ, (∑ z, h z * χ z) ^ (n - 1) ∂F.law a t| ≤ E := abs_integral_le_integral_abs.trans x2
  set I1 := ∑ y, a ^ 3 * f y * smc_U F a g y with hI1
  set I2 := F.I a fun y => f y * g y with hI2
  have eD : ∫ χ, n * (∑ z, h z * χ z) ^ (n - 1) * I1 ∂F.law a t = n * I1 * ∫ χ, (∑ z, h z * χ z) ^ (n - 1) ∂F.law a t := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun χ => by ring)
  rw [eD] at sc
  have y1 : |n * I1 * ∫ χ, (∑ z, h z * χ z) ^ (n - 1) ∂F.law a t - n * I2 * ∫ χ, (∑ z, h z * χ z) ^ (n - 1) ∂F.law a t| ≤ ε / 8 * E := by
    have e : n * I1 * ∫ χ, (∑ z, h z * χ z) ^ (n - 1) ∂F.law a t - n * I2 * ∫ χ, (∑ z, h z * χ z) ^ (n - 1) ∂F.law a t = n * (I1 - I2) * ∫ χ, (∑ z, h z * χ z) ^ (n - 1) ∂F.law a t := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    refine mul_le_mul ?_ x3 (abs_nonneg _) ε8.le
    have as2 : (a * smb_s F a) ^ 2 ≤ cQ ^ 2 * bx_LL a ^ (-(1 / 2) : ℝ) := by
      calc _ ≤ (cQ * bx_LL a ^ (-(51 / 200) : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) Q.as1 2
        _ = cQ ^ 2 * bx_LL a ^ (-(51 / 100) : ℝ) := by rw [mul_pow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)) (by positivity)
    unfold sm_pl at sml2; rw [pow_zero, mul_one] at sml2
    calc _ ≤ n * (512000 * Cf * Kw * Cκ * (cQ ^ 2 * bx_LL a ^ (-(1 / 2) : ℝ))) := mul_le_mul_of_nonneg_left (iu.trans (mul_le_mul_of_nonneg_left as2 (by positivity))) (Nat.cast_nonneg n)
      _ = n * (512000 * Cf * Kw * Cκ * cQ ^ 2) * bx_LL a ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ _ := sml2
  have x1' : ε / 8 * ∫ χ, |(∑ z, h z * χ z) ^ n| ∂F.law a t ≤ ε / 8 * E := mul_le_mul_of_nonneg_left x1 ε8.le
  have eE : ε / 8 ≤ ε / 8 * E := le_mul_of_one_le_right ε8.le E1
  have eE8 : ε * E = 8 * (ε / 8 * E) := by ring
  have nn : 0 ≤ ε / 8 * E := by positivity
  have sc2 := sc.trans (add_le_add x1' at2)
  have cb2 := cb.trans (add_le_add c1 c2)
  rw [eE8]
  rw [abs_le] at sc2 cb2 y1 ⊢
  constructor <;> linarith [sc2.1, sc2.2, cb2.1, cb2.2, y1.1, y1.2]
end Rg
