import RealTime.MassQC
import FixedCoupling.RgSmcC52
/-!
# The full field for `t ≤ 0`, part 4: the equation of motion against a direction
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace RealTime.Mass.N
open Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma cen_ar2 {k r : ℝ} (k1 : 1 ≤ k) (r0 : 0 ≤ r) (h : 4 * k * r ≤ 1) : r ≤ 1 := by nlinarith

lemma cen_ar {y G K1 C2 Cf CT s p T δ : ℝ} (y1 : 1 ≤ y) (G0 : 0 ≤ G) (hG : G ≤ 9 / y ^ 200) (K10 : 0 ≤ K1) (C20 : 0 ≤ C2) (Cf0 : 0 ≤ Cf) (CT0 : 0 ≤ CT) (li : s ≤ K1 * y ^ 51) (s0 : 0 ≤ s) (ply : p ≤ y) (p0 : 0 ≤ p) (hT : T ≤ CT * y ^ 68) (δ0 : 0 < δ)
    (yb : 54 * K1 * C2 * Cf * K1 ^ 2 * CT / δ ≤ y) : G * (6 * K1 * (C2 * p) * Cf * s ^ 2 * T) ≤ δ := by
  have yp : 0 < y := by linarith
  have hN0 : 0 ≤ 54 * K1 * C2 * Cf * K1 ^ 2 * CT := by positivity
  rw [div_le_iff₀ δ0] at yb
  calc _ ≤ G * (6 * K1 * (C2 * p) * Cf * s ^ 2 * (CT * y ^ 68)) := by gcongr
    _ ≤ 9 / y ^ 200 * (6 * K1 * (C2 * y) * Cf * (K1 * y ^ 51) ^ 2 * (CT * y ^ 68)) := by gcongr
    _ = (54 * K1 * C2 * Cf * K1 ^ 2 * CT) * (y ^ 171 / y ^ 200) := by ring
    _ ≤ (54 * K1 * C2 * Cf * K1 ^ 2 * CT) * y⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hN0
        rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ yp, ← pow_succ]
        exact pow_le_pow_right₀ y1 (by norm_num)
    _ ≤ _ := by rw [← div_eq_mul_inv, div_le_iff₀ yp]; linarith

set_option maxHeartbeats 4000000 in
/-- **The equation of motion**, uniformly in `-3/2 ≤ τ ≤ 0`, if `S` is bounded at `t = 0`: `⟨(f,φ)(v,φ)⟩ = ∫ f g + o(1)` for `v = Hg/a² - 2τΩ²g`. -/
theorem smc_cen1 (B : sm_Base F) (D : sm_Dict F) (BN : sm_BaseN F) {K K' : ℝ} (K0 : 0 < K) (HD : Rg.sm_D F K) (Hd : Rg.sm_dec F K) (hS : ∀ᶠ a in 𝓝[>] 0, F.S a 0 ≤ K')
    {Cκ Cf Cv : ℝ} (Cκ1 : 1 ≤ Cκ) (Cf0 : 0 ≤ Cf) (Cv0 : 0 ≤ Cv) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.RngN a t →
    ∀ (f v g : F.Site a → ℝ), (∀ y, |f y| ≤ Cf * F.O3 a y) → (∀ y, |v y| ≤ Cv * bx_LL a ^ 2 * F.O3 a y) → smc_Dq F a Cκ (2 * F.tau a t) v g →
      |∫ χ, F.lin a f χ * F.lin a v χ ∂F.law a t - F.I a fun y => f y * g y| ≤ ε := by
  obtain ⟨k, hA⟩ := smc_At_ev B D
  have hAN := smb_at_ev B D BN (hA.mono fun a h => h.1)
  obtain ⟨K1, ky, K11, hYy⟩ := smc_Yy_ev B D BN HD Hd
  have hYy := hYy 1 le_rfl
  obtain ⟨CT, CT0, hT⟩ := Th_ev B D Hd K1 ky hS
  obtain ⟨C2, C21, hU⟩ := smc_uq B D Cκ1
  have C20 : 0 ≤ C2 := by linarith
  obtain ⟨Cm, hCm⟩ : ∃ z : ℝ, z = 1 + Cf ^ 2 * smc_Xc k * (1 + |K'|) := ⟨_, rfl⟩
  have Cm1 : 1 ≤ Cm := by rw [hCm]; have := smc_Xc0 k; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨δ, hδ⟩ : ∃ z : ℝ, z = ε / (4 * (1 + Cm)) := ⟨_, rfl⟩
  have ε8 : 0 < δ := by rw [hδ]; positivity
  have δε : δ * (1 + Cm) = ε / 4 := by rw [hδ]; field_simp
  obtain ⟨c, c0, hcr⟩ := smc_crT B D BN K0 HD C20 Cf0 Cv0 1
  obtain ⟨M, M1, hTy⟩ := sm_TyN B D BN HD (2 * (2 * 1 + 14 + 3))
  obtain ⟨CΘ, CΘ0, hΘ⟩ := sh1_Typ_cut
  obtain ⟨C', c', C'0, hlast⟩ := BN.last sh_k (4 * M) smb_k.1 smb_k.2 (by linarith)
  obtain ⟨cQ, cQ1, hQ⟩ := smc_Q_ev B
  obtain ⟨Kw, Kw0, hW⟩ := smc_Wk B D
  set W1 := CΘ * (k * Cκ * cQ ^ 3) with hW1
  have big : ∀ᶠ a : ℝ in 𝓝[>] 0, |K'| ≤ K * √(bx_LL a) :=
    ((Real.tendsto_sqrt_atTop.comp sm_LL).const_mul_atTop K0).eventually_ge_atTop _
  filter_upwards [hYy, hT, hAN, hS, big, sm_ev B, sm_newk B D BN, smc_len_ev B (4 * k), smb_pl_ev 1, smb_y_top.eventually_ge_atTop 16, (smb_y_top.eventually_ge_atTop (54 * K1 * C2 * Cf * K1 ^ 2 * CT / δ)), hU, hcr, hA, hTy, hlast, hQ, hW, sma_ok B, smc_len_ev B 1, smc_remq B D hA (M := 4 * M) C'0.le (by linarith) (by linarith : 0 ≤ Cκ) ε8 c' 0,
      smc_small (3 * c + W1 * c) 0 (show (0 : ℝ) < 1 by norm_num) ε8, smc_small (1 * (512000 * Cf * Kw * Cκ * cQ ^ 2)) 0 (show (0 : ℝ) < 1 / 2 by norm_num) ε8, D.c1.choose_spec]
    with a hYy hT hAN hS big ev hN l1k ply y16 yb hU hcr hA hTy last Q hW ok l1 hrem sml sml2 hc1 t htr f v g hf hv R
  have ht : F.PathN K a t := ⟨htr, (hS.trans (le_abs_self _)).trans big⟩
  have p0 := path0 ev.2.2.2.2.1.le ht
  have A := hAN t ht.1
  have A0 := hA.1 0 p0.1
  obtain ⟨-, Y0⟩ := hYy t ht
  have hT := hT 1 p0 Y0
  have a0 := A.O.a0
  have pr := A.pr
  have Us := hU 0 p0.1 v g _ R
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have g0 := Q.Z.g0
  have g1 : F.g a < 1 := by linarith [Q.Z.g3]
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Q.Z.G1]
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast Q.s1
  obtain ⟨R0, lk, lR, _, _, _⟩ := l1
  have as1 : a * smb_s F a ≤ 1 := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨⟨QW, Q3, EY, L, ωQ, Ker, T⟩, ϖ, zb, Co⟩ := last t ht.1
  obtain ⟨Θ, cΘ, oΘ, sΘ⟩ := hΘ (F.par a) (F.m a) M (F.g a) (by linarith) g0 g1
  have sC := hc1.2.1
  have hK : (F.C1 a)⁻¹.IsSymm := by unfold Matrix.IsSymm; rw [Matrix.transpose_nonsing_inv, sC]
  set h : F.Site a → ℝ := fun z => a ^ 3 * f z with hh
  set β : F.Site a → ℝ := fun z => a ^ 3 * v z with hβ
  have lf : ∀ (f : F.Site a → ℝ) (χ : F.Fld a), F.lin a f χ = ∑ z, a ^ 3 * f z * χ z := fun f χ => by unfold sm_Fam.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [lf]
  have pX := smc_Po.lin h
  have pP : smc_Po (smc_Pq F a g) := (smc_Po.sum univ fun y _ => (((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * F.C1 a 0 0))).mul (smc_Po.const (smc_U F a g y))).cmul (F.G a)
  have pD : smc_Po fun χ : F.Fld a => (1 : ℕ) * (∑ z, h z * χ z) ^ (1 - 1) * ∑ y, h y * smc_U F a g y := ((pX.pow (1 - 1)).cmul (1 : ℕ)).mul (smc_Po.const _)
  have sc := smc_scoreq B A hK (β := β) (h := fun y => a * smc_H g y) (U := smc_U F a g) L CΘ0.le cΘ oΘ sΘ (pX.pow 1) (smc_cdn h 1) pD (smc_Uinv B ok g) (fun χ => smc_fdn h _ 1 χ) ε8.le pP
    (fun χ hχ => by
      have := hrem t ht.1 (by linarith : 0 ≤ Cκ) (le_of_eq (by unfold sm_pl; simp)) R L T Co χ hχ
      simp only [mul_zero, add_zero] at this
      exact this)
  obtain ⟨r1, r2, r3, r4⟩ := hcr t ht f v g hf hv Us
  -- the atypical part
  set q := √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have q1 : q ≤ (bx_LL a ^ (2 * 1 + 14 + 3))⁻¹ := by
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
  have at2 := at1.trans (show _ ≤ δ by
    unfold sm_pl at sml; rw [pow_zero, mul_one, Real.rpow_neg_one] at sml; exact sml)
  simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero] at sc
  rw [integral_const, probReal_univ, one_smul] at sc
  -- the cubic term
  have y1 := Y0.y1
  have yp : 0 < smb_y a := by linarith
  have q1' : 1 ≤ √(bx_LL a) := Real.one_le_sqrt.2 L1
  have sA : 16 * sm_A a ≤ 4 * √(bx_LL a) + 1 := by
    have e1 : sm_A a ^ 2 = smb_y a ^ 125 := by
      rw [smc_A_eq L1]; unfold smb_y
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul L0.le, ← Real.rpow_mul L0.le]; norm_num
    have e2 : bx_LL a = smb_y a ^ 200 := by unfold smb_y; rw [← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    have h : 4 * sm_A a ≤ √(bx_LL a) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, e1, e2]
      calc (4 : ℝ) ^ 2 * smb_y a ^ 125 ≤ smb_y a * smb_y a ^ 125 := by gcongr; linarith
        _ = smb_y a ^ 126 := by ring
        _ ≤ _ := pow_le_pow_right₀ y1 (by norm_num)
    linarith
  have pl0 : 0 ≤ sm_pl a 1 := by unfold sm_pl; exact pow_nonneg (Real.log_nonneg L1) _
  have cb := cub_le B Y0 A (hN t ht.1) ht.1.1 G0 (mul_nonneg C20 pl0) Us sA Cf0 hf
  have cb2 : |∫ χ, (∑ x, a ^ 3 * f x * χ x) * smc_Pq F a g χ ∂F.law a t| ≤ δ := by
    refine cb.trans ?_
    have e2 : bx_LL a = smb_y a ^ 200 := by unfold smb_y; rw [← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    have hG : F.G a ≤ 9 / smb_y a ^ 200 := by rw [le_div_iff₀ (by positivity), ← e2]; exact Q.Z.G2
    exact cen_ar y1 G0 hG (by linarith) C20 Cf0 CT0 Y0.li (by positivity) ply pl0 hT ε8 yb
  -- the right side
  have iu := smc_IU a0 (by exact_mod_cast Q.s1) as1 Kw0 hW Cf0 hf R.Hg
  have as2 : (a * smb_s F a) ^ 2 ≤ cQ ^ 2 * bx_LL a ^ (-(1 / 2) : ℝ) := by
    calc _ ≤ (cQ * bx_LL a ^ (-(51 / 200) : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) Q.as1 2
      _ = cQ ^ 2 * bx_LL a ^ (-(51 / 100) : ℝ) := by rw [mul_pow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)) (by positivity)
  unfold sm_pl at sml2; rw [pow_zero, mul_one, one_mul] at sml2
  have iu2 : _ ≤ δ := iu.trans ((mul_le_mul_of_nonneg_left as2 (by positivity)).trans (le_trans (le_of_eq (by ring)) sml2))
  -- the first moment
  have h8 : 4 * k * (a * smb_s F a) ≤ 1 := l1k.2.1.trans (by
    have h1 := l1k.2.2.1
    have := A.K.k1
    have : (1 : ℝ) ≤ k := by exact_mod_cast this
    exact cen_ar2 this l1k.1.le h1)
  have r0 : 0 ≤ F.ra a := by linarith [ev.2.2.1]
  have Vf : F.GGk a t h h ≤ Cm - 1 := by
    refine ((GGk_le B r0 ht.1.1 _ _).trans (smc_GG3 B A0 h8 Cf0 hf)).trans ?_
    rw [hCm, add_sub_cancel_left]
    have := smc_Xc0 k
    gcongr
    exact hS.trans (le_abs_self _)
  have x1 : ∫ χ, |∑ z, h z * χ z| ∂F.law a t ≤ Cm := by
    have m := A.nm h 1
    rw [pow_one] at m
    have d1 : ((2 * 1 - 1).doubleFactorial : ℝ) = 1 := by norm_num
    rw [d1, one_mul] at m
    refine (integral_mono (pX.abs.intN A) (((smc_Po.const 1).add (pX.pow 2)).intN A) fun χ => ?_).trans ?_
    · dsimp only; nlinarith [sq_abs (∑ z, h z * χ z), sq_nonneg (|∑ z, h z * χ z| - 1)]
    · rw [integral_add (integrable_const _) ((pX.pow 2).intN A)]
      simp only [integral_const, probReal_univ, one_smul]
      linarith
  have x1' : δ * ∫ χ, |∑ z, h z * χ z| ∂F.law a t ≤ δ * Cm := mul_le_mul_of_nonneg_left x1 ε8.le
  simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero] at at2
  have sc2 := sc.trans (add_le_add x1' at2)
  have e4 : ε = 4 * δ + 4 * (δ * Cm) := by linear_combination -4 * δε
  have nn : 0 ≤ δ * Cm := by positivity
  rw [abs_le] at sc2 cb2 iu2 ⊢
  constructor <;> linarith [sc2.1, sc2.2, cb2.1, cb2.2, iu2.1, iu2.2]
end RealTime.Mass.N
