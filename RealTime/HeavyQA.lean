import RealTime.MassQA
import RealTime.HeavyNEq
/-!
# The full field for `t ≤ 0`, part 1: the score equation for a general direction

Copies of `smc_alg`, `smc_rem1q`, `smc_remq`, `smc_scoreq` of `FixedCoupling` for `-C_t/4 ≤ τ ≤ 0`.  The lump enters only through `p tl + 2τ a² Ω²`, which does not depend on `t`.
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
open scoped Matrix
set_option linter.unusedVariables false
namespace RealTime.Heavy.N
open RealTime.Mass.N RealTime.Heavy
open Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The right side of `smc_alg`, bounded by five products. -/
theorem smc_rem1q (K : smb_Kn F a k) (B : sm_Base F) (ok : sma_Ok F a) (Z : smb_Sz F a) {κ τ} {v g : F.Site a → ℝ} (R : smc_Dq F a κ τ v g) (κ0 : 0 ≤ κ) (τ3 : |τ| ≤ F.Ct) (A1 : 1 ≤ sm_A a) (AP : sm_A a ≤ F.side a)
    {C M Kw Ct Cw θ q zb y : ℝ} {c' : ℕ} (C0 : 0 ≤ C) (u1 : 1 ≤ sh_u M (F.g a)) (Kw0 : 0 ≤ Kw) (Ct0 : 0 ≤ Ct) (Cw0 : 0 ≤ Cw) (θ0 : 0 ≤ θ) (q0 : 0 ≤ q) (hy : y = a * smb_s F a) (LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a)
    (hW : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then Kw * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0)
    (hz : |zb| ≤ C * F.g a) (hp0 : ∀ y : F.Site a, 0 ≤ F.p a * F.om a y) (hp : ∀ y, F.p a * F.om a y ≤ Ct * a ^ 2 * (F.Om a y ^ 2 + q)) (hq : q * sm_A a ^ 2 ≤ 1) (g1 : F.g a ≤ 1) :
    sh_u M (F.g a) / smb_s F a * (a ^ 3 * ∑ y, |smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - v y - 0| + |τ| * a ^ 2 * ∑ y, F.Om a y ^ 2 * |smc_U F a g y - a * g y| + a ^ 2 * θ * ∑ y, |smc_U F a g y|
      + |zb| * ∑ y, |∑ μ, st_L μ (smc_U F a g) y|) +
    ∑ y, smc_Hm F a k g y * (smc_f0 ((F.L : ℝ) ^ F.J a) (sh_u M (F.g a) / smb_s F a) C c' (sh_u M (F.g a)) (F.g a) + smc_f1 ((F.L : ℝ) ^ F.J a) (smb_s F a) (sh_u M (F.g a) / smb_s F a) C c' (sh_u M (F.g a)) (F.g a) a (Cw * a ^ 2) * (F.p a * F.om a y)) ≤
    sh_u M (F.g a) * κ * (y⁻¹ * bx_LL a ^ (-(5 / 8) : ℝ) + 256000 * F.Ct * Kw * y + 81 * k ^ 5 * (y⁻¹ * (θ * sm_A a ^ 2)) + 162 * k ^ 5 * C * (y⁻¹ * F.g a)) +
      smc_cH k F.q.P * smc_cE * κ * (8 * F.L ^ 3 * C * sh_u M (F.g a) ^ (c' + 9) * (y⁻¹ * F.g a * sm_A a ^ 2)) +
      C * sh_u M (F.g a) ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y) * (Ct * (smc_cH k F.q.P * smc_cE * (smc_kO + 1) * κ)) := by
  have a0 := Z.a0; have g0 := Z.g0; have T0 := B.Ct.le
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
  have t1 : u / smb_s F a * (a ^ 3 * ∑ y, |smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - v y - 0|) ≤ u * κ * (y⁻¹ * bx_LL a ^ (-(5 / 8) : ℝ)) := by
    rw [X]
    calc _ = u * y⁻¹ * (a ^ 4 * ∑ y, |smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - v y - 0|) := by ring
      _ ≤ u * y⁻¹ * (κ * bx_LL a ^ (-(5 / 8) : ℝ)) := mul_le_mul_of_nonneg_left R.rem (by positivity)
      _ = _ := by ring
  have t2 : u / smb_s F a * (|τ| * a ^ 2 * ∑ y, F.Om a y ^ 2 * |smc_U F a g y - a * g y|) ≤ u * κ * (256000 * F.Ct * Kw * y) := by
    have h1 := smc_Ug_O2 a0 K.s1 Z.hs Kw0 hW g
    have h2 : ∑ z, F.Om a z ^ 2 * |smc_H g z| ≤ 4 * (κ / a ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left G3 (by norm_num)); rw [mul_sum]
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (smb_Om_pos z).le (smc_O_le z) 2
        _ = 4 := by norm_num
    calc _ ≤ u / smb_s F a * (F.Ct * a ^ 2 * (a * (64000 * Kw * (smb_s F a : ℝ) ^ 2) * (4 * (κ / a ^ 2)))) := by gcongr; exact h1.trans (by gcongr)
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

set_option maxHeartbeats 1000000 in
/-- The remainder is at most `ε₀`, `-C_t/4 ≤ τ ≤ 0`. -/
theorem smc_remq (B : sm_Base F) (D : sm_Dict F) {k : ℕ} (hA : ∀ᶠ a : ℝ in 𝓝[>] 0, (∀ t, F.Rng a t → Rg.smb_At F a t k) ∧ smb_Kd F a k) {C M Cκ : ℝ} (C0 : 0 ≤ C) (M1 : 1 ≤ M) (Cκ0 : 0 ≤ Cκ) {ε0 : ℝ} (ε00 : 0 < ε0) (c' n : ℕ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, RngH F a t → ∀ {κ : ℝ} {v g : F.Site a → ℝ}, 0 ≤ κ → κ ≤ Cκ * sm_pl a n → smc_Dq F a κ (2 * F.tau a t) v g →
      ∀ {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ} {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ},
      sh_LastStep' (F.par a) (F.m a) C M (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY →
      sh_J (F.par a) (F.m a) C c' M (F.g a) (F.p a) (F.om a) (sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3) (sh_EE (F.par a) (F.m a) EY) ωQ Ker →
      sh_Coef (F.par a) (F.m a) a C (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) (F.fl a t).1 ϖ zb →
      ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a),
      |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ (smc_U F a g)
        + ∑ y, (a ^ 3 * v y + a ^ 3 * 0 - a * smc_H g y) * χ y + F.G a * ∑ y, (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * smc_U F a g y| ≤ ε0 := by
  obtain ⟨Cθ, Cθ0, hθ⟩ := smc_tl B
  obtain ⟨Kw, Kw0, hW⟩ := smc_Wk B D
  obtain ⟨c, c1, hs⟩ := smc_sizes B
  have Ct0 := B.Ct.le
  have cH0 : 0 ≤ smc_cH k F.q.P := by unfold smc_cH; positivity
  have cE0 : 0 ≤ smc_cE := by unfold smc_cE; norm_num
  have cO0 : 0 ≤ smc_kO := by unfold smc_kO; norm_num
  have L0 : (0 : ℝ) ≤ F.L := Nat.cast_nonneg _
  have c0 : 0 ≤ c := by linarith
  set W1 := (c + 256000 * F.Ct * Kw * c + 81 * (k : ℝ) ^ 5 * (Cθ * c) + 162 * (k : ℝ) ^ 5 * C * c) + smc_cH k F.q.P * smc_cE * (8 * F.L ^ 3 * C * c) + C * (138 * c + 6 * F.Ct * c) * (F.Ct * (smc_cH k F.q.P * smc_cE * (smc_kO + 1))) with hW1
  have W0 : 0 ≤ W1 := by positivity
  set N := c' + 9 with hN
  filter_upwards [hA, hθ, hW, hs, smb_sz B, sma_ok B, smb_lump B, smb_pom B, smc_pl1, smc_len_ev B 1, smc_len_ev B (4 * k), smc_small (W1 * M ^ N * Cκ) (N + n) (show (0 : ℝ) < 1 / 10 by norm_num) ε00, tl_zero B, sm_ev B]
    with a hA hθ hW hs Z ok lu pom lg l1 lk sml htl ev t ht κ v g κ0 κ1 R V₀ QW Q3 EY ωQ Ker ϖ zb L T Co χ hχ
  have h0 : F.Rng a 0 := ⟨le_rfl, by rw [mul_zero]; have := ev.2.2.2.2.1; positivity⟩
  have A := hA.1 0 h0
  have τ3 : |2 * F.tau a t| ≤ F.Ct := by
    have z0 := ev.2.2.2.2.1; have r1 := ev.2.2.1
    have h2 : 2 * F.tau a t = F.ra a * t / F.zs a := by unfold sm_Fam.tau; field_simp
    rw [h2, abs_le]
    refine ⟨by rw [le_div_iff₀ z0]; nlinarith [ht.2, mul_nonneg Ct0 z0.le], (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) ht.1) z0.le).trans Ct0⟩
  have a0 := Z.a0; have g0 := Z.g0
  have lu := lu 0 h0
  obtain ⟨-, hθ⟩ := hθ 0 h0
  simp only [← htl t] at hθ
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
  have h1 := Mass.N.smc_alg B ok A.K hA.2 a0 L T Co C0 g0.le (w := 6 * F.Ct * a ^ 2) (fun x => (lu.2 x).1) (by linarith) (g := g) (e := fun _ => 0) (v := v) hθ sU hχ
  refine h1.trans ?_
  have LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a := by
    unfold smb_s; push_cast; exact pow_le_pow_right₀ (by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)) (by omega)
  have h2 := smc_rem1q (c' := c') (M := M) (Cw := 6 * F.Ct) (θ := Cθ * (bx_LL a ^ 3 / F.side a ^ 2)) (q := 2 * ((bx_LL a ^ (2 * F.pw))⁻¹ + bx_LL a ^ 3 / F.side a ^ 2)) A.K B ok Z R κ0 τ3 A1 (by linarith [l1.2.2.2.1]) C0 u1 Kw0 Ct0 (by positivity) (by positivity) (by positivity) rfl LS hW Co.zbb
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
  calc _ ≤ U * κ * (c * l + 256000 * F.Ct * Kw * (c * l) + 81 * k ^ 5 * (Cθ * (c * l)) + 162 * k ^ 5 * C * (c * l)) +
      smc_cH k F.q.P * smc_cE * κ * (8 * F.L ^ 3 * C * U * (c * l)) +
      C * U * (138 * (c * l) + 6 * F.Ct * (c * l)) * (F.Ct * (smc_cH k F.q.P * smc_cE * (smc_kO + 1) * κ)) := by gcongr
    _ = W1 * U * κ * l := by rw [hW1]; ring
    _ ≤ W1 * U * (Cκ * sm_pl a n) * l := by gcongr
    _ = W1 * M ^ N * Cκ * sm_pl a (N + n) * l := by rw [hU]; unfold sm_pl; ring
    _ ≤ ε0 := sml

end RealTime.Heavy.N
