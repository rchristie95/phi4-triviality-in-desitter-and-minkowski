import FixedCoupling.RgSmcC41
import FixedCoupling.RgSmcC46
import FixedCoupling.RgSmcC47
import FixedCoupling.RgSmcC33
/-!
# The other modes, part C53: the tail; the remainder `Ω³h₀ - v - (2τ-κ) Ω³G` is small in `L^q`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The mass of `Ω³` outside a ball. -/
lemma smc_tailm (B : sm_Base F) : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, a ^ 4 * ∑ y : F.Site a, (if sm_A a ≤ F.nr a y then F.O3 a y else 0) ≤ c * sm_pl a 1 * bx_LL a ^ (-(5 / 8) : ℝ) := by
  obtain ⟨cp, cp1, hp⟩ := smc_par B
  refine ⟨2 * (1024 * cp), by positivity, ?_⟩
  filter_upwards [hp 1 le_rfl, smc_len_ev B 1, smc_pl1, smb_sz B] with a ⟨Sz, _, hℓ, _⟩ l1 pl Z
  have a0 := Z.a0
  have L1 : 1 ≤ bx_LL a := by linarith [Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have A0 : 0 < sm_A a := by linarith [l1.2.2.2.2.1]
  have s0 : 0 < (bx_LL a)⁻¹ := by positivity
  have s1' : (bx_LL a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have hP : 1 ≤ a * ((F.L ^ F.N a : ℕ) : ℝ) := by linarith [Sz.P, Sz.ρ1]
  have hS := smc_hℓ (n := F.L ^ F.N a) a0 Sz.as s1' hP
  have oO := smc_O2 a0 s0 s1' (mem_univ (0 : F.Site a)) (fun x _ => hS x)
  have A2 : (sm_A a ^ 2)⁻¹ = bx_LL a ^ (-(5 / 8) : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le, ← Real.rpow_neg L0.le]; norm_num
  calc _ ≤ a ^ 4 * ∑ y : F.Site a, 2 * (sm_A a ^ 2)⁻¹ * smc_O a y ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
        have o := smc_O_pos (a := a) y
        split_ifs with h
        · have : smc_O a y ≤ 2 * (sm_A a ^ 2)⁻¹ := by
            rw [smc_O_eq, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num)
            have := pow_le_pow_left₀ A0.le h 2; change _ ≤ 1 + F.nr a y ^ 2; linarith
          change smc_O a y ^ 3 ≤ _
          calc _ = smc_O a y * smc_O a y ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
        · positivity
    _ = 2 * (sm_A a ^ 2)⁻¹ * (a ^ 4 * ∑ y : F.Site a, smc_O a y ^ 2) := by rw [← mul_sum]; ring
    _ ≤ 2 * (sm_A a ^ 2)⁻¹ * (1024 * (cp * sm_pl a 1)) := mul_le_mul_of_nonneg_left (oO.trans (by gcongr)) (by positivity)
    _ = _ := by rw [A2]; ring

/-- Weights outside the ball of radius `4A`. -/
theorem smc_tailG (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (K0 : 0 < K) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (c : ℝ), 0 ≤ c → ∀ f : F.Site a → ℝ,
      (∀ y, |f y| ≤ c * if 4 * sm_A a ≤ F.nr a y then F.O3 a y else 0) → F.GGk a t (fun x => a ^ 3 * f x) (fun x => a ^ 3 * f x) ≤ ε * c ^ 2 := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨cm, cm0, hm⟩ := smc_tailm B
  obtain ⟨cQ, cQ1, hQ⟩ := smc_Q_ev B
  obtain ⟨W1, hW1⟩ : ∃ z : ℝ, z = 1024 * (2049 / 2) ^ 6 * (81 * (k : ℝ) ^ 5 * 2049 ^ 3 * (2049 ^ 3 * cm)) ^ 2 * K := ⟨_, rfl⟩
  filter_upwards [smc_small 4 0 (show (0 : ℝ) < 5 / 16 by norm_num) one_pos, hA, hm, hQ, smc_len_ev B (4 * k + 1), smc_pl1, smc_small W1 2 (show (0 : ℝ) < 3 / 4 by norm_num) (half_pos ε0), smc_small (81 * (k : ℝ) ^ 5 * cQ ^ 2 * 8 * 40000) 0 (show (0 : ℝ) < 51 / 100 by norm_num) (half_pos ε0)] with a a4 hA hm Q l1 pl sm1 sm2 t ht c c0 f hf
  have A := hA t ht.1
  have a0 := A.O.a0
  obtain ⟨R0, lk, lR, _, A1, _⟩ := l1
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have A4 : 4 ≤ sm_A a := by
    unfold sm_pl at a4; rw [pow_zero, mul_one] at a4
    rw [smc_A_eq L1]
    have h1 : bx_LL a ^ (-(5 / 16) : ℝ) * bx_LL a ^ (5 / 16 : ℝ) = 1 := by rw [← Real.rpow_add L0]; norm_num
    have h2 : 0 < bx_LL a ^ (5 / 16 : ℝ) := by positivity
    calc (4 : ℝ) = 4 * bx_LL a ^ (-(5 / 16) : ℝ) * bx_LL a ^ (5 / 16 : ℝ) := by rw [mul_assoc, h1, mul_one]
      _ ≤ 1 * bx_LL a ^ (5 / 16 : ℝ) := by gcongr
      _ = _ := one_mul _
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
  have p0 : 0 ≤ a * smb_s F a := by positivity
  have ks : 4 * k * (a * smb_s F a) ≤ 1 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) R0.le]
  have o := fun x : F.Site a => smb_O3_pos x
  have near : ∀ (r : ℕ) (y z : F.Site a), a * r ≤ 1 / 4 → z ∈ smb_cu y r → F.nr a y ≤ F.nr a z + 1 := fun r y z hr hz => by
    have h1 := smb_nr_cu a0 (smb_cu_symm.1 hz); linarith
  set c1 := c * (81 * (k : ℝ) ^ 5 * 2049 ^ 3) with hc1
  have h1 : ∀ u, smc_sm F a f u ≤ c1 * if 3 * sm_A a ≤ F.nr a u then F.O3 a u else 0 := fun u => by
    refine (smc_near A.K u f (c := c * (2049 ^ 3 * if 3 * sm_A a ≤ F.nr a u then F.O3 a u else 0)) fun x hx => ?_).trans (le_of_eq (by rw [hc1]; ring))
    refine (hf x).trans (mul_le_mul_of_nonneg_left ?_ c0)
    have hkk : a * ((k * smb_s F a : ℕ) : ℝ) ≤ 1 / 4 := by push_cast; nlinarith
    have h2 := near _ _ _ hkk (smb_cu_symm.1 (smb_cu_symm.1 hx))
    have h3 := near _ _ _ hkk (smb_cu_symm.1 hx)
    have ou := o u
    split_ifs with q1 q2
    · have := pow_le_pow_left₀ (smb_Om_pos x).le (smb_Om_slow a0 (by linarith) hx) 3
      rwa [mul_pow] at this
    · exfalso; apply q2; linarith
    · positivity
    · simp
  have f8 : ∀ x, |f x| ≤ c * F.O3 a x := fun x => (hf x).trans (mul_le_mul_of_nonneg_left (by have := o x; split_ifs <;> linarith) c0)
  have O8 : ∀ x : F.Site a, F.O3 a x ≤ 8 := fun x => by unfold sm_Fam.O3; have := pow_le_pow_left₀ (smb_Om_pos x).le (smb_Om2 x) 3; norm_num at this; exact this
  have h2 := smc_GGk A.K B A.O (t := t) h1 (m := c * 8) fun x => (f8 x).trans (mul_le_mul_of_nonneg_left (O8 x) c0)
  rw [smc_GG_smul] at h2
  have g1 := smc_GGw (t := t) B A.O A.a1 A.sd (f := fun u => if 3 * sm_A a ≤ F.nr a u then F.O3 a u else 0) (w := fun u => if 3 * sm_A a ≤ F.nr a u then F.O3 a u else 0) (w' := fun u => if sm_A a ≤ F.nr a u then F.O3 a u else 0) (c := 2049 ^ 3) (by positivity)
    (fun x => by have := o x; split_ifs <;> positivity) (fun y => by have := o y; rw [abs_of_nonneg]; split_ifs <;> positivity) fun r y z hr hz => by
      have h3 := smb_nr_cu a0 (smb_cu_symm.1 hz)
      have oz := o z
      split_ifs with q1 q2
      · have := pow_le_pow_left₀ (smb_Om_pos y).le (smb_Om_slow a0 (by linarith) hz) 3
        rwa [mul_pow] at this
      · exfalso; apply q2
        linarith
      · positivity
      · simp
  have S0 := sm_S_nn (F := F) a t
  have m0 : 0 ≤ a ^ 4 * ∑ y : F.Site a, (if sm_A a ≤ F.nr a y then F.O3 a y else 0) := mul_nonneg (by positivity) (sum_nonneg fun x _ => by have := o x; split_ifs <;> positivity)
  have p10 : 0 ≤ sm_pl a 1 := by have := smc_pl_one pl 1; linarith
  have g2 : c1 ^ 2 * F.GG a t (fun u => if 3 * sm_A a ≤ F.nr a u then F.O3 a u else 0) (fun u => if 3 * sm_A a ≤ F.nr a u then F.O3 a u else 0) ≤ ε / 2 * c ^ 2 := by
    calc _ ≤ c1 ^ 2 * (1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * (cm * sm_pl a 1 * bx_LL a ^ (-(5 / 8) : ℝ))) ^ 2 * (K * √(bx_LL a))) := by
          refine mul_le_mul_of_nonneg_left (g1.trans ?_) (sq_nonneg _)
          have := ht.2
          gcongr
      _ = c ^ 2 * (W1 * sm_pl a 2 * (bx_LL a ^ (-(5 / 8) : ℝ) * bx_LL a ^ (-(5 / 8) : ℝ) * bx_LL a ^ (1 / 2 : ℝ))) := by
          rw [hc1, hW1, Real.sqrt_eq_rpow, show sm_pl a 2 = sm_pl a 1 ^ 2 by unfold sm_pl; ring]; ring
      _ = c ^ 2 * (W1 * sm_pl a 2 * bx_LL a ^ (-(3 / 4) : ℝ)) := by rw [← Real.rpow_add L0, ← Real.rpow_add L0]; norm_num
      _ ≤ c ^ 2 * (ε / 2) := mul_le_mul_of_nonneg_left sm1 (sq_nonneg _)
      _ = _ := by ring
  have h5 : a ^ 4 * ∑ x : F.Site a, |f x| ≤ c * 40000 := by
    have := smb_O3_sum (F := F) a0 A.a1
    rw [le_div_iff₀ (by positivity)] at this
    calc _ ≤ a ^ 4 * ∑ x : F.Site a, c * F.O3 a x := by gcongr with x _; exact f8 x
      _ = c * ((∑ x : F.Site a, F.O3 a x) * a ^ 4) := by rw [← mul_sum]; ring
      _ ≤ _ := by gcongr
  have as2 : (a * smb_s F a) ^ 2 ≤ cQ ^ 2 * bx_LL a ^ (-(51 / 100) : ℝ) := by
    calc _ ≤ (cQ * bx_LL a ^ (-(51 / 200) : ℝ)) ^ 2 := pow_le_pow_left₀ p0 Q.as1 2
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num
  have g3 : 81 * (k : ℝ) ^ 5 * (a * smb_s F a) ^ 2 * (c * 8) * (a ^ 4 * ∑ x, |f x|) ≤ ε / 2 * c ^ 2 := by
    unfold sm_pl at sm2; rw [pow_zero, mul_one] at sm2
    calc _ ≤ 81 * (k : ℝ) ^ 5 * (cQ ^ 2 * bx_LL a ^ (-(51 / 100) : ℝ)) * (c * 8) * (c * 40000) := by gcongr
      _ = c ^ 2 * (81 * (k : ℝ) ^ 5 * cQ ^ 2 * 8 * 40000 * bx_LL a ^ (-(51 / 100) : ℝ)) := by ring
      _ ≤ c ^ 2 * (ε / 2) := mul_le_mul_of_nonneg_left sm2 (sq_nonneg _)
      _ = _ := by ring
  linarith

lemma smc_aL8 {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) : a * bx_LL a ^ 8 ≤ 8 ^ 8 := by
  have h := Real.log_le_rpow_div (x := 1 / a) (by positivity) (show (0 : ℝ) < 1 / 8 by norm_num)
  have l0 : 0 ≤ bx_LL a := Real.log_nonneg (by rw [le_div_iff₀ a0]; linarith)
  have h2 : bx_LL a ^ 8 ≤ ((1 / a) ^ (1 / 8 : ℝ) / (1 / 8)) ^ 8 := pow_le_pow_left₀ l0 h 8
  have h3 : ((1 / a) ^ (1 / 8 : ℝ) / (1 / 8)) ^ 8 = 8 ^ 8 * (1 / a) := by
    have : ((1 / a) ^ (1 / 8 : ℝ)) ^ 8 = 1 / a := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [div_pow, this]; ring
  calc _ ≤ a * (8 ^ 8 * (1 / a)) := mul_le_mul_of_nonneg_left (h2.trans (le_of_eq h3)) a0.le
    _ = _ := by field_simp
end Rg
