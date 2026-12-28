import FixedCoupling.RgSmaB13
import FixedCoupling.RgSmaB1
import FixedCoupling.RgSmGl1

/-!
# Package P2, final file: `sma_P2 : sm_P2`
-/
open Finset Filter Topology Matrix FlatTriviality
namespace Rg
variable {F : sm_Fam}

/-- `Λ⁻¹ ≤ R_b`: the exponents are `-1/4-e/2` and `-2e`. -/
lemma sma_LiRb (B : sm_Base F) : ∀ᶠ a in 𝓝[>] 0, F.Li a ≤ sm_Rb a := by
  have p := Real.pi_gt_three
  have p2 := Real.pi_lt_d2
  have L1 := sma_L1 B
  have hl := (tendsto_rpow_atTop (show (0:ℝ) < 47 / 100 by norm_num)).comp sm_LL
  filter_upwards [B.J, B.mm sh_k sma_k.1 sma_k.2, B.g.eventually (Ioo_mem_nhds (show (0:ℝ) < 8 * Real.pi ^ 2 / 9 by positivity) (show 8 * Real.pi ^ 2 / 9 < 10 by nlinarith)), sm_LL.eventually_ge_atTop 1,
    hl.eventually_ge_atTop (10 * (F.L : ℝ) ^ 2), sm_pos] with a h1 h2 h3 h4 h5 a0
  have h1 := h1.2.2.1
  have h2 := h2.2.2.2
  simp only [Function.comp_apply] at h5
  set l := bx_LL a with hl
  have l0 : 0 < l := by linarith
  have g0 : 0 < F.g a := by by_contra hc; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) l0.le; linarith [h3.1]
  have g1 : F.g a ≤ 10 / l := by rw [le_div_iff₀ l0]; exact h3.2.le
  refine Real.le_sqrt_of_sq_le ?_
  have e : F.Li a ^ 2 = (a ^ 2 * (F.L : ℝ) ^ (2 * F.J a)) * (F.L : ℝ) ^ (2 * F.m a) := by unfold sm_Fam.Li; ring
  have k1 : F.g a * F.g a ^ (-sh_k) = F.g a ^ (51 / 100 : ℝ) := by
    rw [← Real.rpow_one_add' g0.le (by unfold sh_k sh_e; norm_num)]; congr 1; unfold sh_k sh_e; norm_num
  have k2 : F.g a ^ (51 / 100 : ℝ) ≤ 10 * l ^ (-(51 / 100) : ℝ) := by
    calc _ ≤ (10 / l) ^ (51 / 100 : ℝ) := by gcongr
      _ = 10 ^ (51 / 100 : ℝ) * l ^ (-(51 / 100) : ℝ) := by rw [Real.div_rpow (by norm_num) l0.le, Real.rpow_neg l0.le]; rfl
      _ ≤ 10 ^ (1:ℝ) * l ^ (-(51 / 100) : ℝ) := by gcongr <;> norm_num
      _ = _ := by rw [Real.rpow_one]
  have k3 : l ^ (47 / 100 : ℝ) * l ^ (-(51 / 100) : ℝ) = l ^ (-4 * sh_e) := by rw [← Real.rpow_add l0]; congr 1; unfold sh_e; norm_num
  change F.Li a ^ 2 ≤ l ^ (-4 * sh_e)
  calc _ ≤ F.g a * ((F.L : ℝ) ^ 2 * F.g a ^ (-sh_k)) := by rw [e]; exact mul_le_mul h1 h2 (by positivity) g0.le
    _ = (F.L : ℝ) ^ 2 * F.g a ^ (51 / 100 : ℝ) := by rw [← k1]; ring
    _ ≤ (F.L : ℝ) ^ 2 * (10 * l ^ (-(51 / 100) : ℝ)) := by gcongr
    _ = (10 * (F.L : ℝ) ^ 2) * l ^ (-(51 / 100) : ℝ) := by ring
    _ ≤ l ^ (47 / 100 : ℝ) * l ^ (-(51 / 100) : ℝ) := by gcongr
    _ = _ := k3

/-- `R_b ≥ √a`. -/
lemma sma_Rb_low {a : ℝ} (a0 : 0 < a) (h : 1 ≤ bx_LL a) : a ≤ sm_Rb a ^ 2 := by
  have l0 : 0 < bx_LL a := by linarith
  have h1 : bx_LL a ≤ a⁻¹ := by
    have := Real.add_one_le_exp (bx_LL a)
    unfold bx_LL at this ⊢
    rw [Real.exp_log (by positivity), one_div] at this
    rw [one_div]; linarith
  unfold sm_Rb sh_Rb2
  rw [Real.sq_sqrt (Real.rpow_nonneg l0.le _)]
  calc a ≤ (bx_LL a)⁻¹ := (le_inv_comm₀ a0 l0).2 h1
    _ = bx_LL a ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h (by unfold sh_e; norm_num)

lemma sma_ok3 (B : sm_Base F) {C : ℝ} (C1 : 1 ≤ C) : ∀ᶠ a in 𝓝[>] 0, sma_Ok3 F C a ∧ bx_LL a ≤ F.side a := by
  filter_upwards [sma_ok B, B.side, sm_LL.eventually_ge_atTop (C + 3), sm_pos, Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 4 by norm_num)] with a h1 h2 h3 a0 a1
  have a1 := a1.2.le
  set l := bx_LL a with hl
  have l4 : 4 ≤ l := by linarith
  have s3 : l ^ 3 ≤ F.side a := (pow_le_pow_right₀ (by linarith) (by omega)).trans h2.1
  have l2 : 16 ≤ l ^ 2 := by nlinarith
  have s1 : l ≤ F.side a := by nlinarith
  refine ⟨⟨h1, a0, a1, by linarith, fun x hx => ?_⟩, s1⟩
  have n0 : 0 ≤ F.nr a x := Real.sqrt_nonneg _
  change F.nr a x ≤ l at hx
  refine ⟨by nlinarith, ?_⟩
  have O1 : (l ^ 2)⁻¹ ≤ F.Om a x := by
    unfold sm_Fam.Om; rw [sma_conf_nr, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : bx_nr (bx_torY a x) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ n0 hx 2
    linarith
  have e : F.m2 a = a ^ 2 * (F.side a ^ 2)⁻¹ := by
    have := sma_L1 B
    unfold sm_Fam.m2 sm_Fam.side; rw [mul_pow, ← pow_mul, mul_comm (F.N a)]; field_simp
  rw [e]
  have : (F.side a ^ 2)⁻¹ ≤ F.Om a x ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) O1 2)
    rw [inv_pow]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    nlinarith
  gcongr

theorem sma_LPex (B : sm_Base F) : sm_LPex F := by
  obtain ⟨Cc, c1, E, C1, c0, E1, hex⟩ := sma_exJV F.q.P
  obtain ⟨Cg, Cg0, hg⟩ := sma_gb B
  obtain ⟨Ck, hk⟩ := (sma_ker B).2
  set D := max Ck 0 with hD
  have D0 : 0 ≤ D := le_max_right _ _
  have t1 : 0 ≤ Cc * (26 * (1 + Cc) ^ 6) := by positivity
  have t2 : 0 ≤ Cg + 360000 * Cc ^ 5 * Cg := by positivity
  have t3 : 0 ≤ 2 * ((2 * D + 1) ^ 4 * D) + 4 * (Cg + 360000 * Cc ^ 5 * Cg) * (2500 * (Cc + 1) ^ 2) := by positivity
  have t4 : 0 ≤ 90000 * Cc ^ 3 * Cg := by positivity
  refine ⟨(Cc + 1) + Cc * (26 * (1 + Cc) ^ 6) + (Cg + 360000 * Cc ^ 5 * Cg) + (2 * ((2 * D + 1) ^ 4 * D) + 4 * (Cg + 360000 * Cc ^ 5 * Cg) * (2500 * (Cc + 1) ^ 2)) + 90000 * Cc ^ 3 * Cg, by linarith, ?_⟩
  filter_upwards [sma_ok3 B C1, hk, sma_LiRb B, sm_LL.eventually_ge_atTop (6 * E + 1), Ioo_mem_nhdsGT (show (0:ℝ) < c1 ^ 2 / 16 by positivity)] with a h hk hLi hl ha R hR R1
  obtain ⟨h, hs⟩ := h
  have a0 := h.a0
  have a1 := h.a1
  have l0 : 1 ≤ bx_LL a := by linarith
  have Rb0 : 0 ≤ sm_Rb a := Real.sqrt_nonneg _
  have Rb1 := sma_Rb_low a0 l0
  have R0 : 0 < R := by
    refine lt_of_lt_of_le (lt_of_le_of_ne Rb0 fun q => ?_) hR
    rw [← q] at Rb1; norm_num at Rb1; linarith
  have S1 := sma_S B a
  have hS : (F.L : ℝ) ^ (F.J a + F.m a) ≤ R / a := by
    rw [le_div_iff₀ a0, mul_comm]; exact hLi.trans hR
  have M0 : (0:ℝ) < ((F.L ^ F.N a : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (F.L ^ F.N a)
  have sd : F.side a = a * ((F.L ^ F.N a : ℕ) : ℝ) := by unfold sm_Fam.side; push_cast; rfl
  have mM := sma_mM B a
  have ρ1 : 1 ≤ R / a := S1.trans hS
  have M2 : 2 ≤ F.L ^ F.N a := by
    have h1 := B.L1
    have h2 := h.n
    calc 2 ≤ F.L := by omega
      _ = F.L ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have b1 : 4 ≤ c1 * (R / a) := by
    have : (4 * a) ^ 2 ≤ (c1 * R) ^ 2 := by
      have h1 : a ≤ R ^ 2 := Rb1.trans (pow_le_pow_left₀ Rb0 hR 2)
      have h2 := ha.2.le
      calc (4 * a) ^ 2 = 16 * a * a := by ring
        _ ≤ c1 ^ 2 * R ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
    rw [mul_div_assoc', le_div_iff₀ a0]; exact this
  have b2 : 6 * E * (R / a) < ((F.L ^ F.N a : ℕ) : ℝ) := by
    rw [mul_div_assoc', div_lt_iff₀ a0, mul_comm _ a, ← sd]
    nlinarith
  have b3 : E * (F.m2 a * (R / a) ^ 2) * (1 + Real.log (2 * E * (R / a))) ≤ 1 := by
    have e : F.m2 a * (R / a) ^ 2 = R ^ 2 / F.side a ^ 2 := by
      rw [sd, mul_pow, eq_div_iff (by positivity)]
      calc _ = (F.m2 a * ((F.L ^ F.N a : ℕ) : ℝ) ^ 2) * (R / a) ^ 2 * a ^ 2 := by ring
        _ = _ := by rw [mM]; field_simp
    have s0 : 0 < F.side a := by linarith
    have lg : Real.log (2 * E * (R / a)) ≤ 2 * E + bx_LL a := by
      have : 2 * E * (R / a) ≤ (2 * E) * (1 / a) := by gcongr
      refine (Real.log_le_log (by positivity) this).trans ?_
      rw [Real.log_mul (by positivity) (by positivity)]
      exact add_le_add ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) le_rfl
    have lg0 : 0 ≤ Real.log (2 * E * (R / a)) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) ρ1)
    have R2 : R ^ 2 ≤ 1 := pow_le_one₀ R0.le R1
    have sq : bx_LL a ^ 2 ≤ F.side a ^ 2 := pow_le_pow_left₀ (by linarith) hs 2
    rw [e, mul_div_assoc', div_mul_eq_mul_div, div_le_one (by positivity)]
    calc _ ≤ E * 1 * (1 + (2 * E + bx_LL a)) := by gcongr
      _ ≤ bx_LL a ^ 2 := by nlinarith
      _ ≤ _ := sq
  obtain ⟨J, V, P⟩ := hex (F.L ^ F.N a) (F.m2 a) (R / a) M2 (sma_m0 B a) (sma_m1 B a) mM ρ1 b1 b2 b3
  have kk : ∀ z, F.kk a 0 z = sma_kg (F.m2 a) (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) z := fun z => by rw [sma_kkeq B h.tosma_Ok]; simp only [sub_zero]
  have S0 : 0 < (F.L : ℝ) ^ (F.J a + F.m a) := by linarith
  refine ⟨_, _, sma_LPone B h C1 Cg0 D0 R0 R1 hS P (hg a h.tosma_Ok) (fun z => ?_) (fun z hz => ?_) ?_ ?_ ?_ ?_ ?_⟩
  · rw [← kk]
    refine ((hk 0 z).1).trans ?_
    gcongr; exact le_max_left _ _
  · rw [← kk] at hz
    have := (hk 0 z).2.1 hz
    rw [sub_zero] at this
    refine this.trans ?_
    gcongr; exact le_max_left _ _
  all_goals linarith

/-- **Package P2**, for every bare coupling `l ≤ 1`; `sm_Dict` is not used. -/
theorem sma_P2 : sm_P2 := fun _ _ _ _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ B _ => sma_LPex B⟩
end Rg
