import FixedCoupling.RgSmbA16
import FixedCoupling.RgSmaA8
import FixedCoupling.RgSmaB7
import FixedCoupling.RgSmaB9
/-!
# P4, part 18: the kernel `𝔨` has column sums near `1`: `smb_col`
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam}

theorem smb_col (B : sm_Base F) (D : sm_Dict F) {η : ℝ} (η0 : 0 < η) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ u : F.Site a, |∑ x, F.kk a x u - 1| ≤ η := by
  classical
  obtain ⟨C, hC⟩ := D.c1
  obtain ⟨K1, K1', hK⟩ := sma_Gk_ok
  filter_upwards [hC, sma_ok B, smb_sz B, B.side, sm_LL.eventually_ge_atTop (1000 * (K1 + 4 * |C|) / η), smb_side B 8] with a hC ok Z sd big hsd u
  have a0 := Z.a0
  set M := F.L ^ F.N a with hM
  have s1 : (1 : ℝ) ≤ smb_s F a := by have := sma_S B a; unfold smb_s; push_cast; exact this
  have es : (F.L : ℝ) ^ (F.J a + F.m a) = smb_s F a := by unfold smb_s; push_cast; rfl
  have m0 := sma_m0 B a
  have mM := sma_mM B a
  set g := sma_g F.Nc M (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2) with hg
  have M2 : 2 ≤ M := by have := hsd.2 0 (by simp); have h1 := hsd.2 (smb_s F a) (by linarith [Z.hs]); have : 1 ≤ smb_s F a := by exact_mod_cast s1
                        omega
  have P := hK M (F.m2 a) M2 m0 (sma_m1 B a) mM
  have e1 : ∑ x, F.kk a x u = F.m2 a * ∑ z, g z := by
    rw [sma_kkeq B ok, ← sma_kg_sum]
    exact Equiv.sum_comp (Equiv.subLeft u) (sma_kg (F.m2 a) g)
  have e2 : F.m2 a * ∑ z, sma_Gk M (F.m2 a) z = 1 := by
    rw [← sma_kg_sum, sum_congr rfl fun z _ => P.eq z, sum_ite_eq' univ (0 : Fin 4 → ZMod M)]; simp
  have W : ∀ z : Fin 4 → ZMod M, |sma_Gk M (F.m2 a) z - g z| ≤ if (cov_len z : ℝ) < smb_s F a then (K1 + 4 * |C|) * ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ else 0 := fun z => by
    have sp := sma_Gk_split (M := M) (sma_Nc B) m0 (sma_m1 B a) (sma_T0 B ok) z
    split_ifs with h
    · have h1 : |sma_Gk M (F.m2 a) z| ≤ K1 * ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ := by rw [abs_of_nonneg (P.G0 z), ← div_eq_mul_inv]; exact P.G1 z
      have h2 : |g z| ≤ 4 * |C| * ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ := by
        have h3 := hC.2.2 0 (Nat.zero_le _) Fin.elim0 z
        simp only [norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, add_zero, es] at h3
        have h4 : F.C1 a 0 z = g z := by rw [sma_C1eq B ok]; change g (z - 0) = g z; rw [sub_zero]
        rw [h4] at h3
        have m : (1 + (cov_len z : ℝ)) / 2 ≤ max (smb_s F a : ℝ) (cov_len z) := by
          have := le_max_left (smb_s F a : ℝ) (cov_len z : ℝ); have := le_max_right (smb_s F a : ℝ) (cov_len z : ℝ); linarith
        have mp : 0 < max (smb_s F a : ℝ) (cov_len z) := lt_max_of_lt_left (by linarith)
        calc _ ≤ |C| / max (smb_s F a : ℝ) (cov_len z) ^ 2 := h3.trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
          _ ≤ |C| / ((1 + (cov_len z : ℝ)) / 2) ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) m 2)
          _ = _ := by field_simp; norm_num
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
    · refine le_of_eq (abs_eq_zero.2 ?_)
      rw [sp, add_sub_cancel_left]
      by_contra k
      have := sma_W_rng (sma_T0 B ok) k
      rw [sub_zero, es] at this
      linarith
  have S : |∑ z, g z - ∑ z, sma_Gk M (F.m2 a) z| ≤ (K1 + 4 * |C|) * (1000 * (smb_s F a : ℝ) ^ 2) := by
    rw [abs_sub_comm, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => W z).trans ?_)
    rw [← sum_filter, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (smb_len_sum s1 _ fun z hz => (mem_filter.1 hz).2) (by positivity)
  have e3 : ∑ x, F.kk a x u - 1 = F.m2 a * (∑ z, g z - ∑ z, sma_Gk M (F.m2 a) z) := by rw [mul_sub, e2, e1]
  rw [e3, abs_mul, abs_of_pos m0]
  have l1 : 1 ≤ F.side a := le_trans (one_le_pow₀ (by linarith [Z.l1])) sd.1
  have l2 : 1000 * (K1 + 4 * |C|) / η ≤ F.side a := big.trans ((le_self_pow₀ (by linarith [Z.l1]) (by omega)).trans sd.1)
  have e4 : F.side a = a * (M : ℝ) := by rw [hM]; push_cast; rfl
  have m3 : F.m2 a * F.side a ^ 2 = a ^ 2 := by rw [e4, mul_pow, mul_left_comm, mM, mul_one]
  have m4 : F.m2 a * (smb_s F a : ℝ) ^ 2 * F.side a ^ 2 ≤ 1 := by
    calc _ = (a * smb_s F a) ^ 2 := by rw [mul_right_comm, m3]; ring
      _ ≤ 1 := pow_le_one₀ (by positivity) Z.hs
  rw [div_le_iff₀ η0] at l2
  have q0 : 0 ≤ F.m2 a * (smb_s F a : ℝ) ^ 2 := by positivity
  calc _ ≤ F.m2 a * ((K1 + 4 * |C|) * (1000 * (smb_s F a : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left S m0.le
    _ = 1000 * (K1 + 4 * |C|) * (F.m2 a * (smb_s F a : ℝ) ^ 2) := by ring
    _ ≤ F.side a * η * (F.m2 a * (smb_s F a : ℝ) ^ 2) := mul_le_mul_of_nonneg_right l2 q0
    _ ≤ F.side a ^ 2 * η * (F.m2 a * (smb_s F a : ℝ) ^ 2) := by gcongr; nlinarith
    _ = η * (F.m2 a * (smb_s F a : ℝ) ^ 2 * F.side a ^ 2) := by ring
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left m4 η0.le
    _ = η := mul_one _
end Rg
