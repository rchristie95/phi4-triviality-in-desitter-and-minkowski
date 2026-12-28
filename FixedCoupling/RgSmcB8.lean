import FixedCoupling.RgSmcB7
import FixedCoupling.RgSmaA8
/-!
# Prop. S, part B8: `U = a 𝔨g` : size, support, `C₁⁻¹U`, `U - a g`, `ΔU`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smc_C0eq : F.C0 a = smc_C (F.L ^ F.N a) := by
  unfold sm_Fam.C0 smc_C sm_Fam.m2; congr 2; push_cast; rw [← pow_mul, mul_comm]
lemma smc_C0inv (w : F.Site a → ℝ) : (F.C0 a)⁻¹ *ᵥ w = smc_H w := by rw [smc_C0eq]; exact smc_Cmul w
lemma smc_Umat (g : F.Site a → ℝ) : smc_U F a g = a • (F.kk a *ᵥ g) := by funext y; rfl

lemma smc_Uinv (B : sm_Base F) (ok : sma_Ok F a) (g : F.Site a → ℝ) (y : F.Site a) : ((F.C1 a)⁻¹ *ᵥ smc_U F a g) y = a * smc_H g y := by
  have d := (Matrix.isUnit_iff_isUnit_det _).1 (sma_pd B ok).1.isUnit
  have h : (F.C1 a)⁻¹ * F.kk a = (F.C0 a)⁻¹ := by unfold sm_Fam.kk; rw [← mul_assoc, nonsing_inv_mul _ d, one_mul]
  rw [smc_Umat, mulVec_smul, mulVec_mulVec, h, smc_C0inv]; rfl

lemma smc_Ug (g : F.Site a → ℝ) (y : F.Site a) : smc_U F a g y = a * (g y - ∑ z, (F.C0 a - F.C1 a) y z * smc_H g z) := by
  have h : F.kk a *ᵥ g = g - (F.C0 a - F.C1 a) *ᵥ smc_H g := by
    rw [Matrix.sub_mulVec, ← smc_C0inv, mulVec_mulVec, mulVec_mulVec, smc_C0eq, mul_nonsing_inv _ smc_C_det, one_mulVec, ← smc_C0eq, sub_sub_cancel]; rfl
  rw [smc_Umat, h]; rfl

/-- Row and column sums of `𝔨`. -/
lemma smc_kk_row (K : smb_Kn F a k) (y : F.Site a) {f : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ z, z ∈ smb_cu y (k * smb_s F a) → |f z| ≤ c) : ∑ z, |F.kk a y z| * |f z| ≤ 81 * k ^ 5 * c := by
  classical
  have s0 : (0 : ℝ) < smb_s F a := by have := K.s1; exact_mod_cast this
  calc _ ≤ ∑ z, if z ∈ smb_cu y (k * smb_s F a) then k / (smb_s F a : ℝ) ^ 4 * c else 0 := sum_le_sum fun z _ => by
        split_ifs with hz
        · exact mul_le_mul (K.kb y z) (h z hz) (abs_nonneg _) (by positivity)
        · rw [show F.kk a y z = 0 by by_contra k'; exact hz (K.ks y z k')]; simp
    _ = ((smb_cu y (k * smb_s F a)).card : ℝ) * (k / (smb_s F a : ℝ) ^ 4 * c) := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ 81 * k ^ 4 * (smb_s F a : ℝ) ^ 4 * (k / (smb_s F a : ℝ) ^ 4 * c) := mul_le_mul_of_nonneg_right (smb_near y K.k1 K.s1) (by positivity)
    _ = _ := by field_simp
lemma smc_kk_r1 (K : smb_Kn F a k) (y : F.Site a) : ∑ z, |F.kk a y z| ≤ 81 * k ^ 5 := by
  have := smc_kk_row K y (f := fun _ => 1) (c := 1) zero_le_one fun z _ => by simp
  simpa using this
lemma smc_kk_c1 (K : smb_Kn F a k) (z : F.Site a) : ∑ y, |F.kk a y z| ≤ 81 * k ^ 5 := by
  classical
  have s0 : (0 : ℝ) < smb_s F a := by have := K.s1; exact_mod_cast this
  calc _ ≤ ∑ y, if y ∈ smb_cu z (k * smb_s F a) then k / (smb_s F a : ℝ) ^ 4 else 0 := sum_le_sum fun y _ => by
        split_ifs with hz
        · exact K.kb y z
        · rw [show F.kk a y z = 0 by by_contra k'; exact hz (smb_cu_symm.1 (K.ks y z k'))]; simp
    _ = ((smb_cu z (k * smb_s F a)).card : ℝ) * (k / (smb_s F a : ℝ) ^ 4) := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ 81 * k ^ 4 * (smb_s F a : ℝ) ^ 4 * (k / (smb_s F a : ℝ) ^ 4) := mul_le_mul_of_nonneg_right (smb_near z K.k1 K.s1) (by positivity)
    _ = _ := by field_simp

lemma smc_U_val (K : smb_Kn F a k) (a0 : 0 < a) (g : F.Site a → ℝ) (y : F.Site a) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ z, z ∈ smb_cu y (k * smb_s F a) → |g z| ≤ c) : |smc_U F a g y| ≤ a * (81 * k ^ 5 * c) := by
  unfold smc_U; rw [abs_mul, abs_of_pos a0]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) a0.le
  simp only [abs_mul]; exact smc_kk_row K y c0 h
lemma smc_U_supp (K : smb_Kn F a k) (g : F.Site a → ℝ) (y : F.Site a) (h : smc_U F a g y ≠ 0) : ∃ z ∈ smb_cu y (k * smb_s F a), g z ≠ 0 := by
  obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  exact ⟨z, K.ks y z (left_ne_zero_of_mul hz), right_ne_zero_of_mul hz⟩
lemma smc_mv_l1 {M : Matrix (F.Site a) (F.Site a) ℝ} {c : ℝ} (hM : ∀ z, ∑ y, |M y z| ≤ c) (f : F.Site a → ℝ) : ∑ y, |∑ z, M y z * f z| ≤ c * ∑ z, |f z| := by
  calc _ ≤ ∑ y, ∑ z, |M y z| * |f z| := sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => (abs_mul _ _).le)
    _ = ∑ z, (∑ y, |M y z|) * |f z| := by rw [sum_comm]; exact sum_congr rfl fun z _ => (sum_mul _ _ _).symm
    _ ≤ ∑ z, c * |f z| := sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hM z) (abs_nonneg _)
    _ = _ := (mul_sum _ _ _).symm
lemma smc_U_l1 (K : smb_Kn F a k) (a0 : 0 < a) (g : F.Site a → ℝ) : ∑ y, |smc_U F a g y| ≤ a * (81 * k ^ 5 * ∑ z, |g z|) := by
  unfold smc_U; simp only [abs_mul, abs_of_pos a0]; rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (smc_mv_l1 (smc_kk_c1 K) g) a0.le

/-- `∑ |ΔU|`. -/
lemma smc_LU (B : sm_Base F) (ok : sma_Ok F a) (K : smb_Kn F a k) (a0 : 0 < a) (g : F.Site a → ℝ) :
    ∑ x, |∑ μ, st_L μ (smc_U F a g) x| ≤ a * (81 * k ^ 5) * ((((F.L ^ F.N a : ℕ) : ℝ) ^ 2)⁻¹ * ∑ z, |g z| + ∑ z, |smc_H g z|) := by
  set n := F.L ^ F.N a with hn
  have e : ∀ x, ∑ μ, st_L μ (smc_U F a g) x = ((n : ℝ) ^ 2)⁻¹ * smc_U F a g x - smc_H (smc_U F a g) x := fun x => by
    unfold smc_H st_L; rw [sub_add_cancel_left, ← sum_neg_distrib]; exact sum_congr rfl fun μ _ => by ring
  have s0 : (F.C0 a)ᵀ = F.C0 a := by ext x y; rw [transpose_apply, smc_C0eq]; exact smc_C_symm _ _
  have s1 : (F.C1 a)ᵀ = F.C1 a := by
    have := (sma_pd B ok).1.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have h : smc_H (smc_U F a g) = a • ((F.kk a)ᵀ *ᵥ smc_H g) := by
    rw [← smc_C0inv, ← smc_C0inv, smc_Umat, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    unfold sm_Fam.kk
    rw [transpose_mul, transpose_nonsing_inv, s0, s1, mul_assoc]
  have h1 := smc_U_l1 K a0 g
  have h2 : ∑ x, |smc_H (smc_U F a g) x| ≤ a * (81 * k ^ 5 * ∑ z, |smc_H g z|) := by
    rw [h]; simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos a0]; rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (smc_mv_l1 (M := (F.kk a)ᵀ) (fun z => smc_kk_r1 K z) _) a0.le
  simp only [e]
  calc _ ≤ ∑ x, (((n : ℝ) ^ 2)⁻¹ * |smc_U F a g x| + |smc_H (smc_U F a g) x|) := sum_le_sum fun x _ => by
        refine (abs_sub _ _).trans (le_of_eq ?_); rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹)]
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * (a * (81 * k ^ 5 * ∑ z, |g z|)) + a * (81 * k ^ 5 * ∑ z, |smc_H g z|) := by rw [sum_add_distrib, ← mul_sum]; gcongr
    _ = _ := by ring

/-- The last covariance `C₀ - C₁`. -/
theorem smc_Wk (B : sm_Base F) (D : sm_Dict F) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0 := by
  obtain ⟨C, hC⟩ := D.c1
  obtain ⟨K, K0, hK⟩ := smc_C_le
  refine ⟨|K| + 4 * |C|, by positivity, ?_⟩
  filter_upwards [hC, sma_ok B, smb_sz B] with a hC ok Z x y
  have a0 := Z.a0
  have s1 : (1 : ℝ) ≤ smb_s F a := by have := sma_S B a; unfold smb_s; push_cast; exact this
  have es : (F.L : ℝ) ^ (F.J a + F.m a) = smb_s F a := by unfold smb_s; push_cast; rfl
  split_ifs with h
  · have h1 : |F.C0 a x y| ≤ |K| * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ := by
      rw [smc_C0eq, abs_of_nonneg (smc_C_nn _ _)]
      refine (hK _ x y).trans ?_
      gcongr; exact le_abs_self K
    have h2 : |F.C1 a x y| ≤ 4 * |C| * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ := by
      have h3 := hC.2.2 0 (Nat.zero_le _) Fin.elim0 (y - x)
      simp only [norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, add_zero, es] at h3
      have h4 : F.C1 a x y = F.C1 a 0 (y - x) := by have := hC.1 0 (y - x) x; rw [zero_add, sub_add_cancel] at this; exact this
      rw [h4]
      have m : (1 + (cov_len (y - x) : ℝ)) / 2 ≤ max (smb_s F a : ℝ) (cov_len (y - x)) := smb_max_ge s1 _
      have mp : 0 < max (smb_s F a : ℝ) (cov_len (y - x)) := lt_max_of_lt_left (by linarith)
      calc _ ≤ |C| / max (smb_s F a : ℝ) (cov_len (y - x)) ^ 2 := h3.trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
        _ ≤ |C| / ((1 + (cov_len (y - x) : ℝ)) / 2) ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) m 2)
        _ = _ := by field_simp; norm_num
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  · refine le_of_eq (abs_eq_zero.2 ?_)
    by_contra k
    have e : F.C0 a - F.C1 a = sma_W F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2) := by
      unfold sm_Fam.C1; rw [sub_sub_cancel, sma_wW B ok]
    rw [e] at k
    have := sma_W_rng (sma_T0 B ok) k
    rw [es] at this
    linarith

/-- `∑ Ω² |U/a - g|`. -/
lemma smc_Ug_O2 (a0 : 0 < a) (s1 : 1 ≤ smb_s F a) (as : a * smb_s F a ≤ 1) {K : ℝ} (K0 : 0 ≤ K)
    (hW : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0) (g : F.Site a → ℝ) :
    ∑ y, F.Om a y ^ 2 * |smc_U F a g y - a * g y| ≤ a * (64000 * K * (smb_s F a : ℝ) ^ 2) * ∑ z, F.Om a z ^ 2 * |smc_H g z| := by
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast s1
  have e : ∀ y, |smc_U F a g y - a * g y| ≤ a * ∑ z, |(F.C0 a - F.C1 a) y z| * |smc_H g z| := fun y => by
    rw [smc_Ug, show a * (g y - ∑ z, (F.C0 a - F.C1 a) y z * smc_H g z) - a * g y = -(a * ∑ z, (F.C0 a - F.C1 a) y z * smc_H g z) by ring, abs_neg, abs_mul, abs_of_pos a0]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => (abs_mul _ _).le)) a0.le
  have key : ∀ z : F.Site a, ∑ y, F.Om a y ^ 2 * |(F.C0 a - F.C1 a) y z| ≤ 64000 * K * (smb_s F a : ℝ) ^ 2 * F.Om a z ^ 2 := fun z => by
    calc _ ≤ ∑ y with (cov_len (z - y) : ℝ) < smb_s F a, 64 * F.Om a z ^ 2 * (K * ((1 + (cov_len (z - y) : ℝ)) ^ 2)⁻¹) := by
          rw [sum_filter]
          refine sum_le_sum fun y _ => ?_
          have h := hW y z
          split_ifs at h ⊢ with c
          · have h1 := smc_O_harn a0 y z
            have d1 : smc_d a y z ≤ 1 := le_trans (mul_le_mul_of_nonneg_left c.le a0.le) as
            have d0 := smc_d_nn a0.le y z
            have oz := (smc_O_pos (a := a) z).le
            have oy := (smc_O_pos (a := a) y).le
            have h2 : smc_O a y ≤ 8 * smc_O a z := h1.trans (by
              refine mul_le_mul_of_nonneg_right ?_ oz; nlinarith)
            have h3 : F.Om a y ^ 2 ≤ 64 * F.Om a z ^ 2 := by
              calc _ ≤ (8 * smc_O a z) ^ 2 := pow_le_pow_left₀ oy h2 2
                _ = 64 * smc_O a z ^ 2 := by ring
            exact mul_le_mul h3 h (abs_nonneg _) (by positivity)
          · rw [abs_nonpos_iff.1 h, abs_zero, mul_zero]
      _ = 64 * F.Om a z ^ 2 * K * ∑ y with (cov_len (z - y) : ℝ) < smb_s F a, ((1 + (cov_len (z - y) : ℝ)) ^ 2)⁻¹ := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ = 64 * F.Om a z ^ 2 * K * ∑ y : F.Site a with (cov_len y : ℝ) < smb_s F a, ((1 + (cov_len y : ℝ)) ^ 2)⁻¹ := by
          congr 1; rw [sum_filter, sum_filter]
          exact Equiv.sum_comp (Equiv.subLeft z) fun y : F.Site a => if (cov_len y : ℝ) < smb_s F a then ((1 + (cov_len y : ℝ)) ^ 2)⁻¹ else 0
      _ ≤ 64 * F.Om a z ^ 2 * K * (1000 * (smb_s F a : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (smb_len_sum s1 _ fun y hy => (mem_filter.1 hy).2) (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ y, F.Om a y ^ 2 * (a * ∑ z, |(F.C0 a - F.C1 a) y z| * |smc_H g z|) := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (e y) (sq_nonneg _)
    _ = a * ∑ z, (∑ y, F.Om a y ^ 2 * |(F.C0 a - F.C1 a) y z|) * |smc_H g z| := by
        simp only [mul_sum, sum_mul]; rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
    _ ≤ a * ∑ z, (64000 * K * (smb_s F a : ℝ) ^ 2 * F.Om a z ^ 2) * |smc_H g z| := mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (key z) (abs_nonneg _)) a0.le
    _ = _ := by rw [mul_assoc a, mul_sum (a := 64000 * K * (smb_s F a : ℝ) ^ 2)]; congr 1; exact sum_congr rfl fun z _ => by ring
end Rg
