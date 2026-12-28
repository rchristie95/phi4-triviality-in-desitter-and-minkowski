import FixedCoupling.RgSmcB3
import FixedCoupling.RgSmbA17
import FixedCoupling.RgSmcA3
/-!
# Prop. S, part B7: the direction `U = a 𝔨g` : differences, majorant, sums
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

section
variable {n : ℕ} [NeZero n]
def smc_cE : ℝ := 2160000 * 200 ^ 6
lemma smc_exp_sum {S : ℝ} (S1 : 1 ≤ S) : ∑ z : norm_Site 4 n, Real.exp (-(cov_len z / (200 * S))) ≤ smc_cE * S ^ 4 := by
  obtain ⟨T, hT, hz⟩ : ∃ T : ℝ, S ≤ T ∧ ∀ z : norm_Site 4 n, (cov_len z : ℝ) < T := by
    obtain ⟨b, hb⟩ := (Finset.univ.image fun z : norm_Site 4 n => (cov_len z : ℝ)).exists_le
    exact ⟨max S (b + 1), le_max_left _ _, fun z => lt_of_lt_of_le (by linarith [hb _ (mem_image_of_mem _ (mem_univ z))]) (le_max_right _ _)⟩
  have h := ln_sum_W (n := n) (r := S) (T := T) (by linarith) hT (e := 6) (by norm_num) univ fun z _ => hz z
  have p : ∀ z : norm_Site 4 n, Real.exp (-(cov_len z / (200 * S))) ≤ 2160 * 200 ^ 6 * S ^ 6 * ((S + cov_len z) ^ 6)⁻¹ := fun z => by
    set d : ℝ := (cov_len z : ℝ) with hd
    have d0 : 0 ≤ d := Nat.cast_nonneg _
    have w0 : 0 < 1 + d / (200 * S) := by positivity
    have e1 := Real.pow_div_factorial_le_exp (1 + d / (200 * S)) w0.le 6
    have e2 : Real.exp (1 + d / (200 * S)) ≤ 3 * Real.exp (d / (200 * S)) := by
      rw [Real.exp_add]; gcongr; linarith [Real.exp_one_lt_d9]
    have e3 : (S + d) / (200 * S) ≤ 1 + d / (200 * S) := by rw [add_div]; gcongr; rw [div_le_one (by positivity)]; linarith
    have e4 : ((S + d) / (200 * S)) ^ 6 ≤ 2160 * Real.exp (d / (200 * S)) := by
      have := pow_le_pow_left₀ (by positivity) e3 6
      norm_num [Nat.factorial] at e1
      linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [div_pow, div_le_iff₀ (by positivity)] at e4
    calc _ = (S + d) ^ 6 := one_mul _
      _ ≤ _ := e4
      _ = _ := by ring
  calc _ ≤ ∑ z : norm_Site 4 n, 2160 * 200 ^ 6 * S ^ 6 * ((S + cov_len z) ^ 6)⁻¹ := sum_le_sum fun z _ => p z
    _ ≤ 2160 * 200 ^ 6 * S ^ 6 * (1000 * ln_W S T 6) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by simp [ln_W, smc_cE]; field_simp; norm_num

def smc_kO : ℝ := 288 * 200 ^ 4
lemma smc_O_exp (a0 : 0 < a) {S : ℝ} (S0 : 0 < S) (h : a * S ≤ 1) (y z : norm_Site 4 n) :
    smc_O a y ^ 2 * Real.exp (-(cov_len (y - z) / (100 * S))) ≤ smc_kO * smc_O a z ^ 2 * Real.exp (-(cov_len (y - z) / (200 * S))) := by
  set d : ℝ := (cov_len (y - z) : ℝ) with hd
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  have e : smc_d a y z = a * d := by unfold smc_d; rw [hd, cov_len_ok.symm]
  have h1 := smc_O_harn a0 y z
  have dl : a * d ≤ d / S := by rw [le_div_iff₀ S0]; nlinarith
  set q := d / S with hq
  have q0 : 0 ≤ q := by positivity
  have oy := (smc_O_pos (a := a) y).le
  have oz := (smc_O_pos (a := a) z).le
  have h2 : smc_O a y ^ 2 ≤ 4 * (1 + q) ^ 4 * smc_O a z ^ 2 := by
    calc _ ≤ (2 * (1 + q) ^ 2 * smc_O a z) ^ 2 := pow_le_pow_left₀ oy (h1.trans (by rw [e]; gcongr)) 2
      _ = _ := by ring
  have h3 : (1 + q) ^ 4 ≤ 72 * 200 ^ 4 * Real.exp (q / 200) := by
    have e1 := Real.pow_div_factorial_le_exp ((1 + q) / 200) (by positivity) 4
    have e2 : Real.exp ((1 + q) / 200) ≤ 3 * Real.exp (q / 200) := by
      rw [show (1 + q) / 200 = 1 / 200 + q / 200 by ring, Real.exp_add]; gcongr
      refine (Real.exp_le_exp.2 (show (1 / 200 : ℝ) ≤ 1 by norm_num)).trans (by linarith [Real.exp_one_lt_d9])
    norm_num [Nat.factorial, div_pow] at e1 ⊢
    linarith
  have e4 : Real.exp (q / 200) * Real.exp (-(d / (100 * S))) = Real.exp (-(d / (200 * S))) := by
    rw [← Real.exp_add]; congr 1; rw [hq]; field_simp; ring
  calc _ ≤ 4 * (72 * 200 ^ 4 * Real.exp (q / 200)) * smc_O a z ^ 2 * Real.exp (-(d / (100 * S))) := by gcongr; exact h2.trans (by gcongr)
    _ = 288 * 200 ^ 4 * smc_O a z ^ 2 * (Real.exp (q / 200) * Real.exp (-(d / (100 * S)))) := by ring
    _ = _ := by rw [e4]; rfl

lemma smc_shiftl (f : norm_Site 4 n → ℝ) (x : norm_Site 4 n) : ∑ y, f (y - x) = ∑ z, f z := Equiv.sum_comp (Equiv.subRight x) f
end

/-- The direction. -/
noncomputable def smc_U (F : sm_Fam) (a : ℝ) (g : F.Site a → ℝ) (y : F.Site a) : ℝ := a * ∑ z, F.kk a y z * g z
noncomputable def smc_cH (k P : ℕ) : ℝ := k * Real.exp (k + P)
/-- Its majorant. -/
noncomputable def smc_Hm (F : sm_Fam) (a : ℝ) (k : ℕ) (g : F.Site a → ℝ) (y : F.Site a) : ℝ :=
  smc_cH k F.q.P * a * ((smb_s F a : ℝ) ^ 4)⁻¹ * ∑ z, Real.exp (-(cov_len (y - z) / (100 * smb_s F a))) * |g z|

lemma smc_U_diffs {n : ℕ} (w : Fin n → Fin 4 × Bool) (g : F.Site a → ℝ) (y : F.Site a) : norm_diffs w (smc_U F a g) y = a * ∑ u, norm_diffs w (fun z => F.kk a z u) y * g u := by
  have e : smc_U F a g = a • ∑ u, g u • fun z => F.kk a z u := by funext y; simp [smc_U, Finset.sum_apply, mul_comm]
  rw [e, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  exact sum_congr rfl fun x _ => by rw [map_smul]; exact mul_comm _ _

lemma smc_Hm_nn (a0 : 0 ≤ a) (g : F.Site a → ℝ) (y : F.Site a) : 0 ≤ smc_Hm F a k g y := by
  have : 0 ≤ smc_cH k F.q.P := by unfold smc_cH; positivity
  unfold smc_Hm; positivity

theorem smc_U_dir (K : smb_Kn F a k) (D : smb_Kd F a k) (a0 : 0 < a) (g : F.Site a → ℝ) : sh_SmDir (F.par a) (F.m a) (smc_U F a g) (smc_Hm F a k g) := by
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast K.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have c0 : 0 ≤ smc_cH k F.q.P := by unfold smc_cH; positivity
  refine ⟨fun x y => ?_, fun n hn w y => ?_⟩
  · rw [es]; unfold smc_Hm
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := cov_len_ok.add (-(x - y)) (x - z)
    rw [cov_len_ok.neg, show -(x - y) + (x - z) = y - z by abel] at h1
    have h1 : (cov_len (y - z) : ℝ) ≤ cov_len (x - y) + cov_len (x - z) := by exact_mod_cast h1
    have := div_le_div_of_nonneg_right h1 (show 0 ≤ 100 * (smb_s F a : ℝ) by positivity)
    rw [add_div] at this; linarith
  · have hn : n ≤ F.q.P := hn
    rw [es, smc_U_diffs, abs_mul, abs_of_pos a0]
    have key : ∀ u, (smb_s F a : ℝ) ^ n * |norm_diffs w (fun z => F.kk a z u) y| ≤ smc_cH k F.q.P * ((smb_s F a : ℝ) ^ 4)⁻¹ * Real.exp (-(cov_len (y - u) / (100 * smb_s F a))) := fun u => by
      by_cases h0 : norm_diffs w (fun z => F.kk a z u) y = 0
      · rw [h0, abs_zero, mul_zero]; positivity
      obtain ⟨z, hz, hu⟩ := smb_diffs_loc w _ y h0
      have h1 := smb_len_cu (smb_cu_symm.1 (smb_cu_tri hz (K.ks z u hu)))
      have h2 : (cov_len (y - u) : ℝ) ≤ 4 * (n + k * smb_s F a) := by exact_mod_cast h1
      have hn' : (n : ℝ) ≤ F.q.P := by exact_mod_cast hn
      have h3 : (cov_len (y - u) : ℝ) / (100 * smb_s F a) ≤ k + F.q.P := by
        rw [div_le_iff₀ (by positivity)]
        have : (n : ℝ) ≤ F.q.P * smb_s F a := hn'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) s1)
        have h5 : 0 ≤ (k : ℝ) * smb_s F a := by positivity
        have h6 : 0 ≤ (F.q.P : ℝ) * smb_s F a := by positivity
        nlinarith
      have h4 := (D n (by omega) w y).1 u
      calc _ ≤ (smb_s F a : ℝ) ^ n * (k / (smb_s F a : ℝ) ^ (4 + n)) := by gcongr
        _ = k * ((smb_s F a : ℝ) ^ 4)⁻¹ * 1 := by rw [pow_add]; field_simp
        _ ≤ k * ((smb_s F a : ℝ) ^ 4)⁻¹ * (Real.exp (k + F.q.P) * Real.exp (-(cov_len (y - u) / (100 * smb_s F a)))) := by
            rw [← Real.exp_add]; gcongr; exact Real.one_le_exp (by linarith)
        _ = _ := by unfold smc_cH; ring
    calc _ ≤ (smb_s F a : ℝ) ^ n * (a * ∑ u, |norm_diffs w (fun z => F.kk a z u) y * g u|) := by gcongr; exact abs_sum_le_sum_abs _ _
      _ = a * ∑ u, ((smb_s F a : ℝ) ^ n * |norm_diffs w (fun z => F.kk a z u) y|) * |g u| := by
          rw [mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun u _ => by rw [abs_mul]; ring
      _ ≤ a * ∑ u, (smc_cH k F.q.P * ((smb_s F a : ℝ) ^ 4)⁻¹ * Real.exp (-(cov_len (y - u) / (100 * smb_s F a)))) * |g u| := mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (key u) (abs_nonneg _)) a0.le
      _ = _ := by unfold smc_Hm; rw [mul_sum, mul_sum]; exact sum_congr rfl fun u _ => by ring

/-- `∑ H`. -/
lemma smc_Hm_sum (s1 : 1 ≤ smb_s F a) (a0 : 0 ≤ a) (g : F.Site a → ℝ) : ∑ y, smc_Hm F a k g y ≤ smc_cH k F.q.P * smc_cE * a * ∑ z, |g z| := by
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have c0 : 0 ≤ smc_cH k F.q.P := by unfold smc_cH; positivity
  unfold smc_Hm
  rw [← mul_sum, sum_comm]
  have h : ∀ z : F.Site a, ∑ y, Real.exp (-(cov_len (y - z) / (100 * smb_s F a))) * |g z| ≤ smc_cE * (smb_s F a : ℝ) ^ 4 * |g z| := fun z => by
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [smc_shiftl (fun y : F.Site a => Real.exp (-((cov_len y : ℝ) / (100 * smb_s F a)))) z]
    refine le_trans (sum_le_sum fun y _ => Real.exp_le_exp.2 ?_) (smc_exp_sum s1)
    have : (cov_len y : ℝ) / (200 * smb_s F a) ≤ cov_len y / (100 * smb_s F a) := by gcongr; norm_num
    linarith
  calc _ ≤ smc_cH k F.q.P * a * ((smb_s F a : ℝ) ^ 4)⁻¹ * ∑ z, smc_cE * (smb_s F a : ℝ) ^ 4 * |g z| := mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => h z) (by positivity)
    _ = _ := by rw [← mul_sum]; field_simp

/-- `∑ Ω² H`. -/
lemma smc_Hm_O2 (s1 : 1 ≤ smb_s F a) (a0 : 0 < a) (as : a * smb_s F a ≤ 1) (g : F.Site a → ℝ) : ∑ y, F.Om a y ^ 2 * smc_Hm F a k g y ≤ smc_cH k F.q.P * smc_cE * smc_kO * a * ∑ z, F.Om a z ^ 2 * |g z| := by
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have c0 : 0 ≤ smc_cH k F.q.P := by unfold smc_cH; positivity
  have cO : 0 ≤ smc_kO := by unfold smc_kO; norm_num
  have e : ∀ y, F.Om a y ^ 2 * smc_Hm F a k g y = smc_cH k F.q.P * a * ((smb_s F a : ℝ) ^ 4)⁻¹ * ∑ z, F.Om a y ^ 2 * Real.exp (-(cov_len (y - z) / (100 * smb_s F a))) * |g z| := fun y => by
    unfold smc_Hm; rw [mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun z _ => by ring
  simp only [e]
  rw [← mul_sum, sum_comm]
  have h : ∀ z : F.Site a, ∑ y, F.Om a y ^ 2 * Real.exp (-(cov_len (y - z) / (100 * smb_s F a))) * |g z| ≤ smc_kO * smc_cE * (smb_s F a : ℝ) ^ 4 * (F.Om a z ^ 2 * |g z|) := fun z => by
    have h1 : ∀ y : F.Site a, F.Om a y ^ 2 * Real.exp (-(cov_len (y - z) / (100 * smb_s F a))) ≤ smc_kO * F.Om a z ^ 2 * Real.exp (-(cov_len (y - z) / (200 * smb_s F a))) := fun y => smc_O_exp a0 s0 as y z
    rw [← sum_mul]
    calc _ ≤ (∑ y : F.Site a, smc_kO * F.Om a z ^ 2 * Real.exp (-(cov_len (y - z) / (200 * smb_s F a)))) * |g z| := mul_le_mul_of_nonneg_right (sum_le_sum fun y _ => h1 y) (abs_nonneg _)
      _ ≤ (smc_kO * F.Om a z ^ 2 * (smc_cE * (smb_s F a : ℝ) ^ 4)) * |g z| := by
          rw [← mul_sum, smc_shiftl (fun y : F.Site a => Real.exp (-((cov_len y : ℝ) / (200 * smb_s F a)))) z]
          gcongr; exact smc_exp_sum s1
      _ = _ := by ring
  calc _ ≤ smc_cH k F.q.P * a * ((smb_s F a : ℝ) ^ 4)⁻¹ * ∑ z, smc_kO * smc_cE * (smb_s F a : ℝ) ^ 4 * (F.Om a z ^ 2 * |g z|) := mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => h z) (by positivity)
    _ = _ := by rw [← mul_sum]; field_simp

/-- The norm of the direction. -/
lemma smc_U_ph (K : smb_Kn F a k) (D : smb_Kd F a k) (a0 : 0 < a) (g : F.Site a → ℝ) {v : ℝ} (v0 : 0 < v) : sh_Ph (F.par a) (F.m a) (v / smb_s F a) (smc_U F a g) ≤ k * a / (v * (smb_s F a : ℝ) ^ 3) * ∑ z, |g z| := by
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast K.s1
  have h0 : 0 < v / (smb_s F a : ℝ) := by positivity
  have hh : (v / (smb_s F a : ℝ)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 h0).ne'
  unfold sh_Ph
  rw [norm_Phi_le_iff hh _ (by positivity)]
  intro n hn w y
  rw [Real.coe_toNNReal _ h0.le]
  have hn : n ≤ F.q.P := hn
  change (smb_s F a : ℝ) ^ n * |norm_diffs w (smc_U F a g) y| ≤ _
  rw [smc_U_diffs, abs_mul, abs_of_pos a0]
  calc _ ≤ (smb_s F a : ℝ) ^ n * (a * ∑ u, k / (smb_s F a : ℝ) ^ (4 + n) * |g u|) := by
        gcongr; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((D n (by omega) w y).1 u) (abs_nonneg _)
    _ = _ := by rw [← mul_sum, pow_add]; field_simp
end Rg
