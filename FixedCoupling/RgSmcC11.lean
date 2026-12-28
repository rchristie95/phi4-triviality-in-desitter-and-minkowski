import FixedCoupling.RgSmcC8
/-!
# Prop. A, part C11: the majorant `H = C a Ω ζ` of the direction `U = a 𝔨 g`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_slow1 {r r' d q : ℝ} (r0 : 0 ≤ r) (r0' : 0 ≤ r') (d0 : 0 ≤ d) (h : r' ≤ r + d) (q0 : 0 < q) (q1 : 1 ≤ q) : 1 + r' ^ 2 / q ≤ Real.exp (2 * d) * (1 + r ^ 2 / q) := by
  have h1 : 1 + 2 * d + 2 * d ^ 2 ≤ Real.exp (2 * d) := by have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * d by linarith); nlinarith
  have h2 : r' ^ 2 ≤ r ^ 2 + 2 * r * d + d ^ 2 := by nlinarith
  have h3 : r' ^ 2 / q ≤ r ^ 2 / q + 2 * d * (r / q) + d ^ 2 := by
    calc _ ≤ (r ^ 2 + 2 * r * d + d ^ 2) / q := by gcongr
      _ = r ^ 2 / q + 2 * d * (r / q) + d ^ 2 / q := by ring
      _ ≤ _ := by have := div_le_self (sq_nonneg d) q1; linarith
  have h4 : 2 * (r / q) ≤ 1 + r ^ 2 / q := by
    have : r ^ 2 / q ≥ (r / q) ^ 2 := by rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg r) q0 (by nlinarith)
    nlinarith [sq_nonneg (r / q - 1)]
  have h5 : 0 ≤ r ^ 2 / q := by positivity
  calc _ ≤ (1 + 2 * d + 2 * d ^ 2) * (1 + r ^ 2 / q) := by nlinarith [mul_nonneg d0 h5, mul_nonneg (sq_nonneg d) h5]
    _ ≤ _ := by gcongr

lemma smc_slowO (a0 : 0 < a) (x z : F.Site a) : F.Om a x ≤ Real.exp (2 * F.dst a x z) * F.Om a z := by
  have h := smc_slow1 (smb_nr0 (F := F) (a := a) x) (smb_nr0 z) (smc_d_nn a0.le x z) (smc_r_tri a0 x z) one_pos le_rfl
  rw [div_one, div_one] at h
  rw [smb_Om_eq, smb_Om_eq, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  change _ ≤ Real.exp (2 * F.dst a x z) * _ at h
  nlinarith
lemma smc_slowz (a0 : 0 < a) (l1 : 1 ≤ bx_LL a) (x z : F.Site a) : smc_ζz F a x ≤ Real.exp (8 * F.dst a x z) * smc_ζz F a z := by
  have h := smc_slow1 (smb_nr0 (F := F) (a := a) x) (smb_nr0 z) (smc_d_nn a0.le x z) (smc_r_tri a0 x z) (by linarith : 0 < bx_LL a) l1
  change _ ≤ Real.exp (2 * F.dst a x z) * _ at h
  have p : 0 < 1 + F.nr a x ^ 2 / bx_LL a := by positivity
  have p' : 0 < 1 + F.nr a z ^ 2 / bx_LL a := by positivity
  have h2 : (1 + F.nr a x ^ 2 / bx_LL a)⁻¹ ≤ Real.exp (2 * F.dst a x z) * (1 + F.nr a z ^ 2 / bx_LL a)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ p', inv_mul_le_iff₀ p, mul_comm]; exact h
  unfold smc_ζz
  refine (pow_le_pow_left₀ (by positivity) h2 4).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring

/-- Both weights, `Ωζ` and `Ω³`, vary slowly. -/
lemma smc_slowW (a0 : 0 < a) (l1 : 1 ≤ bx_LL a) (x z : F.Site a) : F.Om a x * smc_ζz F a x ≤ Real.exp (10 * F.dst a x z) * (F.Om a z * smc_ζz F a z) ∧ F.O3 a x ≤ Real.exp (10 * F.dst a x z) * F.O3 a z := by
  have o := smb_Om_pos (F := F) (a := a)
  have d0 : 0 ≤ F.dst a x z := smc_d_nn a0.le x z
  constructor
  · calc _ ≤ (Real.exp (2 * F.dst a x z) * F.Om a z) * (Real.exp (8 * F.dst a x z) * smc_ζz F a z) := mul_le_mul (smc_slowO a0 x z) (smc_slowz a0 l1 x z) (smc_ζz0 (by linarith) x).1.le (by have := o z; positivity)
      _ = (Real.exp (2 * F.dst a x z) * Real.exp (8 * F.dst a x z)) * (F.Om a z * smc_ζz F a z) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · unfold sm_Fam.O3
    calc _ ≤ (Real.exp (2 * F.dst a x z) * F.Om a z) ^ 3 := pow_le_pow_left₀ (o x).le (smc_slowO a0 x z) 3
      _ = Real.exp (6 * F.dst a x z) * F.Om a z ^ 3 := by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
      _ ≤ _ := by have := o z; gcongr; norm_num

/-- The constant of the direction. -/
noncomputable def smc_cU (k P : ℕ) (K0 : ℝ) : ℝ := 81 * ((k + P : ℕ) + 1 : ℝ) ^ 4 * K0 * 8 * 17 ^ 4

theorem smc_U_sm (Y : smc_Yy F K0 k Pl a t) (hy : 10 ^ 4 ≤ smb_y a) {g : F.Site a → ℝ} (g0 : ∀ y, |g y| ≤ F.Om a y) (g3 : ∀ y, g y ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a)) :
    sh_SmDir (F.par a) (F.m a) (smc_U F a g) fun x => a * smc_cU k F.q.P K0 * (F.Om a x * smc_ζz F a x) := by
  have a0 := Y.a0; have s1 := Y.s1; have K1 := Y.K1; have y1 := Y.y1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have l1 := Y.Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have C0 : 0 ≤ smc_cU k F.q.P K0 := by unfold smc_cU; positivity
  have as : 1000 * (a * smb_s F a) ≤ 1 := by
    have h := Y.ls
    have h2 : K0 / smb_y a ^ 51 ≤ 1 / smb_y a := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have := pow_le_pow_right₀ y1 (show 2 ≤ 51 by norm_num)
      nlinarith [Y.yb]
    have h3 : 1 / smb_y a ≤ 1 / 10 ^ 4 := one_div_le_one_div_of_le (by norm_num) hy
    linarith
  constructor
  · intro x y
    rw [es]
    have h := (smc_slowW (F := F) a0 (by linarith) x y).1
    have h2 : Real.exp (10 * F.dst a x y) ≤ Real.exp ((cov_len (x - y) : ℝ) / (100 * smb_s F a)) := by
      refine Real.exp_le_exp.2 ?_
      have e : F.dst a x y = a * cov_len (x - y) := smc_d_symm x y
      rw [e, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right as (Nat.cast_nonneg (cov_len (x - y)) : (0 : ℝ) ≤ _)
      linarith
    have w0 : 0 ≤ F.Om a y * smc_ζz F a y := mul_nonneg (smb_Om_pos y).le (smc_ζz0 l0 y).1.le
    calc _ ≤ a * smc_cU k F.q.P K0 * (Real.exp ((cov_len (x - y) : ℝ) / (100 * smb_s F a)) * (F.Om a y * smc_ζz F a y)) := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right h2 w0)) (by positivity)
      _ = _ := by ring
  · intro n hn w x
    rw [es]
    change n ≤ F.q.P at hn
    have e : norm_diffs w (smc_U F a g) x = a * ∑ z, norm_diffs w (fun y => F.kk a y z) x * g z := by
      rw [smb_dw_eq w (smc_U F a g) x]
      simp only [smb_dw_eq w (fun y => F.kk a y _) x]
      unfold smc_U
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
    have b : ∀ z, |norm_diffs w (fun y => F.kk a y z) x * g z| ≤ if z ∈ smb_cu x ((k + F.q.P) * smb_s F a) then K0 / (smb_s F a : ℝ) ^ (4 + n) * (8 * 17 ^ 4 * (F.Om a x * smc_ζz F a x)) else 0 := fun z => by
      by_cases h0 : norm_diffs w (fun y => F.kk a y z) x * g z = 0
      · rw [h0, abs_zero]; have := (smb_Om_pos x).le; have := (smc_ζz0 (F := F) l0 x).1.le; split_ifs <;> positivity
      obtain ⟨v, hv, h2⟩ := smb_diffs_loc w _ x (left_ne_zero_of_mul h0)
      have hz : z ∈ smb_cu x ((k + F.q.P) * smb_s F a) := smb_cu_mono (by have := Y.A.K.s1; nlinarith) (smb_cu_tri hv (Y.A.K.ks v z h2))
      rw [ite_eq_left hz, abs_mul]
      refine mul_le_mul ((Y.kd n (by omega) 0 (Nat.zero_le _) w Fin.elim0 x z).1) ?_ (abs_nonneg _) (by positivity)
      have nr := Y.near (r := k + F.q.P) (by omega) hz
      have hx : F.nr a x ≤ 3 * √(bx_LL a) + 1 := by
        have h3 := g3 z (right_ne_zero_of_mul h0)
        have h4 : F.nr a x ≤ F.nr a z + F.dst a x z := smc_r_tri' a0 x z
        linarith
      have oz : F.Om a z ≤ 8 * F.Om a x := smc_O_near a0 nr
      have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
      have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
      have hz1 : 1 ≤ 17 ^ 4 * smc_ζz F a x := by
        have h5 : 1 + F.nr a x ^ 2 / bx_LL a ≤ 17 := by
          have : F.nr a x ^ 2 / bx_LL a ≤ 16 := by
            rw [div_le_iff₀ l0, ← q2]
            have := pow_le_pow_left₀ (smb_nr0 x) (hx.trans (show _ ≤ 4 * √(bx_LL a) by linarith)) 2
            linarith
          linarith
        have p : 0 < 1 + F.nr a x ^ 2 / bx_LL a := by positivity
        unfold smc_ζz
        rw [← mul_pow]; refine one_le_pow₀ ?_
        rw [← div_eq_mul_inv, le_div_iff₀ p]; linarith
      calc _ ≤ 8 * F.Om a x := (g0 z).trans oz
        _ ≤ 8 * F.Om a x * (17 ^ 4 * smc_ζz F a x) := le_mul_of_one_le_right (by have := smb_Om_pos x; positivity) hz1
        _ = _ := by ring
    have w0 : 0 ≤ F.Om a x * smc_ζz F a x := mul_nonneg (smb_Om_pos x).le (smc_ζz0 l0 x).1.le
    rw [e, abs_mul, abs_of_pos a0]
    calc _ ≤ (smb_s F a : ℝ) ^ n * (a * (81 * (((k + F.q.P : ℕ) : ℝ) + 1) ^ 4 * (smb_s F a : ℝ) ^ 4 * (K0 / (smb_s F a : ℝ) ^ (4 + n) * (8 * 17 ^ 4 * (F.Om a x * smc_ζz F a x))))) := by
          gcongr
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => b z).trans ?_)
          rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
          exact mul_le_mul_of_nonneg_right (smc_near2 x Y.A.K.s1 _) (by positivity)
      _ = _ := by unfold smc_cU; rw [pow_add]; field_simp
end Rg
