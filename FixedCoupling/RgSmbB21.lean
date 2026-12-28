import FixedCoupling.RgSmbB14
import FixedCoupling.RgSmbB15
import FixedCoupling.RgSmbB19
import FixedCoupling.RgSmbA25
/-!
# P5, part 21: the sizes in powers of `y = 𝖫^{1/200}`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

noncomputable def smb_y (a : ℝ) : ℝ := bx_LL a ^ (1 / 200 : ℝ)
lemma smb_y_pow (l1 : 100 ≤ bx_LL a) (n : ℕ) : smb_y a ^ n = bx_LL a ^ ((n : ℝ) / 200) := by
  unfold smb_y; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
lemma smb_y1 (l1 : 100 ≤ bx_LL a) : 1 ≤ smb_y a := Real.one_le_rpow (by linarith) (by norm_num)
lemma smb_y200 (l1 : 100 ≤ bx_LL a) : smb_y a ^ 200 = bx_LL a := by rw [smb_y_pow l1]; norm_num
lemma smb_y100 (l1 : 100 ≤ bx_LL a) : smb_y a ^ 100 = √(bx_LL a) := by rw [smb_y_pow l1, Real.sqrt_eq_rpow]; norm_num
lemma smb_y_top : Tendsto smb_y (𝓝[>] 0) atTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp sm_LL
/-- Powers of the logarithm. -/
lemma smb_pl_ev (n : ℕ) : ∀ᶠ a : ℝ in 𝓝[>] 0, sm_pl a n ≤ smb_y a := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := n)).bound (show (0 : ℝ) < (200 ^ n)⁻¹ by positivity)
  filter_upwards [smb_y_top.eventually h, sm_LL.eventually_ge_atTop 100] with a h l1
  have y1 := smb_y1 l1
  have e : Real.log (bx_LL a) = 200 * Real.log (smb_y a) := by unfold smb_y; rw [Real.log_rpow (by linarith)]; ring
  have l0 := Real.log_nonneg y1
  simp only [id, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg l0 n), abs_of_pos (by linarith : 0 < smb_y a)] at h
  unfold sm_pl; rw [e, mul_pow]
  calc _ ≤ 200 ^ n * ((200 ^ n)⁻¹ * smb_y a) := by gcongr
    _ = _ := by field_simp

/-- The dyadic index. -/
lemma smb_jj (l1 : 100 ≤ bx_LL a) : ∃ j : ℕ, 4 * √(bx_LL a) + 4 ≤ 2 ^ j ∧ (j + 1 : ℝ) ≤ 3 * sm_pl a 1 := by
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have g2 : 2 ≤ Real.log (bx_LL a) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; nlinarith [Real.exp_pos 1]
  refine ⟨⌈2 * Real.log (bx_LL a) - 1⌉₊ + 1, ?_, ?_⟩
  · have h1 := Nat.le_ceil (2 * Real.log (bx_LL a) - 1)
    refine le_trans (show _ ≤ bx_LL a by nlinarith) ?_
    rw [← Real.rpow_natCast]
    calc bx_LL a = Real.exp (Real.log (bx_LL a)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log 2 * (2 * Real.log (bx_LL a))) := Real.exp_le_exp.2 (by nlinarith [Real.log_two_gt_d9])
      _ = 2 ^ (2 * Real.log (bx_LL a)) := by rw [Real.rpow_def_of_pos (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  · have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log (bx_LL a) - 1 by linarith)).le
    unfold sm_pl; push_cast; rw [pow_one]; linarith

/-- `V` and `V_θ`. -/
lemma smb_VV (Z : smb_Sz F a) (pw : 10 ≤ F.pw) (sd : bx_LL a ^ (F.pw + 3) ≤ F.side a) {v : F.Site a → ℝ} (hv : ∀ x, |v x| ≤ F.Om a x ∧ (v x ≠ 0 → F.nr a x ≤ 4 * √(bx_LL a))) :
    0 ≤ smb_V F a v ∧ smb_V F a v ≤ 10 ^ 6 * bx_LL a * sm_pl a 1 ∧ 0 ≤ smb_Vθ F a v ∧ F.g a * smb_V F a v + smb_Vθ F a v ≤ 10 ^ 8 * sm_pl a 1 := by
  have a0 := Z.a0; have l1 := Z.l1; have g0 := Z.g0
  have l0 : 0 < bx_LL a := by linarith
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have p1 : 1 ≤ sm_pl a 1 := by
    unfold sm_pl; rw [pow_one, Real.le_log_iff_exp_le l0]; linarith [Real.exp_one_lt_d9]
  obtain ⟨j, hj, hj'⟩ := smb_jj l1
  have V0 : 0 ≤ smb_V F a v := mul_nonneg (by positivity) (sum_nonneg fun x _ => abs_nonneg _)
  have t0 : ∀ x, 0 ≤ F.th a x := fun x => by unfold sm_Fam.th; positivity
  have T0 : 0 ≤ smb_Vθ F a v := mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (t0 x))
  have V1 : smb_V F a v ≤ 10 ^ 6 * bx_LL a * sm_pl a 1 := by
    have h := smb_Om1_sum (F := F) a0 Z.a1 (R := 4 * √(bx_LL a)) (by positivity) (j := j) (by linarith)
    have : smb_V F a v ≤ a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ 4 * √(bx_LL a) then F.Om a x else 0) := by
      unfold smb_V
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
      split_ifs with h
      · exact (hv x).1
      · rw [abs_nonpos_iff]; by_contra h'; exact h ((hv x).2 h')
    refine (this.trans h).trans ?_
    calc _ = (1 + 16 * bx_LL a) * (4096 * (j + 1)) := by rw [mul_pow, q2]; norm_num
      _ ≤ (17 * bx_LL a) * (4096 * (3 * sm_pl a 1)) := by gcongr; linarith
      _ ≤ _ := by nlinarith [mul_pos l0 (by linarith : 0 < sm_pl a 1)]
  refine ⟨V0, V1, T0, ?_⟩
  have ht : ∀ x, |v x| * F.th a x ≤ F.O3 a x + 2 * (bx_LL a)⁻¹ * |v x| := fun x => by
    have o0 := smb_Om_pos x
    have h1 : (bx_LL a ^ (2 * F.pw))⁻¹ ≤ (bx_LL a)⁻¹ := inv_anti₀ l0 (le_self_pow₀ (by linarith) (by omega))
    have h2 : bx_LL a ^ 3 / F.side a ^ 2 ≤ (bx_LL a)⁻¹ := by
      have : bx_LL a ^ 2 ≤ F.side a := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) sd
      calc _ ≤ bx_LL a ^ 3 / (bx_LL a ^ 2) ^ 2 := by gcongr
        _ = _ := by field_simp
    have n0 := smb_nr0 x
    have h3 : (min 1 (F.nr a x / bx_LL a ^ F.pw)) ^ 4 ≤ 1 := pow_le_one₀ (le_min zero_le_one (by positivity)) (min_le_left _ _)
    have h4 : (bx_LL a ^ (2 * F.pw))⁻¹ * (min 1 (F.nr a x / bx_LL a ^ F.pw)) ^ 4 ≤ (bx_LL a)⁻¹ := (mul_le_of_le_one_right (by positivity) h3).trans h1
    have h5 : F.th a x ≤ F.Om a x ^ 2 + 2 * (bx_LL a)⁻¹ := by unfold sm_Fam.th; linarith
    calc _ ≤ |v x| * (F.Om a x ^ 2 + 2 * (bx_LL a)⁻¹) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ = |v x| * F.Om a x ^ 2 + 2 * (bx_LL a)⁻¹ * |v x| := by ring
      _ ≤ F.Om a x * F.Om a x ^ 2 + 2 * (bx_LL a)⁻¹ * |v x| := by have := (hv x).1; gcongr
      _ = _ := by unfold sm_Fam.O3; ring
  have V2 : smb_Vθ F a v ≤ 40000 + 2 * (bx_LL a)⁻¹ * smb_V F a v := by
    unfold smb_Vθ smb_V
    calc _ ≤ a ^ 4 * ∑ x, (F.O3 a x + 2 * (bx_LL a)⁻¹ * |v x|) := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ht x) (by positivity)
      _ = a ^ 4 * ∑ x, F.O3 a x + 2 * (bx_LL a)⁻¹ * (a ^ 4 * ∑ x, |v x|) := by rw [sum_add_distrib, ← mul_sum]; ring
      _ ≤ a ^ 4 * (40000 / a ^ 4) + 2 * (bx_LL a)⁻¹ * (a ^ 4 * ∑ x, |v x|) := by gcongr; exact smb_O3_sum a0 Z.a1
      _ = _ := by field_simp
  have g9 : F.g a ≤ 9 * (bx_LL a)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ l0]; exact Z.g2
  calc _ ≤ 9 * (bx_LL a)⁻¹ * smb_V F a v + (40000 + 2 * (bx_LL a)⁻¹ * smb_V F a v) := by gcongr
    _ = 40000 + 11 * (bx_LL a)⁻¹ * smb_V F a v := by ring
    _ ≤ 40000 + 11 * (bx_LL a)⁻¹ * (10 ^ 6 * bx_LL a * sm_pl a 1) := by gcongr
    _ = 40000 + 11 * 10 ^ 6 * sm_pl a 1 := by field_simp
    _ ≤ _ := by linarith

/-- **`T` from (decay1).** -/
theorem smb_TT (B : sm_Base F) (A : smb_At F a t k) (Z : smb_Sz F a) (hr : 4 * (a * (k * smb_s F a)) ≤ 1) (sd : bx_LL a ^ (F.pw + 3) ≤ F.side a) {C : ℝ} {n : ℕ} (C0 : 0 ≤ C) (z0 : 0 ≤ F.zs a)
    (dec : ∀ (x : F.Site a) (f : F.Site a → ℝ), F.nr a x ≤ F.side a / 4 → (∀ y, |f y| ≤ 1 ∧ (f y ≠ 0 → F.dst a x y ≤ 1)) → F.GG a t f (F.O3 a) ≤ C * sm_pl a n * min (1 + F.S a t) ((1 + F.zs a * F.S a t) / (1 + F.nr a x ^ 2))) :
    0 ≤ smb_T F a t (4 * √(bx_LL a)) ∧ smb_T F a t (4 * √(bx_LL a)) ≤ (2049 * smb_c10 k ^ 2 * (2 ^ 31 * C * 3) + 2 * (40000 * (81 * k ^ 5))) * (sm_pl a (n + 1) * (1 + F.zs a * F.S a t)) := by
  have a0 := Z.a0; have l1 := Z.l1
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have S0 := smb_S_nn B A
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have lg : 1 ≤ Real.log (bx_LL a) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have p1 : ∀ i, 1 ≤ sm_pl a i := fun i => one_le_pow₀ lg
  obtain ⟨j, hj, hj'⟩ := smb_jj l1
  have w0 : ∀ x : F.Site a, 0 ≤ (if F.nr a x ≤ 4 * √(bx_LL a) + 1 then F.Om a x else 0) := fun x => by split_ifs; exacts [(smb_Om_pos x).le, le_rfl]
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun z _ => mul_nonneg (w0 z) (smb_GGk_nn B r0 _ _)), ?_⟩
  have h1 := smb_κ_sum B A hr Z.hs (w := fun x => if F.nr a x ≤ 4 * √(bx_LL a) + 1 then F.Om a x else 0) (R := 4 * √(bx_LL a) + 1) w0
    (fun x => by split_ifs; exacts [le_rfl, (smb_Om_pos x).le]) (fun x h => by by_contra h'; exact h (ite_eq_right h'))
  have z1 : 1 ≤ 1 + F.zs a * F.S a t := by have := mul_nonneg z0 S0; linarith
  have sd' : 4 * √(bx_LL a) + 1 + 1 + 1 ≤ F.side a / 4 := by
    have : bx_LL a ^ 2 ≤ F.side a := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) sd
    nlinarith
  have h2 := smb_GGW B A (Q := C * sm_pl a n * (1 + F.zs a * F.S a t)) (R := 4 * √(bx_LL a) + 1 + 1) (j := j) (by have := p1 n; positivity) sd' (by linarith) fun x f h h' => by
    refine (dec x f h h').trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by have := p1 n; positivity)
  have c0 : 0 ≤ 2049 * smb_c10 k ^ 2 := by positivity
  change smb_T F a t (4 * √(bx_LL a)) ≤ _ at h1
  refine h1.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h2 c0) _).trans ?_)
  have e : sm_pl a (n + 1) = sm_pl a n * sm_pl a 1 := by unfold sm_pl; rw [pow_add]
  have pp : 1 ≤ sm_pl a (n + 1) * (1 + F.zs a * F.S a t) := one_le_mul_of_one_le_of_one_le (p1 _) z1
  have pn := p1 n
  calc _ ≤ 2049 * smb_c10 k ^ 2 * (2 ^ 31 * (C * sm_pl a n * (1 + F.zs a * F.S a t)) * (3 * sm_pl a 1)) + 2 * (40000 * (81 * k ^ 5)) * (sm_pl a (n + 1) * (1 + F.zs a * F.S a t)) := by
        refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) pp)
        gcongr
    _ = _ := by rw [e]; ring
end Rg
