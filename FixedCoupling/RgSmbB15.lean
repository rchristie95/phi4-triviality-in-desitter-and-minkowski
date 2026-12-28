import FixedCoupling.RgSmbB14
/-!
# P5, part 15: `a⁴ ∑_{|x| ≤ R} Ω² ≤ C log R`; the average `∬ Ω 1_{|x| ≤ R} G Ω³` from (decay1)
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smb_nr0 (x : F.Site a) : 0 ≤ F.nr a x := Real.sqrt_nonneg _
/-- The number of points in a ball. -/
lemma smb_cnt (a0 : 0 < a) (a1 : a ≤ 1) {ρ : ℝ} (ρ0 : 0 ≤ ρ) : a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ ρ then (1 : ℝ) else 0) ≤ (2 * ρ + 1) ^ 4 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have sub : (univ.filter fun x : F.Site a => F.nr a x ≤ ρ) ⊆ smb_cu 0 ⌊ρ / a⌋₊ := fun x hx => by
    have h := (mem_filter.1 hx).2
    refine smb_cu_mem.2 fun i => Nat.le_floor ?_
    rw [le_div_iff₀ a0]
    refine le_trans ?_ h
    unfold sm_Fam.nr bx_nr
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i => bx_torY a x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
    rw [Pi.zero_apply, zero_sub, smb_ab_neg]
    unfold smb_ab bx_torY
    rw [mul_pow, mul_pow, mul_comm]; congr 1
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h1 : ((univ.filter fun x : F.Site a => F.nr a x ≤ ρ).card : ℝ) ≤ (2 * (ρ / a) + 1) ^ 4 := by
    refine le_trans (by exact_mod_cast card_le_card sub) ((smb_cu_cardx _ _).trans ?_)
    have := Nat.floor_le (by positivity : 0 ≤ ρ / a)
    gcongr
  calc _ ≤ a ^ 4 * (2 * (ρ / a) + 1) ^ 4 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * ρ + a) ^ 4 := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ _ := by gcongr

lemma smb_Om4 (x : F.Site a) : F.Om a x ≤ 4 / (1 + F.nr a x) ^ 2 := by
  have n0 := smb_nr0 x
  rw [smb_Om_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (F.nr a x - 1)]

/-- `∫_{|x| ≤ R} Ω² ≤ C log R`. -/
theorem smb_Om2_sum (a0 : 0 < a) (a1 : a ≤ 1) {R : ℝ} {j : ℕ} (hj : 1 + R ≤ 2 ^ j) : a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ R then F.Om a x ^ 2 else 0) ≤ 4096 * (j + 1) := by
  have pt : ∀ x : F.Site a, (if F.nr a x ≤ R then F.Om a x ^ 2 else 0) ≤ ∑ i ∈ range (j + 1), 256 / (2 ^ i) ^ 4 * (if F.nr a x ≤ 2 ^ i - 1 then (1 : ℝ) else 0) := fun x => by
    have n0 := smb_nr0 x
    have nn : ∀ i ∈ range (j + 1), 0 ≤ 256 / ((2 : ℝ) ^ i) ^ 4 * (if F.nr a x ≤ 2 ^ i - 1 then (1 : ℝ) else 0) := fun i _ => by split_ifs <;> positivity
    split_ifs with h
    swap; · exact sum_nonneg nn
    classical
    have ex : ∃ i : ℕ, F.nr a x ≤ 2 ^ i - 1 := ⟨j, by linarith⟩
    set i := Nat.find ex with hi
    have h1 := Nat.find_spec ex
    rw [← hi] at h1
    have h2 : i ≤ j := Nat.find_min' ex (by linarith)
    refine le_trans ?_ (single_le_sum nn (mem_range.2 (by omega : i < j + 1)))
    rw [ite_eq_left h1, mul_one]
    have h3 : (2 : ℝ) ^ i ≤ 2 * (1 + F.nr a x) := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0]; norm_num; linarith
      · have := Nat.find_min ex (m := i - 1) (by omega)
        push Not at this
        have e : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
        rw [e]; linarith
    calc _ ≤ (4 / (1 + F.nr a x) ^ 2) ^ 2 := pow_le_pow_left₀ (smb_Om_pos x).le (smb_Om4 x) 2
      _ = 256 / (2 * (1 + F.nr a x)) ^ 4 := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) h3 4)
  calc _ ≤ a ^ 4 * ∑ x : F.Site a, ∑ i ∈ range (j + 1), 256 / (2 ^ i) ^ 4 * (if F.nr a x ≤ 2 ^ i - 1 then (1 : ℝ) else 0) := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => pt x) (by positivity)
    _ = ∑ i ∈ range (j + 1), 256 / (2 ^ i) ^ 4 * (a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ 2 ^ i - 1 then (1 : ℝ) else 0)) := by
        rw [sum_comm]; simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
    _ ≤ ∑ i ∈ range (j + 1), (4096 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        have p1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
        calc _ ≤ 256 / ((2 : ℝ) ^ i) ^ 4 * (2 * (2 ^ i - 1) + 1) ^ 4 := mul_le_mul_of_nonneg_left (smb_cnt a0 a1 (by linarith)) (by positivity)
          _ ≤ 256 / ((2 : ℝ) ^ i) ^ 4 * (2 * 2 ^ i) ^ 4 := by gcongr; linarith
          _ = _ := by field_simp; norm_num
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- `∫_{|x| ≤ R} Ω`. -/
lemma smb_Om1_sum (a0 : 0 < a) (a1 : a ≤ 1) {R : ℝ} (R0 : 0 ≤ R) {j : ℕ} (hj : 1 + R ≤ 2 ^ j) : a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ R then F.Om a x else 0) ≤ (1 + R ^ 2) * (4096 * (j + 1)) := by
  have h0 := mul_le_mul_of_nonneg_left (smb_Om2_sum (F := F) a0 a1 hj) (by positivity : (0 : ℝ) ≤ 1 + R ^ 2)
  refine le_trans ?_ h0
  rw [mul_left_comm, mul_sum _ _ (1 + R ^ 2)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
  split_ifs with h
  · have n0 := smb_nr0 x
    have o := smb_Om_pos x
    have e : F.Om a x * (1 + F.nr a x ^ 2) = 2 := by rw [smb_Om_eq]; field_simp
    have : F.nr a x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ n0 h 2
    nlinarith [mul_pos o o]
  · simp

/-- **`∬ Ω 1_{|x| ≤ R} G Ω³` from the decay in the mean over unit balls.** -/
theorem smb_GGW (B : sm_Base F) (A : smb_At F a t k) {Q R : ℝ} {j : ℕ} (Q0 : 0 ≤ Q) (hR : R + 1 ≤ F.side a / 4) (hj : 1 + (R + 1) ≤ 2 ^ j)
    (dec : ∀ (x : F.Site a) (f : F.Site a → ℝ), F.nr a x ≤ F.side a / 4 → (∀ y, |f y| ≤ 1 ∧ (f y ≠ 0 → F.dst a x y ≤ 1)) → F.GG a t f (F.O3 a) ≤ Q / (1 + F.nr a x ^ 2)) :
    F.GG a t (fun u => if F.nr a u ≤ R then F.Om a u else 0) (F.O3 a) ≤ 2 ^ 31 * Q * (j + 1) := by
  classical
  have a0 := A.O.a0
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have G0 := sm_G2_nn B (t := t) r0
  set r := ⌊1 / (4 * a)⌋₊ with hr
  have r1 : (r : ℝ) ≤ 1 / (4 * a) := Nat.floor_le (by positivity)
  have r2 : 1 / (4 * a) ≤ r + 1 := (Nat.lt_floor_add_one _).le
  have r3 : 4 * (a * r) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at r1; linarith
  set f : F.Site a → F.Site a → ℝ := fun x u => if u ∈ smb_cu x r then 1 else 0 with hf
  set W : F.Site a → ℝ := fun u => if F.nr a u ≤ R then F.Om a u else 0 with hW
  set W' : F.Site a → ℝ := fun u => if F.nr a u ≤ R + 1 then F.Om a u else 0 with hW'
  have W0 : ∀ u, 0 ≤ W u := fun u => by simp only [hW]; split_ifs; exacts [(smb_Om_pos u).le, le_rfl]
  have W'0 : ∀ u, 0 ≤ W' u := fun u => by simp only [hW']; split_ifs; exacts [(smb_Om_pos u).le, le_rfl]
  have f0 : ∀ x u, 0 ≤ f x u := fun x u => by simp only [hf]; split_ifs <;> norm_num
  -- averaging
  have av : ∀ u, W u ≤ 256 * a ^ 4 * ∑ x, 2049 * W' x * f x u := fun u => by
    by_cases hu : F.nr a u ≤ R
    swap
    · simp only [hW, hu, ite_false]; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (mul_nonneg (by norm_num) (W'0 x)) (f0 x u))
    have e : W u = F.Om a u := by simp only [hW, hu, ite_true]
    have h1 : ∑ x, F.Om a u * f x u ≤ ∑ x, 2049 * W' x * f x u := sum_le_sum fun x _ => by
      by_cases hx : u ∈ smb_cu x r
      · refine mul_le_mul_of_nonneg_right ?_ (f0 x u)
        have m := smb_cu_symm.1 hx
        have n1 := smb_nr_cu a0 m
        have : W' x = F.Om a x := by simp only [hW']; rw [ite_eq_left (by linarith)]
        rw [this]; exact smb_Om_slow a0 (by linarith) m
      · simp [hf, hx]
    have h2 : ∑ x, F.Om a u * f x u = F.Om a u * (smb_cu u r).card := by
      rw [← mul_sum]; congr 1
      have : ∀ x, f x u = if x ∈ smb_cu u r then 1 else 0 := fun x => by simp only [hf, smb_cu_symm (x := x) (y := u)]
      simp only [this]; rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    have h3 := smb_cu_card_ge u (A.sd r (by linarith))
    have h4 : 1 ≤ 256 * a ^ 4 * (smb_cu u r).card := by
      calc (1 : ℝ) = 256 * a ^ 4 * (1 / (4 * a)) ^ 4 := by field_simp; norm_num
        _ ≤ 256 * a ^ 4 * (r + 1 : ℝ) ^ 4 := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [e]
    have o := smb_Om_pos u
    calc _ ≤ F.Om a u * (256 * a ^ 4 * (smb_cu u r).card) := le_mul_of_one_le_right o.le h4
      _ = 256 * a ^ 4 * ∑ x, F.Om a u * f x u := by rw [h2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have key : F.GG a t W (F.O3 a) ≤ 256 * a ^ 4 * ∑ x, 2049 * W' x * F.GG a t (f x) (F.O3 a) := by
    have e : 256 * a ^ 4 * ∑ x, 2049 * W' x * F.GG a t (f x) (F.O3 a) = a ^ 8 * ∑ u, ∑ v, (256 * a ^ 4 * ∑ x, 2049 * W' x * f x u) * F.G2 a t u v * |F.O3 a v| := by
      unfold sm_Fam.GG
      have e1 : ∀ x u, |f x u| = f x u := fun x u => abs_of_nonneg (f0 x u)
      simp only [e1, mul_sum, sum_mul]
      rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by ring
    rw [e]; unfold sm_Fam.GG
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (by positivity)
    rw [abs_of_nonneg (W0 u)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (av u) (G0 u v)) (abs_nonneg _)
  refine key.trans ?_
  have h5 : ∀ x, 2049 * W' x * F.GG a t (f x) (F.O3 a) ≤ 2049 * (Q / 2) * (if F.nr a x ≤ R + 1 then F.Om a x ^ 2 else 0) := fun x => by
    by_cases hx : F.nr a x ≤ R + 1
    · have d := dec x (f x) (hx.trans hR) fun y => ⟨by rw [abs_of_nonneg (f0 x y)]; simp only [hf]; split_ifs <;> norm_num, fun hy => by
        have m : y ∈ smb_cu x r := by by_contra h; simp [hf, h] at hy
        have := smb_len_cu m
        unfold sm_Fam.dst
        calc a * (cov_len (y - x) : ℝ) ≤ a * ((4 * r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast this) a0.le
          _ ≤ 1 := by push_cast; linarith⟩
      have e1 : W' x = F.Om a x := by simp only [hW']; rw [ite_eq_left hx]
      rw [e1, ite_eq_left hx]
      have e2 : Q / (1 + F.nr a x ^ 2) = Q / 2 * F.Om a x := by rw [smb_Om_eq]; ring
      rw [e2] at d
      calc _ ≤ 2049 * F.Om a x * (Q / 2 * F.Om a x) := mul_le_mul_of_nonneg_left d (mul_nonneg (by norm_num) (smb_Om_pos x).le)
        _ = _ := by ring
    · have e1 : W' x = 0 := by simp only [hW']; rw [ite_eq_right hx]
      rw [e1, ite_eq_right hx]; simp
  calc _ ≤ 256 * a ^ 4 * ∑ x, 2049 * (Q / 2) * (if F.nr a x ≤ R + 1 then F.Om a x ^ 2 else 0) := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h5 x) (by positivity)
    _ = 256 * 2049 * (Q / 2) * (a ^ 4 * ∑ x, (if F.nr a x ≤ R + 1 then F.Om a x ^ 2 else 0)) := by rw [← mul_sum]; ring
    _ ≤ 256 * 2049 * (Q / 2) * (4096 * (j + 1)) := mul_le_mul_of_nonneg_left (smb_Om2_sum a0 A.a1 hj) (by positivity)
    _ ≤ _ := by have : 0 ≤ Q * (j + 1) := by positivity
                nlinarith
end Rg
