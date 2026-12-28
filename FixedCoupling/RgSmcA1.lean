import FixedCoupling.RgSmGl4
import FixedCoupling.RgLnC2

/-!
# Prop. S, part 1: distances on the torus, the kernel `e_s = 1/(s²+d²)`, counting

General torus of side `n`, spacing `a`. `smc_d` : distance, `smc_r` : `|x|`, `smc_O` : `Ω`, `smc_e s` : `1/(s² + d²)`.
`smc_Oe` : `Ω(z) e(y,z) ≤ Ω(y) (2 e(y,z) + Ω(z))`; `smc_OO` : `Ω(y) Ω(z) ≤ 64 e_s(y,z)`, `s ≤ 1`; `smc_cnt`, `smc_cnt_low` : the number of sites in a ball.
-/
open Finset Filter Topology FlatTriviality
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
section
variable {n : ℕ} [NeZero n] {a : ℝ}

noncomputable def smc_d (a : ℝ) (x y : norm_Site 4 n) : ℝ := a * cov_len (y - x)
noncomputable def smc_r (a : ℝ) (x : norm_Site 4 n) : ℝ := bx_nr (bx_torY a x)
noncomputable def smc_O (a : ℝ) (x : norm_Site 4 n) : ℝ := conf (bx_torY a x)
noncomputable def smc_e (s a : ℝ) (x y : norm_Site 4 n) : ℝ := (s ^ 2 + smc_d a x y ^ 2)⁻¹

lemma smc_d_symm (x y : norm_Site 4 n) : smc_d a x y = smc_d a y x := by unfold smc_d; rw [cov_len_ok.symm]
lemma smc_d_nn (a0 : 0 ≤ a) (x y : norm_Site 4 n) : 0 ≤ smc_d a x y := by unfold smc_d; positivity
lemma smc_d_tri (a0 : 0 ≤ a) (x y z : norm_Site 4 n) : smc_d a x z ≤ smc_d a x y + smc_d a y z := by
  unfold smc_d
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ a0
  have := cov_len_ok.tri z y x
  exact_mod_cast this.trans_eq (add_comm _ _)
lemma smc_d_self (x : norm_Site 4 n) : smc_d a x x = 0 := by unfold smc_d; rw [sub_self, cov_len_ok.zero]; simp
lemma smc_r_nn (x : norm_Site 4 n) : 0 ≤ smc_r a x := Real.sqrt_nonneg _
lemma smc_r_tri (a0 : 0 < a) (x y : norm_Site 4 n) : smc_r a y ≤ smc_r a x + smc_d a x y := sm_nr_tri a0 x y
lemma smc_r_tri' (a0 : 0 < a) (x y : norm_Site 4 n) : smc_r a x ≤ smc_r a y + smc_d a x y := by rw [smc_d_symm]; exact smc_r_tri a0 y x
lemma smc_r_zero : smc_r a (0 : norm_Site 4 n) = 0 := by simp [smc_r, bx_nr, bx_torY]
/-- `d ≤ 2(|x|+|y|)`. -/
lemma smc_d_le (a0 : 0 < a) (x y : norm_Site 4 n) : smc_d a x y ≤ 2 * (smc_r a x + smc_r a y) := by
  have h : ∀ z : norm_Site 4 n, smc_d a 0 z ≤ 2 * smc_r a z := fun z => by
    have e : smc_d a 0 z = ∑ i, a * |((z i).valMinAbs : ℝ)| := by
      unfold smc_d cov_len; rw [sub_zero, ← mul_sum]; push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl
    have s : smc_r a z ^ 2 = ∑ i, (a * |((z i).valMinAbs : ℝ)|) ^ 2 := by
      unfold smc_r bx_nr bx_torY; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      exact sum_congr rfl fun i _ => by rw [mul_pow, mul_pow, sq_abs]
    refine abs_le_of_sq_le_sq' (a := smc_d a 0 z) ?_ (by have := smc_r_nn (a := a) z; linarith) |>.2
    rw [e, mul_pow, s]
    refine (sq_sum_le_card_mul_sum_sq).trans (le_of_eq ?_)
    simp; norm_num
  have h1 := smc_d_tri a0.le x 0 y
  rw [smc_d_symm x 0] at h1
  linarith [h x, h y]

lemma smc_O_eq (x : norm_Site 4 n) : smc_O a x = 2 / (1 + smc_r a x ^ 2) := by
  unfold smc_O conf smc_r bx_nr; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
lemma smc_O_pos (x : norm_Site 4 n) : 0 < smc_O a x := by rw [smc_O_eq]; positivity
lemma smc_O_le (x : norm_Site 4 n) : smc_O a x ≤ 2 := by
  rw [smc_O_eq, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (smc_r a x)]
lemma smc_e_pos {s : ℝ} (s0 : 0 < s) (x y : norm_Site 4 n) : 0 < smc_e s a x y := by unfold smc_e; positivity
lemma smc_e_symm {s : ℝ} (x y : norm_Site 4 n) : smc_e s a x y = smc_e s a y x := by unfold smc_e; rw [smc_d_symm]
lemma smc_e_le {s : ℝ} (s0 : 0 < s) (x y : norm_Site 4 n) : smc_e s a x y ≤ (s ^ 2)⁻¹ := by
  unfold smc_e; exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
lemma smc_e_anti {s s' : ℝ} (s0 : 0 < s) (h : s ≤ s') (x y : norm_Site 4 n) : smc_e s' a x y ≤ smc_e s a x y := by
  unfold smc_e; exact inv_anti₀ (by positivity) (by gcongr)

/-- `Ω` slowly varying. -/
lemma smc_O_harn (a0 : 0 < a) (x y : norm_Site 4 n) : smc_O a x ≤ 2 * (1 + smc_d a x y) ^ 2 * smc_O a y := by
  have h := smc_r_tri a0 x y
  have d0 := smc_d_nn a0.le x y
  have r0 := smc_r_nn (a := a) x
  have k := pow_le_pow_left₀ (smc_r_nn (a := a) y) h 2
  rw [smc_O_eq, smc_O_eq, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 1 + smc_r a y ^ 2 ≤ 2 * (1 + smc_d a x y) ^ 2 * (1 + smc_r a x ^ 2) := by
    have := sq_nonneg (smc_r a x - smc_d a x y); have := mul_nonneg d0 (sq_nonneg (smc_r a x)); have := mul_nonneg (sq_nonneg (smc_d a x y)) (sq_nonneg (smc_r a x))
    nlinarith
  nlinarith
lemma smc_e_harn (a0 : 0 < a) {s : ℝ} (s0 : 0 < s) {x y z : norm_Site 4 n} (h : smc_d a y z ≤ s) : smc_e s a x y ≤ 3 * smc_e s a x z := by
  have t := smc_d_tri a0.le x y z
  have k := pow_le_pow_left₀ (smc_d_nn a0.le x z) (t.trans (add_le_add_right h _)) 2
  unfold smc_e
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (smc_d a x y - s), sq_nonneg (smc_d a x y)]

/-- `Ω(z) e(y,z) ≤ Ω(y) (2e(y,z) + Ω(z))`. -/
lemma smc_Oe (a0 : 0 < a) {s : ℝ} (s0 : 0 < s) (y z : norm_Site 4 n) : smc_O a z * smc_e s a y z ≤ smc_O a y * (2 * smc_e s a y z + smc_O a z) := by
  have t := pow_le_pow_left₀ (smc_r_nn (a := a) y) (smc_r_tri' a0 y z) 2
  have k : 1 + smc_r a y ^ 2 ≤ 2 * (1 + smc_r a z ^ 2) + 2 * smc_d a y z ^ 2 := by nlinarith [sq_nonneg (smc_r a z - smc_d a y z)]
  have e0 := smc_e_pos (a := a) s0 y z
  have e1 : smc_d a y z ^ 2 * smc_e s a y z ≤ 1 := by
    unfold smc_e; rw [← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith [sq_nonneg s]
  rw [smc_O_eq y, smc_O_eq z]
  have p : 0 < 1 + smc_r a y ^ 2 := by positivity
  have q : 0 < 1 + smc_r a z ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ q p, show smc_e s a y z = smc_e s a y z from rfl]
  have : 2 * (2 * smc_e s a y z + 2 / (1 + smc_r a z ^ 2)) * (1 + smc_r a z ^ 2) = 4 * smc_e s a y z * (1 + smc_r a z ^ 2) + 4 := by field_simp; ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left k e0.le]
/-- `Ω(y) Ω(z) ≤ 64 e_s(y,z)` for `s ≤ 1`. -/
lemma smc_OO (a0 : 0 < a) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) (y z : norm_Site 4 n) : smc_O a y * smc_O a z ≤ 64 * smc_e s a y z := by
  have t := pow_le_pow_left₀ (smc_d_nn a0.le y z) (smc_d_le a0 y z) 2
  have p := sq_nonneg (smc_r a y); have q := sq_nonneg (smc_r a z)
  have s2 : s ^ 2 ≤ 1 := pow_le_one₀ s0.le s1
  rw [smc_O_eq y, smc_O_eq z, div_mul_div_comm]
  unfold smc_e
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (smc_r a y - smc_r a z), mul_nonneg p q]
/-- `Ω(z) ≤ 8 e_s(0,z)` for `s ≤ 1`. -/
lemma smc_O_e0 (a0 : 0 < a) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) (z : norm_Site 4 n) : smc_O a z ≤ 32 * smc_e s a 0 z := by
  have := smc_OO a0 s0 s1 (0 : norm_Site 4 n) z
  have e : smc_O a (0 : norm_Site 4 n) = 2 := by rw [smc_O_eq, smc_r_zero]; norm_num
  rw [e] at this; linarith

/-! ## Counting -/
lemma smc_vma (k : ℤ) : ((k : ZMod n)).valMinAbs.natAbs ≤ k.natAbs := by
  rcases mom_vma (M := n) (k := k) _ rfl with h | h
  · rw [h]
  · have := ZMod.natAbs_valMinAbs_le (k : ZMod n)
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h; omega
lemma smc_cnt0 (m : ℕ) (x : norm_Site 4 n) : ((univ.filter fun y : norm_Site 4 n => cov_len (y - x) ≤ m).card : ℝ) ≤ (2 * m + 1) ^ 4 := by
  classical
  have h : (univ.filter fun y : norm_Site 4 n => cov_len (y - x) ≤ m).card ≤ (Fintype.piFinset fun _ : Fin 4 => univ.filter fun v : ZMod n => v.valMinAbs.natAbs ≤ m).card := by
    refine card_le_card_of_injOn (fun y => y - x) (fun y hy => ?_) fun y _ z _ h => sub_left_injective h
    have hy : cov_len (y - x) ≤ m := by simpa using hy
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact fun i => (single_le_sum (f := fun i => ((y - x) i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hy
  have k : (univ.filter fun y : norm_Site 4 n => cov_len (y - x) ≤ m).card ≤ (2 * m + 1) ^ 4 := by
    refine h.trans ?_
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (ln_cardB m) 4
  exact_mod_cast k
/-- A ball of radius `ρ ≥ a` has at most `81 (ρ/a)⁴` sites. -/
lemma smc_cnt (a0 : 0 < a) {ρ : ℝ} (h : a ≤ ρ) (x : norm_Site 4 n) : a ^ 4 * ((univ.filter fun y : norm_Site 4 n => smc_d a x y ≤ ρ).card : ℝ) ≤ 81 * ρ ^ 4 := by
  classical
  set m := ⌊ρ / a⌋₊ with hm
  have q : 1 ≤ ρ / a := (one_le_div₀ a0).2 h
  have m1 : (m : ℝ) ≤ ρ / a := Nat.floor_le (by positivity)
  have e : (univ.filter fun y : norm_Site 4 n => smc_d a x y ≤ ρ) ⊆ univ.filter fun y : norm_Site 4 n => cov_len (y - x) ≤ m := fun y hy => by
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    refine Nat.le_floor ?_
    rw [le_div_iff₀ a0, mul_comm]; exact hy
  have c := (Nat.cast_le (α := ℝ)).2 (card_le_card e) |>.trans (smc_cnt0 m x)
  calc _ ≤ a ^ 4 * (2 * m + 1) ^ 4 := by gcongr
    _ ≤ a ^ 4 * (3 * (ρ / a)) ^ 4 := by gcongr; linarith
    _ = 81 * ρ ^ 4 := by field_simp; ring
/-- and at least `(ρ/(4a))⁴` sites, if `ρ ≤ a n`. -/
lemma smc_cnt_low (a0 : 0 < a) {ρ : ℝ} (h : a ≤ ρ) (h' : ρ ≤ a * n) (x : norm_Site 4 n) : ρ ^ 4 / 256 ≤ a ^ 4 * ((univ.filter fun y : norm_Site 4 n => smc_d a x y ≤ ρ).card : ℝ) := by
  classical
  set m := ⌊ρ / (4 * a)⌋₊ with hm
  have q0 : 0 ≤ ρ / (4 * a) := by have : 0 < ρ := lt_of_lt_of_le a0 h; positivity
  have m1 : (m : ℝ) ≤ ρ / (4 * a) := Nat.floor_le q0
  have m2 : ρ / (4 * a) < m + 1 := Nat.lt_floor_add_one _
  have m3 : (m : ℝ) < n := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    refine m1.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos a0 hn]
  have m4 : m < n := by exact_mod_cast m3
  have c : (m + 1) ^ 4 ≤ (univ.filter fun y : norm_Site 4 n => smc_d a x y ≤ ρ).card := by
    have : (m + 1) ^ 4 = (Fintype.piFinset fun _ : Fin 4 => range (m + 1)).card := by simp
    rw [this]
    refine card_le_card_of_injOn (fun j i => x i + ((j i : ℕ) : ZMod n)) (fun j hj => ?_) fun j hj k hk e => ?_
    · simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, coe_range, Set.mem_Iio] at hj
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      unfold smc_d
      have : cov_len ((fun i => x i + ((j i : ℕ) : ZMod n)) - x) ≤ 4 * m := by
        unfold cov_len
        refine (sum_le_card_nsmul univ _ m fun i _ => ?_).trans (by simp)
        simp only [Pi.sub_apply, add_sub_cancel_left]
        have := smc_vma (n := n) (j i : ℤ)
        have h2 := hj i
        simp only [Int.cast_natCast, Int.natAbs_natCast] at this
        omega
      have h3 : (cov_len ((fun i => x i + ((j i : ℕ) : ZMod n)) - x) : ℝ) ≤ 4 * m := by exact_mod_cast this
      calc _ ≤ a * (4 * (ρ / (4 * a))) := by gcongr; linarith
        _ = ρ := by field_simp
    · funext i
      simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, coe_range, Set.mem_Iio] at hj hk
      have h1 := add_left_cancel (congrFun e i)
      have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
      rwa [Nat.mod_eq_of_lt (by have := hj i; omega), Nat.mod_eq_of_lt (by have := hk i; omega)] at h2
  have c' : ((m : ℝ) + 1) ^ 4 ≤ ((univ.filter fun y : norm_Site 4 n => smc_d a x y ≤ ρ).card : ℝ) := by exact_mod_cast c
  calc ρ ^ 4 / 256 = a ^ 4 * (ρ / (4 * a)) ^ 4 := by field_simp; norm_num
    _ ≤ a ^ 4 * ((m : ℝ) + 1) ^ 4 := by gcongr
    _ ≤ _ := by gcongr
end
end Rg
