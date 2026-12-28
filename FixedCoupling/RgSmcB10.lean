import FixedCoupling.RgSmcB9
/-!
# Prop. S, part B10: the direction `g` for a bump near `|x| ≤ A`, all sums
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- What is used of the direction. -/
structure smc_Dr (F : sm_Fam) (a κ τ : ℝ) (x : F.Site a) (b g e : F.Site a → ℝ) : Prop where
  D0 : 0 ≤ smc_D a b
  D1 : smc_D a b ≤ κ
  sg : ∀ y, 12 * sm_A a ≤ F.nr a y → g y = 0
  bg : ∀ y, |g y| ≤ κ * (smc_e (sm_Rb a) a x y + F.Om a y)
  be : ∀ y, |e y| ≤ κ * ((4 * sm_A a) ^ 4)⁻¹ ∧ (e y ≠ 0 → 4 * sm_A a ≤ F.nr a y ∧ F.nr a y ≤ 4 * (4 * sm_A a))
  g1 : a ^ 4 * ∑ y, |g y| ≤ κ * sm_A a ^ 2
  g2 : a ^ 4 * ∑ y, F.Om a y ^ 2 * |g y| ≤ κ
  Hg : a ^ 2 * ∑ y, |smc_H g y| ≤ κ
  rem : a ^ 4 * ∑ y, |smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - (b y - smc_D a b * F.O3 a y) - e y| ≤ κ * bx_LL a ^ (-(5 / 8) : ℝ)

section
variable {n : ℕ} [NeZero n]
lemma smc_ball (a0 : 0 < a) {ρ c : ℝ} (h : a ≤ ρ) (c0 : 0 ≤ c) {f : norm_Site 4 n → ℝ} (hf : ∀ y, f y ≤ if smc_r a y ≤ ρ then c else 0) : a ^ 4 * ∑ y, f y ≤ 1296 * ρ ^ 4 * c := by
  classical
  have h2 : ∀ y : norm_Site 4 n, smc_d a (0 : norm_Site 4 n) y ≤ 2 * smc_r a y := fun y => by have := smc_d_le a0 0 y; rwa [smc_r_zero, zero_add] at this
  have h1 : ∑ y, f y ≤ ∑ y ∈ univ.filter (fun y : norm_Site 4 n => smc_d a (0 : norm_Site 4 n) y ≤ 2 * ρ), c := by
    rw [sum_filter]
    refine sum_le_sum fun y _ => (hf y).trans ?_
    by_cases c1 : smc_r a y ≤ ρ
    · rw [ite_eq_left c1, ite_eq_left ((h2 y).trans (by linarith))]
    · rw [ite_eq_right c1]; split_ifs <;> [exact c0; exact le_rfl]
  have h3 := smc_cnt a0 (show a ≤ 2 * ρ by linarith) (0 : norm_Site 4 n)
  calc _ ≤ a ^ 4 * ∑ y ∈ univ.filter (fun y : norm_Site 4 n => smc_d a (0 : norm_Site 4 n) y ≤ 2 * ρ), c := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = a ^ 4 * ((univ.filter fun y : norm_Site 4 n => smc_d a (0 : norm_Site 4 n) y ≤ 2 * ρ).card : ℝ) * c := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 81 * (2 * ρ) ^ 4 * c := mul_le_mul_of_nonneg_right h3 c0
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The sums, on one torus. -/
theorem smc_Dsum {M s R A l T τ C₀ : ℝ} (a0 : 0 < a) (as : a ≤ s) (sR : s ≤ R) (R1 : R ≤ 1) (A1 : 1 ≤ A) (M1 : 1 ≤ M) (C1 : 1 ≤ C₀) (T1 : 1 ≤ T) (l0 : 0 < l) (l1 : l ≤ 1) (hA : A ^ 2 * l = 1) (hs : s ^ 2 * (R ^ 4)⁻¹ ≤ l ^ 3) (hP : 1 ≤ a * n)
    (hℓ : smc_ℓ n a s ≤ T) (hη : smc_η n a s (4 * A) ≤ T * l) (hη1 : smc_η n a s (4 * A) ≤ 1) (τ0 : 0 ≤ τ) (τ3 : τ ≤ 3) {x : norm_Site 4 n} (hx : smc_r a x ≤ A) {b g : norm_Site 4 n → ℝ} (hb : smc_Bump C₀ R a x b)
    (D0 : 0 ≤ smc_D a b) (D1 : smc_D a b ≤ M) (sg : ∀ y, 3 * (4 * A) ≤ smc_r a y → g y = 0) (bg : ∀ y, |g y| ≤ M * smc_ℓ n a s ^ 3 * (smc_e R a x y + smc_O a y))
    (hE : ∀ y, |smc_H g y / a ^ 2 - τ * smc_O a y ^ 2 * g y - (b y - smc_D a b * smc_O a y ^ 3)| ≤ M * smc_Er a s R (4 * A) y) :
    (∀ y, |g y| ≤ M * T ^ 3 * (smc_e R a x y + smc_O a y)) ∧ a ^ 4 * ∑ y, |g y| ≤ 2 * 10 ^ 8 * M * T ^ 3 * A ^ 2 ∧ a ^ 4 * ∑ y, smc_O a y ^ 2 * |g y| ≤ 2200 * M * T ^ 4 ∧ a ^ 2 * ∑ y, |smc_H g y| ≤ 10 ^ 9 * C₀ ^ 5 * M * T ^ 4 ∧
      ∃ e : norm_Site 4 n → ℝ, (∀ y, |e y| ≤ 273 * M * T ^ 3 * ((4 * A) ^ 4)⁻¹ ∧ (e y ≠ 0 → 4 * A ≤ smc_r a y ∧ smc_r a y ≤ 4 * (4 * A))) ∧
        a ^ 4 * ∑ y, |smc_H g y / a ^ 2 - τ * smc_O a y ^ 2 * g y - (b y - smc_D a b * smc_O a y ^ 3) - e y| ≤ 10 ^ 6 * M * T ^ 2 * l := by
  classical
  have s0 : 0 < s := lt_of_lt_of_le a0 as
  have R0 : 0 < R := by linarith
  have s1 : s ≤ 1 := sR.trans R1
  have h1ℓ := smc_ℓ1 (n := n) s0 s1 hP
  have hS := smc_hℓ (n := n) a0 as s1 hP
  obtain ⟨ℓ, hℓe⟩ : ∃ ℓ, ℓ = smc_ℓ n a s := ⟨_, rfl⟩
  rw [← hℓe] at hℓ bg h1ℓ hS
  have ℓ3 : ℓ ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) hℓ 3
  have ℓ2 : ℓ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) hℓ 2
  have o0 : ∀ y : norm_Site 4 n, 0 ≤ smc_O a y := fun y => (smc_O_pos y).le
  have bg' : ∀ y, |g y| ≤ M * T ^ 3 * (smc_e R a x y + smc_O a y) := fun y => (bg y).trans (by
    have := smc_e_pos (a := a) R0 x y; have := o0 y; gcongr)
  have O2 := smc_O2 a0 s0 s1 (mem_univ (0 : norm_Site 4 n)) (fun x _ => hS x)
  have aA : a ≤ A := by linarith
  have r0 := smc_r_nn (a := a) x
  have Mp : 0 < M := by linarith
  have Tp : 0 < T := by linarith
  have e1 : a ^ 4 * ∑ y, |g y| ≤ 2 * 10 ^ 8 * M * T ^ 3 * A ^ 2 := by
    have h1 := smc_S0 a0 (show a ≤ 26 * A by linarith) x (univ.filter fun y => smc_d a x y ≤ 26 * A) fun y hy => (mem_filter.1 hy).2
    have h2 := smc_S0 a0 (show a ≤ 26 * A by linarith) (0 : norm_Site 4 n) (univ.filter fun y => smc_d a (0 : norm_Site 4 n) y ≤ 26 * A) fun y hy => (mem_filter.1 hy).2
    have p : ∀ y, |g y| ≤ M * T ^ 3 * ((if smc_d a x y ≤ 26 * A then smc_e a a x y else 0) + 32 * (if smc_d a (0 : norm_Site 4 n) y ≤ 26 * A then smc_e a a (0 : norm_Site 4 n) y else 0)) := fun y => by
      by_cases c : 3 * (4 * A) ≤ smc_r a y
      · rw [sg y c, abs_zero]
        skip
        refine mul_nonneg (by positivity) (add_nonneg ?_ (mul_nonneg (by norm_num) ?_)) <;> split_ifs <;> [exact (smc_e_pos a0 x y).le; exact le_rfl; exact (smc_e_pos a0 (0 : norm_Site 4 n) y).le; exact le_rfl]
      · have d1 := smc_d_le a0 x y
        have d2 := smc_d_le a0 0 y
        rw [smc_r_zero] at d2
        have r1 := smc_r_nn (a := a) y
        rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
        refine (bg' y).trans (mul_le_mul_of_nonneg_left (add_le_add (smc_e_anti a0 (as.trans sR) x y) ?_) (by positivity))
        exact smc_O_e0 (n := n) a0 a0 (as.trans s1) y
    calc _ ≤ a ^ 4 * ∑ y, M * T ^ 3 * ((if smc_d a x y ≤ 26 * A then smc_e a a x y else 0) + 32 * (if smc_d a (0 : norm_Site 4 n) y ≤ 26 * A then smc_e a a (0 : norm_Site 4 n) y else 0)) := mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => p y) (by positivity)
      _ = M * T ^ 3 * (a ^ 4 * ∑ y with smc_d a x y ≤ 26 * A, smc_e a a x y + 32 * (a ^ 4 * ∑ y with smc_d a (0 : norm_Site 4 n) y ≤ 26 * A, smc_e a a (0 : norm_Site 4 n) y)) := by rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_filter, sum_filter]; ring
      _ ≤ M * T ^ 3 * (8000 * (26 * A) ^ 2 + 32 * (8000 * (26 * A) ^ 2)) := by gcongr
      _ = M * T ^ 3 * A ^ 2 * 178464000 := by ring
      _ ≤ M * T ^ 3 * A ^ 2 * (2 * 10 ^ 8) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  have e2 : a ^ 4 * ∑ y, smc_O a y ^ 2 * |g y| ≤ 2200 * M * T ^ 4 := by
    have h := smc_IF a0 as sR R1 hP (fun z => hS z) x
    calc _ ≤ a ^ 4 * ∑ y, M * T ^ 3 * smc_F a R x y := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
          calc _ ≤ smc_O a y ^ 2 * (M * T ^ 3 * (smc_e R a x y + smc_O a y)) := mul_le_mul_of_nonneg_left (bg' y) (sq_nonneg _)
            _ = _ := by unfold smc_F; ring
      _ = M * T ^ 3 * (a ^ 4 * ∑ y, smc_F a R x y) := by rw [← mul_sum]; ring
      _ ≤ M * T ^ 3 * (2200 * T) := mul_le_mul_of_nonneg_left (h.trans (by linarith)) (by positivity)
      _ = _ := by ring
  -- the remainder
  obtain ⟨η, hηe⟩ : ∃ η, η = smc_η n a s (4 * A) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : norm_Site 4 n → ℝ, δ = fun y => smc_H g y / a ^ 2 - τ * smc_O a y ^ 2 * g y - (b y - smc_D a b * smc_O a y ^ 3) := ⟨_, rfl⟩
  have hE' : ∀ y, |δ y| ≤ M * smc_Er a s R (4 * A) y := fun y => by rw [hδ]; exact hE y
  have η0 : 0 ≤ η := by
    rw [hηe]; unfold smc_η; have := smc_lP_nn hP; positivity
  have a4 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
  have l3 : l ^ 3 ≤ l := by calc _ = l * l ^ 2 := by ring
                          _ ≤ l * 1 := by gcongr; exact pow_le_one₀ l0.le l1
                          _ = l := mul_one l
  have A4 : ((4 * A) ^ 4)⁻¹ = l ^ 2 / 256 := by
    have : A ^ 4 * l ^ 2 = 1 := by calc _ = (A ^ 2 * l) ^ 2 := by ring
                                    _ = 1 := by rw [hA]; norm_num
    rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity)]; linear_combination 256 * this
  have far : ∀ y : norm_Site 4 n, 4 * A ≤ smc_r a y → smc_O a y ≤ l / 8 := fun y hy => by
    rw [smc_O_eq, div_le_iff₀ (by positivity)]
    have : (4 * A) ^ 2 ≤ smc_r a y ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
    nlinarith
  have O3s : a ^ 4 * ∑ y : norm_Site 4 n, smc_O a y ^ 3 ≤ 2048 * T := by
    calc _ ≤ a ^ 4 * ∑ y : norm_Site 4 n, 2 * smc_O a y ^ 2 := by
          gcongr with y _; have := smc_O_le (a := a) y; have := sq_nonneg (smc_O a y); nlinarith
      _ = 2 * (a ^ 4 * ∑ y : norm_Site 4 n, smc_O a y ^ 2) := by rw [← mul_sum]; ring
      _ ≤ _ := by linarith
  have hr : a ^ 4 * ∑ y, |if 4 * A ≤ smc_r a y ∧ smc_r a y ≤ 4 * (4 * A) then 0 else δ y| ≤ 10 ^ 6 * M * T ^ 2 * l := by
    have p : ∀ y, |if 4 * A ≤ smc_r a y ∧ smc_r a y ≤ 4 * (4 * A) then 0 else δ y| ≤ (if smc_r a y ≤ 4 * A then M * (T ^ 2 * l ^ 3) else 0) + M * (T * l + l / 8) * smc_O a y ^ 2 * 2 := fun y => by
      have op := o0 y
      have o2 := smc_O_le (a := a) y
      have q : 0 ≤ M * (T * l + l / 8) * smc_O a y ^ 2 * 2 := by positivity
      split_ifs with c c2 c2
      · rw [abs_zero]; positivity
      · rw [abs_zero, zero_add]; exact q
      · refine (hE' y).trans ?_
        unfold smc_Er
        rw [ite_eq_left c2, ite_eq_right c, ← hℓe, ← hηe, add_zero, mul_add]
        refine add_le_add ?_ ?_
        · gcongr
        · calc _ = M * η * smc_O a y ^ 2 * smc_O a y := by ring
            _ ≤ M * (T * l + l / 8) * smc_O a y ^ 2 * 2 := by gcongr; linarith
      · refine (hE' y).trans ?_
        unfold smc_Er
        rw [ite_eq_right c2, ite_eq_right c, add_zero, zero_add]
        have := far y (not_le.1 c2).le
        calc _ = M * smc_O a y * smc_O a y ^ 2 * 1 := by ring
          _ ≤ M * (T * l + l / 8) * smc_O a y ^ 2 * 2 := by gcongr; exacts [by nlinarith, by norm_num]
    have h1 := smc_ball (n := n) (f := fun y => if smc_r a y ≤ 4 * A then M * (T ^ 2 * l ^ 3) else 0) a0 (show a ≤ 4 * A by linarith) (show 0 ≤ M * (T ^ 2 * l ^ 3) by positivity) fun _ => le_rfl
    have A4' : (4 * A) ^ 4 * l ^ 3 = 256 * l := by calc _ = 256 * (A ^ 2 * l) ^ 2 * l := by ring
                                                  _ = _ := by rw [hA]; ring
    calc _ ≤ a ^ 4 * ∑ y, ((if smc_r a y ≤ 4 * A then M * (T ^ 2 * l ^ 3) else 0) + M * (T * l + l / 8) * smc_O a y ^ 2 * 2) := mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => p y) (by positivity)
      _ = a ^ 4 * ∑ y, (if smc_r a y ≤ 4 * A then M * (T ^ 2 * l ^ 3) else 0) + M * (T * l + l / 8) * 2 * (a ^ 4 * ∑ y : norm_Site 4 n, smc_O a y ^ 2) := by rw [sum_add_distrib, ← sum_mul, ← mul_sum]; ring
      _ ≤ 1296 * (4 * A) ^ 4 * (M * (T ^ 2 * l ^ 3)) + M * (T * l + l / 8) * 2 * (1024 * T) := add_le_add h1 (mul_le_mul_of_nonneg_left (O2.trans (by linarith)) (by positivity))
      _ = 1296 * M * T ^ 2 * ((4 * A) ^ 4 * l ^ 3) + M * l * 2048 * T ^ 2 + M * l * 256 * T := by ring
      _ ≤ 1296 * M * T ^ 2 * (256 * l) + M * l * 2048 * T ^ 2 + M * l * 256 * T ^ 2 := by rw [A4']; gcongr; exact le_self_pow₀ T1 (by norm_num)
      _ = M * T ^ 2 * l * 334080 := by ring
      _ ≤ M * T ^ 2 * l * 10 ^ 6 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  obtain ⟨e, he⟩ : ∃ e : norm_Site 4 n → ℝ, e = fun y => if 4 * A ≤ smc_r a y ∧ smc_r a y ≤ 4 * (4 * A) then δ y else 0 := ⟨_, rfl⟩
  have be : ∀ y, |e y| ≤ 273 * M * T ^ 3 * ((4 * A) ^ 4)⁻¹ ∧ (e y ≠ 0 → 4 * A ≤ smc_r a y ∧ smc_r a y ≤ 4 * (4 * A)) := fun y => by
    rw [he]; dsimp only
    split_ifs with c
    · refine ⟨(hE' y).trans ?_, fun _ => c⟩
      unfold smc_Er
      rw [ite_eq_left c, ← hℓe, ← hηe, A4, show 273 * M * T ^ 3 * (l ^ 2 / 256) = M * (273 * T ^ 3 * (l ^ 2 / 256)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ Mp.le
      have op := o0 y
      have h3 : smc_O a y ^ 3 ≤ l ^ 2 / 512 := by
        calc _ ≤ (l / 8) ^ 3 := pow_le_pow_left₀ op (far y c.1) 3
          _ = l ^ 2 * l / 512 := by ring
          _ ≤ l ^ 2 * 1 / 512 := by gcongr
          _ = _ := by ring
      have T3 : 1 ≤ T ^ 3 := one_le_pow₀ T1
      have T23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ T1 (by norm_num)
      have l2 : l ^ 3 ≤ l ^ 2 := pow_le_pow_of_le_one l0.le l1 (by norm_num)
      have h4 : (if smc_r a y ≤ 4 * A then ℓ ^ 2 * (s ^ 2 * (R ^ 4)⁻¹) + η * smc_O a y ^ 3 else smc_O a y ^ 3) ≤ T ^ 3 * l ^ 2 + l ^ 2 / 512 := by
        split_ifs
        · refine add_le_add ?_ ((mul_le_of_le_one_left (by positivity) (hηe ▸ hη1)).trans h3)
          exact mul_le_mul (ℓ2.trans T23) (hs.trans l2) (by positivity) (by positivity)
        · exact h3.trans (le_add_of_nonneg_left (by positivity))
      have h5 : ℓ ^ 3 * (l ^ 2 / 256) ≤ T ^ 3 * (l ^ 2 / 256) := by gcongr
      have : l ^ 2 ≤ T ^ 3 * l ^ 2 := le_mul_of_one_le_left (by positivity) T3
      linarith [sq_nonneg l]
    · exact ⟨by rw [abs_zero]; positivity, fun h => absurd rfl h⟩
  have hr' : a ^ 4 * ∑ y, |δ y - e y| ≤ 10 ^ 6 * M * T ^ 2 * l := by
    refine le_trans (le_of_eq ?_) hr
    congr 1; refine sum_congr rfl fun y _ => ?_
    rw [he]; dsimp only; split_ifs <;> simp
  refine ⟨bg', e1, e2, ?_, e, be, by rw [hδ] at hr'; exact hr'⟩
  -- `∑ |H g|`
  have hes : a ^ 4 * ∑ y, |e y| ≤ 1296 * 256 * 273 * M * T ^ 3 := by
    have h1 := smc_ball (n := n) (f := fun y => |e y|) a0 (show a ≤ 4 * (4 * A) by linarith) (show 0 ≤ 273 * M * T ^ 3 * ((4 * A) ^ 4)⁻¹ by positivity) fun y => by
      split_ifs with c
      · exact (be y).1
      · rw [abs_nonpos_iff]; by_contra h; exact c ((be y).2 h).2
    refine h1.trans (le_of_eq ?_); field_simp; norm_num
  have hbs := smc_b1 hb a0 C1 R0 (as.trans sR)
  have p : ∀ y, |smc_H g y| / a ^ 2 ≤ |δ y - e y| + |e y| + 3 * (smc_O a y ^ 2 * |g y|) + b y + M * smc_O a y ^ 3 := fun y => by
    have e0 : smc_H g y / a ^ 2 = (δ y - e y) + e y + τ * smc_O a y ^ 2 * g y + b y - smc_D a b * smc_O a y ^ 3 := by rw [hδ]; ring
    have h1 : |τ * smc_O a y ^ 2 * g y| ≤ 3 * (smc_O a y ^ 2 * |g y|) := by
      rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]; gcongr
    have h2 : |smc_D a b * smc_O a y ^ 3| ≤ M * smc_O a y ^ 3 := by have := o0 y; rw [abs_of_nonneg (by positivity)]; gcongr
    have h3 : |b y| = b y := abs_of_nonneg (hb y).1
    have e2' : |smc_H g y| / a ^ 2 = |smc_H g y / a ^ 2| := by rw [abs_div, abs_of_pos (show 0 < a ^ 2 by positivity)]
    rw [e2', e0]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h1)) h3.le)) h2)
  calc _ = a ^ 4 * ∑ y, |smc_H g y| / a ^ 2 := by rw [← sum_div]; field_simp
    _ ≤ a ^ 4 * ∑ y, (|δ y - e y| + |e y| + 3 * (smc_O a y ^ 2 * |g y|) + b y + M * smc_O a y ^ 3) := mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => p y) (by positivity)
    _ = a ^ 4 * ∑ y, |δ y - e y| + a ^ 4 * ∑ y, |e y| + 3 * (a ^ 4 * ∑ y, smc_O a y ^ 2 * |g y|) + a ^ 4 * ∑ y, b y + M * (a ^ 4 * ∑ y : norm_Site 4 n, smc_O a y ^ 3) := by
        simp only [sum_add_distrib, ← mul_sum]; ring
    _ ≤ 10 ^ 6 * M * T ^ 2 * 1 + 1296 * 256 * 273 * M * T ^ 3 + 3 * (2200 * M * T ^ 4) + 81 * C₀ ^ 5 + M * (2048 * T) := by
        have := hr'.trans (mul_le_mul_of_nonneg_left l1 (show 0 ≤ 10 ^ 6 * M * T ^ 2 by positivity))
        gcongr
    _ ≤ 10 ^ 6 * (C₀ ^ 5 * M * T ^ 4) + 1296 * 256 * 273 * (C₀ ^ 5 * M * T ^ 4) + 6600 * (C₀ ^ 5 * M * T ^ 4) + 81 * (C₀ ^ 5 * M * T ^ 4) + 2048 * (C₀ ^ 5 * M * T ^ 4) := by
        have c5 : 1 ≤ C₀ ^ 5 := one_le_pow₀ C1
        have t4 : 1 ≤ T ^ 4 := one_le_pow₀ T1
        have t2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ T1 (by norm_num)
        have t3 : T ^ 3 ≤ T ^ 4 := pow_le_pow_right₀ T1 (by norm_num)
        have t1 : T ≤ T ^ 4 := le_self_pow₀ T1 (by norm_num)
        have q : ∀ X, 0 ≤ X → X ≤ T ^ 4 → M * X ≤ C₀ ^ 5 * M * T ^ 4 := fun X X0 hX => by
          calc _ ≤ 1 * M * T ^ 4 := by rw [one_mul]; gcongr
            _ ≤ _ := by gcongr
        have q1 := q (T ^ 2) (by positivity) t2
        have q2 := q (T ^ 3) (by positivity) t3
        have q3 := q (T ^ 4) (by positivity) le_rfl
        have q4 := q T (by positivity) t1
        have q5 : C₀ ^ 5 ≤ C₀ ^ 5 * M * T ^ 4 := by rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le M1 t4)
        linarith
    _ ≤ _ := by
        have : 0 ≤ C₀ ^ 5 * M * T ^ 4 := by positivity
        linarith
end

theorem smc_dirB (B : sm_Base F) (C₀ : ℝ) (C1 : 1 ≤ C₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ τ : ℝ, 0 ≤ τ → τ ≤ 3 → ∀ (x : F.Site a) (b : F.Site a → ℝ), F.nr a x ≤ sm_A a → smc_Bump C₀ (sm_Rb a) a x b →
    ∃ g e : F.Site a → ℝ, smc_Dr F a (C * sm_pl a 4) τ x b g e := by
  obtain ⟨M, M1, h⟩ := smc_dir0 C₀ C1
  obtain ⟨c, c1, hp⟩ := smc_par B
  have m1 : 1 ≤ C₀ ^ 5 * M * c ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ C1) M1) (one_le_pow₀ c1)
  refine ⟨10 ^ 9 * (C₀ ^ 5 * M * c ^ 4), by linarith, ?_⟩
  filter_upwards [hp M M1, smc_len_ev B 1, smc_len_ev B C₀, smc_pl1, sm_LL.eventually_ge_atTop 1, smb_sz B] with a ⟨Sz, a8, hℓ, hη⟩ l1 l2 pl L1 Z τ τ0 τ3 x b hx hb
  have L0 : 0 < bx_LL a := by linarith
  have A1 := l1.2.2.2.2.1
  have p1 : 1 ≤ sm_pl a 1 := smc_pl_one pl 1
  have T1 : 1 ≤ c * sm_pl a 1 := one_le_mul_of_one_le_of_one_le c1 p1
  obtain ⟨D0, D1, g, sg, bg, hE⟩ := h (F.L ^ F.N a) a _ _ _ Sz a8 τ τ0 τ3 x b (by change 4 * F.nr a x ≤ _; linarith) (by linarith [l2.2.2.1]) hb
  have hA : sm_A a ^ 2 * bx_LL a ^ (-(5 / 8) : ℝ) = 1 := by
    rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le, ← Real.rpow_add L0]; norm_num
  have hs : (bx_LL a)⁻¹ ^ 2 * (sm_Rb a ^ 4)⁻¹ ≤ (bx_LL a ^ (-(5 / 8) : ℝ)) ^ 3 := by
    rw [smc_Rb_eq L1, ← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul L0.le, ← Real.rpow_mul L0.le, ← Real.rpow_mul L0.le, ← Real.rpow_neg L0.le, ← Real.rpow_add L0]
    exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  have P1 : 1 ≤ a * ((F.L ^ F.N a : ℕ) : ℝ) := by linarith [Sz.P]
  have η1 : smc_η (F.L ^ F.N a) a (bx_LL a)⁻¹ (4 * sm_A a) ≤ 1 := by
    have h0 : 0 ≤ smc_η (F.L ^ F.N a) a (bx_LL a)⁻¹ (4 * sm_A a) := by
      unfold smc_η; have := smc_lP_nn P1; have := Sz.a0; positivity
    exact (le_mul_of_one_le_left h0 M1).trans Sz.η
  obtain ⟨b1, b2, b3, b4, e, b5, b6⟩ := smc_Dsum (T := c * sm_pl a 1) (l := bx_LL a ^ (-(5 / 8) : ℝ)) Sz.a0 Sz.as Sz.sR Sz.R1 A1 M1 C1 T1 (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos L1 (by norm_num)) hA hs P1 hℓ hη η1 τ0 τ3 hx hb D0 D1 sg bg hE
  have e4 : 10 ^ 9 * (C₀ ^ 5 * M * c ^ 4) * sm_pl a 4 = 10 ^ 9 * C₀ ^ 5 * M * (c * sm_pl a 1) ^ 4 := by unfold sm_pl; ring
  obtain ⟨T, hT⟩ : ∃ T, T = c * sm_pl a 1 := ⟨_, rfl⟩
  rw [e4]
  rw [← hT] at T1 b1 b2 b3 b4 b5 b6 ⊢
  have c5 : 1 ≤ C₀ ^ 5 := one_le_pow₀ C1
  have t4 : 1 ≤ T ^ 4 := one_le_pow₀ T1
  have t2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ T1 (by norm_num)
  have t3 : T ^ 3 ≤ T ^ 4 := pow_le_pow_right₀ T1 (by norm_num)
  have T0 : 0 < T := by linarith
  have M0 : 0 < M := by linarith
  have q : ∀ K X : ℝ, 0 ≤ K → K ≤ 10 ^ 9 → 0 ≤ X → X ≤ T ^ 4 → K * M * X ≤ 10 ^ 9 * C₀ ^ 5 * M * T ^ 4 := fun K X K0 hK X0 hX => by
    calc _ ≤ 10 ^ 9 * 1 * M * T ^ 4 := by rw [mul_one]; gcongr
      _ ≤ _ := by gcongr
  have q1 := q 1 (T ^ 3) (by norm_num) (by norm_num) (by positivity) t3
  have a0 := Sz.a0
  have R0 := l1.1
  refine ⟨g, e, D0, D1.trans (by have := q 1 1 (by norm_num) (by norm_num) (by norm_num) t4; linarith), fun y hy => sg y (by change _ ≤ F.nr a y; linarith), fun y => (b1 y).trans ?_, fun y => ⟨(b5 y).1.trans ?_, (b5 y).2⟩, b2.trans ?_, b3.trans ?_, b4, b6.trans ?_⟩
  · have h1 := smc_e_pos (a := a) R0 x y
    have h2 := smc_O_pos (a := a) y
    rw [one_mul] at q1
    exact mul_le_mul_of_nonneg_right q1 (add_pos h1 h2).le
  · exact mul_le_mul_of_nonneg_right (q 273 (T ^ 3) (by norm_num) (by norm_num) (by positivity) t3) (by positivity)
  · exact mul_le_mul_of_nonneg_right (q (2 * 10 ^ 8) (T ^ 3) (by norm_num) (by norm_num) (by positivity) t3) (by positivity)
  · exact q 2200 (T ^ 4) (by norm_num) (by norm_num) (by positivity) le_rfl
  · exact mul_le_mul_of_nonneg_right (q (10 ^ 6) (T ^ 2) (by norm_num) (by norm_num) (by positivity) t2) (by positivity)
end Rg
