import FixedCoupling.RgSmcA13
/-!
# Prop. A, part C1: `Ω` at neighbouring points; `(n⁻² - Δ)Ω`, `(n⁻² - Δ)Ω³`; the test direction `g = Ω·cut`
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {n : ℕ} [NeZero n] {a : ℝ}

lemma smc_len_e (hn : 12 ≤ n) (y : norm_Site 4 n) (i : Fin 4) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : cov_len (y + Pi.single i (σ : ZMod n) - y) ≤ 1 := by
  rw [add_sub_cancel_left]
  have h := smc_vma (n := n) σ
  unfold cov_len
  rw [sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp only [Pi.single_eq_same]
  refine h.trans ?_
  rcases hσ with rfl | rfl <;> simp

/-- `|r(y ± e) - r(y)| ≤ a`. -/
lemma smc_r_e (a0 : 0 < a) (hn : 12 ≤ n) (y : norm_Site 4 n) (i : Fin 4) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : |smc_r a (y + Pi.single i (σ : ZMod n)) - smc_r a y| ≤ a := by
  have d : smc_d a y (y + Pi.single i (σ : ZMod n)) ≤ a := by
    unfold smc_d
    have : (cov_len (y + Pi.single i (σ : ZMod n) - y) : ℝ) ≤ 1 := by exact_mod_cast smc_len_e hn y i σ hσ
    nlinarith
  have h1 := smc_r_tri a0 y (y + Pi.single i (σ : ZMod n))
  have h2 := smc_r_tri' a0 y (y + Pi.single i (σ : ZMod n))
  rw [abs_le]; constructor <;> linarith

lemma smc_O_dif {r r' : ℝ} (r0 : 0 ≤ r) (r0' : 0 ≤ r') (a0 : 0 < a) (a1 : a ≤ 1 / 4) (h : |r' - r| ≤ a) :
    |2 / (1 + r' ^ 2) - 2 / (1 + r ^ 2)| ≤ 2 * a * (2 / (1 + r ^ 2)) ∧ ∀ ρ, 1 ≤ ρ → ρ ≤ r → |2 / (1 + r' ^ 2) - 2 / (1 + r ^ 2)| ≤ 12 * (a / ρ) * (2 / (1 + r ^ 2)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have p : 0 < 1 + r ^ 2 := by positivity
  have p' : 0 < 1 + r' ^ 2 := by positivity
  have e : 2 / (1 + r' ^ 2) - 2 / (1 + r ^ 2) = -((r' - r) * ((r + r') / (1 + r' ^ 2))) * (2 / (1 + r ^ 2)) := by field_simp; ring
  have q : 0 ≤ (r + r') / (1 + r' ^ 2) := by positivity
  have o : 0 < 2 / (1 + r ^ 2) := by positivity
  rw [e, abs_mul, abs_neg, abs_mul, abs_of_nonneg q, abs_of_pos o]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ o.le
    have : (r + r') / (1 + r' ^ 2) ≤ 2 := by rw [div_le_iff₀ p']; nlinarith [sq_nonneg (r' - 1 / 2)]
    nlinarith [mul_le_mul h this q a0.le]
  · intro ρ ρ1 hρ
    refine mul_le_mul_of_nonneg_right ?_ o.le
    have r2 : r / 2 ≤ r' := by linarith
    have : (r + r') / (1 + r' ^ 2) ≤ 12 / ρ := by
      rw [div_le_div_iff₀ p' (by linarith)]
      have : (r + r') * ρ ≤ 3 * r' * (2 * r') := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith
    calc _ ≤ a * (12 / ρ) := mul_le_mul h this q a0.le
      _ = _ := by ring

/-- First differences of `Ω`. -/
lemma smc_O_e (a0 : 0 < a) (a1 : a ≤ 1 / 4) (hn : 12 ≤ n) (y : norm_Site 4 n) (i : Fin 4) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    |smc_O a (y + Pi.single i (σ : ZMod n)) - smc_O a y| ≤ 2 * a * smc_O a y ∧ ∀ ρ, 1 ≤ ρ → ρ ≤ smc_r a y → |smc_O a (y + Pi.single i (σ : ZMod n)) - smc_O a y| ≤ 12 * (a / ρ) * smc_O a y := by
  simp only [smc_O_eq]
  exact smc_O_dif (smc_r_nn y) (smc_r_nn _) a0 a1 (smc_r_e a0 hn y i σ hσ)

lemma smc_O_p (y : norm_Site 4 n) (i : Fin 4) (f : norm_Site 4 n → ℝ) : f (y + Pi.single i 1) = f (y + Pi.single i ((1 : ℤ) : ZMod n)) ∧ f (y - Pi.single i 1) = f (y + Pi.single i ((-1 : ℤ) : ZMod n)) := by
  constructor
  · simp
  · congr 1; rw [sub_eq_add_neg]; congr 1; rw [Int.cast_neg, Int.cast_one, Pi.single_neg]

/-- Second differences of `Ω` away from the faces of the torus. -/
lemma smc_O_lap (a0 : 0 < a) (a1 : a ≤ 1 / 4) (hn : 12 ≤ n) (y : norm_Site 4 n) (hy : 8 * smc_r a y ≤ a * n) :
    (∀ i, smc_r a (y + Pi.single i 1) ^ 2 = smc_r a y ^ 2 + 2 * a * smc_t a y i + a ^ 2 ∧ smc_r a (y - Pi.single i 1) ^ 2 = smc_r a y ^ 2 - 2 * a * smc_t a y i + a ^ 2) ∧
    |∑ i, (2 * smc_O a y - smc_O a (y + Pi.single i 1) - smc_O a (y - Pi.single i 1)) - 2 * a ^ 2 * smc_O a y ^ 3| ≤ 80 * a ^ 4 * smc_O a y := by
  have n0 : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have r0 := smc_r_nn (a := a) y
  have key : ∀ i (σ : ℤ), σ = 1 ∨ σ = -1 → smc_r a (y + Pi.single i (σ : ZMod n)) ^ 2 = smc_r a y ^ 2 + 2 * a * (σ * smc_t a y i) + a ^ 2 := fun i σ hσ => by
    rcases smc_nbr a0 hn y i σ hσ with h | ⟨_, h⟩
    · exact h
    · exfalso
      have h1 := (abs_le.1 (smc_r_e a0 hn y i σ hσ)).2
      have h2 : smc_r a (y + Pi.single i (σ : ZMod n)) < a * n / 4 := by nlinarith
      have h3 := pow_lt_pow_left₀ h2 (smc_r_nn _) (two_ne_zero)
      nlinarith
  have k2 : ∀ i, smc_r a (y + Pi.single i 1) ^ 2 = smc_r a y ^ 2 + 2 * a * smc_t a y i + a ^ 2 ∧ smc_r a (y - Pi.single i 1) ^ 2 = smc_r a y ^ 2 - 2 * a * smc_t a y i + a ^ 2 := fun i => by
    rw [(smc_O_p y i (fun z => smc_r a z)).1, (smc_O_p y i (fun z => smc_r a z)).2, key i 1 (Or.inl rfl), key i (-1) (Or.inr rfl)]
    constructor <;> push_cast <;> ring
  refine ⟨k2, ?_⟩
  have lo := smc_lap_lo (smc_r2 (a := a) y) a0 a1
  have up := smc_lap_up (smc_r2 (a := a) y) a0 a1
  have o := smc_O_pos (a := a) y
  have o2 := smc_O_le (a := a) y
  have e : ∀ i, 2 * smc_O a y - smc_O a (y + Pi.single i 1) - smc_O a (y - Pi.single i 1) = 2 * (2 / (1 + smc_r a y ^ 2)) - 2 / (1 + (smc_r a y ^ 2 + 2 * a * smc_t a y i + a ^ 2)) - 2 / (1 + (smc_r a y ^ 2 - 2 * a * smc_t a y i + a ^ 2)) := fun i => by
    simp only [smc_O_eq]; rw [(k2 i).1, (k2 i).2]
  simp only [e]
  rw [← smc_O_eq] at *
  have o3 : smc_O a y ^ 3 ≤ 4 * smc_O a y := by nlinarith [mul_pos o o]
  have a4 : a ^ 4 * smc_O a y ^ 3 ≤ a ^ 4 * (4 * smc_O a y) := by gcongr
  have a4' : 0 ≤ a ^ 4 * smc_O a y ^ 3 := by positivity
  rw [abs_le]; constructor <;> nlinarith

/-- `(n⁻² - Δ)Ω³`. -/
lemma smc_H_O3 (a0 : 0 < a) (a1 : a ≤ 1 / 4) (hn : 12 ≤ n) (y : norm_Site 4 n) (hy : 8 * smc_r a y ≤ a * n) (hP : 1 ≤ a * n) : |smc_H (fun z => smc_O a z ^ 3) y| ≤ 500 * a ^ 2 * smc_O a y ^ 3 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨_, h2⟩ := smc_O_lap a0 a1 hn y hy
  have o := smc_O_pos (a := a) y
  have o2 := smc_O_le (a := a) y
  set o' := smc_O a y with ho
  have e : ∀ i, 2 * o' ^ 3 - smc_O a (y + Pi.single i 1) ^ 3 - smc_O a (y - Pi.single i 1) ^ 3 = 3 * o' ^ 2 * (2 * o' - smc_O a (y + Pi.single i 1) - smc_O a (y - Pi.single i 1))
      - (3 * o' * ((smc_O a (y + Pi.single i 1) - o') ^ 2 + (smc_O a (y - Pi.single i 1) - o') ^ 2) + ((smc_O a (y + Pi.single i 1) - o') ^ 3 + (smc_O a (y - Pi.single i 1) - o') ^ 3)) := fun i => by ring
  have b : ∀ i, |3 * o' * ((smc_O a (y + Pi.single i 1) - o') ^ 2 + (smc_O a (y - Pi.single i 1) - o') ^ 2) + ((smc_O a (y + Pi.single i 1) - o') ^ 3 + (smc_O a (y - Pi.single i 1) - o') ^ 3)| ≤ 28 * a ^ 2 * o' ^ 3 := fun i => by
    have h1 := (smc_O_e a0 a1 hn y i 1 (Or.inl rfl)).1
    have h3 := (smc_O_e a0 a1 hn y i (-1) (Or.inr rfl)).1
    rw [← (smc_O_p y i (smc_O a)).1] at h1
    rw [← (smc_O_p y i (smc_O a)).2] at h3
    set d := smc_O a (y + Pi.single i 1) - o'
    set d' := smc_O a (y - Pi.single i 1) - o'
    have sq : ∀ d : ℝ, |d| ≤ 2 * a * o' → d ^ 2 ≤ 4 * a ^ 2 * o' ^ 2 ∧ |d ^ 3| ≤ 2 * a ^ 2 * o' ^ 3 := fun d h => by
      have h2 : d ^ 2 ≤ (2 * a * o') ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      refine ⟨by nlinarith, ?_⟩
      rw [abs_pow]
      calc |d| ^ 3 ≤ (2 * a * o') ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h 3
        _ = 8 * a * (a ^ 2 * o' ^ 3) := by ring
        _ ≤ 2 * (a ^ 2 * o' ^ 3) := by gcongr; linarith
        _ = _ := by ring
    obtain ⟨a1', a2⟩ := sq d h1
    obtain ⟨b1, b2⟩ := sq d' h3
    refine (abs_add_le _ _).trans ?_
    have : |3 * o' * (d ^ 2 + d' ^ 2)| ≤ 24 * a ^ 2 * o' ^ 3 := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ 3 * o' * (4 * a ^ 2 * o' ^ 2 + 4 * a ^ 2 * o' ^ 2) := by gcongr
        _ = _ := by ring
    have := (abs_add_le (d ^ 3) (d' ^ 3)).trans (add_le_add a2 b2)
    linarith
  unfold smc_H
  rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, ← mul_sum]
  set S := ∑ i, (2 * o' - smc_O a (y + Pi.single i 1) - smc_O a (y - Pi.single i 1)) with hS
  have bS := (abs_sum_le_sum_abs (fun i => 3 * o' * ((smc_O a (y + Pi.single i 1) - o') ^ 2 + (smc_O a (y - Pi.single i 1) - o') ^ 2) + ((smc_O a (y + Pi.single i 1) - o') ^ 3 + (smc_O a (y - Pi.single i 1) - o') ^ 3)) univ).trans (sum_le_sum fun i _ => b i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at bS
  have mm : ((n : ℝ) ^ 2)⁻¹ ≤ a ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) ≤ (a * n) ^ 2 := one_le_pow₀ hP
      _ = _ := by ring
  have m0 : 0 < ((n : ℝ) ^ 2)⁻¹ := by positivity
  have t1 : |((n : ℝ) ^ 2)⁻¹ * o' ^ 3| ≤ a ^ 2 * o' ^ 3 := by rw [abs_of_nonneg (by positivity)]; gcongr
  have t2 : |3 * o' ^ 2 * S| ≤ 3 * o' ^ 2 * (13 * a ^ 2 * o') := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * o' ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 := (abs_sub_abs_le_abs_sub _ _).trans h2
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * a ^ 2 * o' ^ 3)] at h4
    have o3 : 2 * a ^ 2 * o' ^ 3 ≤ 8 * a ^ 2 * o' := by have : o' ^ 3 ≤ 4 * o' := by nlinarith [mul_pos o o]
                                                        nlinarith [sq_nonneg a]
    have a4 : 80 * a ^ 4 * o' ≤ 5 * a ^ 2 * o' := by
      have : a ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg a) (mul_nonneg (sub_nonneg.2 this) o.le)]
    linarith
  refine (abs_add_le _ _).trans ((add_le_add t1 ((abs_sub _ _).trans (add_le_add t2 bS))).trans ?_)
  have : 0 ≤ a ^ 2 * o' ^ 3 := by positivity
  nlinarith

/-- The test direction. -/
noncomputable def smc_gA (a ρ : ℝ) (y : norm_Site 4 n) : ℝ := smc_cut a ρ y * smc_O a y
lemma smc_cut01 (ρ : ℝ) (y : norm_Site 4 n) : 0 ≤ smc_cut a ρ y ∧ smc_cut a ρ y ≤ 1 := smc_ζ01 _
lemma smc_gA0 (ρ : ℝ) (y : norm_Site 4 n) : 0 ≤ smc_gA a ρ y ∧ smc_gA a ρ y ≤ smc_O a y :=
  ⟨mul_nonneg (smc_cut01 ρ y).1 (smc_O_pos y).le, mul_le_of_le_one_left (smc_O_pos y).le (smc_cut01 ρ y).2⟩
lemma smc_cut_1 {ρ : ℝ} (ρ0 : 0 < ρ) {y : norm_Site 4 n} (h : smc_r a y ≤ 2 * ρ) : smc_cut a ρ y = 1 := smc_ζ1 (by
  rw [div_le_iff₀ (by positivity)]; nlinarith [smc_r_nn (a := a) y])
lemma smc_cut_0 {ρ : ℝ} (ρ0 : 0 < ρ) {y : norm_Site 4 n} (h : 3 * ρ ≤ smc_r a y) : smc_cut a ρ y = 0 := smc_ζ0 (by
  rw [le_div_iff₀ (by positivity)]; nlinarith)

/-- **`(n⁻² - Δ) g = 2 a² Ω³ cut + O(a²(a² + ρ⁻²)) Ω`**, zero for `|y| > 4ρ`. -/
theorem smc_H_gA : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (a ρ : ℝ), 0 < a → a ≤ 1 / 4 → 1 ≤ ρ → 32 * ρ ≤ a * n → ∀ y : norm_Site 4 n,
    (4 * ρ < smc_r a y → smc_H (smc_gA a ρ) y = 0) ∧ (smc_r a y ≤ 4 * ρ → |smc_H (smc_gA a ρ) y - 2 * a ^ 2 * (smc_cut a ρ y * smc_O a y ^ 3)| ≤ C * (a ^ 2 * (a ^ 2 + (ρ ^ 2)⁻¹)) * smc_O a y) := by
  obtain ⟨C, C0, h⟩ := smc_comm
  refine ⟨13 * C + 81, by positivity, fun n _ a ρ a0 a1 ρ1 hP y => ?_⟩
  have ρ0 : 0 < ρ := by linarith
  have hn' : (12 : ℝ) ≤ n := by by_contra h; nlinarith
  have hn : 12 ≤ n := by exact_mod_cast hn'
  obtain ⟨c1, c2⟩ := h n a ρ a0 ρ0 (by linarith) (by linarith) (smc_O a) y
  have o := smc_O_pos (a := a) y
  constructor
  · intro hy
    have := c1 (Or.inr hy.le)
    refine this.trans ?_
    rw [smc_cut_0 ρ0 (by linarith), zero_mul]
  intro hy
  obtain ⟨_, h2⟩ := smc_O_lap a0 a1 hn y (by linarith)
  have com : |smc_H (smc_gA a ρ) y - smc_cut a ρ y * smc_H (smc_O a) y| ≤ 13 * C * (a ^ 2 * (ρ ^ 2)⁻¹) * smc_O a y := by
    by_cases h3 : smc_r a y ≤ 3 / 2 * ρ
    · have : smc_H (smc_gA a ρ) y = _ := c1 (Or.inl h3)
      rw [this, sub_self, abs_zero]; positivity
    · push Not at h3
      have := c2 (smc_O a y) (12 * (a / ρ) * smc_O a y) (abs_of_pos o).le (fun i σ hσ => (smc_O_e a0 a1 hn y i σ hσ).2 ρ ρ1 (by linarith)) hy
      refine le_trans this (le_of_eq ?_)
      field_simp; ring
  obtain ⟨u0, u1⟩ := smc_cut01 (a := a) ρ y
  have n0 : (0 : ℝ) < n := by linarith
  have mm : ((n : ℝ) ^ 2)⁻¹ ≤ a ^ 2 * (ρ ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc ρ ^ 2 ≤ (a * n) ^ 2 := pow_le_pow_left₀ ρ0.le (by linarith) 2
      _ = _ := by ring
  have t : |smc_cut a ρ y * smc_H (smc_O a) y - 2 * a ^ 2 * (smc_cut a ρ y * smc_O a y ^ 3)| ≤ 80 * a ^ 4 * smc_O a y + a ^ 2 * (ρ ^ 2)⁻¹ * smc_O a y := by
    have e : smc_cut a ρ y * smc_H (smc_O a) y - 2 * a ^ 2 * (smc_cut a ρ y * smc_O a y ^ 3) =
        smc_cut a ρ y * (((n : ℝ) ^ 2)⁻¹ * smc_O a y + (∑ i, (2 * smc_O a y - smc_O a (y + Pi.single i 1) - smc_O a (y - Pi.single i 1)) - 2 * a ^ 2 * smc_O a y ^ 3)) := by unfold smc_H; ring
    rw [e, abs_mul, abs_of_nonneg u0]
    refine (mul_le_of_le_one_left (abs_nonneg _) u1).trans ((abs_add_le _ _).trans ?_)
    rw [abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹ * smc_O a y), add_comm]
    exact add_le_add h2 (mul_le_mul_of_nonneg_right mm o.le)
  have e := abs_sub_le (smc_H (smc_gA a ρ) y) (smc_cut a ρ y * smc_H (smc_O a) y) (2 * a ^ 2 * (smc_cut a ρ y * smc_O a y ^ 3))
  refine e.trans ((add_le_add com t).trans ?_)
  have p1 : 0 ≤ C * (a ^ 2 * a ^ 2) * smc_O a y := by positivity
  have p2 : 0 ≤ a ^ 2 * (ρ ^ 2)⁻¹ * smc_O a y := by positivity
  have p3 : 0 ≤ a ^ 4 * smc_O a y := by positivity
  nlinarith
end Rg
