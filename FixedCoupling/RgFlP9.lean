import FixedCoupling.RgFlP8
/-! # Package PROD, part 9: the product, for the recursion of the numbers -/
open Finset
namespace Rg

theorem flP_sum {C0 : ℝ} (hC : 1 ≤ C0) {n0 J : ℕ} {g h : ℕ → ℝ} (g0 : ∀ j ≤ J, 0 < g j) (ga : ∀ j ≤ J, g j ≤ g 0) (g1 : g 0 ≤ 1) (h0 : ∀ j ≤ J, 0 ≤ h j)
    (h1 : h 0 ≤ g 0 / 2) (hs : ∀ j, j + n0 < J → g j ^ 2 ≤ 2 * C0 * (h j - h (j + 1))) : ∀ j ≤ J, ∑ l ∈ range j, g l ^ 2 ≤ (C0 + n0) * g 0 := by
  have p := g0 0 (Nat.zero_le _)
  have a : ∀ j ≤ J - n0, ∑ l ∈ range j, g l ^ 2 ≤ 2 * C0 * (h 0 - h j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih => intro hj; rw [sum_range_succ]; linarith [ih (by omega), hs j (by omega)]
  have a' : ∀ j ≤ J - n0, ∑ l ∈ range j, g l ^ 2 ≤ C0 * g 0 := fun j hj => (a j hj).trans (by nlinarith [h0 j (by omega)])
  have b : ∀ k, J - n0 + k ≤ J → ∑ l ∈ range (J - n0 + k), g l ^ 2 ≤ C0 * g 0 + k * g 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using a' _ le_rfl
    | succ k ih =>
      intro hk
      rw [← add_assoc, sum_range_succ]
      have q := g0 (J - n0 + k) (by omega)
      have q' := ga (J - n0 + k) (by omega)
      have : g (J - n0 + k) ^ 2 ≤ g 0 := by nlinarith
      push_cast; linarith [ih (by omega)]
  intro j hj
  rcases le_total j (J - n0) with h | h
  · have : 0 ≤ (n0 : ℝ) * g 0 := by positivity
    linarith [a' j h]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (b k hj).trans ?_
    have : (k : ℝ) ≤ n0 := by exact_mod_cast (by omega : k ≤ n0)
    nlinarith

theorem flP_cub {C0 K g a4 m κ h' : ℝ} (hC : 1 ≤ C0) (hg : 0 < g) (hg1 : g ≤ 1) (h4 : |a4| ≤ 5 / 16 * g) (hm : |m| ≤ C0 ^ 2 * g) (hm' : |8 * m| ≤ 1 / 4)
    (hκ : |κ| ≤ C0) (hs : |h' - a4 * (1 + 8 * m) + 36 * a4 ^ 2 * κ| ≤ K * g ^ 3) :
    |(1 - 12 * a4 * κ) ^ 3 * (a4 * (1 + 8 * m)) - h'| ≤ (K + 100 * C0 ^ 3) * g ^ 3 := by
  have c0 : 0 < C0 := by linarith
  have e : (1 - 12 * a4 * κ) ^ 3 * (a4 * (1 + 8 * m)) - h' = -(h' - a4 * (1 + 8 * m) + 36 * a4 ^ 2 * κ) + (-(288 * (a4 ^ 2 * κ * m)) +
      432 * (a4 ^ 3 * κ ^ 2 * (1 + 8 * m)) + -(1728 * (a4 ^ 4 * κ ^ 3 * (1 + 8 * m)))) := by ring
  have h8 : |1 + 8 * m| ≤ 5 / 4 := by have := abs_le.1 hm'; rw [abs_le]; constructor <;> linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have t1 : |-(288 * (a4 ^ 2 * κ * m))| ≤ 288 * ((5 / 16 * g) ^ 2 * C0 * (C0 ^ 2 * g)) := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 288)]; gcongr
  have t2 : |432 * (a4 ^ 3 * κ ^ 2 * (1 + 8 * m))| ≤ 432 * ((5 / 16 * g) ^ 3 * C0 ^ 2 * (5 / 4)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 432)]; gcongr
  have t3 : |-(1728 * (a4 ^ 4 * κ ^ 3 * (1 + 8 * m)))| ≤ 1728 * ((5 / 16 * g) ^ 4 * C0 ^ 3 * (5 / 4)) := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 1728)]; gcongr
  have g3 : 0 < g ^ 3 := by positivity
  have c3 : C0 ^ 2 ≤ C0 ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have g4 : g ^ 4 ≤ g ^ 3 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
  have u2 : g ^ 3 * C0 ^ 2 ≤ g ^ 3 * C0 ^ 3 := by gcongr
  have u3 : g ^ 4 * C0 ^ 3 ≤ g ^ 3 * C0 ^ 3 := by gcongr
  have u4 : 0 < g ^ 3 * C0 ^ 3 := by positivity
  have s := (abs_add_le (-(288 * (a4 ^ 2 * κ * m)) + 432 * (a4 ^ 3 * κ ^ 2 * (1 + 8 * m))) (-(1728 * (a4 ^ 4 * κ ^ 3 * (1 + 8 * m))))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have v1 : 288 * ((5 / 16 * g) ^ 2 * C0 * (C0 ^ 2 * g)) = 225 / 8 * (g ^ 3 * C0 ^ 3) := by ring
  have v2 : 432 * ((5 / 16 * g) ^ 3 * C0 ^ 2 * (5 / 4)) ≤ 17 * (g ^ 3 * C0 ^ 2) := by
    have : 0 < g ^ 3 * C0 ^ 2 := by positivity
    calc _ = 432 * (5 / 16) ^ 3 * (5 / 4) * (g ^ 3 * C0 ^ 2) := by ring
      _ ≤ _ := by gcongr; norm_num
  have v3 : 1728 * ((5 / 16 * g) ^ 4 * C0 ^ 3 * (5 / 4)) ≤ 21 * (g ^ 4 * C0 ^ 3) := by
    have : 0 < g ^ 4 * C0 ^ 3 := by positivity
    calc _ = 1728 * (5 / 16) ^ 4 * (5 / 4) * (g ^ 4 * C0 ^ 3) := by ring
      _ ≤ _ := by gcongr; norm_num
  linarith

theorem flP_rpow {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (h1 : 1 / 8 * r ≤ R ^ 3) (h2 : R ^ 3 ≤ 8 * r) :
    1 / 2 * r ^ (1 / 3 : ℝ) ≤ R ∧ R ≤ 2 * r ^ (1 / 3 : ℝ) := by
  have e : (r ^ (1 / 3 : ℝ)) ^ 3 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have p : 0 < r ^ (1 / 3 : ℝ) := by positivity
  constructor
  · refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hR.le ?_
    rw [mul_pow, e]; linarith
  · refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [mul_pow, e]; linarith

/-- From `q ≍ R` to `d`. -/
theorem flP_re {R ε : ℝ} {d q : ℂ} {x : ℂ} (hR : 0 < R) (hq : q = R * x) (hx : ‖x - 1 / 2‖ ≤ 1 / 4) (hd : ‖q - d‖ ≤ ε * ‖d‖) (hε : ε ≤ 1 / 12) :
    1 / 4 * R ≤ (2 * d).re ∧ (2 * d).re ≤ 2 * R := by
  have nx : ‖x‖ ≤ 3 / 4 := by
    have := norm_le_norm_add_norm_sub' x (1 / 2)
    have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have nq : ‖q‖ ≤ 3 / 4 * R := by rw [hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; nlinarith
  have nd0 := norm_nonneg d
  have nd : ‖d‖ ≤ R := by
    have := norm_le_norm_add_norm_sub q d
    nlinarith
  have k : ‖q - d‖ ≤ 1 / 12 * R := hd.trans (by nlinarith)
  have k1 := abs_le.1 ((Complex.abs_re_le_norm _).trans k)
  have k2 := abs_le.1 ((Complex.abs_re_le_norm _).trans hx)
  have e1 : q.re = R * x.re := by rw [hq]; simp
  have e2 : (x - 1 / 2).re = x.re - 1 / 2 := by simp
  rw [e2] at k2
  rw [Complex.sub_re, e1] at k1
  have e3 : (2 * d).re = 2 * d.re := by simp
  rw [e3]
  constructor <;> nlinarith [k1.1, k1.2, k2.1, k2.2]
end Rg
