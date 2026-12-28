import FixedCoupling.RgSmcA9

/-!
# Prop. S, part 10: the contraction
`k_s = c_s - ΩΩ'/(8π²)`: `∑_{y ∈ B} |k_s(z,y)| Ω(y)³ ≤ (3/10) Ω(z)`; the exact value of the bound is `13/45`. From `|c-e| ≤ (17/15) c - (5/3) e + (5/6) e²/c`.
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

noncomputable def smc_ee {n : ℕ} [NeZero n] (a : ℝ) (y z : norm_Site 4 n) : ℝ := smc_O a y * smc_O a z / (8 * Real.pi ^ 2)
noncomputable def smc_k {n : ℕ} [NeZero n] (s a : ℝ) (y z : norm_Site 4 n) : ℝ := smc_cs s a y z - smc_ee a y z

lemma smc_abs {c e : ℝ} (hc : 0 < c) : |c - e| ≤ 17 / 15 * c - 5 / 3 * e + 5 / 6 * (e ^ 2 * c⁻¹) := by
  have h : 17 / 15 * c - 5 / 3 * e + 5 / 6 * (e ^ 2 * c⁻¹) = c * (17 / 15 - 5 / 3 * (e / c) + 5 / 6 * (e / c) ^ 2) := by field_simp
  have h2 : |c - e| = c * |1 - e / c| := by
    rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc]; congr 1; field_simp
  rw [h, h2]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [abs_le]; constructor
  · nlinarith [sq_nonneg (1 - e / c + 3 / 5)]
  · nlinarith [sq_nonneg (1 - e / c - 3 / 5)]

/-- `1/c_s ≤ s² + 2K a² + (1001/999) 4π² |y-z|²`. -/
theorem smc_cinv : ∃ M, 1 ≤ M ∧ ∀ (n : ℕ) [NeZero n] (a s ρ : ℝ), 0 < a → a ≤ 1 → 0 < s → 1 ≤ ρ → 8 * ρ ≤ a * n → 14 ≤ n → M * ((1 + Real.log n) * ρ ^ 2) ≤ (a * n) ^ 2 →
    ∀ y ∈ smc_B n a ρ, ∀ z ∈ smc_B n a ρ, 0 < smc_cs s a z y ∧ (smc_cs s a z y)⁻¹ ≤ s ^ 2 + 2 * M * a ^ 2 + 1001 / 999 * (4 * Real.pi ^ 2) * (a ^ 2 * sq2 (smc_v (y - z))) := by
  obtain ⟨K, K0, h⟩ := smc_Clow (1 / 1000) (by norm_num)
  refine ⟨1 + K + 1000 * (K * (K + 200)), by nlinarith [mul_nonneg K0.le K0.le], fun n _ a s ρ a0 a1 s0 ρ1 hP n14 hM y hy z hz => ?_⟩
  have n0 : (14 : ℝ) ≤ n := by exact_mod_cast n14
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have l := h n n14 z y
  set E := sq2 (smc_v (y - z)) with hE
  have E0 : 0 ≤ E := sq2_nn _
  have pi0 := Real.pi_pos
  have pi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
  set A := (1 + 1 / 1000) * (4 * Real.pi ^ 2 * E) + K with hA
  have A0 : 0 < A := by positivity
  have E4 : a ^ 2 * E ≤ 4 * ρ ^ 2 := by
    rw [hE, smc_dE a0 hP hy hz]
    have ry := pow_le_pow_left₀ (smc_r_nn (a := a) y) (smc_memB.1 hy) 2
    have rz := pow_le_pow_left₀ (smc_r_nn (a := a) z) (smc_memB.1 hz) 2
    have : -(2 * ∑ i, smc_t a z i * smc_t a y i) ≤ smc_r a y ^ 2 + smc_r a z ^ 2 := by
      rw [← smc_r2, ← smc_r2, ← sum_add_distrib, mul_sum, ← sum_neg_distrib]
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (smc_t a y i + smc_t a z i)]
    linarith
  have P0 : 0 < a * n := by positivity
  have small : K * (1 + Real.log n) / (n : ℝ) ^ 2 * A ≤ 1 / 1000 := by
    have e : K * (1 + Real.log n) / (n : ℝ) ^ 2 * A = K * (1 + Real.log n) * (a ^ 2 * A) / (a * n) ^ 2 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have a2A : a ^ 2 * A ≤ (K + 200) * ρ ^ 2 := by
      have e2 : a ^ 2 * A = (1 + 1 / 1000) * (4 * Real.pi ^ 2 * (a ^ 2 * E)) + K * a ^ 2 := by rw [hA]; ring
      rw [e2]
      have q1 : 4 * Real.pi ^ 2 * (a ^ 2 * E) ≤ 4 * 10 * (4 * ρ ^ 2) := by gcongr
      have q2 : K * a ^ 2 ≤ K * ρ ^ 2 := by gcongr; linarith
      nlinarith [sq_nonneg ρ]
    have q3 : K * (1 + Real.log n) * (a ^ 2 * A) ≤ K * (1 + Real.log n) * ((K + 200) * ρ ^ 2) := by gcongr
    have q4 : 1000 * (K * (K + 200)) * ((1 + Real.log n) * ρ ^ 2) ≤ (1 + K + 1000 * (K * (K + 200))) * ((1 + Real.log n) * ρ ^ 2) := by
      gcongr; linarith
    nlinarith
  have low : 999 / 1000 * A⁻¹ ≤ smc_C n z y := by
    have : K * (1 + Real.log n) / (n : ℝ) ^ 2 ≤ 1 / 1000 * A⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ A0]; exact small
    linarith
  have Cp : 0 < smc_C n z y := lt_of_lt_of_le (by positivity) low
  have cp : 0 < smc_c a z y := div_pos Cp (by positivity)
  have ci : (smc_c a z y)⁻¹ ≤ 2 * K * a ^ 2 + 1001 / 999 * (4 * Real.pi ^ 2) * (a ^ 2 * E) := by
    have : (smc_C n z y)⁻¹ ≤ 1000 / 999 * A := by
      refine (inv_anti₀ (by positivity) low).trans (le_of_eq ?_)
      rw [mul_inv, inv_inv]; norm_num
    unfold smc_c
    rw [inv_div, div_eq_mul_inv]
    calc _ ≤ a ^ 2 * (1000 / 999 * A) := by gcongr
      _ = 1000 / 999 * (K * a ^ 2) + 1001 / 999 * (4 * Real.pi ^ 2) * (a ^ 2 * E) := by rw [hA]; ring
      _ ≤ _ := by have : 0 ≤ K * a ^ 2 := by positivity
                  linarith
  refine ⟨lt_min cp (by positivity), ?_⟩
  have M0 : K ≤ 1 + K + 1000 * (K * (K + 200)) := by nlinarith [mul_nonneg K0.le K0.le]
  have big : 2 * K * a ^ 2 ≤ 2 * (1 + K + 1000 * (K * (K + 200))) * a ^ 2 := by gcongr
  have E1 : 0 ≤ 1001 / 999 * (4 * Real.pi ^ 2) * (a ^ 2 * E) := by positivity
  unfold smc_cs
  rcases min_choice (smc_c a z y) (s ^ 2)⁻¹ with k | k <;> rw [k]
  · have := sq_nonneg s; linarith
  · rw [inv_inv]; have : 0 ≤ 2 * K * a ^ 2 := by positivity
    linarith

lemma smc_fin {O r p b S4 S5 T : ℝ} (o : 0 < O) (r0 : 0 ≤ r) (pi9 : 9 ≤ p) (b0 : 0 ≤ b) (b2 : b ≤ 1 / 1000) (Or : O * (1 + r) = 2) (u1 : -(1 / 1000) ≤ S4 - 8 * p / 3) (u2 : S4 - 8 * p / 3 ≤ 1 / 1000)
    (w1 : -(1 / 1000) ≤ S5 - 8 * p / 3) (w2 : S5 - 8 * p / 3 ≤ 1 / 1000) (T1 : T ≤ (1 / 2 + 1 / 1000) * O) :
    17 / 15 * T - 5 / 3 * (O / (8 * p) * S4) + 5 / 6 * (O ^ 2 / (64 * p ^ 2) * ((b + 1001 / 999 * (4 * p) * (r - 1)) * S5 + 1001 / 999 * (4 * p) * (2 * S4))) ≤ 3 / 10 * O := by
  have p0 : 0 < p := by linarith
  have o2 : O ≤ 2 := by nlinarith
  have br : 2 * S4 + (r - 1) * S5 ≤ (1 + r) * (8 * p / 3 + 3 / 1000) := by
    have h1 : (1 + r) * (S5 - 8 * p / 3) ≤ (1 + r) * (1 / 1000) := by gcongr
    nlinarith
  have S50 : 0 ≤ S5 := by linarith
  have i1 : O ^ 2 / (64 * p ^ 2) * ((b + 1001 / 999 * (4 * p) * (r - 1)) * S5 + 1001 / 999 * (4 * p) * (2 * S4)) ≤ O ^ 2 / (64 * p ^ 2) * (1 / 1000 * (8 * p / 3 + 1 / 1000) + 1001 / 999 * (4 * p) * ((1 + r) * (8 * p / 3 + 3 / 1000))) := by
    have e : (b + 1001 / 999 * (4 * p) * (r - 1)) * S5 + 1001 / 999 * (4 * p) * (2 * S4) = b * S5 + 1001 / 999 * (4 * p) * (2 * S4 + (r - 1) * S5) := by ring
    rw [e]
    have : b * S5 ≤ 1 / 1000 * (8 * p / 3 + 1 / 1000) := mul_le_mul b2 (by linarith) S50 (by norm_num)
    gcongr
  have i2 : O ^ 2 / (64 * p ^ 2) * (1001 / 999 * (4 * p) * ((1 + r) * (8 * p / 3 + 3 / 1000))) ≤ O * (3345 / 10000) := by
    have e : O ^ 2 / (64 * p ^ 2) * (1001 / 999 * (4 * p) * ((1 + r) * (8 * p / 3 + 3 / 1000))) = O * (O * (1 + r)) * (1001 / 999 * (1 / 6 + 3 / 1000 / (16 * p))) := by field_simp; ring
    rw [e, Or, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ o.le
    have : 3 / 1000 / (16 * p) ≤ 1 / 40000 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have i3 : O ^ 2 / (64 * p ^ 2) * (1 / 1000 * (8 * p / 3 + 1 / 1000)) ≤ O * (1 / 1000) := by
    have : 8 * p / 3 + 1 / 1000 ≤ 32 * p ^ 2 := by nlinarith
    calc _ ≤ O ^ 2 / (64 * p ^ 2) * (1 / 1000 * (32 * p ^ 2)) := by gcongr
      _ = O * O / 2000 := by field_simp; norm_num
      _ ≤ O * 2 / 2000 := by gcongr
      _ = _ := by ring
  have i4 : O * (1 / 3 - 1 / 72000) ≤ O / (8 * p) * S4 := by
    have h : 1 / 3 - 1 / 72000 ≤ S4 / (8 * p) := by rw [le_div_iff₀ (by positivity)]; linarith
    calc _ ≤ O * (S4 / (8 * p)) := by gcongr
      _ = _ := by ring
  have i5 : O ^ 2 / (64 * p ^ 2) * (1 / 1000 * (8 * p / 3 + 1 / 1000) + 1001 / 999 * (4 * p) * ((1 + r) * (8 * p / 3 + 3 / 1000))) ≤ O * (1 / 1000) + O * (3345 / 10000) := by rw [mul_add]; exact add_le_add i3 i2
  have i6 := i1.trans i5
  linarith


set_option maxHeartbeats 1600000 in
theorem smc_contr : ∃ M, 1 ≤ M ∧ ∀ (n : ℕ) [NeZero n] (a s ρ : ℝ), 0 < a → a ≤ s → s ≤ 1 → a ≤ 1 / 4 → 1 ≤ ρ → 8 * ρ ≤ a * n → M * ((1 + Real.log n) * ρ ^ 2) ≤ (a * n) ^ 2 → M * smc_η n a s ρ ≤ 1 →
    ∀ z ∈ smc_B n a ρ, a ^ 4 * ∑ y ∈ smc_B n a ρ, |smc_k s a z y| * smc_O a y ^ 3 ≤ 3 / 10 * smc_O a z := by
  obtain ⟨M1, M10, h1⟩ := smc_half
  obtain ⟨M2, M20, h2⟩ := smc_cinv
  obtain ⟨C4, C40, h4⟩ := smc_S45 (p := 4) (Or.inl rfl)
  obtain ⟨C5, C50, h5⟩ := smc_S45 (p := 5) (Or.inr rfl)
  refine ⟨M2 + 1000 * (M1 + C4 + C5 + 2 * M2 + 1), by linarith, fun n _ a s ρ a0 as s1 a4 ρ1 hP hM hη z hz => ?_⟩
  have s0 : 0 < s := lt_of_lt_of_le a0 as
  have P1 : 1 ≤ a * n := by linarith
  have n14 : 14 ≤ n := by
    have : (14 : ℝ) ≤ n := by have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
                              nlinarith
    exact_mod_cast this
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by have : (14 : ℝ) ≤ n := by exact_mod_cast n14
                                                  linarith)
  have ℓ1 := smc_lP_nn P1
  set θ := smc_η n a s ρ with hθ
  have η0 : a + s ^ 2 + (ρ ^ 2)⁻¹ ≤ θ := by
    rw [hθ]; unfold smc_η
    have x : 0 ≤ (ρ ^ 2)⁻¹ := by positivity
    have y : 0 ≤ ρ ^ 4 / (a * n) ^ 2 := by positivity
    nlinarith [mul_nonneg (by linarith : 0 ≤ smc_lP (a * n) - 1) x, mul_nonneg (by linarith : 0 ≤ smc_lP (a * n)) y]
  have ρ0 : 0 ≤ (ρ ^ 2)⁻¹ := by positivity
  have θ0 : 0 ≤ θ := le_trans (by positivity) η0
  have b1 : M1 * θ ≤ 1 / 1000 := by nlinarith [mul_nonneg C40 θ0, mul_nonneg C50 θ0, mul_nonneg (by linarith : 0 ≤ M2) θ0]
  have b4 : C4 * θ ≤ 1 / 1000 := by nlinarith [mul_nonneg M10.le θ0, mul_nonneg C50 θ0, mul_nonneg (by linarith : 0 ≤ M2) θ0]
  have b5 : C5 * θ ≤ 1 / 1000 := by nlinarith [mul_nonneg C40 θ0, mul_nonneg M10.le θ0, mul_nonneg (by linarith : 0 ≤ M2) θ0]
  have b2 : s ^ 2 + 2 * M2 * a ^ 2 ≤ 1 / 1000 := by
    have : a ^ 2 ≤ a := by nlinarith
    have : 2 * M2 * a ^ 2 ≤ 2 * M2 * θ := by gcongr; nlinarith [sq_nonneg s]
    nlinarith [mul_nonneg C40 θ0, mul_nonneg C50 θ0, mul_nonneg M10.le θ0, mul_nonneg (by linarith : 0 ≤ M2) θ0]
  have hM' : M2 * ((1 + Real.log n) * ρ ^ 2) ≤ (a * n) ^ 2 := by
    refine le_trans ?_ hM
    gcongr; linarith
  have H1 := h1 n a s ρ a0 as s1 a4 ρ1 hP z hz
  have H4 := (h4 n a ρ a0 (by linarith) ρ1 hP).trans ((mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) C40).trans b4)
  have H5 := (h5 n a ρ a0 (by linarith) ρ1 hP).trans ((mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) C50).trans b5)
  have H2 := fun y hy => h2 n a s ρ a0 (by linarith) s0 ρ1 hP n14 hM' y hy z hz
  set B := smc_B n a ρ with hB
  set O := smc_O a z with hO
  have o : 0 < O := smc_O_pos z
  have o2 : O ≤ 2 := smc_O_le z
  set S4 := a ^ 4 * ∑ y ∈ B, smc_O a y ^ 4 with hS4
  set S5 := a ^ 4 * ∑ y ∈ B, smc_O a y ^ 5 with hS5
  set T := a ^ 4 * ∑ y ∈ B, smc_cs s a z y * smc_O a y ^ 3 with hT
  have pi0 := Real.pi_pos
  have pi9 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  set p := Real.pi ^ 2 with hp
  set b := s ^ 2 + 2 * M2 * a ^ 2 with hb
  have b0 : 0 ≤ b := by positivity
  set r := smc_r a z ^ 2 with hr
  have Or : O * (1 + r) = 2 := by rw [hO, smc_O_eq]; field_simp; rfl
  -- pointwise
  have pt : ∀ y ∈ B, |smc_k s a z y| * smc_O a y ^ 3 ≤ 17 / 15 * (smc_cs s a z y * smc_O a y ^ 3) - 5 / 3 * (O / (8 * p) * smc_O a y ^ 4) +
      5 / 6 * (O ^ 2 / (64 * p ^ 2) * ((b + 1001 / 999 * (4 * p) * (r - 1)) * smc_O a y ^ 5 + 1001 / 999 * (4 * p) * (2 * smc_O a y ^ 4) - 1001 / 999 * (4 * p) * (2 * ∑ i, smc_t a z i * (smc_O a y ^ 5 * smc_t a y i)))) := fun y hy => by
    obtain ⟨c0, ci⟩ := H2 y hy
    have oy := smc_O_pos (a := a) y
    have e0 : smc_ee a z y = O * smc_O a y / (8 * p) := rfl
    have k := smc_abs (e := smc_ee a z y) c0
    have k2 : smc_ee a z y ^ 2 * (smc_cs s a z y)⁻¹ ≤ smc_ee a z y ^ 2 * (b + 1001 / 999 * (4 * p) * (a ^ 2 * sq2 (smc_v (y - z)))) := by gcongr
    have k3 : |smc_k s a z y| ≤ 17 / 15 * smc_cs s a z y - 5 / 3 * smc_ee a z y + 5 / 6 * (smc_ee a z y ^ 2 * (b + 1001 / 999 * (4 * p) * (a ^ 2 * sq2 (smc_v (y - z))))) := by
      unfold smc_k; linarith
    refine (mul_le_mul_of_nonneg_right k3 (pow_pos oy 3).le).trans (le_of_eq ?_)
    rw [smc_dE a0 hP hy hz, e0]
    have ey : smc_O a y ^ 5 * smc_r a y ^ 2 = 2 * smc_O a y ^ 4 - smc_O a y ^ 5 := by
      have : smc_O a y * (1 + smc_r a y ^ 2) = 2 := by rw [smc_O_eq]; field_simp
      linear_combination smc_O a y ^ 4 * this
    have es : ∑ i, smc_t a z i * (smc_O a y ^ 5 * smc_t a y i) = smc_O a y ^ 5 * ∑ i, smc_t a z i * smc_t a y i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [es]
    have e1 : (O * smc_O a y / (8 * p)) ^ 2 * smc_O a y ^ 3 = O ^ 2 / (64 * p ^ 2) * smc_O a y ^ 5 := by rw [div_pow]; ring
    linear_combination (5 / 6 * (b + 1001 / 999 * (4 * p) * (smc_r a y ^ 2 + r - 2 * ∑ i, smc_t a z i * smc_t a y i))) * e1 + (5 / 6 * (O ^ 2 / (64 * p ^ 2)) * (1001 / 999 * (4 * p))) * ey
  have odd : ∑ y ∈ B, ∑ i, smc_t a z i * (smc_O a y ^ 5 * smc_t a y i) = 0 := by
    rw [sum_comm]; refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum]
    have := smc_odd (n := n) (ρ := ρ) a0 hP (fun x => (2 / (1 + x ^ 2)) ^ 5) i
    simp only [← smc_O_eq] at this
    rw [this, mul_zero]
  have tot : a ^ 4 * ∑ y ∈ B, |smc_k s a z y| * smc_O a y ^ 3 ≤ 17 / 15 * T - 5 / 3 * (O / (8 * p) * S4) + 5 / 6 * (O ^ 2 / (64 * p ^ 2) * ((b + 1001 / 999 * (4 * p) * (r - 1)) * S5 + 1001 / 999 * (4 * p) * (2 * S4))) := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum pt) (by positivity)).trans (le_of_eq ?_)
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, odd]
    rw [hT, hS4, hS5]; ring
  refine tot.trans ?_
  have v : bx_vv = 8 * p / 3 := rfl
  rw [v] at H4 H5
  have r0 : 0 ≤ r := sq_nonneg _
  obtain ⟨u1, u2⟩ := abs_le.1 H4
  obtain ⟨w1, w2⟩ := abs_le.1 H5
  have T1 : T ≤ (1 / 2 + 1 / 1000) * O := by
    have := (abs_le.1 H1).2
    nlinarith [mul_le_mul_of_nonneg_right b1 o.le]
  exact smc_fin o r0 pi9 b0 b2 Or u1 u2 w1 w2 T1
end Rg
