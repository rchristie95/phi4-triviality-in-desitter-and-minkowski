import FixedCoupling.RgSmcA8

/-!
# Prop. S, part 9: the kernel `c = C/a²`, its truncation `c_s = min(c, s⁻²)`, and `∑_B Ω³ c_s = Ω/2 + small`
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
section
variable {n : ℕ} [NeZero n] {a s : ℝ}
noncomputable def smc_c (a : ℝ) (y z : norm_Site 4 n) : ℝ := smc_C n y z / a ^ 2
noncomputable def smc_cs (s a : ℝ) (y z : norm_Site 4 n) : ℝ := min (smc_c a y z) (s ^ 2)⁻¹
lemma smc_c_nn (y z : norm_Site 4 n) : 0 ≤ smc_c a y z := div_nonneg (smc_C_nn y z) (sq_nonneg a)
lemma smc_c_symm (y z : norm_Site 4 n) : smc_c a y z = smc_c a z y := by unfold smc_c; rw [smc_C_symm]
lemma smc_cs_nn (y z : norm_Site 4 n) : 0 ≤ smc_cs s a y z := le_min (smc_c_nn y z) (by positivity)
lemma smc_cs_symm (y z : norm_Site 4 n) : smc_cs s a y z = smc_cs s a z y := by unfold smc_cs; rw [smc_c_symm]
lemma smc_cs_le (y z : norm_Site 4 n) : smc_cs s a y z ≤ smc_c a y z := min_le_left _ _

theorem smc_c_le : ∃ K, 1 ≤ K ∧ ∀ (n : ℕ) [NeZero n] (a : ℝ), 0 < a → ∀ y z : norm_Site 4 n, smc_c a y z ≤ K * smc_e a a y z := by
  obtain ⟨K, K0, h⟩ := smc_C_le
  refine ⟨K + 1, by linarith, fun n _ a a0 y z => ?_⟩
  unfold smc_c smc_e smc_d
  have l0 : (0 : ℝ) ≤ cov_len (z - y) := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  refine (h n y z).trans ?_
  have : ((1 + (cov_len (z - y) : ℝ)) ^ 2)⁻¹ ≤ (a ^ 2 + (a * cov_len (z - y)) ^ 2)⁻¹ * a ^ 2 := by
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    have := sq_nonneg a
    nlinarith [mul_nonneg this l0]
  calc _ ≤ K * ((a ^ 2 + (a * cov_len (z - y)) ^ 2)⁻¹ * a ^ 2) := by gcongr
    _ ≤ (K + 1) * ((a ^ 2 + (a * cov_len (z - y)) ^ 2)⁻¹ * a ^ 2) := by gcongr; linarith
    _ = _ := by ring

/-- `c_s ≤ 2K e_s`. -/
lemma smc_cs_le_e {K : ℝ} (K1 : 1 ≤ K) (a0 : 0 < a) (s0 : 0 < s) {y z : norm_Site 4 n} (h : smc_c a y z ≤ K * smc_e a a y z) : smc_cs s a y z ≤ 2 * K * smc_e s a y z := by
  by_cases c : smc_d a y z ≤ s
  · refine (min_le_right _ _).trans ?_
    have := pow_le_pow_left₀ (smc_d_nn a0.le y z) c 2
    unfold smc_e
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg s]
  · refine (min_le_left _ _).trans (h.trans ?_)
    have := pow_le_pow_left₀ s0.le (not_le.1 c).le 2
    unfold smc_e
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg a, mul_nonneg (by linarith : 0 ≤ K) (sq_nonneg a)]

/-- `c - c_s` lives at distance `≤ √K s`. -/
lemma smc_cd {K : ℝ} (K1 : 1 ≤ K) (a0 : 0 < a) (s0 : 0 < s) {y z : norm_Site 4 n} (h : smc_c a y z ≤ K * smc_e a a y z) :
    0 ≤ smc_c a y z - smc_cs s a y z ∧ smc_c a y z - smc_cs s a y z ≤ if smc_d a y z ≤ K * s then K * smc_e a a y z else 0 := by
  refine ⟨sub_nonneg.2 (min_le_left _ _), ?_⟩
  split_ifs with c
  · linarith [smc_cs_nn (s := s) (a := a) y z]
  · have c := not_le.1 c
    have : smc_c a y z ≤ (s ^ 2)⁻¹ := by
      refine h.trans ?_
      unfold smc_e
      have := pow_le_pow_left₀ (by positivity) c.le 2
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg a, mul_nonneg (sub_nonneg.2 K1) (sq_nonneg s), mul_nonneg (mul_nonneg (sub_nonneg.2 K1) (by linarith : 0 ≤ K)) (sq_nonneg s)]
    unfold smc_cs; rw [min_eq_left this, sub_self]

/-- `∑ e_s Ω² ≤ C ℓ Ω`. -/
lemma smc_I3 (a0 : 0 < a) (s0 : 0 < s) (s1 : s ≤ 1) {D : Finset (norm_Site 4 n)} (z0 : (0 : norm_Site 4 n) ∈ D) {ℓ : ℝ} (hℓ : ∀ x ∈ D, a ^ 4 * ∑ z ∈ D, smc_e s a x z ^ 2 ≤ ℓ)
    {y : norm_Site 4 n} (hy : y ∈ D) : a ^ 4 * ∑ z ∈ D, smc_e s a y z * smc_O a z ^ 2 ≤ 1100 * ℓ * smc_O a y := by
  have h1 := smc_EO a0 s0 s1 z0 hℓ hy
  have h2 := smc_O2 a0 s0 s1 z0 hℓ
  have o := smc_O_pos (a := a) y
  have p : 0 ≤ ℓ := le_trans (by positivity) (hℓ 0 z0)
  calc _ ≤ a ^ 4 * ∑ z ∈ D, smc_O a y * (2 * (smc_e s a y z * smc_O a z) + smc_O a z ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
        have k := smc_Oe a0 s0 y z
        calc _ = (smc_O a z * smc_e s a y z) * smc_O a z := by ring
          _ ≤ smc_O a y * (2 * smc_e s a y z + smc_O a z) * smc_O a z := mul_le_mul_of_nonneg_right k (smc_O_pos z).le
          _ = _ := by ring
    _ = smc_O a y * (2 * (a ^ 4 * ∑ z ∈ D, smc_e s a y z * smc_O a z) + a ^ 4 * ∑ z ∈ D, smc_O a z ^ 2) := by rw [← mul_sum, sum_add_distrib, ← mul_sum]; ring
    _ ≤ smc_O a y * (2 * (32 * ℓ) + 1024 * ℓ) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg o.le p]

/-- The logarithm of the whole torus. -/
noncomputable def smc_lP (P : ℝ) : ℝ := 4000 * (1 + Real.log (4 * P))
lemma smc_lP_nn {P : ℝ} (hP : 1 ≤ P) : 1 ≤ smc_lP P := by
  unfold smc_lP; have := Real.log_nonneg (show 1 ≤ 4 * P by linarith); linarith
lemma smc_univ (a0 : 0 < a) (a1 : a ≤ 1) (hP : 1 ≤ a * n) (x : norm_Site 4 n) : a ^ 4 * ∑ z, smc_e 1 a x z ^ 2 ≤ smc_lP (a * n) := by
  have := smc_S1 a0 a1 (ρ := 2 * (a * n)) (by linarith) x univ fun y _ => by
    unfold smc_d; have := mul_le_mul_of_nonneg_left (smc_len_le (y - x)) a0.le; linarith
  refine this.trans (le_of_eq ?_)
  unfold smc_lP; congr 3; ring

/-- `a⁴ ∑ c Ω^p` over the whole torus, `p = 1, 2`. -/
lemma smc_cO {K : ℝ} (K1 : 1 ≤ K) (h : ∀ y z : norm_Site 4 n, smc_c a y z ≤ K * smc_e a a y z) (a0 : 0 < a) (a1 : a ≤ 1) (hP : 1 ≤ a * n) (z : norm_Site 4 n) :
    a ^ 4 * ∑ y, smc_c a z y * smc_O a y ^ 2 ≤ K * 10 ^ 14 * smc_lP (a * n) * smc_O a z ∧ a ^ 4 * ∑ y, smc_c a z y * smc_O a y ≤ K * 10 ^ 11 * smc_lP (a * n) := by
  have K0 : 0 ≤ K := by linarith
  have ℓ0 := smc_lP_nn hP
  have hn : ∀ x y : norm_Site 4 n, smc_d a x y ≤ 1 → smc_O a x ≤ 8 * smc_O a y := fun x y d => by
    refine (smc_O_harn a0 x y).trans (mul_le_mul_of_nonneg_right ?_ (smc_O_pos y).le)
    have := smc_d_nn a0.le x y; nlinarith
  have up : ∀ (φ : norm_Site 4 n → ℝ), (∀ y, 0 ≤ φ y) → a ^ 4 * ∑ y, smc_c a z y * φ y ≤ K * (a ^ 4 * ∑ y, smc_e a a z y * φ y) := fun φ h0 => by
    calc _ ≤ a ^ 4 * ∑ y, K * smc_e a a z y * φ y := by gcongr with y _; exacts [h0 y, h z y]
      _ = _ := by simp only [mul_assoc]; rw [← mul_sum]; ring
  have ℓ := smc_univ a0 a1 hP
  have oz := smc_O_pos (a := a) z
  constructor
  · refine (up _ fun y => sq_nonneg _).trans ?_
    have g := smc_SH a0 a1 hP (C₀ := 64) (h := fun y => smc_O a y ^ 2) (fun y => sq_nonneg _) (fun x y d => by
      calc _ ≤ (8 * smc_O a y) ^ 2 := pow_le_pow_left₀ (smc_O_pos x).le (hn x y d) 2
        _ = _ := by ring) z univ univ (subset_refl _) fun _ _ => mem_univ _
    have i := smc_I3 a0 one_pos le_rfl (mem_univ 0) (fun x _ => ℓ x) (mem_univ z)
    calc _ ≤ K * ((5000000 * 64 ^ 2 + 2) * (1100 * smc_lP (a * n) * smc_O a z)) := mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left i (by norm_num))) K0
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg K0 (by linarith : 0 ≤ smc_lP (a * n))) oz.le]
  · refine (up _ fun y => (smc_O_pos y).le).trans ?_
    have g := smc_SH a0 a1 hP (C₀ := 8) (h := smc_O a) (fun y => (smc_O_pos y).le) hn z univ univ (subset_refl _) fun _ _ => mem_univ _
    have i := smc_EO a0 one_pos le_rfl (mem_univ 0) (fun x _ => ℓ x) (mem_univ z)
    calc _ ≤ K * ((5000000 * 8 ^ 2 + 2) * (32 * smc_lP (a * n))) := mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left i (by norm_num))) K0
      _ ≤ _ := by nlinarith [mul_nonneg K0 (by linarith : 0 ≤ smc_lP (a * n))]
end

/-- The size of all errors. -/
noncomputable def smc_η (n : ℕ) (a s ρ : ℝ) : ℝ := a + s ^ 2 + smc_lP (a * n) * ((ρ ^ 2)⁻¹ + ρ ^ 4 / (a * n) ^ 2)

lemma smc_arith {K M1 T O Q ℓ R a s t1 t2 L : ℝ} (K0 : 0 ≤ K) (M10 : 0 ≤ M1) (aO : 0 ≤ a * O) (sO : 0 ≤ s ^ 2 * O) (RO : 0 ≤ ℓ * (R * O)) (QO : 0 ≤ ℓ * (Q * O)) (QO' : 0 ≤ Q * O) (Ql : Q * O ≤ ℓ * (Q * O))
    (a2O : a ^ 2 * O ≤ a * O / 4) (a2Q : a ^ 2 * (Q * O) ≤ Q * O) (a2T : a ^ 2 * T ≤ a * O / 2 + 9216 * (Q * O)) (hi : 2 * T ≤ O + 4608 * (Q * O) + 40 * a ^ 2 * (O + 4608 * (Q * O)))
    (lo : O ≤ (1 + 3 * a ^ 2) * (2 * T) + L) (lc : L ≤ K * 10 ^ 11 * ℓ * (Q * O)) (h1 : t1 ≤ 2 * R * (K * 10 ^ 14 * ℓ * O)) (h1' : 0 ≤ t1) (h2 : t2 ≤ M1 * s ^ 2 * O) (h2' : 0 ≤ t2) :
    |T - t1 - t2 - O / 2| ≤ (100000 + 3 * K * 10 ^ 14 + M1) * ((a * O) + (s ^ 2 * O) + ℓ * (R * O) + ℓ * (Q * O)) := by
  have k1 := mul_nonneg K0 aO; have k2 := mul_nonneg K0 sO; have k3 := mul_nonneg K0 RO; have k4 := mul_nonneg K0 QO
  have m1 := mul_nonneg M10 aO; have m2 := mul_nonneg M10 sO; have m3 := mul_nonneg M10 RO; have m4 := mul_nonneg M10 QO
  have e : (100000 + 3 * K * 10 ^ 14 + M1) * ((a * O) + (s ^ 2 * O) + ℓ * (R * O) + ℓ * (Q * O)) = 100000 * (a * O + s ^ 2 * O + ℓ * (R * O) + ℓ * (Q * O)) +
    3 * 10 ^ 14 * (K * (a * O) + K * (s ^ 2 * O) + K * (ℓ * (R * O)) + K * (ℓ * (Q * O))) + (M1 * (a * O) + M1 * (s ^ 2 * O) + M1 * (ℓ * (R * O)) + M1 * (ℓ * (Q * O))) := by ring
  have e1 : 2 * R * (K * 10 ^ 14 * ℓ * O) = 2 * 10 ^ 14 * (K * (ℓ * (R * O))) := by ring
  have e2 : M1 * s ^ 2 * O = M1 * (s ^ 2 * O) := by ring
  have e3 : K * 10 ^ 11 * ℓ * (Q * O) = 10 ^ 11 * (K * (ℓ * (Q * O))) := by ring
  have e4 : 40 * a ^ 2 * (O + 4608 * (Q * O)) = 40 * (a ^ 2 * O) + 40 * 4608 * (a ^ 2 * (Q * O)) := by ring
  have e5 : (1 + 3 * a ^ 2) * (2 * T) = 2 * T + 6 * (a ^ 2 * T) := by ring
  rw [e4] at hi; rw [e5] at lo; rw [e1] at h1; rw [e2] at h2; rw [e3] at lc; rw [e]
  generalize K * (a * O) = x1 at *; generalize K * (s ^ 2 * O) = x2 at *; generalize K * (ℓ * (R * O)) = x3 at *; generalize K * (ℓ * (Q * O)) = x4 at *
  generalize M1 * (a * O) = y1 at *; generalize M1 * (s ^ 2 * O) = y2 at *; generalize M1 * (ℓ * (R * O)) = y3 at *; generalize M1 * (ℓ * (Q * O)) = y4 at *
  generalize a ^ 2 * O = z1 at *; generalize a ^ 2 * (Q * O) = z2 at *; generalize a ^ 2 * T = z3 at *; generalize ℓ * (R * O) = z4 at *; generalize ℓ * (Q * O) = z5 at *
  generalize a * O = z6 at *; generalize s ^ 2 * O = z7 at *; generalize Q * O = z8 at *
  rw [abs_le]
  constructor <;> linarith

/-- `∑_{y ∈ B}
 Ω(y)³ c_s(z,y) = Ω(z)/2 + small`. -/
theorem smc_half : ∃ M, 0 < M ∧ ∀ (n : ℕ) [NeZero n] (a s ρ : ℝ), 0 < a → a ≤ s → s ≤ 1 → a ≤ 1 / 4 → 1 ≤ ρ → 8 * ρ ≤ a * n → ∀ z ∈ smc_B n a ρ,
    |a ^ 4 * ∑ y ∈ smc_B n a ρ, smc_cs s a z y * smc_O a y ^ 3 - smc_O a z / 2| ≤ M * smc_η n a s ρ * smc_O a z := by
  classical
  obtain ⟨K, K1, hc⟩ := smc_c_le
  have K0 : 0 < K := by linarith
  set M1 := 4 * K ^ 3 * 8000 * (8 * (1 + K) ^ 6) with hM1
  refine ⟨100000 + 3 * K * 10 ^ 14 + M1, by positivity, fun n _ a s ρ a0 as s1 a4 ρ1 hP z hz => ?_⟩
  have hc := hc n a a0
  have s0 : 0 < s := lt_of_lt_of_le a0 as
  have P1 : 1 ≤ a * n := by linarith
  have P0 : 0 < a * n := by linarith
  have n12 : 12 ≤ n := by
    have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have : (12 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have ℓ1 := smc_lP_nn P1
  set ℓ := smc_lP (a * n) with hℓ
  have o := smc_O_pos (a := a) z
  have rz := smc_memB.1 hz
  have oρ : 1 ≤ ρ ^ 2 * smc_O a z := by
    rw [smc_O_eq, mul_div_assoc', le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (smc_r_nn (a := a) z) rz 2
    nlinarith
  obtain ⟨c2, c1⟩ := smc_cO K1 hc a0 (by linarith) P1 z
  set T := a ^ 4 * ∑ y, smc_c a z y * smc_O a y ^ 3 with hT
  have eT : a ^ 2 * ∑ y, smc_C n z y * (2 * smc_O a y ^ 3) = 2 * T := by
    rw [hT, mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun y _ => ?_
    unfold smc_c; field_simp
  have up := smc_COup a0 a4 n12 z
  have lo := smc_COlo a0 a4 n12 z
  rw [eT] at up lo
  have eL : ((n : ℝ) ^ 2)⁻¹ * ∑ y, smc_C n z y * smc_O a y = ((a * n) ^ 2)⁻¹ * (a ^ 4 * ∑ y, smc_c a z y * smc_O a y) := by
    rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun y _ => ?_
    unfold smc_c; field_simp
  rw [eL] at lo
  have a2 : a ^ 2 ≤ 1 / 16 := by nlinarith
  have T0 : 0 ≤ T := by rw [hT]; exact mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg (smc_c_nn _ _) (pow_pos (smc_O_pos y) 3).le)
  set Q := ρ ^ 4 / (a * n) ^ 2 with hQ
  have Q0 : 0 ≤ Q := by positivity
  -- errors relative to `Ω(z)`
  have g1 : ((a * n) ^ 2)⁻¹ ≤ Q * smc_O a z := by
    have : ((a * n) ^ 2)⁻¹ * 1 ≤ ((a * n) ^ 2)⁻¹ * (ρ ^ 2 * (ρ ^ 2 * smc_O a z)) := by gcongr; nlinarith
    calc _ ≤ _ := by simpa using this
      _ = _ := by rw [hQ]; ring
  have g2 : 512 / (a * n) ^ 4 * smc_r a z ^ 2 ≤ 512 * (Q * smc_O a z) := by
    have h1 : smc_r a z ^ 2 ≤ (a * n) ^ 2 := pow_le_pow_left₀ (smc_r_nn z) (by linarith) 2
    calc _ ≤ 512 / (a * n) ^ 4 * (a * n) ^ 2 := by gcongr
      _ = 512 * ((a * n) ^ 2)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have g3 : 4096 / (a * n) ^ 2 ≤ 4096 * (Q * smc_O a z) := by rw [div_eq_mul_inv]; gcongr
  have T4 : T ≤ 2 * (smc_O a z + 4608 * (Q * smc_O a z)) := by nlinarith
  have hi : 2 * T ≤ smc_O a z + 4608 * (Q * smc_O a z) + 40 * a ^ 2 * (smc_O a z + 4608 * (Q * smc_O a z)) := by nlinarith [sq_nonneg a]
  -- the tail
  set B := smc_B n a ρ with hB
  have t1 : a ^ 4 * ∑ y ∈ univ \ B, smc_c a z y * smc_O a y ^ 3 ≤ 2 * (ρ ^ 2)⁻¹ * (K * 10 ^ 14 * ℓ * smc_O a z) := by
    calc _ ≤ a ^ 4 * ∑ y ∈ univ \ B, 2 * (ρ ^ 2)⁻¹ * (smc_c a z y * smc_O a y ^ 2) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) (by positivity)
          have hy : ρ < smc_r a y := by by_contra hc; exact (mem_sdiff.1 hy).2 (smc_memB.2 (not_lt.1 hc))
          have : smc_O a y ≤ 2 * (ρ ^ 2)⁻¹ := by
            rw [smc_O_eq, div_eq_mul_inv]; gcongr
            have := pow_le_pow_left₀ (by linarith) hy.le 2; linarith
          have p := mul_nonneg (smc_c_nn (a := a) z y) (sq_nonneg (smc_O a y))
          calc _ = smc_O a y * (smc_c a z y * smc_O a y ^ 2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right this p
      _ ≤ a ^ 4 * ∑ y, 2 * (ρ ^ 2)⁻¹ * (smc_c a z y * smc_O a y ^ 2) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => ?_) (by positivity)
          have := mul_nonneg (smc_c_nn (a := a) z y) (sq_nonneg (smc_O a y)); positivity
      _ = 2 * (ρ ^ 2)⁻¹ * (a ^ 4 * ∑ y, smc_c a z y * smc_O a y ^ 2) := by rw [← mul_sum]; ring
      _ ≤ _ := by gcongr
  -- the truncation
  have t2 : a ^ 4 * ∑ y ∈ B, (smc_c a z y - smc_cs s a z y) * smc_O a y ^ 3 ≤ M1 * s ^ 2 * smc_O a z := by
    have ks : a ≤ K * s := as.trans (le_mul_of_one_le_left s0.le K1)
    set N := B.filter fun y => smc_d a z y ≤ K * s with hN
    calc _ ≤ a ^ 4 * ∑ y ∈ N, K * smc_e a a z y * (8 * (1 + K) ^ 6 * (4 * smc_O a z)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hN, sum_filter]
          refine sum_le_sum fun y _ => ?_
          obtain ⟨q1, q2⟩ := smc_cd (s := s) K1 a0 s0 (hc z y)
          split_ifs at q2 ⊢ with c
          · have : smc_O a y ^ 3 ≤ 8 * (1 + K) ^ 6 * (4 * smc_O a z) := by
              have d0 := smc_d_nn a0.le z y
              have e1 : smc_O a y ≤ 2 * (1 + K) ^ 2 * smc_O a z := by
                refine (smc_O_harn a0 y z).trans ?_
                rw [smc_d_symm]; gcongr; exact c.trans (mul_le_of_le_one_right K0.le s1)
              calc _ ≤ (2 * (1 + K) ^ 2 * smc_O a z) ^ 3 := pow_le_pow_left₀ (smc_O_pos y).le e1 3
                _ = 8 * (1 + K) ^ 6 * (smc_O a z * smc_O a z * smc_O a z) := by ring
                _ ≤ 8 * (1 + K) ^ 6 * (2 * 2 * smc_O a z) := by have := smc_O_le (a := a) z; gcongr
                _ = _ := by ring
            exact mul_le_mul q2 this (pow_pos (smc_O_pos y) 3).le (q1.trans q2)
          · rw [le_antisymm q2 q1, zero_mul]
      _ = K * (8 * (1 + K) ^ 6 * (4 * smc_O a z)) * (a ^ 4 * ∑ y ∈ N, smc_e a a z y) := by rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ ≤ K * (8 * (1 + K) ^ 6 * (4 * smc_O a z)) * (8000 * (K * s) ^ 2) := mul_le_mul_of_nonneg_left (smc_S0 a0 ks z N fun y hy => (mem_filter.1 hy).2) (by positivity)
      _ = _ := by rw [hM1]; ring
  have t2' : 0 ≤ a ^ 4 * ∑ y ∈ B, (smc_c a z y - smc_cs s a z y) * smc_O a y ^ 3 := mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg (smc_cd (s := s) K1 a0 s0 (hc z y)).1 (pow_pos (smc_O_pos y) 3).le)
  have t1' : 0 ≤ a ^ 4 * ∑ y ∈ univ \ B, smc_c a z y * smc_O a y ^ 3 := mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg (smc_c_nn _ _) (pow_pos (smc_O_pos y) 3).le)
  have dec : a ^ 4 * ∑ y ∈ B, smc_cs s a z y * smc_O a y ^ 3 = T - a ^ 4 * ∑ y ∈ univ \ B, smc_c a z y * smc_O a y ^ 3 - a ^ 4 * ∑ y ∈ B, (smc_c a z y - smc_cs s a z y) * smc_O a y ^ 3 := by
    rw [hT, ← sum_sdiff (subset_univ B)]; simp only [sub_mul, sum_sub_distrib]; ring
  have lc : ((a * n) ^ 2)⁻¹ * (a ^ 4 * ∑ y, smc_c a z y * smc_O a y) ≤ K * 10 ^ 11 * ℓ * (Q * smc_O a z) := by
    calc _ ≤ (Q * smc_O a z) * (K * 10 ^ 11 * ℓ) := mul_le_mul g1 c1 (mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg (smc_c_nn _ _) (smc_O_pos y).le)) (by positivity)
      _ = _ := by ring
  rw [dec]
  have ρ0 : 0 ≤ (ρ ^ 2)⁻¹ := by positivity
  have M10 : 0 < M1 := by positivity
  set R := (ρ ^ 2)⁻¹ with hR
  set O := smc_O a z with hO
  -- all products
  have E : (100000 + 3 * K * 10 ^ 14 + M1) * smc_η n a s ρ * O = (100000 + 3 * K * 10 ^ 14 + M1) * ((a * O) + (s ^ 2 * O) + ℓ * (R * O) + ℓ * (Q * O)) := by
    unfold smc_η; ring
  rw [E]
  have aO : 0 ≤ a * O := by positivity
  have sO : 0 ≤ s ^ 2 * O := by positivity
  have RO : 0 ≤ ℓ * (R * O) := by positivity
  have QO : 0 ≤ ℓ * (Q * O) := by positivity
  have QO' : 0 ≤ Q * O := by positivity
  have Ql : Q * O ≤ ℓ * (Q * O) := le_mul_of_one_le_left QO' ℓ1
  have a2O : a ^ 2 * O ≤ a * O / 4 := by have := mul_le_mul_of_nonneg_right a4 aO; have e : a ^ 2 * O = a * (a * O) := by ring
                                         rw [e]; linarith
  have a2Q : a ^ 2 * (Q * O) ≤ Q * O := mul_le_of_le_one_left QO' (by linarith)
  have a2T : a ^ 2 * T ≤ a * O / 2 + 9216 * (Q * O) := by
    have h := mul_le_mul_of_nonneg_left T4 (sq_nonneg a)
    have e : a ^ 2 * (2 * (O + 4608 * (Q * O))) = 2 * (a ^ 2 * O) + 9216 * (a ^ 2 * (Q * O)) := by ring
    rw [e] at h; linarith
  exact smc_arith K0.le M10.le aO sO RO QO QO' Ql a2O a2Q a2T hi lo lc t1 t1' t2 t2'
end Rg
