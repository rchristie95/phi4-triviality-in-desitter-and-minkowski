import FixedCoupling.RgCrDef
import FixedCoupling.RgCrA7
/-!
# Package COEF, part 8: the statements (A1), (A2) and the sum of the `β_i`

`crA_A1 : crit_A1`, `crA_A2 : crit_A2`, `crA_sumbeta : crit_sumbeta`.
-/
open MeasureTheory Filter Topology
open scoped Real
namespace Rg

/-- **The sum of the `β_i`**, with an error `O(1)` instead of `ε j`. -/
theorem crA_sumbeta : crit_sumbeta := by
  intro Nc hN L hL ε hε
  obtain ⟨T, hT0, hT⟩ := crA_sb (by omega : 2 ≤ Nc) hL
  refine ⟨T, fun N j σ m2 hj h1 h2 h3 h4 hz => (hT N j σ m2 hj h1 h2 h3 h4 hz).trans ?_⟩
  have : 0 ≤ ε * j := by positivity
  linarith

/-- **(A1)**: `β_j` is between two positive constants at every scale. -/
theorem crA_A1 : crit_A1 := by
  intro Nc hN L hL
  obtain ⟨T, hT0, hT⟩ := crA_sb (by omega : 2 ≤ Nc) hL
  obtain ⟨c, hc, hC⟩ := crA_low (by omega : 2 ≤ Nc) hL
  refine ⟨9 * c, 9 * Real.log L / (8 * π ^ 2) + 2 * T, by positivity, fun N j σ m2 hj h1 h2 h3 h4 hz => ⟨?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (hC N j σ m2 hj h1 h2 h3 h4 hz) (by norm_num)
  · have a1 := abs_le.1 (hT N j σ m2 (by omega) h1 h2 h3 h4 hz)
    have a2 := abs_le.1 (hT N (j + 1) σ m2 hj h1 h2 h3 h4 hz)
    rw [Finset.sum_sub_distrib, mul_sub]
    push_cast at a2
    linarith [a1.1, a2.2]

/-- **(A2)**: the coefficients of the second-order flow are bounded. -/
theorem crA_A2 : crit_A2 := by
  intro Nc hN L hL
  obtain ⟨A, hA, hb⟩ := crA_mom (by omega : 5 ≤ Nc) hL
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  set T := A + 27 * A ^ 2 + 39 * A ^ 3 + 3 * (L:ℝ) ^ 2 * A + (L:ℝ) ^ 2 * (78 * A ^ 3 + 27 * A ^ 3) + 36 * (L:ℝ) ^ 2 * A ^ 2 with hT
  have p1 : 0 ≤ 27 * A ^ 2 := by positivity
  have p2 : 0 ≤ 39 * A ^ 3 := by positivity
  have p3 : 0 ≤ 3 * (L:ℝ) ^ 2 * A := by positivity
  have p4 : 0 ≤ (L:ℝ) ^ 2 * (78 * A ^ 3 + 27 * A ^ 3) := by positivity
  have p5 : 0 ≤ 36 * (L:ℝ) ^ 2 * A ^ 2 := by positivity
  refine ⟨T, fun N j σ m2 hj h1 h2 h3 h4 hz => ?_⟩
  set Y : ℝ := (L:ℝ) ^ j with hYd
  have hY : 0 < Y := by positivity
  set l : norm_Site 4 (L ^ N) → ℝ := fun x => (cov_len x : ℝ) with hl
  have hl0 : ∀ x, 0 ≤ l x := fun x => Nat.cast_nonneg _
  set Gs := crA_G Nc L N σ m2 with hGs
  have q1 : ∀ i ≤ j, ∀ x, |Gs i x| ≤ A * ((L:ℝ) ^ (2 * i))⁻¹ := fun i hi x => by
    have := ((hb N i σ m2 (by omega) h1 h2 h3 h4 hz).1 x).1
    rwa [div_eq_mul_inv, ← pow_mul, mul_comm i 2] at this
  have q2 : ∀ i ≤ j, ∀ k ≤ 2, ∑ x, l x ^ k * |Gs i x| ≤ A * (L:ℝ) ^ ((2 + k) * i) := fun i hi k hk => by
    have := (hb N i σ m2 (by omega) h1 h2 h3 h4 hz).2 k hk
    rwa [← pow_mul, mul_comm i (2 + k)] at this
  set w : norm_Site 4 (L ^ N) → ℝ := crA_ws Gs j with hw
  set G : norm_Site 4 (L ^ N) → ℝ := Gs j with hG
  have ew : ∀ x, crit_w Nc L N j σ m2 0 x = w x := fun x => crA_w_ws Nc L N j σ m2 x
  have ew' : ∀ x, crit_w Nc L N (j + 1) σ m2 0 x = w x + G x := fun x => by
    rw [← crA_ws_succ]; exact crA_w_ws Nc L N (j + 1) σ m2 x
  have hj0 := hb N j σ m2 hj h1 h2 h3 h4 hz
  have g1 : ∀ x, |G x| ≤ A / Y ^ 2 := fun x => (hj0.1 x).1
  have g2 : ∀ k ≤ 2, ∑ x, l x ^ k * |G x| ≤ A * Y ^ (2 + k) := hj0.2
  have w1 : ∀ k ≤ 2, ∑ x, l x ^ k * |w x| ≤ A * Y ^ (2 + k) := fun k hk => by
    have := crA_M1 hl0 hA (by linarith) q2 (Nat.le_succ j) hk
    rwa [mul_comm (2 + k) j, pow_mul] at this
  have w1' : ∀ k ≤ 2, ∑ x, l x ^ k * |w x + G x| ≤ A * (L * Y) ^ (2 + k) := fun k hk => by
    have := crA_M1 hl0 hA (by linarith) q2 (le_refl (j + 1)) hk
    simp only [crA_ws_succ] at this
    rwa [mul_comm (2 + k) (j + 1), pow_mul, pow_succ, mul_comm ((L:ℝ) ^ j)] at this
  have w2 : ∀ k ≤ 2, 1 ≤ k → ∑ x, l x ^ k * w x ^ 2 ≤ 3 * A ^ 2 * Y ^ k := fun k hk hk1 => by
    have := crA_M2 hl0 hA (by linarith) q1 q2 (Nat.le_succ j) hk hk1
    rwa [mul_comm k j, pow_mul] at this
  set s : norm_Site 4 (L ^ N) → ℝ := fun x => (((x 0).valMinAbs : ℤ) : ℝ) ^ 2 with hs
  have s0 : ∀ x, 0 ≤ s x := fun x => sq_nonneg _
  have s1 : ∀ x, s x ≤ l x ^ 2 := fun x => by
    have h5 : ((x 0).valMinAbs.natAbs) ≤ cov_len x :=
      Finset.single_le_sum (f := fun i => (x i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    have h6 : |(((x 0).valMinAbs : ℤ) : ℝ)| ≤ l x := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.2 h5
    simp only [hs]; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h6 2
  -- the sums
  have m0 : ∀ (u : norm_Site 4 (L ^ N) → ℝ) (Z : ℝ), (∀ k ≤ 2, ∑ x, l x ^ k * |u x| ≤ A * Z ^ (2 + k)) → 0 < Z →
      |(∑ x, u x) / Z ^ 2| ≤ A ∧ |(∑ x, s x * u x) / 2 / Z ^ 4| ≤ A := fun u Z hu hZ => by
    constructor
    · rw [abs_div, abs_of_pos (by positivity : 0 < Z ^ 2), div_le_iff₀ (by positivity)]
      have := hu 0 (by norm_num)
      simp only [pow_zero, one_mul, add_zero] at this
      exact (Finset.abs_sum_le_sum_abs _ _).trans this
    · rw [abs_div, abs_div, abs_two, abs_of_pos (by positivity : 0 < Z ^ 4), div_le_iff₀ (by positivity)]
      have h5 : |∑ x, s x * u x| ≤ A * Z ^ 4 := crA_abs_sum (B := fun x => l x ^ 2 * |u x|) (fun x => by
        rw [abs_mul, abs_of_nonneg (s0 x)]; exact mul_le_mul_of_nonneg_right (s1 x) (abs_nonneg _)) (hu 2 le_rfl)
      have : 0 ≤ A * Z ^ 4 := by positivity
      linarith
  obtain ⟨c1, c2⟩ := m0 w Y w1 hY
  obtain ⟨c3, c4⟩ := m0 (fun x => w x + G x) (L * Y) w1' (by positivity)
  have c5 := crA_c_beta hA hY g1 g2 w1
  have c6 := crA_c_theta hl0 hA hY g1 g2 w1 w2 s0 s1
  have c7 := crA_c_xi hA hY g1 g2 w1 w2 (G0 := G 0) fun x => (hj0.1 x).2.1
  have c8 := crA_c_pi hA hY g2 w1 fun x => (hj0.1 x).2.2
  have g0 := g1 0
  have eY : (L:ℝ) ^ (2 * j) = Y ^ 2 := by rw [hYd, ← pow_mul, mul_comm]
  have eY4 : (L:ℝ) ^ (4 * j) = Y ^ 4 := by rw [hYd, ← pow_mul, mul_comm]
  have eY' : (L:ℝ) ^ (2 * (j + 1)) = (L * Y) ^ 2 := by rw [hYd, mul_pow, ← pow_mul]; ring
  have eZ : ((L * Y) ^ 2) ^ 2 = (L * Y) ^ 4 := by ring
  have hZ : 0 < (L * Y) ^ 2 := by positivity
  have hβ : |9 * ∑ x, ((w x + G x) ^ 2 - w x ^ 2)| ≤ 27 * A ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9)]; linarith
  have eG : ∀ x, w x + G x - w x = G x := fun x => add_sub_cancel_left _ _
  have h2w : ∀ x, (2 * w x + G x) = 2 * w x + G x := fun _ => rfl
  simp only [crit_coef, ew, ew', eG, eY, eY4, eY', eZ]
  refine ⟨c1.trans (by linarith), c3.trans (by linarith), c2.trans (by linarith), c4.trans (by linarith), hβ.trans (by linarith), ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    refine le_trans (mul_le_mul_of_nonneg_left c6 (by norm_num)) (by linarith)
  · rw [abs_mul, abs_mul, abs_of_pos hZ, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    calc _ ≤ (L * Y) ^ 2 * (3 * (A / Y ^ 2)) := by gcongr
      _ = 3 * (L:ℝ) ^ 2 * A := by field_simp
      _ ≤ T := by linarith
  · rw [abs_mul, abs_of_pos hZ]
    have d1 : |6 * ∑ x, ((w x + G x) ^ 3 - w x ^ 3 - 3 * w x ^ 2 * G 0) + 9 * ∑ x, ((w x + G x) ^ 2 - w x ^ 2) * G 0| ≤
        6 * (13 * A ^ 3 / Y ^ 2) + 27 * A ^ 2 * (A / Y ^ 2) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]; linarith
      · rw [← Finset.sum_mul, ← mul_assoc, abs_mul]
        exact mul_le_mul hβ g0 (abs_nonneg _) (by positivity)
    rw [← Finset.sum_mul, ← mul_assoc] at d1
    calc _ ≤ (L * Y) ^ 2 * (6 * (13 * A ^ 3 / Y ^ 2) + 27 * A ^ 2 * (A / Y ^ 2)) := mul_le_mul_of_nonneg_left d1 hZ.le
      _ = (L:ℝ) ^ 2 * (78 * A ^ 3 + 27 * A ^ 3) := by field_simp; ring
      _ ≤ T := by linarith
  · rw [abs_mul, abs_mul, abs_of_pos hZ, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    calc _ ≤ (L * Y) ^ 2 * (3 * (12 * A ^ 2 / Y ^ 2)) := by gcongr
      _ = 36 * (L:ℝ) ^ 2 * A ^ 2 := by field_simp; ring
      _ ≤ T := by linarith

end Rg
