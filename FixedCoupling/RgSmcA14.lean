import FixedCoupling.RgSmcA12

/-!
# Prop. S, part 14: the solution `f` for the source `w = b - (∫bΩ/𝗏) Ω³` cut to `B`, with its pointwise bound
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

/-- The one logarithm: `4000 (1 + log(4P/s))`. -/
noncomputable def smc_ℓ (n : ℕ) (a s : ℝ) : ℝ := smc_lP (a * n / s)
section
variable {n : ℕ} [NeZero n] {a s : ℝ}
lemma smc_ℓ1 (s0 : 0 < s) (s1 : s ≤ 1) (hP : 1 ≤ a * n) : 1 ≤ smc_ℓ n a s := smc_lP_nn (by rw [le_div_iff₀ s0]; linarith)
lemma smc_hℓ (a0 : 0 < a) (as : a ≤ s) (s1 : s ≤ 1) (hP : 1 ≤ a * n) (x : norm_Site 4 n) : a ^ 4 * ∑ z, smc_e s a x z ^ 2 ≤ smc_ℓ n a s := by
  have := smc_S1 a0 as (ρ := 2 * (a * n)) (by linarith) x univ fun y _ => by
    unfold smc_d; have := mul_le_mul_of_nonneg_left (smc_len_le (y - x)) a0.le; linarith
  refine this.trans (le_of_eq ?_)
  unfold smc_ℓ smc_lP; congr 3; ring

/-- `∫ bΩ / 𝗏`. -/
noncomputable def smc_D (a : ℝ) (b : norm_Site 4 n → ℝ) : ℝ := (a ^ 4 * ∑ y, b y * smc_O a y) / bx_vv
end
lemma smc_vv24 : 24 ≤ bx_vv := by unfold bx_vv; nlinarith [Real.pi_gt_three]

/-- What the size parameters satisfy. -/
structure smc_Sz (M : ℝ) (n : ℕ) (a s R ρ : ℝ) : Prop where
  a0 : 0 < a
  as : a ≤ s
  sR : s ≤ R
  R1 : R ≤ 1
  a4 : a ≤ 1 / 4
  ρ1 : 1 ≤ ρ
  P : 12 * ρ ≤ a * n
  lg : M * ((1 + Real.log n) * ρ ^ 2) ≤ (a * n) ^ 2
  η : M * smc_η n a s ρ ≤ 1
lemma smc_Sz.mono {M M' : ℝ} (h : M' ≤ M) {n : ℕ} [NeZero n] {a s R ρ : ℝ} (H : smc_Sz M n a s R ρ) : smc_Sz M' n a s R ρ := by
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have e0 : 0 ≤ smc_η n a s ρ := by
    have := smc_lP_nn (show 1 ≤ a * n by linarith [H.P, H.ρ1]); have := H.a0; unfold smc_η; positivity
  exact ⟨H.a0, H.as, H.sR, H.R1, H.a4, H.ρ1, H.P, (mul_le_mul_of_nonneg_right h (by positivity)).trans H.lg, (mul_le_mul_of_nonneg_right h e0).trans H.η⟩

set_option maxHeartbeats 1000000 in
theorem smc_solf (C₀ : ℝ) (C1 : 1 ≤ C₀) : ∃ M, 1 ≤ M ∧ ∀ (n : ℕ) [NeZero n] (a s R ρ : ℝ), smc_Sz M n a s R ρ → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 3 → ∀ (x : norm_Site 4 n) (b : norm_Site 4 n → ℝ),
    smc_r a x + C₀ * R ≤ ρ → smc_Bump C₀ R a x b → 0 ≤ smc_D a b ∧ smc_D a b ≤ M ∧ ∃ (f : norm_Site 4 n → ℝ) (J : ℝ), |J| ≤ M * smc_η n a s ρ ∧ (∀ y, y ∉ smc_B n a ρ → f y = 0) ∧
      (∀ y ∈ smc_B n a ρ, f y = b y - smc_D a b * smc_O a y ^ 3 + τ * smc_O a y ^ 2 * (a ^ 4 * ∑ z, smc_cs s a y z * f z - smc_O a y * J)) ∧
      (∀ y, |f y| ≤ b y + M * smc_ℓ n a s ^ 2 * (smc_O a y ^ 2 * smc_e R a x y + smc_O a y ^ 3)) := by
  classical
  obtain ⟨K, K1, hc⟩ := smc_c_le
  obtain ⟨M1, M11, h1⟩ := smc_sol
  obtain ⟨C4, C40, h4⟩ := smc_S45 (p := 4) (Or.inl rfl)
  have c0 : 0 < C₀ := by linarith
  -- constants
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = 324 * C₀ ^ 5 * (1 + C₀) ^ 2 := ⟨_, rfl⟩
  have c10 : 0 < c1 := by rw [hc1]; positivity
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = c1 + c1 * (bx_vv + 2 * C4) := ⟨_, rfl⟩
  have vv := smc_vv24
  have c20 : 0 ≤ c2 := by rw [hc2]; positivity
  obtain ⟨cJ, hcJ⟩ : ∃ c : ℝ, c = 2 * (c1 * C4) + M1 * c2 := ⟨_, rfl⟩
  have cJ0 : 0 ≤ cJ := by rw [hcJ]; positivity
  obtain ⟨k0, hk0⟩ : ∃ c : ℝ, c = 1000000 * C₀ ^ 5 := ⟨_, rfl⟩
  have k01 : 1 ≤ k0 := by have := one_le_pow₀ C1 (n := 5); rw [hk0]; linarith
  obtain ⟨k1, hk1⟩ : ∃ c : ℝ, c = 1 + c1 + 3 * cJ := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ c : ℝ, c = 6 * K := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ c : ℝ, c = 1 + 10 * c2 := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ c : ℝ, c = 10 ^ 8 * (k0 * k1 * k2 ^ 2 * k3) := ⟨_, rfl⟩
  have k10 : 1 ≤ k1 := by rw [hk1]; linarith
  have k20 : 1 ≤ k2 := by rw [hk2]; linarith
  have k30 : 1 ≤ k3 := by rw [hk3]; linarith
  have k40 : 0 ≤ k4 := by rw [hk4]; positivity
  refine ⟨M1 + c1 + cJ + k1 + k2 * k4, by nlinarith [mul_nonneg (by linarith : 0 ≤ k2) k40], fun n _ a s R ρ Z τ τ0 τ3 x b hx H => ?_⟩
  have a0 := Z.a0; have as := Z.as; have ρ1 := Z.ρ1
  have s0 : 0 < s := lt_of_lt_of_le a0 as
  have R0 : 0 < R := lt_of_lt_of_le s0 Z.sR
  have s1 : s ≤ 1 := Z.sR.trans Z.R1
  have Z1 : smc_Sz M1 n a s R ρ := Z.mono (by nlinarith [mul_nonneg (by linarith : 0 ≤ k2) k40])
  have P8 : 8 * ρ ≤ a * n := by linarith [Z.P]
  have P1 : 1 ≤ a * n := by linarith [Z.P]
  have ℓ1 : 1 ≤ smc_ℓ n a s := smc_ℓ1 s0 s1 P1
  have hℓ := smc_hℓ (n := n) a0 as s1 P1
  have hP1 := smc_lP_nn P1
  set θ := smc_η n a s ρ with hθ
  have θ0 : 0 ≤ θ := by rw [hθ]; unfold smc_η; positivity
  have θ1 : a + (ρ ^ 2)⁻¹ ≤ θ := by
    rw [hθ]; unfold smc_η
    have x : 0 ≤ (ρ ^ 2)⁻¹ := by positivity
    have y : 0 ≤ ρ ^ 4 / (a * n) ^ 2 := by positivity
    nlinarith [mul_nonneg (by linarith : 0 ≤ smc_lP (a * n) - 1) x, mul_nonneg (by linarith : 0 ≤ smc_lP (a * n)) y, sq_nonneg s]
  have a1 : a + (ρ ^ 2)⁻¹ ≤ 2 := by
    have : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ρ1)
    linarith [Z.a4]
  have aR : a ≤ R := as.trans Z.sR
  have ox := smc_O_pos (a := a) x
  have ox2 := smc_O_le (a := a) x
  -- `D`
  set q := a ^ 4 * ∑ y, b y * smc_O a y with hq
  have q0 : 0 ≤ q := mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg (H y).1 (smc_O_pos y).le)
  have q1 : q ≤ c1 := by
    refine (smc_bO H a0 C1 R0 aR Z.R1).trans ?_
    calc _ ≤ 162 * C₀ ^ 5 * (1 + C₀) ^ 2 * 2 := by gcongr
      _ = _ := by rw [hc1]; ring
  set D := smc_D a b with hD
  have eD : D * bx_vv = q := by rw [hD]; unfold smc_D; rw [div_mul_cancel₀ _ (by linarith)]
  have D0 : 0 ≤ D := by rw [hD]; exact div_nonneg q0 (by linarith)
  have D1 : D ≤ c1 := by nlinarith
  have bB : ∀ y, y ∉ smc_B n a ρ → b y = 0 := fun y hy => by
    by_contra hc
    refine hy (smc_memB.2 ?_)
    linarith [smc_r_tri a0 x y, (H y).2.2 hc]
  set B := smc_B n a ρ with hB
  set w : norm_Site 4 n → ℝ := fun y => if y ∈ B then b y - D * smc_O a y ^ 3 else 0 with hw
  obtain ⟨f, f0, fe, fN, fJ⟩ := h1 n a s ρ a0 as s1 Z.a4 ρ1 P8 Z1.lg Z1.η τ τ0 τ3 w fun y hy => if_neg hy
  have O0 := fun y : norm_Site 4 n => smc_O_pos (a := a) y
  have S4 := h4 n a ρ a0 (by linarith [Z.a4]) ρ1 P8
  rw [← hB] at S4
  set S := a ^ 4 * ∑ y ∈ B, smc_O a y ^ 4 with hS
  have w1 : a ^ 4 * ∑ y ∈ B, smc_O a y * |w y| ≤ c2 := by
    have u1 : a ^ 4 * ∑ y ∈ B, smc_O a y * |w y| ≤ q + D * S := by
      calc _ ≤ a ^ 4 * ∑ y ∈ B, (b y * smc_O a y + D * smc_O a y ^ 4) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) (by positivity)
            simp only [hw, if_pos hy]
            have : |b y - D * smc_O a y ^ 3| ≤ b y + D * smc_O a y ^ 3 := by
              refine (abs_sub _ _).trans (le_of_eq ?_)
              rw [abs_of_nonneg (H y).1, abs_of_nonneg (mul_nonneg D0 (pow_pos (O0 y) 3).le)]
            calc _ ≤ smc_O a y * (b y + D * smc_O a y ^ 3) := mul_le_mul_of_nonneg_left this (O0 y).le
              _ = _ := by ring
        _ = a ^ 4 * ∑ y ∈ B, b y * smc_O a y + D * S := by rw [sum_add_distrib, ← mul_sum, hS]; ring
        _ ≤ _ := by
            refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (H y).1 (O0 y).le
    have S0 : 0 ≤ S := mul_nonneg (by positivity) (sum_nonneg fun y _ => (pow_pos (O0 y) 4).le)
    have S1 : S ≤ bx_vv + 2 * C4 := by have := (abs_le.1 S4).2; nlinarith
    have : D * S ≤ c1 * (bx_vv + 2 * C4) := mul_le_mul D1 S1 S0 c10.le
    linarith
  have w0 : |a ^ 4 * ∑ y ∈ B, smc_O a y * w y| ≤ c1 * C4 * θ := by
    have e : a ^ 4 * ∑ y ∈ B, smc_O a y * w y = -(D * (S - bx_vv)) := by
      have e1 : ∑ y ∈ B, smc_O a y * w y = ∑ y, b y * smc_O a y - D * ∑ y ∈ B, smc_O a y ^ 4 := by
        have e2 : ∑ y, b y * smc_O a y = ∑ y ∈ B, b y * smc_O a y := (sum_subset (subset_univ B) fun y _ hy => by rw [bB y hy, zero_mul]).symm
        rw [e2, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun y hy => ?_
        simp only [hw, if_pos hy]; ring
      rw [e1, mul_sub, ← hq, ← eD, hS]; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg D0, mul_assoc]
    exact mul_le_mul D1 (S4.trans (mul_le_mul_of_nonneg_left θ1 C40)) (abs_nonneg _) c10.le
  set I0 := a ^ 4 * ∑ y ∈ B, smc_O a y * f y with hI0
  have J1 : |I0| ≤ cJ * θ := by
    refine fJ.trans ?_
    have : M1 * θ * (a ^ 4 * ∑ y ∈ B, smc_O a y * |w y|) ≤ M1 * θ * c2 := by gcongr
    calc _ ≤ 2 * (c1 * C4 * θ) + M1 * θ * c2 := by gcongr
      _ = _ := by rw [hcJ]; ring
  have pi9 : 1 ≤ 8 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  set J := I0 / (8 * Real.pi ^ 2) with hJ
  have J2 : |J| ≤ cJ * θ := by
    rw [hJ, abs_div, abs_of_pos (by linarith : 0 < 8 * Real.pi ^ 2)]; exact (div_le_self (abs_nonneg _) pi9).trans J1
  have θle : θ ≤ 1 := by have := Z1.η; nlinarith
  have J3 : |J| ≤ cJ := J2.trans (mul_le_of_le_one_right cJ0 θle)
  have big : 0 ≤ k2 * k4 := by positivity
  have sB : ∀ φ : norm_Site 4 n → ℝ, ∑ z ∈ B, φ z * f z = ∑ z, φ z * f z := fun φ => sum_subset (subset_univ B) fun y _ hy => by rw [f0 y hy, mul_zero]
  have fe' : ∀ y ∈ B, f y = b y - D * smc_O a y ^ 3 + τ * smc_O a y ^ 2 * (a ^ 4 * ∑ z, smc_cs s a y z * f z - smc_O a y * J) := fun y hy => by
    rw [fe y hy, sB]; simp only [hw, if_pos hy]; rw [hJ]; ring
  refine ⟨D0, by linarith, f, J, J2.trans (mul_le_mul_of_nonneg_right (by linarith) θ0), f0, fe', ?_⟩
  -- the pointwise bound
  set G : norm_Site 4 n → ℝ := fun y => a ^ 4 * ∑ z, smc_e s a y z * |f z| with hG
  have G0 : ∀ y, 0 ≤ G y := fun y => mul_nonneg (by positivity) (sum_nonneg fun z _ => mul_nonneg (smc_e_pos s0 y z).le (abs_nonneg _))
  have st : ∀ y, |f y| ≤ b y + k1 * smc_O a y ^ 3 + k2 * smc_O a y ^ 2 * G y := fun y => by
    have oy := O0 y
    by_cases hy : y ∈ B
    · have cf : |a ^ 4 * ∑ z, smc_cs s a y z * f z| ≤ 2 * K * G y := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 4)]
        calc _ ≤ a ^ 4 * ∑ z, 2 * K * smc_e s a y z * |f z| := by
              refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)) (by positivity)
              rw [abs_mul, abs_of_nonneg (smc_cs_nn y z)]
              exact mul_le_mul_of_nonneg_right (smc_cs_le_e K1 a0 s0 (hc n a a0 y z)) (abs_nonneg _)
          _ = _ := by simp only [hG, mul_sum]; exact sum_congr rfl fun z _ => by ring
      have j : |smc_O a y * J| ≤ smc_O a y * cJ := by rw [abs_mul, abs_of_pos oy]; gcongr
      have t : |τ * smc_O a y ^ 2 * (a ^ 4 * ∑ z, smc_cs s a y z * f z - smc_O a y * J)| ≤ 3 * smc_O a y ^ 2 * (2 * K * G y + smc_O a y * cJ) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ * smc_O a y ^ 2)]
        exact mul_le_mul (by gcongr) ((abs_sub _ _).trans (add_le_add cf j)) (abs_nonneg _) (by positivity)
      have d : |b y - D * smc_O a y ^ 3| ≤ b y + c1 * smc_O a y ^ 3 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (H y).1, abs_of_nonneg (mul_nonneg D0 (pow_pos oy 3).le)]; gcongr
      rw [fe' y hy]
      refine (abs_add_le _ _).trans ((add_le_add d t).trans ?_)
      have : 0 ≤ smc_O a y ^ 3 := by positivity
      have e : b y + k1 * smc_O a y ^ 3 + k2 * smc_O a y ^ 2 * G y = b y + c1 * smc_O a y ^ 3 + 3 * smc_O a y ^ 2 * (2 * K * G y + smc_O a y * cJ) + smc_O a y ^ 3 := by rw [hk1, hk2]; ring
      linarith
    · rw [f0 y hy, abs_zero]
      have := G0 y; have := (H y).1; positivity
  have N : a ^ 4 * ∑ y, smc_O a y * |f y| ≤ k3 := by
    have e : ∑ y, smc_O a y * |f y| = ∑ y ∈ B, smc_O a y * |f y| := (sum_subset (subset_univ B) fun y _ hy => by rw [f0 y hy, abs_zero, mul_zero]).symm
    rw [e]; refine fN.trans ?_; rw [hk3]; linarith
  have Hb := smc_Eb H a0 C1 R0 aR as
  rw [← hk0] at Hb
  have Gb := smc_pt2 (b := b) a0 R0 as Z.sR Z.R1 hℓ ℓ1 k01 k10 k20 k30 Hb (fun y => abs_nonneg (f y)) st N
  intro y
  refine (st y).trans ?_
  have oy := O0 y
  have e0 := smc_e_pos (a := a) R0 x y
  have g := Gb y
  rw [← hk4] at g
  set ℓ := smc_ℓ n a s with hℓd
  have ℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ ℓ1
  have t1 : k2 * smc_O a y ^ 2 * G y ≤ k2 * smc_O a y ^ 2 * (k4 * ℓ ^ 2 * (smc_e R a x y + smc_O a y)) := by gcongr
  have t2 : k1 * smc_O a y ^ 3 ≤ k1 * ℓ ^ 2 * smc_O a y ^ 3 := by
    have : 0 ≤ k1 * smc_O a y ^ 3 := by positivity
    nlinarith
  have t3 : 0 ≤ (M1 + c1 + cJ) * ℓ ^ 2 * (smc_O a y ^ 2 * smc_e R a x y + smc_O a y ^ 3) := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  have t4 : 0 ≤ k1 * ℓ ^ 2 * (smc_O a y ^ 2 * smc_e R a x y) := by positivity
  have e : (M1 + c1 + cJ + k1 + k2 * k4) * ℓ ^ 2 * (smc_O a y ^ 2 * smc_e R a x y + smc_O a y ^ 3) = (M1 + c1 + cJ) * ℓ ^ 2 * (smc_O a y ^ 2 * smc_e R a x y + smc_O a y ^ 3) + k1 * ℓ ^ 2 * (smc_O a y ^ 2 * smc_e R a x y) +
    k1 * ℓ ^ 2 * smc_O a y ^ 3 + k2 * smc_O a y ^ 2 * (k4 * ℓ ^ 2 * (smc_e R a x y + smc_O a y)) := by ring
  rw [e]; linarith
end Rg
