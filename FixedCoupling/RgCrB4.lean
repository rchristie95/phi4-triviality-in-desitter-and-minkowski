import FixedCoupling.RgCrB3
/-!
# Package C8, part 4: exponential moments of the remaining field at the last scale

`crB_mom`: on the torus of side `L^(n+1)`, `n ≥ 1`, for the covariance that remains after the scales below `σL^n/2`, zero mode included:
`E exp(τ ∑_b mom_K b) ≤ 2` for at most `L⁴` blocks, uniformly in `n`, `σ`, and in `m² ≥ L^{-2N-2}`, once `L` is large and `ℓ₀ ≥ L^(2P+9)`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Rg
section
variable {Nh : ℕ} {h f : ℝ → ℝ}

lemma crB_pr_unit {M : ℕ} (i : Fin 4) : mom_pr M (cov_unitZ i) = cov_unit M i := by
  ext j
  by_cases h : j = i
  · subst h; simp [mom_pr_apply, cov_unitZ, cov_unit]
  · simp [mom_pr_apply, cov_unitZ, cov_unit, h]

/-- One constant for all orders `1 ≤ k ≤ K`. -/
lemma crB_G_diffs (H : cov_Cut Nh h f) (hN : 2 ≤ Nh) (h0 : f 0 ≠ 0) {K : ℕ} (hK : K + 8 ≤ 2 * Nh) : ∃ C, 0 ≤ C ∧
    ∀ k, 1 ≤ k → k ≤ K → ∀ (M : ℕ) [NeZero M] (m2 T : ℝ), 0 < m2 → m2 ≤ 1 → 1/2 ≤ T → T ≤ M → ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length = k → ∀ z,
      |cov_diffs (as.map (mom_pr M)) (crB_G h f M m2 T) z| ≤ C * (T ^ (k + 2))⁻¹ := by
  have hh : ∀ k : ℕ, ∃ C, 0 ≤ C ∧ (1 ≤ k → k ≤ K → ∀ (M : ℕ) [NeZero M] (m2 T : ℝ), 0 < m2 → m2 ≤ 1 → 1/2 ≤ T → T ≤ M → ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length = k → ∀ z,
      |cov_diffs (as.map (mom_pr M)) (crB_G h f M m2 T) z| ≤ C * (T ^ (k + 2))⁻¹) := fun k => by
    by_cases hk : 1 ≤ k ∧ k ≤ K
    · obtain ⟨C, a, b⟩ := crB_G_diff H hN h0 hk.1 (by omega : k + 8 ≤ 2 * Nh)
      exact ⟨C, a, fun _ _ => b⟩
    · exact ⟨0, le_rfl, fun a b => absurd ⟨a, b⟩ hk⟩
  choose C a b using hh
  refine ⟨∑ k ∈ range (K + 1), C k, sum_nonneg fun k _ => a k, fun k h1 h2 M _ m2 T hm hm1 hT hTM as has hl z => (b k h1 h2 M m2 T hm hm1 hT hTM as has hl z).trans ?_⟩
  have : 0 < T := by linarith
  gcongr
  exact single_le_sum (f := C) (fun k _ => a k) (mem_range.2 (by omega))

/-- **All scaled differences of the remaining covariance**, orders `0 ≤ k ≤ 2P+8`. -/
theorem crB_G_all (H : cov_Cut Nh h f) (h0 : f 0 ≠ 0) {P : ℕ} (hN : 2 * P + 16 ≤ 2 * Nh) : ∃ D, 0 ≤ D ∧
    ∀ (L n : ℕ) [NeZero L] (σ m2 : ℝ), 2 ≤ L → 1 ≤ n → (L : ℝ)⁻¹ < σ → σ ≤ 1 → ((L : ℝ) ^ (2 * (n + 1) + 2))⁻¹ ≤ m2 → m2 ≤ 1 →
    ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ 2 * P + 8 → ∀ z,
      ((L ^ n : ℕ) : ℝ) ^ as.length * |cov_diffs (as.map (mom_pr (L ^ (n + 1)))) (crB_G h f (L ^ (n + 1)) m2 (σ * L ^ n / 2)) z| ≤
        D * (L : ℝ) ^ (2 * P + 10) * (((L ^ n : ℕ) : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := crB_G_diffs H (by omega) h0 (by omega : 2 * P + 8 + 8 ≤ 2 * Nh)
  refine ⟨C * 2 ^ (2 * P + 10) + 1 + 32 * C, by positivity, fun L n _ σ m2 hL hn hσ hσ1 hm hm1 as has hl z => ?_⟩
  have L2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0:ℝ) < L := by linarith
  have m0 : 0 < m2 := lt_of_lt_of_le (by positivity) hm
  have σ0 : 0 < σ := lt_trans (by positivity) hσ
  set R : ℝ := ((L ^ n : ℕ) : ℝ) with hR
  have hR' : R = (L:ℝ) ^ n := by rw [hR]; push_cast; rfl
  have R1 : (L:ℝ) ≤ R := by rw [hR']; exact le_self_pow₀ (by linarith) (by omega)
  have R0 : 0 < R := by linarith
  set T := σ * (L:ℝ) ^ n / 2 with hT
  have T1 : R / (2 * L) ≤ T := by
    rw [hT, ← hR', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ σ * L := by have := (inv_lt_iff_one_lt_mul₀ L0).1 hσ; linarith
    nlinarith
  have T2 : 1/2 ≤ T := le_trans (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith) T1
  have T0 : 0 < T := by linarith
  have TM : T ≤ ((L ^ (n + 1) : ℕ) : ℝ) := by
    have : ((L ^ (n + 1) : ℕ) : ℝ) = L * R := by rw [hR']; push_cast; ring
    rw [this, hT, ← hR']; nlinarith [mul_nonneg σ0.le R0.le]
  have Ti : T⁻¹ ≤ 2 * L / R := by rw [inv_le_comm₀ T0 (by positivity), inv_div]; exact T1
  have pw : ∀ k, (T ^ (k + 2))⁻¹ ≤ (2 * L) ^ (k + 2) * (R ^ (k + 2))⁻¹ := fun k => by
    rw [← inv_pow, ← div_eq_mul_inv, ← div_pow]; exact pow_le_pow_left₀ (by positivity) Ti _
  have Lp : ∀ k ≤ 2 * P + 10, (L:ℝ) ^ k ≤ (L:ℝ) ^ (2 * P + 10) := fun k hk => pow_le_pow_right₀ (by linarith) hk
  rcases Nat.eq_zero_or_pos as.length with hz | hz
  · obtain rfl := List.length_eq_zero_iff.1 hz
    have step : ∀ z i, |crB_G h f (L ^ (n + 1)) m2 T (z + cov_unit _ i) - crB_G h f (L ^ (n + 1)) m2 T z| ≤ C * (T ^ 3)⁻¹ := fun z i => by
      have := hC 1 le_rfl (by omega) (L ^ (n + 1)) m2 T m0 hm1 T2 TM [cov_unitZ i] (by simp; exact ⟨i, Or.inl rfl⟩) rfl z
      simpa [cov_diffs, cov_diff, crB_pr_unit] using this
    have h1 := crB_G_val H (by omega) h0 m0 hm1 T0.le step z
    simp only [List.map_nil, cov_diffs, List.length_nil, pow_zero, one_mul]
    refine h1.trans ?_
    have e1 : (((L ^ (n + 1) : ℕ)) : ℝ) = L * R := by rw [hR']; push_cast; ring
    rw [e1]
    have a1 : (m2 * (L * R) ^ 4)⁻¹ ≤ (R ^ 2)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have : (L:ℝ) ^ (2 * (n + 1) + 2) = L ^ 4 * R ^ 2 := by rw [hR']; ring
      rw [this, inv_le_iff_one_le_mul₀ (by positivity)] at hm
      calc R ^ 2 ≤ R ^ 2 * (m2 * (L ^ 4 * R ^ 2)) := le_mul_of_one_le_right (by positivity) hm
        _ = _ := by ring
    have a2 : 4 * (L * R) * (C * (T ^ 3)⁻¹) ≤ 32 * C * L ^ 4 * (R ^ 2)⁻¹ := by
      calc _ ≤ 4 * (L * R) * (C * ((2 * L) ^ 3 * (R ^ 3)⁻¹)) := by gcongr; exact pw 1
        _ = _ := by field_simp; ring
    have a3 : (1:ℝ) ≤ L ^ (2 * P + 10) := one_le_pow₀ (by linarith)
    calc _ ≤ 1 * (R ^ 2)⁻¹ + 32 * C * L ^ 4 * (R ^ 2)⁻¹ := by linarith
      _ ≤ L ^ (2 * P + 10) * (R ^ 2)⁻¹ + 32 * C * L ^ (2 * P + 10) * (R ^ 2)⁻¹ := by
        have b1 := mul_le_mul_of_nonneg_left (Lp 4 (by omega)) (by positivity : 0 ≤ 32 * C * (R ^ 2)⁻¹)
        have b2 := mul_le_mul_of_nonneg_right a3 (by positivity : 0 ≤ (R ^ 2)⁻¹)
        linarith
      _ ≤ _ := by
        have : 0 ≤ C * 2 ^ (2 * P + 10) * L ^ (2 * P + 10) * (R ^ 2)⁻¹ := by positivity
        linarith
  · set k := as.length with hk
    have h1 := hC k hz hl (L ^ (n + 1)) m2 T m0 hm1 T2 TM as has rfl z
    calc _ ≤ R ^ k * (C * ((2 * L) ^ (k + 2) * (R ^ (k + 2))⁻¹)) := by gcongr; exact h1.trans (by gcongr; exact pw k)
      _ = C * (2 * L) ^ (k + 2) * (R ^ 2)⁻¹ := by rw [pow_add R]; field_simp
      _ ≤ C * (2 * L) ^ (2 * P + 10) * (R ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hC0) (by positivity)
      _ ≤ _ := by
        rw [mul_pow]
        have : 0 ≤ (1 + 32 * C) * L ^ (2 * P + 10) * (R ^ 2)⁻¹ := by positivity
        linarith

/-- **Exponential moments of the remaining field.** -/
theorem crB_mom (H : cov_Cut Nh h f) (h0 : f 0 ≠ 0) {P : ℕ} (hN : 2 * P + 16 ≤ 2 * Nh) {τ : ℝ} (hτ : 0 ≤ τ) : ∃ Ls : ℕ,
    ∀ (L n : ℕ) [NeZero L] (σ m2 : ℝ) (l₀ : ℝ≥0), Ls ≤ L → 2 ≤ L → 1 ≤ n → (L : ℝ)⁻¹ < σ → σ ≤ 1 → ((L : ℝ) ^ (2 * (n + 1) + 2))⁻¹ ≤ m2 → m2 ≤ 1 →
      (L : ℝ) ^ (2 * P + 9) ≤ l₀ → ∀ X : Finset (norm_Site 4 (L ^ (n + 1))), (X : Set (norm_Site 4 (L ^ (n + 1)))) ⊆ mom_grid (L ^ n) → X.card ≤ L ^ 4 →
      Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ (n + 1))) => Real.exp (τ * ∑ b ∈ X, mom_K P (L ^ n) (mom_l l₀ L n) (WithLp.ofLp ζ) b))
          (multivariateGaussian 0 (Matrix.of fun x y => crB_G h f (L ^ (n + 1)) m2 (σ * L ^ n / 2) (y - x))) ∧
        ∫ ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ (n + 1))), Real.exp (τ * ∑ b ∈ X, mom_K P (L ^ n) (mom_l l₀ L n) (WithLp.ofLp ζ) b)
          ∂(multivariateGaussian 0 (Matrix.of fun x y => crB_G h f (L ^ (n + 1)) m2 (σ * L ^ n / 2) (y - x))) ≤ 2 := by
  obtain ⟨D, hD0, hD⟩ := crB_G_all H h0 hN
  set W : ℝ := mom_nW (P + 4) * (65 + 2 * P) ^ 4 with hW
  have W0 : 0 ≤ W := by positivity
  refine ⟨⌈4 * (τ * D * W)⌉₊, fun L n _ σ m2 l₀ hLs hL hn hσ hσ1 hm hm1 hl X hX hXc => ?_⟩
  have L2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0:ℝ) < L := by linarith
  have LK : 4 * (τ * D * W) ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hLs)
  have m0 : 0 < m2 := lt_of_lt_of_le (by positivity) hm
  have σ0 : 0 < σ := lt_trans (by positivity) hσ
  have l0 : (0:ℝ) < l₀ := lt_of_lt_of_le (by positivity) hl
  have RN : 0 < L ^ n := by positivity
  set R : ℝ := ((L ^ n : ℕ) : ℝ) with hR
  have hR' : R = (L:ℝ) ^ n := by rw [hR]; push_cast; rfl
  have R0 : 0 < R := by rw [hR']; positivity
  set c := τ * (((l₀:ℝ) ^ 2)⁻¹ * (R ^ 2)⁻¹) with hc
  set ε := τ * D * L ^ (2 * P + 10) * ((l₀:ℝ) ^ 2)⁻¹ * (R ^ 4)⁻¹ with hε
  have psd := crB_G_psd (M := L ^ (n + 1)) H (by omega) h0 m0 hm1 (T := σ * L ^ n / 2) (by positivity)
  have small : ε * (W * (L * R) ^ 4) ≤ 1/4 := by
    have a : (L:ℝ) ^ (2 * P + 10) * L ^ 4 * L ≤ (l₀:ℝ) ^ 2 := by
      calc _ = (L:ℝ) ^ (2 * P + 15) := by ring
        _ ≤ L ^ (2 * (2 * P + 9)) := pow_le_pow_right₀ (by linarith) (by omega)
        _ = (L ^ (2 * P + 9)) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ _ := by gcongr
    calc _ = (τ * D * W) * ((L:ℝ) ^ (2 * P + 10) * L ^ 4 * ((l₀:ℝ) ^ 2)⁻¹) := by rw [hε]; field_simp
      _ ≤ (τ * D * W) * (L:ℝ)⁻¹ := by
        have b : (L:ℝ) ^ (2 * P + 10) * L ^ 4 * ((l₀:ℝ) ^ 2)⁻¹ ≤ (L:ℝ)⁻¹ := by
          rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) L0]; linarith
        gcongr
      _ ≤ _ := by rw [← div_eq_mul_inv, div_le_iff₀ L0]; linarith
  have M4 : (((univ : Finset (norm_Site 4 (L ^ (n + 1)))).card : ℕ)) = (L ^ (n + 1)) ^ 4 := by simp [norm_Site, ZMod.card]
  have mm := mom_moment (P := P) (R := L ^ n) (n₀ := (L ^ (n + 1)) ^ 4) RN (pow_dvd_pow L (Nat.le_succ n)) X hX psd (c := c) (ε := ε) (by positivity) (by positivity)
    (fun _ => univ) (fun _ => M4.le) (fun l l' h1 h2 x x' => by
      have e := mom_DD_ker (crB_G h f (L ^ (n + 1)) m2 (σ * L ^ n / 2)) l l' x x'
      have b := hD L n σ m2 hL hn hσ hσ1 hm hm1 (mom_steps l l') (mom_steps_ok l l') (by rw [mom_steps_length]; omega) (x' - x)
      rw [mom_steps_length] at b
      rw [show mom_DD (Matrix.of fun x y => crB_G h f (L ^ (n + 1)) m2 (σ * L ^ n / 2) (y - x)) l l' x x' = _ from e, mul_assoc]
      calc _ ≤ c * (D * (L : ℝ) ^ (2 * P + 10) * (R ^ 2)⁻¹) := by gcongr
        _ = _ := by rw [hc, hε]; field_simp)
    (fun _ _ _ _ _ x' hx' => absurd (mem_univ x') hx') (by
      have e1 : ((((L ^ (n + 1)) ^ 4 : ℕ)) : ℝ) = (L * R) ^ 4 := by rw [hR']; push_cast; ring
      rw [e1, ← hW]; exact small)
  have e : ∀ ζ : norm_Site 4 (L ^ (n + 1)) → ℝ, τ * ∑ b ∈ X, mom_K P (L ^ n) (mom_l l₀ L n) ζ b = c * ∑ b ∈ X, mom_S (L ^ n) (P + 4) (mom_star P (L ^ n) b) ζ := fun ζ => by
    simp only [mom_K, ← mul_sum]
    rw [← mul_assoc]; congr 1
    rw [hc, ← hR]
    have : ((mom_l l₀ L n : ℝ≥0) : ℝ) = l₀ / R := by rw [hR']; simp [mom_l]
    rw [this]; field_simp
  simp only [e]
  refine ⟨mm.1, mm.2.trans ?_⟩
  have fin : ε * (mom_nW (P + 4) * ((65 + 2 * P) * R) ^ 4) * X.card ≤ 1/4 := by
    have Xc : (X.card : ℝ) ≤ (L:ℝ) ^ 4 := by exact_mod_cast hXc
    calc _ ≤ ε * (mom_nW (P + 4) * ((65 + 2 * P) * R) ^ 4) * (L:ℝ) ^ 4 := by gcongr
      _ = ε * (W * (L * R) ^ 4) := by rw [hW]; ring
      _ ≤ _ := small
  calc _ ≤ Real.exp (1/2 * (1:ℕ)) := Real.exp_le_exp.2 (by rw [← hR]; push_cast; linarith)
    _ ≤ 2 ^ 1 := mom_exp_two le_rfl 1
    _ = 2 := by norm_num
end
end Rg
