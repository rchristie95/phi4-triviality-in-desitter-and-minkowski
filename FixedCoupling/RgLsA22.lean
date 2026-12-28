import FixedCoupling.RgLsA21
/-!
Package S4b (first half), part 22: **the gas theorem**, abstractly: `log Ξ(a)` = polynomial part (cumulants up to order 11) + remainder, with bounds.
`p₁` is the large radius, `p₂` the small one.
-/
open Finset MeasureTheory Filter Topology
open scoped ContDiff Nat
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p p₁ p₂ : Seminorm ℝ E}
variable {α : Type*} [LinearOrder α] [Fintype α] {G : SimpleGraph α} {A v : α → E → Ω → ℂ}

/-- `∑_{n ≤ 11}` of the cumulants of `A + v`. -/
noncomputable def lsA_QT (μ : Measure Ω) (A v : α → E → Ω → ℂ) (Y : Finset α) (χ : E) : ℝ := ∑ n ∈ Icc 1 11, lsA_mb (lsA_mo μ (fun a χ o => A a χ o + v a χ o) χ) Y n
/-- The mean of `v`. -/
noncomputable def lsA_QV (μ : Measure Ω) (v : α → E → Ω → ℂ) (Y : Finset α) (χ : E) : ℝ := lsA_mb (lsA_mo μ v χ) Y 1
/-- The second cumulant of `A`. -/
noncomputable def lsA_QA (μ : Measure Ω) (A : α → E → Ω → ℂ) (Y : Finset α) (χ : E) : ℝ := lsA_mb (lsA_mo μ A χ) Y 2
/-- The remainder. -/
noncomputable def lsA_ER (G : SimpleGraph α) (μ : Measure Ω) (A v : α → E → Ω → ℂ) (a : Finset α → E → ℂ) (Y : Finset α) (χ : E) : ℝ :=
  (ln_F G (fun Z => a Z χ) Y).re - lsA_QT μ A v Y χ

lemma lsA_T_re (p : Seminorm ℝ E) {U : Set E} (hU : IsOpen U) {F : E → ℂ} {f : E → ℝ} (hF : ContDiffOn ℝ ∞ F U) (h : ∀ χ ∈ U, f χ = (F χ).re) :
    ContDiffOn ℝ ∞ f U ∧ ∀ χ ∈ U, norm_T p f χ ≤ norm_T p F χ := by
  refine ⟨(Complex.reCLM.contDiff.comp_contDiffOn hF).congr h, fun χ hχ => ?_⟩
  rw [ln_T_congrU hU p h hχ]
  have := ln_T_lin hU p hχ ⊤ (by simp) Complex.reCLM zero_le_one (fun f _ => by rw [one_mul]; exact Complex.abs_re_le_norm f) hF fun _ _ => trivial
  simpa using this

/-- The pairs that belong to `Q3`. -/
def lsA_J3 : Finset (ℕ × ℕ) := (lsA_J.erase (2, 0)).erase (0, 1)

variable {U : Set E}
/-- **Lemma 15, gas part**: the polynomial part. -/
theorem lsA_gas_Q (H₁ : lsA_Hyp G p₁ μ A v) (hU : IsOpen U) {ρ₁ σ₁ ρ₂ : ℝ} (r1 : 1 ≤ ρ₁) (s1 : 1 ≤ σ₁) (r2 : 0 < ρ₂)
    (h1 : ∀ Y, Conn G Y → ∀ χ ∈ U, ∑ x ∈ lsA_I α, ENNReal.ofReal (ρ₁ ^ x.1 * σ₁ ^ x.2) * norm_T p₁ (lsA_c μ A v x Y) χ ≤ ENNReal.ofReal (lsA_x0 ^ Y.card))
    (h2 : ∀ Y, Conn G Y → ∀ χ ∈ U, ∑ x ∈ lsA_I α, ENNReal.ofReal (ρ₂ ^ x.1 * ρ₂ ^ x.2) * norm_T p₂ (lsA_c μ A v x Y) χ ≤ ENNReal.ofReal (lsA_x0 ^ Y.card)) (Y : Finset α) :
    ∀ χ ∈ U, norm_T p₁ (fun χ => lsA_QT μ A v Y χ - lsA_QV μ v Y χ - lsA_QA μ A Y χ) χ ≤
      ENNReal.ofReal (144 * (ρ₁⁻¹ ^ 3 + ρ₁⁻¹ * σ₁⁻¹ + σ₁⁻¹ ^ 2)) * ENNReal.ofReal (4 / 400000) ^ Y.card := by
  have x0 : ∀ n : ℕ, lsA_x0 ^ n ≤ 2 * lsA_x0 ^ n := fun n => le_mul_of_one_le_left (by unfold lsA_x0; positivity) one_le_two
  have L1 : ln_Act2 G 80 p₁ U (1/2) 400000 ρ₁ σ₁ (lsA_I α) (lsA_c μ A v) := lsA_mkAct H₁.hG H₁.hdeg hU (fun x Y => (H₁.cs x Y).contDiffOn) (by linarith) (by linarith)
    fun Y hY χ hχ => (h1 Y hY χ hχ).trans (ENNReal.ofReal_le_ofReal (x0 _))
  have L2 : ln_Act2 G 80 p₂ U (1/2) 400000 ρ₂ 1 (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v)) := lsA_mkAct H₁.hG H₁.hdeg hU (fun x Y => (ContDiff.sum fun y _ => H₁.cs y Y).contDiffOn) r2 one_pos
    fun Y hY χ hχ => ((lsA_dc_T p₂ H₁.cs Y χ).trans (h2 Y hY χ hχ)).trans (ENNReal.ofReal_le_ofReal (x0 _))
  obtain ⟨T1, T2⟩ := ln_app_tt L1 Y
  set c2 := ln_c2 G (lsA_I α) (lsA_c μ A v) Y with hc2
  -- the coefficient of order `(1,0)` vanishes
  have c10 : ∀ χ ∈ U, c2 1 0 χ = 0 := fun χ hχ => by
    rw [hc2, (H₁.cum2 L1 Y hχ le_rfl (by norm_num)).1]
    have : lsA_mb (lsA_mo μ A χ) Y 1 = 0 := by
      refine sum_eq_zero fun V _ => ?_
      have : lsA_mo μ A χ V 1 = 0 := by
        simp only [lsA_mo, pow_one]
        have hi : ∀ a ∈ V, Integrable (fun o => (A a χ o).re) μ := fun a _ => (((H₁.hA a).ex H₁.hp H₁.hC).1 χ).re
        rw [integral_finsetSum _ hi, sum_eq_zero fun a _ => H₁.mean a χ]
      simp [sh_cum_one, this]
    rw [this]; simp
  have key : ∀ χ ∈ U, ((lsA_QT μ A v Y χ - lsA_QV μ v Y χ - lsA_QA μ A Y χ : ℝ) : ℂ) = ∑ x ∈ lsA_J3.erase (1, 0), c2 x.1 x.2 χ := fun χ hχ => by
    have e1 : ((lsA_QT μ A v Y χ : ℝ) : ℂ) = ∑ x ∈ lsA_J, c2 x.1 x.2 χ := by
      rw [lsA_QT]; push_cast
      rw [sum_congr rfl fun n hn => (H₁.cum1 L2 Y hχ (mem_Icc.1 hn).1 (mem_Icc.1 hn).2).symm.trans (T2 χ hχ n), sum_sigma']
      refine sum_bij' (fun s _ => s.2) (fun κ _ => ⟨κ.1 + κ.2, κ⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨k, κ⟩ hs
        simp only [mem_sigma, mem_Icc, Finset.HasAntidiagonal.mem_antidiagonal] at hs
        exact lsA_mem_J.2 (show 1 ≤ κ.1 + κ.2 ∧ κ.1 + κ.2 ≤ 11 by omega)
      · intro κ hκ
        have := lsA_mem_J.1 hκ
        exact mem_sigma.2 ⟨mem_Icc.2 this, Finset.HasAntidiagonal.mem_antidiagonal.2 rfl⟩
      · rintro ⟨k, κ⟩ hs
        simp only [mem_sigma, mem_Icc, Finset.HasAntidiagonal.mem_antidiagonal] at hs
        obtain ⟨-, rfl⟩ := hs; rfl
      · intro κ _; rfl
      · intro κ _; rfl
    have j1 : ((2, 0) : ℕ × ℕ) ∈ lsA_J := lsA_mem_J.2 (by norm_num)
    have j2 : ((0, 1) : ℕ × ℕ) ∈ lsA_J.erase (2, 0) := mem_erase.2 ⟨by simp, lsA_mem_J.2 (by norm_num)⟩
    have j3 : ((1, 0) : ℕ × ℕ) ∈ lsA_J3 := mem_erase.2 ⟨by simp, mem_erase.2 ⟨by simp, lsA_mem_J.2 (by norm_num)⟩⟩
    push_cast
    rw [e1, lsA_QV, lsA_QA, ← (H₁.cum2 L1 Y hχ (n := 2) (by norm_num) (by norm_num)).1, ← (H₁.cum2 L1 Y hχ (n := 2) (by norm_num) (by norm_num)).2,
      ← add_sum_erase _ _ j1, ← add_sum_erase _ _ j2]
    have := add_sum_erase lsA_J3 (fun x => c2 x.1 x.2 χ) j3
    simp only [c10 χ hχ, zero_add] at this
    rw [this, lsA_J3]; ring
  intro χ hχ
  have hs : ContDiffOn ℝ ∞ (fun χ => ∑ x ∈ lsA_J3.erase (1, 0), c2 x.1 x.2 χ) U := ContDiffOn.sum fun x _ => (T1 x.1 x.2).1
  refine ((lsA_T_re p₁ hU hs fun χ hχ => by rw [← key χ hχ, Complex.ofReal_re]).2 χ hχ).trans ?_
  refine (ln_T_sum hU p₁ hχ _ fun x _ => (T1 x.1 x.2).1).trans ?_
  refine (sum_le_sum fun x _ => (T1 x.1 x.2).2 χ hχ).trans ?_
  rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have a1 : ρ₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ r1
  have a2 : σ₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ s1
  have b1 : 0 ≤ ρ₁⁻¹ := by positivity
  have b2 : 0 ≤ σ₁⁻¹ := by positivity
  have each : ∀ x ∈ lsA_J3.erase (1, 0), ρ₁⁻¹ ^ x.1 * σ₁⁻¹ ^ x.2 ≤ ρ₁⁻¹ ^ 3 + ρ₁⁻¹ * σ₁⁻¹ + σ₁⁻¹ ^ 2 := by
    rintro ⟨i, j⟩ hx
    simp only [lsA_J3, mem_erase, lsA_mem_J, ne_eq, Prod.mk.injEq] at hx
    have c1 : 0 ≤ ρ₁⁻¹ ^ 3 := by positivity
    have c2 : 0 ≤ ρ₁⁻¹ * σ₁⁻¹ := by positivity
    have c3 : 0 ≤ σ₁⁻¹ ^ 2 := by positivity
    have pw : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → ∀ {m n : ℕ}, m ≤ n → y ^ n ≤ y ^ m := fun h0 h1 _ _ h => pow_le_pow_of_le_one h0 h1 h
    dsimp only
    rcases Nat.eq_zero_or_pos i with hi | hi
    · have : 2 ≤ j := by omega
      calc _ ≤ 1 * σ₁⁻¹ ^ 2 := mul_le_mul (pow_le_one₀ b1 a1) (pw b2 a2 this) (by positivity) zero_le_one
        _ ≤ _ := by linarith
    rcases Nat.eq_zero_or_pos j with hj | hj
    · have : 3 ≤ i := by omega
      calc _ ≤ ρ₁⁻¹ ^ 3 * 1 := mul_le_mul (pw b1 a1 this) (pow_le_one₀ b2 a2) (by positivity) (by positivity)
        _ ≤ _ := by linarith
    · calc _ ≤ ρ₁⁻¹ ^ 1 * σ₁⁻¹ ^ 1 := mul_le_mul (pw b1 a1 hi) (pw b2 a2 hj) (by positivity) (by positivity)
        _ ≤ _ := by rw [pow_one, pow_one]; linarith
  refine (sum_le_card_nsmul _ _ _ each).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (lsA_J3.erase (1, 0)).card ≤ 144 := by
    refine (card_le_card (t := range 12 ×ˢ range 12) fun x hx => ?_).trans (by simp)
    have := lsA_mem_J.1 (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx)))
    simp only [mem_product, mem_range]; omega
  exact_mod_cast this
end Rg
