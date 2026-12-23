import DSTriviality.OneLoopLaw
import DSTriviality.HeavyFields
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The coupling window of Theorem 4

With `V G_L = ∑ d_n / (n(n+3))` and `V I₂ = ∑ d_n / (n(n+3))²`, the window `3 λ G_L + κ₋ √λ ≤ 4 (1-η)` gives
`λ = O(L⁻²)`, `I₂ = O(log L)` and so `λ^{1/4} I₂ → 0`.  The multiplicities `d_n` are taken as given.
Here `λ = ℓ⁴`.
-/

open MeasureTheory Filter Topology Real

namespace DSTriviality

/-- `V G_L`. -/
noncomputable def sumG (L : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 L, mult n / ((n : ℝ) * (n + 3))

/-- `V I₂`. -/
noncomputable def sumI (L : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 L, mult n / ((n : ℝ) * (n + 3)) ^ 2

lemma sumG_nonneg (L : ℕ) : 0 ≤ sumG L :=
  Finset.sum_nonneg fun n _ => by unfold mult; positivity

lemma sumI_nonneg (L : ℕ) : 0 ≤ sumI L :=
  Finset.sum_nonneg fun n _ => by unfold mult; positivity

/-- The variance grows at least like `L²`. -/
theorem sumG_ge (L : ℕ) : (L : ℝ) ^ 2 / 6 ≤ sumG L := by
  induction L with
  | zero => simp [sumG]
  | succ L ih =>
    unfold sumG at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
    have t : ((L : ℝ) + 1) / 3 ≤ mult (L + 1) / (((L + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) + 3)) := by
      unfold mult; push_cast
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_nonneg hL hL, mul_nonneg (mul_nonneg hL hL) hL]
    push_cast at t ⊢
    nlinarith

/-- The sum behind `I₂` grows at most like `log L`. -/
theorem sumI_le (L : ℕ) : sumI L ≤ 1 + log L := by
  refine le_trans ?_ (harmonic_le_one_add_log L)
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine Finset.sum_le_sum fun n hn => ?_
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
  have h0 : (0:ℝ) < n := by linarith
  unfold mult
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) h0]
  nlinarith [pow_pos h0 2, pow_pos h0 3, pow_pos h0 4]

/-- The window gives `ℓ ≤ C / √L`. -/
lemma window_bound {V l κ : ℝ} (hV : 0 < V) (hl : 0 < l) {L : ℕ}
    (w : 3 * l ^ 4 * (sumG L / V) + max (-κ) 0 * l ^ 2 ≤ 4) :
    l ^ 4 * (sumG L / V) ≤ 4 / 3 ∧ l * √L ≤ √(8 * V + 1) := by
  have h1 : l ^ 4 * (sumG L / V) ≤ 4 / 3 := by
    have : 0 ≤ max (-κ) 0 * l ^ 2 := by positivity
    linarith
  refine ⟨h1, Real.le_sqrt_of_sq_le ?_⟩
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have h2 : l ^ 4 * sumG L ≤ 4 / 3 * V := by
    rwa [← mul_div_assoc, div_le_iff₀ hV] at h1
  have h3 : l ^ 4 * ((L : ℝ) ^ 2 / 6) ≤ l ^ 4 * sumG L := by gcongr; exact sumG_ge L
  rw [mul_pow, Real.sq_sqrt hL]
  nlinarith [sq_nonneg (l ^ 2 * L - 1)]

/-- **Law of the constant mode in Theorem 4, from the window.**  As `oneloop_law`, but the conditions on `λ`, `λ G_L` and
`λ^{1/4} I₂` are derived from `3 λ G_L + κ₋ √λ ≤ 4`.  The variance bounds remain a hypothesis. -/
theorem oneloop_law_window {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hV : 0 < vol μ) (κ γ : ℝ) (hγ : 0 ≤ γ) {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]
    (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)] (ψ : ∀ L, Ω L → X → ℝ) (ℓ : ℕ → ℝ)
    (h : ∀ L, WickField μ (P L) (ψ L) (sumG L / vol μ))
    (vb : ∀ L, VarianceBounds μ (P L) (ψ L) (sumG L / vol μ) (ℓ L) κ γ (sumI L / vol μ))
    (hℓ : ∀ L, 0 < ℓ L)
    (window : ∀ L, 3 * ℓ L ^ 4 * (sumG L / vol μ) + max (-κ) 0 * ℓ L ^ 2 ≤ 4)
    (F : ℝ → ℝ) (hF : Measurable F) (hF1 : ∀ s, |F s| ≤ 1) :
    Tendsto (fun L => ctExpect μ (P L) (ψ L) (sumG L / vol μ) (ℓ L) κ F) atTop
      (𝓝 ((∫ s, F s * exp (-(vol μ * (s ^ 4 / 4 + κ * s ^ 2 / 2))))
        / ∫ s, exp (-(vol μ * (s ^ 4 / 4 + κ * s ^ 2 / 2))))) := by
  set C := √(8 * vol μ + 1) with hC
  have bd := fun L => window_bound hV (hℓ L) (window L)
  have cast : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have le : ∀ᶠ L : ℕ in atTop, ℓ L ≤ C * (√(L : ℝ))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    have : 0 < √(L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
    rw [← div_eq_mul_inv, le_div_iff₀ this]
    exact (bd L).2
  have inv0 : Tendsto (fun L : ℕ => (√(L : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp cast).inv_tendsto_atTop
  have log0 : Tendsto (fun L : ℕ => log (L : ℝ) * (√(L : ℝ))⁻¹) atTop (𝓝 0) := by
    have := ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero).comp cast
    refine this.congr fun L => ?_
    simp only [Function.comp, Real.sqrt_eq_rpow, div_eq_mul_inv]
  refine oneloop_law hV κ γ (4 / 3) hγ P ψ _ ℓ _ h vb (fun L => div_nonneg (sumG_nonneg L) hV.le)
    (fun L => div_nonneg (sumI_nonneg L) hV.le) hℓ ?_ (fun L => (bd L).1) ?_ F hF hF1
  · exact squeeze_zero' (Eventually.of_forall fun L => (hℓ L).le) le (by simpa using inv0.const_mul C)
  · refine squeeze_zero' (Eventually.of_forall fun L => mul_nonneg (hℓ L).le (div_nonneg (sumI_nonneg L) hV.le))
      (g := fun L : ℕ => C / vol μ * ((√(L : ℝ))⁻¹ + log (L : ℝ) * (√(L : ℝ))⁻¹)) ?_
      (by simpa using (inv0.add log0).const_mul (C / vol μ))
    filter_upwards [le] with L hL
    have a : sumI L / vol μ ≤ (1 + log L) / vol μ := by gcongr; exact sumI_le L
    calc ℓ L * (sumI L / vol μ) ≤ C * (√(L : ℝ))⁻¹ * ((1 + log L) / vol μ) :=
          mul_le_mul hL a (div_nonneg (sumI_nonneg L) hV.le) (by positivity)
      _ = _ := by ring

end DSTriviality
