module

public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Global solutions of ordinary differential equations with a Lipschitz field

Mathlib's Picard-Lindelöf theorem is local.  For a field that is Lipschitz with one constant the time step does not depend on the initial value, and the steps can be put together.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal

namespace DSTriviality.Src

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma ode_step {v : ℝ → E → E} {Λ : ℝ≥0} (hL : ∀ t, LipschitzWith Λ (v t)) (hc : ∀ x, Continuous fun t => v t x) {ε : ℝ} (e0 : 0 ≤ ε) (he : Λ * ε ≤ 1 / 2) (c : ℝ) (x : E) :
    ∃ α : ℝ → E, α c = x ∧ ∀ t ∈ Icc c (c + ε), HasDerivWithinAt α (v t (α t)) (Icc c (c + ε)) t := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc c (c + ε)) (hc x).continuousOn
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA c ⟨le_rfl, by linarith⟩)
  set a : ℝ≥0 := ⟨2 * A * ε, by positivity⟩
  set L : ℝ≥0 := ⟨A + Λ * (2 * A * ε), by positivity⟩
  have p : IsPicardLindelof v (tmin := c) (tmax := c + ε) ⟨c, le_rfl, by linarith⟩ x a 0 L Λ := by
    refine ⟨fun t _ => (hL t).lipschitzOnWith, fun y _ => (hc y).continuousOn, fun t ht y hy => ?_, ?_⟩
    · have h1 := (hL t).dist_le_mul y x
      rw [dist_eq_norm] at h1
      have h2 : dist y x ≤ 2 * A * ε := hy
      have h3 := norm_add_le (v t y - v t x) (v t x)
      rw [sub_add_cancel] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 Λ.2
      have h5 := hA t ht
      change _ ≤ A + Λ * (2 * A * ε)
      linarith [show (Λ:ℝ) * dist y x ≤ Λ * (2 * A * ε) from h4]
    · change (A + Λ * (2 * A * ε)) * max (c + ε - c) (c - c) ≤ 2 * A * ε - 0
      rw [add_sub_cancel_left, sub_self, max_eq_left e0]
      have := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * A * ε)
      nlinarith
  exact p.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma ode_steps {v : ℝ → E → E} {Λ : ℝ≥0} (hL : ∀ t, LipschitzWith Λ (v t)) (hc : ∀ x, Continuous fun t => v t x) {ε : ℝ} (e0 : 0 ≤ ε) (he : Λ * ε ≤ 1 / 2) (x : E) (n : ℕ) :
    ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Icc 0 (n * ε), HasDerivWithinAt α (v t (α t)) (Icc 0 (n * ε)) t := by
  induction n with
  | zero =>
    refine ⟨fun _ => x, rfl, fun t ht => ?_⟩
    simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff] at ht ⊢
    rw [ht]
    exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_subsingleton subsingleton_singleton)
  | succ n ih =>
    obtain ⟨α, a0, ha⟩ := ih
    obtain ⟨β, b0, hb⟩ := ode_step hL hc e0 he (n * ε) (α (n * ε))
    have ne : 0 ≤ n * ε := by positivity
    have e : ((n + 1 : ℕ) : ℝ) * ε = n * ε + ε := by push_cast; ring
    rw [e]
    set γ : ℝ → E := fun t => if t ≤ n * ε then α t else β t with hγ
    have g1 : ∀ t ∈ Icc 0 (n * ε), γ t = α t := fun t ht => ite_eq_left ht.2
    have g2 : ∀ t ∈ Icc (n * ε) (n * ε + ε), γ t = β t := fun t ht => by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, hγ]; simp only [le_refl, ite_true]; exact b0.symm
      · exact ite_eq_right (not_le.2 h)
    refine ⟨γ, by rw [g1 0 ⟨le_rfl, ne⟩, a0], fun t ht => ?_⟩
    rw [← Icc_union_Icc_eq_Icc ne (by linarith : n * ε ≤ n * ε + ε)]
    refine HasDerivWithinAt.union ?_ ?_
    · by_cases h : t ∈ Icc 0 (n * ε)
      · rw [g1 t h]; exact (ha t h).congr g1 (g1 t h)
      · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_notMem_closure (by rwa [isClosed_Icc.closure_eq]))
    · by_cases h : t ∈ Icc (n * ε) (n * ε + ε)
      · rw [g2 t h]; exact (hb t h).congr g2 (g2 t h)
      · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_notMem_closure (by rwa [isClosed_Icc.closure_eq]))

/-- **A solution on `[0, T]`.** -/
theorem ode_global {v : ℝ → E → E} {Λ : ℝ≥0} (hL : ∀ t, LipschitzWith Λ (v t)) (hc : ∀ x, Continuous fun t => v t x) {T : ℝ} (T0 : 0 ≤ T) (x : E) :
    ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt α (v t (α t)) (Icc 0 T) t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Λ * T)
  have L0 : (0:ℝ) ≤ Λ := Λ.2
  have n0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨α, a0, ha⟩ := ode_steps hL hc (ε := T / n) (by positivity) (by rw [mul_div_assoc', div_le_iff₀ n0]; linarith) x n
  rw [mul_div_cancel₀ _ n0.ne'] at ha
  exact ⟨α, a0, ha⟩

end DSTriviality.Src
