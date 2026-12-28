import FixedCoupling.RgLsA12
import FixedCoupling.RgLnG10
import FixedCoupling.RgShDef3
/-!
Package S4b (first half), part 19: cumulants. If `Ξ = e^ℓ` near `0`, `ℓ(0) = 0`, and `μ_k = Ξ^{(k)}(0)` for `k ≤ N`, then `ℓ^{(n)}(0) = sh_cum μ n` for `1 ≤ n ≤ N`.
The truncated exponentials `∏_{a ∈ V} (1 + P(t A_a, t v_a))` have the moments of `∑_{a ∈ V} (A_a + v_a)` up to order `11`.
-/
open Finset MeasureTheory Filter Topology
open scoped ContDiff Nat
namespace Rg

theorem lsA_cum {Ξ ℓ : ℂ → ℂ} (hℓ : AnalyticAt ℂ ℓ 0) (h0 : ℓ 0 = 0) (he : ∀ᶠ t in 𝓝 0, Ξ t = Complex.exp (ℓ t)) {m : ℕ → ℝ} {N : ℕ}
    (hm : ∀ k ≤ N, iteratedDeriv k Ξ 0 = m k) : ∀ n, 1 ≤ n → n ≤ N → iteratedDeriv n ℓ 0 = sh_cum m n := by
  have hΞ : AnalyticAt ℂ Ξ 0 := hℓ.cexp.congr (he.mono fun t h => h.symm)
  have hd : deriv Ξ =ᶠ[𝓝 0] fun t => deriv ℓ t * Ξ t := by
    filter_upwards [he.eventually_nhds, hℓ.eventually_analyticAt] with t h1 h2
    rw [Filter.EventuallyEq.deriv_eq h1, h1.self_of_nhds]
    rw [(h2.differentiableAt.hasDerivAt.cexp).deriv, mul_comm]
  have hz : Ξ 0 = 1 := by rw [he.self_of_nhds, h0, Complex.exp_zero]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e1 : iteratedDeriv (n + 1) Ξ 0 = ∑ i ∈ range (n + 1), (n.choose i : ℂ) * iteratedDeriv i (deriv ℓ) 0 * iteratedDeriv (n - i) Ξ 0 := by
      rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n]
      exact iteratedDeriv_mul (hℓ.deriv.contDiffAt) hΞ.contDiffAt
    simp only [← iteratedDeriv_succ'] at e1
    rw [sum_range_succ, hm _ hn, Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, hz, Nat.cast_one, one_mul, mul_one] at e1
    rw [sh_cum, eq_sub_of_add_eq' e1.symm]
    push_cast
    congr 1
    rw [← Fin.sum_univ_eq_sum_range fun i => (n.choose i : ℂ) * iteratedDeriv (i + 1) ℓ 0 * iteratedDeriv (n - i) Ξ 0]
    refine sum_congr rfl fun i _ => ?_
    have hi := i.2
    rw [ih (i + 1) (by omega) (by omega) (by omega), hm _ (by omega)]

/-- The truncated exponential. -/
noncomputable def lsA_te (x : ℂ) : Polynomial ℂ := ∑ k ∈ range 12, Polynomial.C (x ^ k / (k ! : ℂ)) * Polynomial.X ^ k
lemma lsA_te_coeff (x : ℂ) {n : ℕ} (hn : n ≤ 11) : (lsA_te x).coeff n = x ^ n / n ! := by
  rw [lsA_te, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, if_pos (mem_range.2 (by omega))]
lemma lsA_te_prod {α : Type*} [DecidableEq α] (V : Finset α) (x : α → ℂ) : ∀ n ≤ 11, (∏ a ∈ V, lsA_te (x a)).coeff n = (∑ a ∈ V, x a) ^ n / n ! := by
  induction V using Finset.induction_on with
  | empty =>
    intro n _
    rcases n with _ | n
    · simp
    · simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    intro n hn
    rw [prod_insert ha, sum_insert ha, Polynomial.coeff_mul, add_pow, sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [lsA_te_coeff _ (by omega), ih _ (by omega)]
    have h1 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h3 : ((n - k) ! : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
    have h4 : (n.choose k : ℂ) * k ! * (n - k) ! = n ! := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
    field_simp
    rw [← h4]; ring

/-- `1 + P(t A, t v) = ∑_{k ≤ 11} t^k (A+v)^k / k!`. -/
lemma lsA_te_P (t A v : ℂ) : 1 + lsA_P (t * A) (t * v) = (lsA_te (A + v)).eval t := by
  have h : ∀ k ∈ range 12, (A + v) ^ k / (k ! : ℂ) = ∑ κ ∈ antidiagonal k, lsA_mon κ A v := fun k _ => by
    rw [add_pow, sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have h1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : (i ! : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    have h3 : ((k - i) ! : ℂ) ≠ 0 := by exact_mod_cast (k - i).factorial_ne_zero
    have h4 : (k.choose i : ℂ) * i ! * (k - i) ! = k ! := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ k)
    rw [lsA_mon]
    field_simp
    rw [← h4]; ring
  rw [lsA_te, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have e1 : ∀ k ∈ range 12, (A + v) ^ k / (k ! : ℂ) * t ^ k = ∑ κ ∈ antidiagonal k, lsA_mon κ (t * A) (t * v) := fun k hk => by
    rw [h k hk, sum_mul]
    refine sum_congr rfl fun κ hκ => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hκ, pow_add]; simp only [lsA_mon, mul_pow]; ring
  rw [sum_congr rfl e1, sum_range_succ', add_comm]
  congr 1
  swap
  · simp [lsA_mon]
  · rw [lsA_P, sum_sigma']
    refine sum_bij' (fun κ _ => ⟨κ.1 + κ.2 - 1, κ⟩) (fun s _ => s.2) ?_ ?_ ?_ ?_ ?_
    · intro κ hκ
      have := lsA_mem_J.1 hκ
      simp only [mem_sigma, mem_range, Finset.HasAntidiagonal.mem_antidiagonal]; omega
    · rintro ⟨k, κ⟩ hs
      simp only [mem_sigma, mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hs
      exact lsA_mem_J.2 (show 1 ≤ κ.1 + κ.2 ∧ κ.1 + κ.2 ≤ 11 by omega)
    · intro κ _; rfl
    · rintro ⟨k, κ⟩ hs
      simp only [mem_sigma, mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hs
      have : κ.1 + κ.2 - 1 = k := by omega
      subst this; rfl
    · intro κ _; rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- **Moments of the truncated product.** -/
theorem lsA_mg {α : Type*} [DecidableEq α] (V : Finset α) {A v : α → Ω → ℂ} (hi : ∀ n, Integrable (fun o => (∏ a ∈ V, lsA_te (A a o + v a o)).coeff n) μ) {n : ℕ} (hn : n ≤ 11) :
    iteratedDeriv n (fun t => ∫ o, ∏ a ∈ V, (1 + lsA_P (t * A a o) (t * v a o)) ∂μ) 0 = ∫ o, (∑ a ∈ V, (A a o + v a o)) ^ n ∂μ := by
  have hdeg : ∀ o, (∏ a ∈ V, lsA_te (A a o + v a o)).natDegree < 12 * V.card + 1 := fun o => by
    refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine (sum_le_card_nsmul _ _ 12 fun a _ => ?_).trans (by simp [mul_comm])
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hk; omega)
  have e : ∀ t : ℂ, ∫ o, ∏ a ∈ V, (1 + lsA_P (t * A a o) (t * v a o)) ∂μ = ∑ i ∈ range (12 * V.card + 1), t ^ i * ∫ o, (∏ a ∈ V, lsA_te (A a o + v a o)).coeff i ∂μ := fun t => by
    simp only [lsA_te_P, ← Polynomial.eval_prod]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (hi i).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun o => ?_)
    dsimp only
    rw [Polynomial.eval_eq_sum_range' (hdeg o)]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have h := ln_coeff (h := fun t => ∫ o, ∏ a ∈ V, (1 + lsA_P (t * A a o) (t * v a o)) ∂μ) (b := fun i => if i ∈ range (12 * V.card + 1) then ∫ o, (∏ a ∈ V, lsA_te (A a o + v a o)).coeff i ∂μ else 0)
    zero_lt_one (fun t _ => by
      rw [e t]
      have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (f := fun i => t ^ i * if i ∈ range (12 * V.card + 1) then ∫ o, (∏ a ∈ V, lsA_te (A a o + v a o)).coeff i ∂μ else 0) (s := range (12 * V.card + 1))
        (fun b hb => by rw [if_neg hb, mul_zero])
      rwa [sum_congr rfl fun i hi => by rw [if_pos hi]] at this) n
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (if n ∈ range (12 * V.card + 1) then ∫ o, (∏ a ∈ V, lsA_te (A a o + v a o)).coeff n ∂μ else 0) = ∫ o, (∏ a ∈ V, lsA_te (A a o + v a o)).coeff n ∂μ := by
    split_ifs with q
    · rfl
    · have : ∀ o, (∏ a ∈ V, lsA_te (A a o + v a o)).coeff n = 0 := fun o => Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg o; have := not_lt.1 fun h => q (mem_range.2 h); omega)
      simp [this]
  rw [h2] at h
  have h3 : iteratedDeriv n (fun t => ∫ o, ∏ a ∈ V, (1 + lsA_P (t * A a o) (t * v a o)) ∂μ) 0 = n ! * ∫ o, (∏ a ∈ V, lsA_te (A a o + v a o)).coeff n ∂μ := by
    rw [← h, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]
  rw [h3]
  simp only [lsA_te_prod V _ n hn]
  rw [integral_div]; field_simp
end Rg
