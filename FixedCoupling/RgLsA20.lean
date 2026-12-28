import FixedCoupling.RgLsA19
/-!
Package S4b (first half), part 20: the polymer gas, abstractly: activities, their expansion in the two parameters, cumulants of the cluster functions.
-/
open Finset MeasureTheory Filter Topology
open scoped ContDiff Nat
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {α : Type*} [LinearOrder α] {G : SimpleGraph α}

/-- Geometric sums over the polymers through a block. -/
def lsA_Geo (G : SimpleGraph α) : Prop := ∀ (b : α) (V : Finset α) (f : Finset α → ℝ≥0∞) (A x : ℝ), 0 ≤ A → 0 ≤ x → 12800 * x ≤ 1 →
  (∀ Y, b ∈ Y → Conn G Y → f Y ≤ ENNReal.ofReal (A * x ^ Y.card)) → ∑ Y ∈ ln_thr G b V, f Y ≤ ENNReal.ofReal (12800 * A * x)
/-- The base of the activities. -/
noncomputable def lsA_x0 : ℝ := 1 / 10 ^ 36

variable {p : Seminorm ℝ E} {U : Set E} {ρ σ : ℝ} {I : Finset (ℕ × ℕ)} {a : ℕ × ℕ → Finset α → E → ℂ}
theorem lsA_mkAct (hG : lsA_Geo G) (hdeg : ∀ b, ∃ s : Finset α, s.card ≤ 80 ∧ ∀ c, G.Adj b c → c ∈ s) (hU : IsOpen U) (hs : ∀ x Y, ContDiffOn ℝ ∞ (a x Y) U) (hρ : 0 < ρ) (hσ : 0 < σ)
    (h : ∀ Y, Conn G Y → ∀ χ ∈ U, ∑ x ∈ I, ENNReal.ofReal (ρ ^ x.1 * σ ^ x.2) * norm_T p (a x Y) χ ≤ ENNReal.ofReal (2 * lsA_x0 ^ Y.card)) :
    ln_Act2 G 80 p U (1/2) 400000 ρ σ I a where
  op := hU
  deg := hdeg
  sm := hs
  k0 := by norm_num
  k1 := le_rfl
  hR := by norm_num
  hρ := hρ
  hσ := hσ
  sum := fun χ hχ V b => by
    refine (hG b V _ 2 ((2 ^ 81 * 400000) * lsA_x0) (by norm_num) (by unfold lsA_x0; norm_num) (by unfold lsA_x0; norm_num) fun Y _ hY => ?_).trans (ENNReal.ofReal_le_ofReal (by unfold lsA_x0; norm_num))
    refine (mul_le_mul_right (h Y hY χ hχ) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow (2 ^ 81 * 400000) lsA_x0]; ring

lemma lsA_an1 (H : ln_Act2 G 80 p U (1/2) 400000 ρ σ I a) (Y : Finset α) {χ : E} (hχ : χ ∈ U) {t' : ℂ} (ht' : ‖t'‖ ≤ σ) : AnalyticAt ℂ (fun t => ln_Ft G I a Y t t' χ) 0 := by
  obtain ⟨Φ, -, h⟩ := ln_core H Y
  obtain ⟨e1, -, e3, -⟩ := h χ hχ
  have h1 : DifferentiableOn ℂ (fun t => ln_Ft G I a Y t t' χ) (Metric.ball 0 ρ) := by
    refine (e3 ((), ⟨t', by simpa using ht'⟩)).congr fun t ht => ?_
    rw [e1, ln_in_val H.hρ.le (by simpa using (Metric.mem_ball.1 ht).le)]
  exact h1.analyticAt (Metric.ball_mem_nhds 0 H.hρ)
lemma lsA_an2 (H : ln_Act2 G 80 p U (1/2) 400000 ρ σ I a) (Y : Finset α) {χ : E} (hχ : χ ∈ U) : AnalyticAt ℂ (fun t => ln_Ft G I a Y 0 t χ) 0 := by
  obtain ⟨Φ, -, h⟩ := ln_core H Y
  obtain ⟨e1, -, -, e4⟩ := h χ hχ
  have h1 : DifferentiableOn ℂ (fun t => ln_Ft G I a Y 0 t χ) (Metric.ball 0 σ) := by
    refine (e4 ⟨0, by simpa using H.hρ.le⟩).congr fun t ht => ?_
    rw [e1, ln_in_val H.hσ.le (by simpa using (Metric.mem_ball.1 ht).le)]
  exact h1.analyticAt (Metric.ball_mem_nhds 0 H.hσ)

/-- The Möbius transform of the cumulants. -/
noncomputable def lsA_mb (m : Finset α → ℕ → ℝ) (Y : Finset α) (n : ℕ) : ℝ := ∑ V ∈ Y.powerset, (-1 : ℝ) ^ (Y \ V).card * (sh_cum (m V) n / n !)

/-- **Cumulants of the cluster functions.** -/
theorem lsA_cumF {w : ℂ → Finset α → ℂ} {m : Finset α → ℕ → ℝ} {Y : Finset α} (h1 : ∀ V ⊆ Y, ∀ᶠ t in 𝓝 0, ln_Xi G (w t) V = Complex.exp (∑ Z ∈ V.powerset, ln_F G (w t) Z))
    (h2 : ∀ Z ⊆ Y, AnalyticAt ℂ (fun t => ln_F G (w t) Z) 0) (h3 : ∀ V ⊆ Y, ln_Xi G (w 0) V = 1) (h4 : ∀ V ⊆ Y, ∀ k ≤ 11, iteratedDeriv k (fun t => ln_Xi G (w t) V) 0 = m V k)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 11) : (n ! : ℂ)⁻¹ * iteratedDeriv n (fun t => ln_F G (w t) Y) 0 = lsA_mb m Y n := by
  have hL0 : ∀ V ⊆ Y, ln_L G (w 0) V = 0 := fun V hV => by
    unfold ln_L
    refine sum_eq_zero fun b _ => ?_
    rw [h3 _ ((filter_subset _ _).trans hV), h3 _ ((filter_subset _ _).trans hV)]; simp
  have hLa : ∀ V ⊆ Y, AnalyticAt ℂ (fun t => ln_L G (w t) V) 0 := fun V hV => by
    have e : (fun t => ln_L G (w t) V) = fun t => ∑ Z ∈ V.powerset, ln_F G (w t) Z := by funext t; rw [ln_F_sum]
    rw [e]
    exact Finset.analyticAt_fun_sum _ fun Z hZ => h2 Z ((mem_powerset.1 hZ).trans hV)
  have hc : ∀ V ⊆ Y, iteratedDeriv n (fun t => ln_L G (w t) V) 0 = sh_cum (m V) n := fun V hV => by
    refine lsA_cum (Ξ := fun t => ln_Xi G (w t) V) (N := 11) (hLa V hV) (hL0 V hV) ?_ (h4 V hV) n hn hn'
    simpa only [ln_F_sum] using h1 V hV
  have e : (fun t => ln_F G (w t) Y) = fun t => ∑ V ∈ Y.powerset, (-1 : ℂ) ^ (Y \ V).card * ln_L G (w t) V := rfl
  have cd : ∀ V ∈ Y.powerset, ContDiffAt ℂ n (fun t => (-1 : ℂ) ^ (Y \ V).card * ln_L G (w t) V) 0 := fun V hV => (analyticAt_const.mul (hLa V (mem_powerset.1 hV))).contDiffAt
  rw [e, iteratedDeriv_fun_sum cd, mul_sum, lsA_mb]
  push_cast
  refine sum_congr rfl fun V hV => ?_
  rw [iteratedDeriv_const_mul _ (hLa V (mem_powerset.1 hV)).contDiffAt, hc V (mem_powerset.1 hV)]
  field_simp

lemma lsA_mb_sum [Fintype α] (m : Finset α → ℕ → ℝ) (n : ℕ) : ∑ Y : Finset α, lsA_mb m Y n = sh_cum (m univ) n / n ! := by
  have h := ln_moeb (fun V => ((sh_cum (m V) n / n ! : ℝ) : ℂ)) (univ : Finset α)
  rw [powerset_univ] at h
  have : ((∑ Y : Finset α, lsA_mb m Y n : ℝ) : ℂ) = (sh_cum (m univ) n / n ! : ℝ) := by
    rw [← h]; unfold lsA_mb; push_cast; rfl
  exact_mod_cast this
end Rg
