import Mathlib
/-! # Package PROD, part 1: algebra of one step and elementary sequence lemmas -/
open Finset
namespace Rg

theorem flP_box (n : ℕ) (F : (Fin n → ℂ) → ℂ) (hF : Continuous F) (M : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ p, (∀ i, ‖p i‖ ≤ M) → ‖F p‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin n → ℂ) |M|).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max K 1, le_max_right _ _, fun p hp => (hK p ?_).trans (le_max_left _ _)⟩
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg M)).2 fun i => (hp i).trans (le_abs_self M)

/-- The first-order parts. -/
def flP_A1 (g α μ s s' t κ η4 : ℂ) : ℂ := -36 * α ^ 2 * κ - 8 * α * (μ + 6 * t * α) * s' + 8 * α * μ * s + g * η4
def flP_D1 (g α μ s s' t κ θ ρ ε2 : ℂ) : ℂ :=
  6 * t * ρ + (-12 * α * κ - 4 * (μ + 6 * t * α) * s' + 4 * μ * s + 48 * t * α * s) * θ + g * ε2

section alg
variable (g Y Λ α μ s s' t κ θ ρ ε2 ε4 η2 η4 : ℂ)
theorem flP_alg (hΛ : Λ ≠ 0) {a4 a2 S S' τ d e a4' a2' d' e' : ℂ} (h1 : a4 = g * α) (h2 : a2 = g * μ / Λ) (h3 : S = Λ * s) (h4 : S' = Λ * s')
    (h5 : τ = t / Λ) (h6 : d = Y * θ / Λ) (h7 : e = g * Y * ρ)
    (h8 : a4' = a4 - 36 * a4 ^ 2 * κ - 8 * a4 * (a2 + 6 * τ * a4) * S' + 8 * a4 * a2 * S + g ^ 3 * η4)
    (h9 : a2' = a2 + 6 * τ * a4 + g ^ 2 * η2 / Λ)
    (h10 : d' = d + 6 * τ * e + (-12 * a4 * κ - 4 * (a2 + 6 * τ * a4) * S' + 4 * a2 * S + 48 * τ * a4 * S) * d + g ^ 2 * Y * ε2 / Λ)
    (h11 : e' = e - 8 * a4 * (S' - S) * d + g ^ 2 * Y * ε4) :
    e' + 8 * a4' * S' * d' - (e + 8 * a4 * S * d) =
      g ^ 2 * Y * (ε4 + 8 * s' * (flP_A1 g α μ s s' t κ η4 * θ + α * flP_D1 g α μ s s' t κ θ ρ ε2 +
        g * flP_A1 g α μ s s' t κ η4 * flP_D1 g α μ s s' t κ θ ρ ε2)) ∧
    d' * (1 + 4 * a2' * S') - d * (1 + 4 * a2 * S) * (1 - 12 * a4 * κ) = 6 * τ * (e + 8 * a4 * S * d) +
      g ^ 2 * (Y / Λ) * (48 * α * κ * μ * s * θ + ε2 + 4 * s' * ((μ + 6 * t * α) * flP_D1 g α μ s s' t κ θ ρ ε2 + η2 * θ +
        g * η2 * flP_D1 g α μ s s' t κ θ ρ ε2)) ∧
    a4' * (1 + 8 * a2' * S') - a4 * (1 + 8 * a2 * S) + 36 * a4 ^ 2 * κ =
      g ^ 3 * (η4 + 8 * s' * (flP_A1 g α μ s s' t κ η4 * (μ + 6 * t * α) + α * η2 + g * flP_A1 g α μ s s' t κ η4 * η2)) := by
  subst h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7
  unfold flP_A1 flP_D1
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
end alg

theorem flP_bds (M : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ g α μ s s' t κ θ ρ ε2 ε4 η2 η4 : ℂ, ‖g‖ ≤ M → ‖α‖ ≤ M → ‖μ‖ ≤ M → ‖s‖ ≤ M → ‖s'‖ ≤ M → ‖t‖ ≤ M →
    ‖κ‖ ≤ M → ‖θ‖ ≤ M → ‖ρ‖ ≤ M → ‖ε2‖ ≤ M → ‖ε4‖ ≤ M → ‖η2‖ ≤ M → ‖η4‖ ≤ M →
    ‖ε4 + 8 * s' * (flP_A1 g α μ s s' t κ η4 * θ + α * flP_D1 g α μ s s' t κ θ ρ ε2 +
        g * flP_A1 g α μ s s' t κ η4 * flP_D1 g α μ s s' t κ θ ρ ε2)‖ ≤ K ∧
    ‖48 * α * κ * μ * s * θ + ε2 + 4 * s' * ((μ + 6 * t * α) * flP_D1 g α μ s s' t κ θ ρ ε2 + η2 * θ +
        g * η2 * flP_D1 g α μ s s' t κ θ ρ ε2)‖ ≤ K ∧
    ‖η4 + 8 * s' * (flP_A1 g α μ s s' t κ η4 * (μ + 6 * t * α) + α * η2 + g * flP_A1 g α μ s s' t κ η4 * η2)‖ ≤ K := by
  obtain ⟨K1, k1, h1⟩ := flP_box 13 (fun p => p 10 + 8 * p 4 * (flP_A1 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 12) * p 7 +
    p 1 * flP_D1 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) + p 0 * flP_A1 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 12) *
    flP_D1 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9))) (by unfold flP_A1 flP_D1; fun_prop) M
  obtain ⟨K2, k2, h2⟩ := flP_box 13 (fun p => 48 * p 1 * p 6 * p 2 * p 3 * p 7 + p 9 + 4 * p 4 * ((p 2 + 6 * p 5 * p 1) *
    flP_D1 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) + p 11 * p 7 + p 0 * p 11 *
    flP_D1 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9))) (by unfold flP_D1; fun_prop) M
  obtain ⟨K3, k3, h3⟩ := flP_box 13 (fun p => p 12 + 8 * p 4 * (flP_A1 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 12) * (p 2 + 6 * p 5 * p 1) +
    p 1 * p 11 + p 0 * flP_A1 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 12) * p 11)) (by unfold flP_A1; fun_prop) M
  refine ⟨max K1 (max K2 K3), k1.trans (le_max_left _ _), fun g α μ s s' t κ θ ρ ε2 ε4 η2 η4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => ?_⟩
  have hp : ∀ i, ‖(![g, α, μ, s, s', t, κ, θ, ρ, ε2, ε4, η2, η4] : Fin 13 → ℂ) i‖ ≤ M := by
    intro i; fin_cases i <;> assumption
  exact ⟨(h1 _ hp).trans (le_max_left _ _), (h2 _ hp).trans ((le_max_left _ _).trans (le_max_right _ _)), (h3 _ hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Products with factors `1 + O(b_l)`, `∑ b_l` small. -/
theorem flP_pert {J : ℕ} {x : ℕ → ℂ} {b : ℕ → ℝ} (hb : ∀ j < J, 0 ≤ b j) (h : ∀ j < J, ‖x (j + 1) - x j‖ ≤ b j * ‖x j‖)
    (hs : ∀ j ≤ J, ∑ l ∈ range j, b l ≤ 1 / 4) : ∀ j ≤ J, ‖x j - x 0‖ ≤ 1 / 2 * ‖x 0‖ := by
  have key : ∀ j ≤ J, ‖x j - x 0‖ ≤ 2 * (∑ l ∈ range j, b l) * ‖x 0‖ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have s := hs j (by omega)
      have n0 := norm_nonneg (x 0)
      have a : ‖x j‖ ≤ 2 * ‖x 0‖ := by
        have := norm_le_norm_add_norm_sub' (x j) (x 0)
        nlinarith
      have c := h j (by omega)
      have d : ‖x (j + 1) - x 0‖ ≤ ‖x (j + 1) - x j‖ + ‖x j - x 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have e := mul_le_mul_of_nonneg_left a (hb j (by omega))
      rw [sum_range_succ]; nlinarith
  intro j hj
  exact (key j hj).trans (by nlinarith [hs j hj, norm_nonneg (x 0)])

/-- `g |log g|` is small. -/
theorem flP_glog (C e : ℝ) (he : 0 < e) : ∃ gs : ℝ, 0 < gs ∧ ∀ g, 0 < g → g ≤ gs → C * g * (1 + |Real.log g|) ≤ e := by
  have h : Filter.Tendsto (fun g : ℝ => C * g * (1 + |Real.log g|)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have a : Filter.Tendsto (fun g : ℝ => |Real.log g * g|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos).abs
      simpa using this
    have b : Filter.Tendsto (fun g : ℝ => g) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have c := ((b.add a).const_mul C)
    rw [add_zero, mul_zero] at c
    refine c.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun g hg => ?_)
    rw [abs_mul, abs_of_pos (Set.mem_Ioi.1 hg)]; ring
  have := h.eventually (eventually_le_nhds he)
  obtain ⟨u, hu, hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 this
  exact ⟨u, hu, fun g h1 h2 => hh ⟨h1, h2⟩⟩
end Rg
