import FixedCoupling.RgFlow5

/-!
# Continuity of the backward sums in the parameters

Text: `notes/small_coupling_revised.tex`, proof of Lemma `lem:crcont`: "Also `V̄'_j → V̄_j` for every `j`": the sums for
`z̄_j` and `μ̄_j` converge uniformly near a given point `(m², g_0)` and their terms are continuous.

Proved: let the coefficients depend on a parameter `p`, with constants `B, c, N, T` that do not, let
`g_p(j), θ_p(j), ...` converge along a filter for every fixed `j`, and `χ^p_n ≤ K χ_n` for a fixed `K` (in the text the scales `j_Ω` differ by a
bounded number). Then `z̄_j` (`flow_back_z_cont`) and `μ̄_j` (`flow_back_mu_cont`) converge.
Together with `flow_tri_solution` this is the continuity of the triangular flow.

Difference from the text: pointwise continuity of the coefficients in `m²` is a hypothesis. The rest of Lemma `lem:crcont` (the
full flow) is not touched.
-/

open Finset Filter Topology

namespace Rg

variable {P : Type*} {F : Filter P} {β : ℕ → ℝ} {g : ℕ → ℝ} {βp gp θp : P → ℕ → ℝ} {B c : ℝ} {N : ℕ} {J : ℕ∞}
  {Jp : P → ℕ∞}

/-- `g_p(j)` converges for every `j` if `β_p(j)` and `g_p(0)` do. -/
theorem flow_g_cont (hr : flow_Rec β g B) (hrp : ∀ p, flow_Rec (βp p) (gp p) B)
    (hβ : ∀ j, Tendsto (fun p => βp p j) F (𝓝 (β j))) (h0 : Tendsto (fun p => gp p 0) F (𝓝 (g 0))) (j : ℕ) :
    Tendsto (fun p => gp p j) F (𝓝 (g j)) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    rw [hr.step]
    exact (ih.sub ((hβ j).mul (ih.pow 2))).congr fun p => ((hrp p).step j).symm

theorem flow_back_split {z a : ℕ → ℝ} (hz : ∀ j, z (j + 1) = z j - a j) {j n : ℕ} (hjn : j ≤ n) :
    z j = ∑ l ∈ Ico j n, a l + z n := by
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_succ_top hn, hz, ih]; ring

/-- **`z̄_j` is continuous in the parameters.** -/
theorem flow_back_z_cont (h : flow_A1 β J B c N) (hr : flow_Rec β g B)
    (hp : ∀ p, flow_A1 (βp p) (Jp p) B c N) (hrp : ∀ p, flow_Rec (βp p) (gp p) B)
    {θ : ℕ → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hθ : ∀ l, |θ l| ≤ T * flow_chi J l)
    (hθp : ∀ p l, |θp p l| ≤ T * flow_chi (Jp p) l) (hK : ∀ p n, flow_chi (Jp p) n ≤ K * flow_chi J n)
    (hg : ∀ j, Tendsto (fun p => gp p j) F (𝓝 (g j))) (ht : ∀ j, Tendsto (fun p => θp p j) F (𝓝 (θ j))) (j : ℕ) :
    Tendsto (fun p => ∑' l, θp p (l + j) * gp p (l + j) ^ 2) F (𝓝 (∑' l, θ (l + j) * g (l + j) ^ 2)) := by
  obtain ⟨z1, z2, -, -⟩ := flow_back_z h hr hT hθ
  have cs := flow_cs_pos h
  set C := T * flow_cs c N with hC
  have C0 : 0 ≤ C := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose the scale `n`
  have lim := ((flow_chi_g_tendsto h hr).const_mul (C * (K + 1))).eventually (gt_mem_nhds
    (show C * (K + 1) * 0 < ε / 2 by linarith))
  obtain ⟨n, hn1, hn2⟩ := (lim.and (eventually_ge_atTop j)).exists
  have t1 : Tendsto (fun p => |∑ l ∈ Ico j n, θp p l * gp p l ^ 2 - ∑ l ∈ Ico j n, θ l * g l ^ 2|
      + (C * (K * (flow_chi J n * gp p n)) + C * (flow_chi J n * g n))) F
      (𝓝 (0 + (C * (K * (flow_chi J n * g n)) + C * (flow_chi J n * g n)))) := by
    refine Tendsto.add ?_ (((((hg n).const_mul _).const_mul K).const_mul C).add tendsto_const_nhds)
    have := (tendsto_finsetSum (Ico j n) fun l _ => (ht l).mul ((hg l).pow 2)).sub_const
      (∑ l ∈ Ico j n, θ l * g l ^ 2)
    rw [sub_self] at this
    simpa using this.abs
  have ev := t1.eventually (gt_mem_nhds (show 0 + (C * (K * (flow_chi J n * g n)) + C * (flow_chi J n * g n)) < ε by
    linarith))
  filter_upwards [ev] with p hpε
  obtain ⟨w1, w2, -, -⟩ := flow_back_z (hp p) (hrp p) hT (hθp p)
  refine lt_of_le_of_lt ?_ hpε
  have e1 := flow_back_split (z := fun j => ∑' l, θp p (l + j) * gp p (l + j) ^ 2)
    (a := fun l => θp p l * gp p l ^ 2) w1 hn2
  have e2 := flow_back_split (z := fun j => ∑' l, θ (l + j) * g (l + j) ^ 2)
    (a := fun l => θ l * g l ^ 2) z1 hn2
  have b1 := w2 n
  have b2 := z2 n
  simp only at e1 e2 b1 b2
  rw [Real.dist_eq, e1, e2]
  have b3 : C * (flow_chi (Jp p) n * gp p n) ≤ C * (K * (flow_chi J n * gp p n)) := by
    rw [← mul_assoc K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK p n) (flow_g_pos (hrp p) n).le) C0
  rw [show ∀ x y u v : ℝ, x + y - (u + v) = (x - u) + (y - v) by intros; ring]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  refine (abs_sub _ _).trans (add_le_add (b1.trans b3) b2)

/-- **`μ̄_j` is continuous in the parameters.** -/
theorem flow_back_mu_cont {lm s : ℕ → ℝ} {lmp sp : P → ℕ → ℝ} {q S : ℝ} (hq : 1 < q)
    (hl : ∀ l, q ≤ lm l) (hlp : ∀ p l, q ≤ lmp p l) (hsp : ∀ p l, |sp p l| ≤ S)
    (cl : ∀ l, Tendsto (fun p => lmp p l) F (𝓝 (lm l))) (cs : ∀ l, Tendsto (fun p => sp p l) F (𝓝 (s l))) (j : ℕ) :
    Tendsto (fun p => -∑' n, (∏ i ∈ range (n + 1), lmp p (j + i))⁻¹ * sp p (j + n)) F
      (𝓝 (-∑' n, (∏ i ∈ range (n + 1), lm (j + i))⁻¹ * s (j + n))) := by
  have q0 : 0 < q := by linarith
  refine (tendsto_tsum_of_dominated_convergence (bound := fun n => S * q⁻¹ * q⁻¹ ^ n)
    ((summable_geometric_of_lt_one (inv_nonneg.2 q0.le) (inv_lt_one_of_one_lt₀ hq)).mul_left _)
    (fun n => ?_) (Eventually.of_forall fun p n => ?_)).neg
  · refine Tendsto.mul (Tendsto.inv₀ (tendsto_finsetProd _ fun i _ => cl (j + i)) ?_) (cs _)
    exact prod_ne_zero_iff.2 fun i _ => (q0.trans_le (hl _)).ne'
  · have a : q ^ (n + 1) ≤ ∏ i ∈ range (n + 1), lmp p (j + i) := by
      have := Finset.prod_le_prod₀ (s := range (n + 1)) (f := fun _ => q) (g := fun i => lmp p (j + i))
        (fun _ _ => q0.le) (fun i _ => hlp p (j + i))
      simpa using this
    have a0 := (pow_pos q0 (n + 1)).trans_le a
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 a0)]
    refine (mul_le_mul (inv_anti₀ (pow_pos q0 _) a) (hsp p _) (abs_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
    rw [pow_succ, mul_inv, inv_pow]; ring

end Rg
