import FixedCoupling.RgNorm2
/-!
Package S4a: the Taylor norm of the diagonal of a multilinear form, `‖M(χ,…,χ)‖_{T(χ)} ≤ B (1+p(χ))^j`, `B` the bound of `M` on the unit ball.
-/
open Finset
open scoped Nat
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ln_diag_zero {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ) {n : ℕ} (hn : n ≠ j) :
    iteratedFDeriv ℝ n (fun x => M fun _ => x) 0 = 0 := by
  have hs : ContDiff ℝ n (fun x : E => M fun _ => x) := M.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
  have h1 := iteratedFDeriv_comp_const_smul (i := n) (2:ℝ) hs
  have h2 : (fun x : E => (fun x => M fun _ => x) ((2:ℝ) • x)) = (2:ℝ) ^ j • fun x : E => M fun _ => x := by
    funext x
    simp only [Pi.smul_apply]
    rw [M.map_smul_univ (fun _ => 2) fun _ => x]; simp
  have h4 := congrFun h1 0
  rw [h2, iteratedFDeriv_const_smul_apply hs.contDiffAt] at h4
  simp only [smul_zero] at h4
  have h5 : ((2:ℝ) ^ j - 2 ^ n) • iteratedFDeriv ℝ n (fun x => M fun _ => x) 0 = 0 := by rw [sub_smul, h4, sub_self]
  refine (smul_eq_zero.1 h5).resolve_left fun h => hn ?_
  exact (pow_right_injective₀ (by norm_num) (by norm_num) (sub_eq_zero.1 h)).symm

theorem ln_diag (p : Seminorm ℝ E) {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ) {B : ℝ}
    (hB : ∀ v : Fin j → E, (∀ i, p (v i) ≤ 1) → |M v| ≤ B) (χ : E) :
    norm_T p (fun x => M fun _ => x) χ ≤ ENNReal.ofReal B * (1 + ENNReal.ofReal (p χ)) ^ j := by
  have hs : ∀ n : ℕ, ContDiff ℝ n (fun x : E => M fun _ => x) := fun n => M.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
  have h1 : ∀ ψ, iteratedFDeriv ℝ (j + 1) (fun x => M fun _ => x) ψ = 0 := by
    have hc : iteratedFDeriv ℝ j (fun x => M fun _ => x) = fun _ => iteratedFDeriv ℝ j (fun x => M fun _ => x) 0 := by
      funext ψ; ext v; rw [M.iteratedFDeriv_comp_diagonal, M.iteratedFDeriv_comp_diagonal]
    intro ψ; ext v
    rw [iteratedFDeriv_succ_apply_left, hc]; simp
  refine (norm_T_poly p (hs (j + 1)) h1 χ).trans (mul_le_mul_left ?_ _)
  rw [norm_T, tsum_eq_single j]
  · rw [norm_A]
    have h2 : norm_D p (fun x => M fun _ => x) j 0 ≤ (j ! : ℝ≥0∞) * ENNReal.ofReal B := by
      refine norm_D_le fun f hf => ?_
      rw [M.iteratedFDeriv_comp_diagonal]
      refine (enorm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (ENNReal.ofReal B) fun σ _ => ?_).trans (le_of_eq ?_))
      · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB _ fun i => hf _)
      · rw [card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ENNReal.inv_mul_cancel (norm_fact_ne j) (ENNReal.natCast_ne_top _), one_mul]
  · intro n hn
    rw [norm_A, le_antisymm (norm_D_le (C := 0) fun f _ => by rw [ln_diag_zero M hn]; simp) zero_le, mul_zero]
end Rg
