import FixedCoupling.RgBbs9
/-!
# Package C14, part 1: two given sequences as flows of an artificial model

`crL_ref`: two sequences `U, U'` with numbers `k_j` (the norms of the differences of the activities) that satisfy the inequalities of one step are
two flows of a map on `ℝ × ℝ³`; so `bbs_refine` compares them. No space of activities and no completeness is needed.
-/
open Finset Filter Topology
set_option linter.unusedVariables false
namespace Rg
section
variable {c : bbs_Coef} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}

theorem crL_min (D x y : ℝ) : |min D x - min D y| ≤ |x - y| := by
  have := abs_min_sub_min_le_max D x D y
  simpa using this

theorem crL_ref (h : bbs_Hyp c ⊤ B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0))
    (s' : bbs_Small2 (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B (flow_cs cc N) a H κ M θ (g 0)) (hRa : R ≤ a)
    {U U' : ℕ → ℝ × ℝ × ℝ} {k : ℕ → ℝ} (k0 : k 0 = 0) (kn : ∀ j, 0 ≤ k j) (kR : ∀ j, k j ≤ R * bbs_u ⊤ g j)
    (kL : ∀ j, k (j + 1) ≤ κ * k j + M * (flow_chi ⊤ (j + 1) * g (j + 1) ^ 2) * ‖U j - U' j‖)
    (r1 : ∀ j, ‖U (j + 1) - bbs_phi c j (U j)‖ ≤ M / 3 * bbs_u ⊤ g (j + 1))
    (r2 : ∀ j, ‖U' (j + 1) - bbs_phi c j (U' j)‖ ≤ M / 3 * bbs_u ⊤ g (j + 1))
    (rL : ∀ j, ‖(U (j + 1) - bbs_phi c j (U j)) - (U' (j + 1) - bbs_phi c j (U' j))‖ ≤
      M * k j + M * (flow_chi ⊤ (j + 1) * g (j + 1) ^ 2) * ‖U j - U' j‖)
    (d : bbs_VDom ⊤ g zb mb H U) (d' : bbs_VDom ⊤ g zb mb H U') {t τ' : ℝ} (h0 : (U 0).1 = g 0) (h0' : (U' 0).1 = g 0 + t)
    (ht : |t| ≤ τ' * g 0 ^ 2) :
    |(U 0).1 - (U' 0).1| ≤ bbs_Cr c.Λ c.γ B cc N T * τ' * g 0 ^ 2 ∧ |(U 0).2.1 - (U' 0).2.1| ≤ bbs_Cr c.Λ c.γ B cc N T * τ' * g 0 ^ 2 ∧
    |(U 0).2.2 - (U' 0).2.2| ≤ bbs_Cr c.Λ c.γ B cc N T * τ' * g 0 ^ 2 := by
  have M0 := s.M0
  have κ0 := s.κ0
  have up := bbs_u_pos h
  set G : ℕ → ℝ := fun j => M * (flow_chi ⊤ (j + 1) * g (j + 1) ^ 2) with hG
  have G0 : ∀ j, 0 ≤ G j := fun j => by have := (flow_chi_pos ⊤ (j + 1)).le; simp only [hG]; positivity
  set r : ℕ → ℝ × ℝ × ℝ := fun j => U (j + 1) - bbs_phi c j (U j) with hr
  set r' : ℕ → ℝ × ℝ × ℝ := fun j => U' (j + 1) - bbs_phi c j (U' j) with hr'
  let ψ : ∀ j : ℕ, ℝ × ℝ × ℝ × ℝ → ℝ := fun j p => min (k (j + 1)) (κ * |p.1| + G j * ‖p.2 - U j‖)
  let A : ∀ j : ℕ, ℝ × ℝ × ℝ × ℝ → ℝ := fun j p => M * |p.1| + G j * ‖p.2 - U j‖
  let ρ : ∀ j : ℕ, ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun j p => r j + (min ‖r' j - r j‖ (A j p) / ‖r' j - r j‖) • (r' j - r j)
  have lipA : ∀ (e : ℝ), 0 ≤ e → ∀ j (p q : ℝ × ℝ × ℝ × ℝ),
      |(e * |p.1| + G j * ‖p.2 - U j‖) - (e * |q.1| + G j * ‖q.2 - U j‖)| ≤ e * ‖p.1 - q.1‖ + G j * ‖p.2 - q.2‖ := by
    intro e he j p q
    have e1 := abs_abs_sub_abs_le_abs_sub p.1 q.1
    have e2 := abs_norm_sub_norm_le (p.2 - U j) (q.2 - U j)
    rw [sub_sub_sub_cancel_right] at e2
    rw [show (e * |p.1| + G j * ‖p.2 - U j‖) - (e * |q.1| + G j * ‖q.2 - U j‖) = e * (|p.1| - |q.1|) + G j * (‖p.2 - U j‖ - ‖q.2 - U j‖) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg he, abs_of_nonneg (G0 j)]
    exact add_le_add (mul_le_mul_of_nonneg_left e1 he) (mul_le_mul_of_nonneg_left e2 (G0 j))
  have A0 : ∀ e : ℝ, 0 ≤ e → ∀ j (p : ℝ × ℝ × ℝ × ℝ), 0 ≤ e * |p.1| + G j * ‖p.2 - U j‖ := fun e he j p => by have := G0 j; positivity
  have hl : bbs_Lip (E := fun _ => ℝ) ⊤ g zb mb a H R κ M ψ ρ := by
    refine ⟨fun j V _ => ?_, fun j p _ q _ => ?_, fun j p _ => ?_, fun j p _ q _ => ?_⟩
    · have : 0 ≤ ψ j ((0 : ℝ), V) := le_min (kn _) (A0 κ κ0 j ((0 : ℝ), V))
      rw [Real.norm_eq_abs, abs_of_nonneg this]
      exact (min_le_left _ _).trans (kR _)
    · exact (crL_min _ _ _).trans (lipA κ κ0 j p q)
    · have e : ‖(min ‖r' j - r j‖ (A j p) / ‖r' j - r j‖) • (r' j - r j)‖ ≤ ‖r' j - r j‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min (norm_nonneg _) (A0 M M0 j p)) (norm_nonneg _))]
        exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (min_le_left _ _) (norm_nonneg _))
      have e2 := norm_sub_le (r' j) (r j)
      have e3 := norm_add_le (r j) ((min ‖r' j - r j‖ (A j p) / ‖r' j - r j‖) • (r' j - r j))
      have e4 := r1 j
      have e5 := r2 j
      change ‖r j‖ ≤ _ at e4
      change ‖r' j‖ ≤ _ at e5
      change ‖r j + _‖ ≤ _
      linarith
    · change ‖(r j + (min ‖r' j - r j‖ (A j p) / ‖r' j - r j‖) • (r' j - r j)) - (r j + (min ‖r' j - r j‖ (A j q) / ‖r' j - r j‖) • (r' j - r j))‖ ≤ _
      rw [add_sub_add_left_eq_sub, ← sub_smul, ← sub_div, norm_smul, norm_div, norm_norm]
      refine le_trans ?_ (lipA M M0 j p q)
      refine le_trans ?_ (crL_min ‖r' j - r j‖ _ _)
      rcases eq_or_ne ‖r' j - r j‖ 0 with z | z
      · rw [z, mul_zero]; exact abs_nonneg _
      · rw [Real.norm_eq_abs, div_mul_cancel₀ _ z]
  let p : bbs_St fun _ => ℝ := (fun _ => 0, U)
  let q : bbs_St fun _ => ℝ := (k, U')
  have dp : bbs_N ⊤ g a H 1 p (bbs_o _ g zb mb) := bbs_mem_dom.2 fun j =>
    ⟨by change ‖(0 : ℝ)‖ ≤ _; rw [norm_zero]; exact mul_nonneg s.a0.le (up j).le, d j⟩
  have dq : bbs_N ⊤ g a H 1 q (bbs_o _ g zb mb) := bbs_mem_dom.2 fun j =>
    ⟨by change ‖k j‖ ≤ _; rw [Real.norm_eq_abs, abs_of_nonneg (kn j)]; exact (kR j).trans (mul_le_mul_of_nonneg_right hRa (up j).le), d' j⟩
  have rp : bbs_Rel c g zb mb ψ ρ 0 p p := (bbs_rel_iff h s.H0.le dp).2 ⟨rfl, by simpa [p] using h0, fun j => by
      change (0 : ℝ) = min (k (j + 1)) (κ * |0| + G j * ‖U j - U j‖)
      simp [kn (j + 1)], fun j => by
      change U (j + 1) = bbs_phi c j (U j) + (r j + (min ‖r' j - r j‖ (M * |0| + G j * ‖U j - U j‖) / ‖r' j - r j‖) • (r' j - r j))
      simp [hr]⟩
  have rq : bbs_Rel c g zb mb ψ ρ t q q := (bbs_rel_iff h s.H0.le dq).2 ⟨k0, h0', fun j => by
      change k (j + 1) = min (k (j + 1)) (κ * |k j| + G j * ‖U' j - U j‖)
      rw [abs_of_nonneg (kn j), norm_sub_rev, min_eq_left (kL j)], fun j => by
      change U' (j + 1) = bbs_phi c j (U' j) + (r j + (min ‖r' j - r j‖ (M * |k j| + G j * ‖U' j - U j‖) / ‖r' j - r j‖) • (r' j - r j))
      have e : ‖r' j - r j‖ ≤ M * |k j| + G j * ‖U' j - U j‖ := by
        rw [abs_of_nonneg (kn j), norm_sub_rev, norm_sub_rev (U' j)]; exact rL j
      rw [min_eq_left e]
      rcases eq_or_ne ‖r' j - r j‖ 0 with z | z
      · rw [z, div_zero, zero_smul, add_zero, ← sub_eq_zero.1 (norm_eq_zero.1 z)]; simp [hr']
      · rw [div_self z, one_smul]; simp [hr']⟩
  have := bbs_refine h s s' hl dp dq rp rq (τ' := τ') (by rwa [zero_sub, abs_neg]) 0
  simpa [p, q, flow_chi_top] using this
end
end Rg
