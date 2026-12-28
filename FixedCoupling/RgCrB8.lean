import FixedCoupling.RgCrI6
import FixedCoupling.RgCrDef2
import FixedCoupling.RgStFinal
/-!
# Package C8, part 8: the lowest momenta as test functions

`crB_cos_Phi`: `‖cos(p·x + α)‖_{ℓ,Φ} ≤ 1/ℓ` for `|k_μ| ≤ 1` and blocks of side `R` with `2πR ≤ M`.
-/
open Finset
open scoped NNReal
namespace Rg
section
variable {M : ℕ} [NeZero M]

lemma crB_cos_diffs {k : Fin 4 → ℤ} (hk : ∀ μ, |k μ| ≤ 1) (α : ℝ) (l : List (Fin 4 × Bool)) : ∃ c β : ℝ, |c| ≤ (2 * Real.pi / M) ^ l.length ∧
    (l.foldr (fun e T => norm_diff e ∘ₗ T) LinearMap.id : (norm_Site 4 M → ℝ) →ₗ[ℝ] (norm_Site 4 M → ℝ)) (fun x => Real.cos (crit_ph k x + α)) =
      fun x => c * Real.cos (crit_ph k x + β) := by
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hp := Real.pi_pos
  induction l with
  | nil => exact ⟨1, α, by simp, by funext x; simp⟩
  | cons e l ih =>
    obtain ⟨c, β, hc, h⟩ := ih
    -- the same shift for all `x`
    set h₀ : ℝ := (if e.2 then 1 else -1) * (2 * Real.pi * k e.1 / M) with hh₀
    have st : ∀ x : norm_Site 4 M, ∃ n : ℤ, crit_ph k (x + Pi.single e.1 (if e.2 then 1 else -1)) = crit_ph k x + h₀ + n * (2 * Real.pi) := fun x => by
      obtain ⟨μ, b⟩ := e
      cases b
      · obtain ⟨n, hn⟩ := crI_ph k (x - Pi.single μ 1) μ
        rw [sub_add_cancel] at hn
        refine ⟨-n, ?_⟩
        have : x + Pi.single μ (-1) = x - Pi.single μ 1 := by rw [Pi.single_neg, sub_eq_add_neg]
        simp only [Bool.false_eq_true, ite_false, this, hh₀]
        push_cast; linarith
      · obtain ⟨n, hn⟩ := crI_ph k x μ
        exact ⟨n, by simpa [hh₀] using hn⟩
    have ah : |h₀| ≤ 2 * Real.pi / M := by
      have a1 : |(if e.2 then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
      have a2 : |(k e.1 : ℝ)| ≤ 1 := by exact_mod_cast hk e.1
      rw [hh₀, abs_mul, a1, one_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos M0]
      have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 * Real.pi)
      exact div_le_div_of_nonneg_right (by linarith) M0.le
    refine ⟨c * (-2 * Real.sin (h₀ / 2)), β + h₀ / 2 - Real.pi / 2, ?_, ?_⟩
    · rw [abs_mul, List.length_cons, pow_succ]
      refine mul_le_mul hc ?_ (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_neg, abs_two]
      have := Real.abs_sin_le_abs (x := h₀ / 2)
      rw [abs_div, abs_two] at this
      linarith
    · rw [List.foldr_cons, LinearMap.comp_apply, h]
      funext x
      obtain ⟨n, hn⟩ := st x
      show c * Real.cos (crit_ph k (x + Pi.single e.1 (if e.2 then 1 else -1)) + β) - c * Real.cos (crit_ph k x + β) = _
      have e1 : Real.cos (crit_ph k (x + Pi.single e.1 (if e.2 then 1 else -1)) + β) = Real.cos (crit_ph k x + β + h₀) := by
        rw [hn, ← Real.cos_add_int_mul_two_pi (crit_ph k x + β + h₀) n]; congr 1; ring
      have e2 : Real.cos (crit_ph k x + (β + h₀ / 2 - Real.pi / 2)) = Real.sin (crit_ph k x + β + h₀ / 2) := by
        rw [← Real.cos_sub_pi_div_two]; congr 1; ring
      have e3 := Real.cos_sub_cos (crit_ph k x + β + h₀) (crit_ph k x + β)
      rw [e1, e2, ← mul_sub, e3, show (crit_ph k x + β + h₀ + (crit_ph k x + β)) / 2 = crit_ph k x + β + h₀ / 2 by ring,
        show (crit_ph k x + β + h₀ - (crit_ph k x + β)) / 2 = h₀ / 2 by ring]
      ring

theorem crB_cos_Phi {k : Fin 4 → ℤ} (hk : ∀ μ, |k μ| ≤ 1) (α : ℝ) {l : ℝ≥0} (hl : l ≠ 0) {R : ℕ} (hR : 2 * Real.pi * R ≤ M) (P : ℕ) :
    norm_Phi l (R : ℝ≥0) P (fun x : norm_Site 4 M => Real.cos (crit_ph k x + α)) ≤ (l : ℝ)⁻¹ := by
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hp := Real.pi_pos
  rw [norm_Phi_le_iff hl _ (by positivity)]
  intro q _ w x
  obtain ⟨c, β, hc, h⟩ := crB_cos_diffs (M := M) hk α (List.ofFn w)
  have e : norm_diffs w (fun x : norm_Site 4 M => Real.cos (crit_ph k x + α)) x = c * Real.cos (crit_ph k x + β) := congrFun h x
  rw [e, abs_mul, inv_mul_cancel₀ (by positivity : (l : ℝ) ≠ 0)]
  rw [List.length_ofFn] at hc
  calc _ ≤ (R : ℝ) ^ q * ((2 * Real.pi / M) ^ q * 1) := by
        push_cast; gcongr; exact Real.abs_cos_le_one _
    _ = (2 * Real.pi * R / M) ^ q := by rw [mul_one, ← mul_pow]; congr 1; ring
    _ ≤ 1 := pow_le_one₀ (by positivity) (by rwa [div_le_one M0])
end
end Rg
