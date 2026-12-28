import FixedCoupling.RgLnG6
/-!
Package S4a, **Lemma 9** of `laststep.md`: if Lemma 8 applies to `R^{|Y|} m(Y)`, `R > 1`, then `‖F_Y‖_{T(χ)} ≤ (4/R)^{|Y|}`.
-/
open Finset Filter Topology
open scoped ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
variable {α : Type*} [LinearOrder α] {G : SimpleGraph α}
variable {D : ℕ} {p : Seminorm ℝ E} {U : Set E} {κ R : ℝ} {m : Finset α → E → C(K, ℂ)}

/-- The activities of Lemma 9: `∑_{Y ∋ b} (2^{D+1} R)^{|Y|} ‖m(Y)‖_{T(χ)} ≤ κ ≤ 1/2` for `χ` in the open set `U`. -/
structure ln_ActR (G : SimpleGraph α) (D : ℕ) (p : Seminorm ℝ E) (U : Set E) (κ R : ℝ) (m : Finset α → E → C(K, ℂ)) : Prop where
  op : IsOpen U
  deg : ∀ a, ∃ s : Finset α, s.card ≤ D ∧ ∀ b, G.Adj a b → b ∈ s
  sm : ∀ Y, ContDiffOn ℝ ∞ (m Y) U
  k0 : 0 ≤ κ
  k1 : κ ≤ 1/2
  hR : 1 < R
  sum : ∀ χ ∈ U, ∀ (V : Finset α) (b : α), ∑ Y ∈ ln_thr G b V, ENNReal.ofReal (2 ^ (D + 1) * R) ^ Y.card * norm_T p (m Y) χ ≤ ENNReal.ofReal κ

lemma ln_actR_act (H : ln_ActR G D p U κ R m) (hR0 : 0 ≤ R) : ln_Act G D p U κ fun Y x => ln_zf K hR0 Y (m Y x) where
  op := H.op
  deg := H.deg
  sm := fun Y => (ln_zf K hR0 Y).contDiff.comp_contDiffOn (H.sm Y)
  k0 := H.k0
  k1 := H.k1
  sum := fun χ hχ V b => by
    refine (sum_le_sum fun Y _ => ?_).trans (H.sum χ hχ V b)
    have h1 := ln_T_lin H.op p hχ ⊤ (by simp) (ln_zf K hR0 Y) (by positivity : 0 ≤ R ^ Y.card) (fun f _ => ln_zf_le hR0 Y f) (H.sm Y) fun _ _ => trivial
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [← mul_assoc]; congr 1
    rw [ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_pow hR0, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← pow_mul]

/-- The gas without `z` satisfies the hypotheses of Lemma 8. -/
lemma ln_actR_one (H : ln_ActR G D p U κ R m) : ln_Act G D p U κ m where
  op := H.op
  deg := H.deg
  sm := H.sm
  k0 := H.k0
  k1 := H.k1
  sum := fun χ hχ V b => by
    refine (sum_le_sum fun Y _ => ?_).trans (H.sum χ hχ V b)
    refine mul_le_mul_left ?_ _
    rw [pow_mul, ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    exact le_mul_of_one_le_right zero_le (one_le_pow₀ (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal H.hR.le))

/-- **Lemmas 8 and 9** of `laststep.md`. The functions `F_Y`, given explicitly by `ln_F`, are smooth on `U` and `‖F_Y‖_{T(χ)} ≤ (4/R)^{|Y|}`. -/
theorem ln_gas_dec (H : ln_ActR G D p U κ R m) : ∃ Φ : Finset α → E → C(K, ℂ), ∀ Y, ContDiffOn ℝ ∞ (Φ Y) U ∧ ∀ χ ∈ U,
    (∀ k, Φ Y χ k = ln_F G (fun Z => m Z χ k) Y) ∧ norm_T p (Φ Y) χ ≤ ENNReal.ofReal (4 / R) ^ Y.card := by
  have hR := H.hR
  have hR0 : 0 ≤ R := by linarith
  have H' := ln_actR_act H hR0
  haveI : Nonempty (ln_Dc R) := ⟨⟨0, by simpa using hR0⟩⟩
  obtain ⟨Ψ, hΨ⟩ := ln_gas H'
  have hS : ∀ Y, ∀ χ ∈ U, Ψ Y χ ∈ ln_S K hR0 Y := by
    intro Y χ hχ b hb k z
    have e := ((hΨ Y).2 χ hχ).1
    constructor
    · rw [e]
      refine ln_F_zero hb (fun V' _ => ln_Xi_ne H' hχ _ V') fun Z _ hbZ => ?_
      rw [ln_zf_apply, prod_eq_zero hbZ, zero_mul]
      simp only [Function.update_self]; exact ln_in_val hR0 (by simpa using hR0)
    · simp only [e]
      refine ln_F_anal (w := fun Z ζ => ln_zf K hR0 Z (m Z χ) (k, Function.update z b (ln_in R hR0 ζ))) (fun Z => ?_)
        (fun ζ _ V => ln_Xi_ne H' hχ _ V) (fun ζ _ V b' hb' => ln_ratio_slit H' hχ _ V b' hb') Y
      simp only [ln_zf_apply]
      refine DifferentiableOn.mul (DifferentiableOn.fun_finsetProd fun c _ => ?_) (differentiableOn_const _)
      by_cases hc : c = b
      · subst hc
        simp only [Function.update_self]
        exact differentiableOn_id.congr fun ζ hζ => ln_in_val hR0 (by simpa using (Metric.mem_ball.1 hζ).le)
      · simp only [Function.update_of_ne hc]; exact differentiableOn_const _
  refine ⟨fun Y x => ln_one K α hR (Ψ Y x), fun Y => ⟨(ln_one K α hR).contDiff.comp_contDiffOn (hΨ Y).1, fun χ hχ => ⟨fun k => ?_, ?_⟩⟩⟩
  · rw [ln_one_apply, ((hΨ Y).2 χ hχ).1]
    congr 1; funext Z; rw [ln_zf_apply]; simp
  · refine (ln_T_lin H.op p hχ (ln_S K hR0 Y) (ln_S_closed hR0 Y) (ln_one K α hR) (by positivity) (ln_one_le hR hR0 Y) (hΨ Y).1 (hS Y)).trans ?_
    refine (mul_le_mul_right ((hΨ Y).2 χ hχ).2 _).trans (le_of_eq ?_)
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, mul_comm]
end Rg
