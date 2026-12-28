import FixedCoupling.RgCrT17
import FixedCoupling.RgStH1b
import FixedCoupling.RgCrDef2
/-!
# Continuity of one step, part 9: the activities; from a uniform `L²` bound to the assumptions `crT_Sr`
-/
open Finset Filter MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section
variable {L N j : ℕ} [NeZero L] {q : st_Prm}
/-- The Taylor norm at `ℓ` from the norm of the activity. -/
theorem crT_nl_le (hρ : 0 < q.ρ) {a g R : ℝ} {K : st_Act L N j} (h : st_nK q a g K ≤ ENNReal.ofReal R) {X : Finset (st_Blk L N j)} (hX : Conn (st_G L N j) X)
    (φ : st_Fld L N) : norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) φ ≤ ENNReal.ofReal R * ENNReal.ofReal (st_A q a X * st_RG q X φ) := by
  have hp : 0 < st_A q a X * st_RG q X φ := mul_pos (stG_A_pos hρ a X) (by unfold st_RG norm_G; exact Real.exp_pos _)
  refine (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).1 ?_
  refine le_trans ?_ (le_self_add.trans h)
  exact le_iSup₂_of_le X hX (le_iSup (fun φ => norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) φ / ENNReal.ofReal (st_A q a X * st_RG q X φ)) φ)
/-- **Pointwise convergence and a bound of the norms give convergence with all derivatives.** -/
theorem crT_K_LI (hρ : 0 < q.ρ) {a R : ℝ} {g : ℕ → ℝ} {K : ℕ → st_Act L N j} {K₀ : st_Act L N j} (h : ∀ n, st_nK q a (g n) (K n) ≤ ENNReal.ofReal R)
    {X : Finset (st_Blk L N j)} (hX : Conn (st_G L N j) X) (s : ∀ n, ContDiff ℝ ∞ (K n X)) (s0 : ContDiff ℝ ∞ (K₀ X))
    (hK : ∀ φ, Tendsto (fun n => K n X φ) atTop (𝓝 (K₀ X φ))) : crT_LI (fun n => K n X) (K₀ X) := by
  refine crT_L_of_bd s s0 (fun k ρ => ?_) hK
  obtain ⟨C, hC, hpC⟩ := norm_fin_bound (st_Ph q N j (mom_l q.l₀ L j) : Seminorm ℝ (st_Fld L N))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : st_Fld L N) ρ).exists_bound_of_continuousOn (stH_RG_cont (q := q) X).continuousOn
  refine ⟨C ^ k * (k.factorial * (max R 0 * (st_A q a X * M))), fun n z hz => ?_⟩
  have h1 := crT_nl_le hρ (h n) hX z
  have h2 : ENNReal.ofReal R * ENNReal.ofReal (st_A q a X * st_RG q X z) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (norm_op_le_T _ hC.le hpC (K n X) k z (ne_top_of_le_ne_top h2 h1)).trans ?_
  have A0 := stG_A_pos hρ a X
  have G0 : 0 ≤ st_RG q X z := by unfold st_RG norm_G; exact (Real.exp_pos _).le
  have hM' : st_RG q X z ≤ M := (le_abs_self _).trans (hM z hz)
  gcongr
  calc _ ≤ (ENNReal.ofReal R * ENNReal.ofReal (st_A q a X * st_RG q X z)).toReal := ENNReal.toReal_mono h2 h1
    _ = max R 0 * (st_A q a X * st_RG q X z) := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal (by positivity)]
    _ ≤ _ := by gcongr
theorem crT_V_lim {v : ℕ → ℝ × ℝ × ℝ} {v₀ : ℝ × ℝ × ℝ} (h : Tendsto v atTop (𝓝 v₀)) : crT_PC (L := L) (N := N) (fun n => crit_V (v n)) (crit_V v₀) := fun x S => by
  have h1 : Tendsto (fun n => (v n).1) atTop (𝓝 v₀.1) := (continuous_fst.tendsto _).comp h
  have h2 : Tendsto (fun n => (v n).2.1) atTop (𝓝 v₀.2.1) := ((continuous_fst.comp continuous_snd).tendsto _).comp h
  have h3 : Tendsto (fun n => (v n).2.2) atTop (𝓝 v₀.2.2) := ((continuous_snd.comp continuous_snd).tendsto _).comp h
  cases S <;> simp only [crit_V]
  case four => exact crT_ofReal (h1.div_const _)
  case two => exact crT_ofReal (h3.div_const _)
  case dd p => split_ifs
               · exact crT_ofReal (h2.neg.div_const _)
               · exact tendsto_const_nhds
  all_goals exact tendsto_const_nhds
/-- A bound in `L²` gives integrability. -/
theorem crT_int_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : AEStronglyMeasurable f μ)
    {M : ℝ≥0∞} (hM : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ M) (ht : M ≠ ⊤) : Integrable f μ := by
  refine ⟨hf, ?_⟩
  calc ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∫⁻ x, (1 + ‖f x‖ₑ ^ 2) ∂μ := lintegral_mono fun x => by
        rcases le_total ‖f x‖ₑ 1 with h | h
        · exact h.trans le_self_add
        · calc ‖f x‖ₑ = 1 * ‖f x‖ₑ := (one_mul _).symm
            _ ≤ ‖f x‖ₑ * ‖f x‖ₑ := by gcongr
            _ = ‖f x‖ₑ ^ 2 := (sq _).symm
            _ ≤ _ := le_add_self
    _ = 1 + ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by rw [lintegral_add_left measurable_const]; simp
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hM.trans_lt ht.lt_top⟩
theorem crT_Sr_of {w Γ : ℕ → st_Cov L N} {w₀ Γ₀ : st_Cov L N} {V : ℕ → st_Pot L N} {V₀ : st_Pot L N} {K : ℕ → st_Act L N j} {K₀ : st_Act L N j}
    (H : crT_Sq w w₀ V V₀ K K₀) (hΓ : crT_MC Γ Γ₀) (p : ∀ n, (Γ n).PosSemidef) (p0 : Γ₀.PosSemidef)
    (s : ∀ n X, Conn (st_G L N j) X → Continuous (st_K2 (w n) (V n) (K n) X)) (s0 : ∀ X, Conn (st_G L N j) X → Continuous (st_K2 w₀ V₀ K₀ X))
    (M : Finset (st_Blk L N j) → Finset (st_Blk L N j) → st_Fld L N → ℝ)
    (b : ∀ n Y W, W ⊆ Y → ∀ φ, ∫⁻ ζ, ‖crT_tm (w n) (Γ n) (V n) (K n) Y W φ (WithLp.ofLp ζ)‖ₑ ^ 2 ∂(st_P (Γ n)) ≤ ENNReal.ofReal (M Y W φ))
    (b0 : ∀ Y W, W ⊆ Y → ∀ φ, ∫⁻ ζ, ‖crT_tm w₀ Γ₀ V₀ K₀ Y W φ (WithLp.ofLp ζ)‖ₑ ^ 2 ∂(st_P Γ₀) ≤ ENNReal.ofReal (M Y W φ)) :
    crT_Sr w Γ w₀ Γ₀ V V₀ K K₀ where
  H := H
  hΓ := hΓ
  p := p
  p0 := p0
  s := s
  s0 := s0
  i n Y W h φ := crT_int_sq ((crT_tm_cont (s n) Y W φ).comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable (b n Y W h φ) ENNReal.ofReal_ne_top
  i0 Y W h φ := crT_int_sq ((crT_tm_cont s0 Y W φ).comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable (b0 Y W h φ) ENNReal.ofReal_ne_top
  b Y W h φ := ⟨(M Y W φ).toNNReal, fun n => b n Y W h φ⟩
end
end Rg
