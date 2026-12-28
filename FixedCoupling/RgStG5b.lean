import FixedCoupling.RgStG5
/-!
# Package 7: 7d. Taylor remainders of an exponential of second and third order in the Taylor norm
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

section gen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem stG_ex_deriv (x y : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (-((1 - t : ℝ) * x + (t : ℂ) * y))) (-((y - x) * Complex.exp (-((1 - t : ℝ) * x + (t : ℂ) * y)))) t := by
  have h : HasDerivAt (fun t : ℝ => -((1 - t : ℝ) * x + (t : ℂ) * y)) (-(y - x)) t := by
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have := ((h3.mul_const (y - x)).const_add x).neg
    rw [one_mul] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.neg_apply]; push_cast; ring
  refine h.cexp.congr_deriv ?_
  ring

theorem stG_seg_tay (p : Seminorm ℝ E) {a b : E → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {Ra Rb : E → ℝ} (ca : Continuous Ra) (cb : Continuous Rb)
    (h0 : ∀ φ, 0 ≤ Ra φ) (h0' : ∀ φ, 0 ≤ Rb φ) (h1 : ∀ φ, norm_T p a φ ≤ ENNReal.ofReal (Ra φ)) (h2 : ∀ φ, norm_T p b φ ≤ ENNReal.ofReal (Rb φ))
    (n : ℕ) {c : ℝ → ℝ} (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, |c t| ≤ 1) {F : ℝ → E → ℂ}
    (hF : ∀ φ, ∀ t : ℝ, HasDerivAt (fun t => F t φ) ((c t : ℂ) * ((b φ - a φ) ^ n * Complex.exp (-((1 - t : ℝ) * a φ + (t : ℂ) * b φ)))) t) (φ : E) :
    norm_T p (F 1 - F 0) φ ≤ ⨆ t : unitInterval, norm_T p (fun ψ => (b ψ - a ψ) ^ n * Complex.exp (-((1 - (t : ℝ) : ℝ) * a ψ + ((t : ℝ) : ℂ) * b ψ))) φ := by
  set G : ℝ → E → ℂ := fun t ψ => (b ψ - a ψ) ^ n * Complex.exp (-((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ)) with hG
  set F' : ℝ → E → ℂ := fun t ψ => (c t : ℂ) * G t ψ with hF'
  have sG : ∀ t : ℝ, ContDiff ℝ ∞ fun ψ => ((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ) := fun t => (contDiff_const.mul ha).add (contDiff_const.mul hb)
  have sG' : ∀ t : ℝ, ContDiff ℝ ∞ (G t) := fun t => ((hb.sub ha).pow n).mul (Complex.contDiff_exp.comp (sG t).neg)
  have sm : ∀ t : ℝ, ContDiff ℝ ∞ (F' t) := fun t => contDiff_const.mul (sG' t)
  have cont : Continuous fun φ => (Ra φ + Rb φ) ^ n * Real.exp (Ra φ + Rb φ) := by fun_prop
  have ce : ∀ (c : ℝ) (G : E → ℂ) (φ : E), |c| ≤ 1 → ContDiff ℝ ∞ G → norm_T p (fun ψ => (c : ℂ) * G ψ) φ ≤ norm_T p G φ := by
    intro c G φ hc hG
    rw [sd_T_csmul p hG]
    calc _ ≤ 1 * norm_T p G φ := by gcongr; rw [← ofReal_norm, ENNReal.ofReal_le_one, Complex.norm_real]; exact hc
      _ = _ := one_mul _
  have bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ, norm_T p (F' t) φ ≤ ENNReal.ofReal ((Ra φ + Rb φ) ^ n * Real.exp (Ra φ + Rb φ)) := by
    intro t ht φ
    have hs : 0 ≤ Ra φ + Rb φ := add_nonneg (h0 φ) (h0' φ)
    have k1 : norm_T p (fun ψ => b ψ - a ψ) φ ≤ ENNReal.ofReal (Ra φ + Rb φ) := by
      refine (norm_sub_T_le p hb ha φ).trans ?_
      rw [add_comm, ENNReal.ofReal_add (h0 φ) (h0' φ)]; exact add_le_add (h1 φ) (h2 φ)
    have k2 : norm_T p (fun ψ => ((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ)) φ ≤ ENNReal.ofReal (Ra φ + Rb φ) := by
      refine (norm_T_add_le p (contDiff_const.mul ha) (contDiff_const.mul hb) φ).trans ?_
      rw [ENNReal.ofReal_add (h0 φ) (h0' φ)]
      exact add_le_add ((ce _ _ _ (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) ha).trans (h1 φ)) ((ce _ _ _ (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) hb).trans (h2 φ))
    have k3 : norm_T p (fun ψ => -((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ)) φ ≤ ENNReal.ofReal (Ra φ + Rb φ) := (norm_T_neg p _ φ).trans_le k2
    have k4 := norm_T_exp p (sG t).neg φ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top k3)
    refine (ce _ _ _ (hc t ht) (sG' t)).trans ?_
    refine (norm_T_mul_le p ((hb.sub ha).pow n) (Complex.contDiff_exp.comp (sG t).neg) φ).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hs]
    refine mul_le_mul' ((stG_T_pow p (hb.sub ha) n φ).trans (pow_le_pow_left₀ zero_le k1 n)) (k4.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    have := ENNReal.toReal_le_of_le_ofReal hs k3
    have := Complex.re_le_norm (-((1 - t : ℝ) * a φ + (t : ℂ) * b φ))
    linarith
  refine (stH_seg p (F := F) (F' := F') cont (fun φ t _ => hF φ t) (fun t _ => sm t) bd φ).trans ?_
  calc _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ⨆ t : unitInterval, norm_T p (G t) φ := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        exact (ce _ _ _ (hc t ⟨ht.1.le, ht.2⟩) (sG' t)).trans (le_iSup (fun t : unitInterval => norm_T p (G t) φ) (⟨t, ht.1.le, ht.2⟩ : unitInterval))
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

theorem stG_tay (p : Seminorm ℝ E) {a b : E → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {Ra Rb : E → ℝ} (ca : Continuous Ra) (cb : Continuous Rb)
    (h0 : ∀ φ, 0 ≤ Ra φ) (h0' : ∀ φ, 0 ≤ Rb φ) (h1 : ∀ φ, norm_T p a φ ≤ ENNReal.ofReal (Ra φ)) (h2 : ∀ φ, norm_T p b φ ≤ ENNReal.ofReal (Rb φ)) (φ : E) :
    norm_T p (fun ψ => Complex.exp (-b ψ) - Complex.exp (-a ψ) + (b ψ - a ψ) * Complex.exp (-a ψ)) φ ≤
      ⨆ t : unitInterval, norm_T p (fun ψ => (b ψ - a ψ) ^ 2 * Complex.exp (-((1 - (t : ℝ) : ℝ) * a ψ + ((t : ℝ) : ℂ) * b ψ))) φ ∧
    norm_T p (fun ψ => Complex.exp (-b ψ) - Complex.exp (-a ψ) + (b ψ - a ψ) * Complex.exp (-a ψ) - 1 / 2 * (b ψ - a ψ) ^ 2 * Complex.exp (-a ψ)) φ ≤
      ⨆ t : unitInterval, norm_T p (fun ψ => (b ψ - a ψ) ^ 3 * Complex.exp (-((1 - (t : ℝ) : ℝ) * a ψ + ((t : ℝ) : ℂ) * b ψ))) φ := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 - (t : ℂ))) (-1) t := fun t => by
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    exact h3.const_sub 1
  have hl2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 / 2 : ℂ) * (1 - (t : ℂ)) ^ 2) (-(1 - (t : ℂ))) t := fun t => by
    refine (((hl t).pow 2).const_mul (1 / 2 : ℂ)).congr_deriv ?_
    push_cast; ring
  let G : ℝ → E → ℂ := fun t ψ => Complex.exp (-((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ))
  have hG : ∀ (φ : E) (t : ℝ), HasDerivAt (fun t => G t φ) (-((b φ - a φ) * G t φ)) t := fun φ t => stG_ex_deriv _ _ t
  let F₃ : ℝ → E → ℂ := fun t ψ => G t ψ + (1 - (t : ℂ)) * (-1 * ((b ψ - a ψ) * G t ψ)) + (1 / 2 : ℂ) * (1 - (t : ℂ)) ^ 2 * ((b ψ - a ψ) ^ 2 * G t ψ)
  let F₂' : ℝ → E → ℂ := fun t ψ => G t ψ + (1 - (t : ℂ)) * (-1 * ((b ψ - a ψ) * G t ψ))
  have d2 : ∀ (φ : E) (t : ℝ), HasDerivAt (fun t => F₂' t φ) (((1 - t : ℝ) : ℂ) * ((b φ - a φ) ^ 2 * G t φ)) t := fun φ t => by
    refine ((hG φ t).add ((hl t).mul (((hG φ t).const_mul (b φ - a φ)).const_mul (-1)))).congr_deriv ?_
    push_cast; ring
  have d3 : ∀ (φ : E) (t : ℝ), HasDerivAt (fun t => F₃ t φ) (((-(1 / 2 * (1 - t) ^ 2) : ℝ) : ℂ) * ((b φ - a φ) ^ 3 * G t φ)) t := fun φ t => by
    refine ((d2 φ t).add ((hl2 t).mul ((hG φ t).const_mul ((b φ - a φ) ^ 2)))).congr_deriv ?_
    push_cast; ring
  constructor
  · have := stG_seg_tay p ha hb ca cb h0 h0' h1 h2 2 (c := fun t => 1 - t) (fun t ht => abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) d2 φ
    refine le_trans (le_of_eq ?_) this
    congr 1; funext ψ
    simp only [F₂', G, Pi.sub_apply, sub_self, sub_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add, add_zero]
    ring
  · have := stG_seg_tay p ha hb ca cb h0 h0' h1 h2 3 (c := fun t => -(1 / 2 * (1 - t) ^ 2)) (fun t ht => abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [sq_nonneg (1 - t)]⟩) d3 φ
    refine le_trans (le_of_eq ?_) this
    congr 1; funext ψ
    simp only [F₃, G, Pi.sub_apply, sub_self, sub_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add, add_zero]
    ring
end gen
end Rg
