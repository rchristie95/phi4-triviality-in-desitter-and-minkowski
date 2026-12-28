import FixedCoupling.RgCrB2
import FixedCoupling.RgFlB4
import FixedCoupling.RgCrB3
import FixedCoupling.RgCrB6
/-!
# Package C8, part 10: `E e^{-V₀(Λ)}(ψ + ζ)` over the full covariance is a positive number times the average of the last weight over the remaining field
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
namespace Rg

theorem crB_flow {Nc L J : ℕ} [NeZero L] {q : st_Prm} {Cp σ m2 : ℝ} {V : ℕ → ℝ × ℝ × ℝ} {K : ∀ j, st_Act L (J + 2) j} (h : crit_Flow Nc L (J + 2) σ m2 V K) :
    ∀ i ≤ J + 1, (crit_par Nc L (J + 2) J q Cp σ m2).flow (fun j => crit_gam (crit_w Nc L (J + 2) j σ m2) (crit_G Nc L (J + 2) j σ m2) (crit_V (V j)) (K j)) (crit_V (V 0)) i =
      (crit_V (V i), K i) := by
  intro i
  induction i with
  | zero => intro _; rw [h.K0]; rfl
  | succ i ih =>
    intro hi
    have e := ih (by omega)
    show (st_oV _ _ _ _ _, st_oK _ _ _ _ _) = _
    rw [e, h.hV i (by omega), h.hK i (by omega)]; rfl

theorem crB_F {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CL CR Cc : ℝ} {Mc : ℕ → ℕ → ℝ} (hN : 2 ≤ Nc) (hS : fl_StepOK Nc L q Cp CL CR Cc Mc) :
    ∃ gs : ℝ, 0 < gs ∧ ∀ (J : ℕ) (C lam σ m2 : ℝ) (gb : ℕ → ℝ) (V : ℕ → ℝ × ℝ × ℝ) (K : ∀ j, st_Act L (J + 2) j), 81 ≤ L → 80 + 2 * q.P < L → (L : ℝ)⁻¹ < σ → σ ≤ 1 → 0 < m2 →
    m2 ≤ ((L : ℝ) ^ (2 * (J + 2)))⁻¹ → crit_Good Nc L (J + 2) q Cp CR C lam σ m2 gb V K → gb 0 ≤ gs →
    let Z : st_Fn L (J + 2) := st_Z (st_wj Nc L (J + 2) (J + 1) σ 0 m2) (crit_V (V (J + 1))) (K (J + 1))
    (∃ Cb, ∀ φ : st_Fld L (J + 2), Real.exp (-crB_U (V 0).1 (V 0).2.1 (V 0).2.2 φ) ≤ Cb) ∧ ∃ r b : ℝ, 0 < r ∧ (∀ φ, ‖Z φ‖ ≤ b) ∧
      ∀ ψ : st_Fld L (J + 2), ((∫ ζ, Real.exp (-crB_U (V 0).1 (V 0).2.1 (V 0).2.2 (ψ + WithLp.ofLp ζ))
          ∂(multivariateGaussian 0 (cov_lam (cov_unit (L ^ (J + 2))) 1 m2)⁻¹) : ℝ) : ℂ) =
        (r : ℂ) * ∫ ζ, Z (ψ + WithLp.ofLp ζ) ∂(multivariateGaussian 0 (Matrix.of fun x y => crB_G (st_cuth Nc) (cov_f0 Nc) (L ^ (J + 2)) m2 (σ * L ^ (J + 1) / 2) (y - x))) := by
  obtain ⟨gs, CB, h1, h2, H⟩ := hS 1 le_rfl
  refine ⟨gs, h1, ?_⟩
  intro J C lam σ m2 gb V K hL hL2 hσ hσ1 hm hm1 hG hg Z
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have σ0 : 0 < σ := lt_trans (by positivity) hσ
  have hok : (crit_par Nc L (J + 2) J q Cp σ m2).Ok := crit_ok le_rfl hL hL2 hσ hσ1 hm.le hm1
  have m1 : m2 ≤ 1 := hm1.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))))
  set E := crit_par Nc L (J + 2) J q Cp σ m2 with hE
  set γ : ℕ → ℂ := fun j => crit_gam (crit_w Nc L (J + 2) j σ m2) (crit_G Nc L (J + 2) j σ m2) (crit_V (V j)) (K j) with hγ
  have fl : ∀ i ≤ J + 1, E.flow γ (crit_V (V 0)) i = (crit_V (V i), K i) := crB_flow hG.flow
  have g0 := hG.pos 0 (by omega)
  have gle : ∀ i ≤ J + 1, gb i ≤ gs := fun i hi => by
    have := (hG.near 0 i (by omega)).1; rw [zero_add] at this; exact this.trans hg
  have dom0 := (hG.K_dom 0 (by omega)).1
  obtain ⟨⟨Cb, hCb⟩, hmeas⟩ := flB_exp_bd g0 dom0
  have ex : ∀ φ : st_Fld L (J + 2), Complex.exp (-st_VX (crit_V (V 0) : st_Pot L (J + 2)) univ φ) = ((Real.exp (-crB_U (V 0).1 (V 0).2.1 (V 0).2.2 φ) : ℝ) : ℂ) := fun φ => by
    rw [crB_U_VX]; push_cast; rfl
  have chain := flB_chain E hN hok (γ := γ) hCb hmeas (m := J + 1) le_rfl fun i hi h0 φ => by
    have hi' : i ≤ J := by omega
    have r := hG.ratio i (by omega)
    have p := hG.pos i (by omega)
    have bg := hG.bg i (by omega)
    rw [fl i (by omega)] at h0 ⊢
    exact (H (J + 2) i σ 0 m2 _ (hok.sc i hi') (gb i) (gb (i + 1)) p (gle i (by omega)) r.1 (r.2.trans (by linarith)) (crit_V (V i)) (K i) (γ i) bg
      _ _ bg.dom bg.adm (bg.small.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))).1.exact h0 φ
  rw [fl (J + 1) le_rfl] at chain
  have ru : (flB_u E γ (crit_V (V 0)) (J + 1)).im = 0 := by
    refine (flB_real E dom0.real fun i hi => ?_).2.2
    have bg := hG.bg i (by omega)
    exact st_real_gam bg.dom.real (hG.real i (by omega)) _ _
  set u := flB_u E γ (crit_V (V 0)) (J + 1) with hu
  have eu : Complex.exp (-u) = ((Real.exp (-u.re) : ℝ) : ℂ) := by
    have : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [ru])
    rw [this]; push_cast; simp
  have pw : (E.w (J + 1)).PosSemidef := by
    show (∑ i ∈ range (J + 1), E.Γ i).PosSemidef
    exact Matrix.posSemidef_sum _ fun i hi => (hok.sc i (by have := mem_range.1 hi; show i ≤ J; omega)).psd (cov_cut_f0 hN) hN (cov_f0_zero _)
  have psd := crB_G_psd (M := L ^ (J + 2)) (cov_cut_f0 hN) hN (cov_f0_zero _) hm m1 (T := σ * L ^ (J + 1) / 2) (by positivity)
  have cov : (cov_lam (cov_unit (L ^ (J + 2))) 1 m2)⁻¹ = E.w (J + 1) + Matrix.of fun x y => crB_G (st_cuth Nc) (cov_f0 Nc) (L ^ (J + 2)) m2 (σ * L ^ (J + 1) / 2) (y - x) := by
    ext x y
    have e : E.w (J + 1) = _ := st_wj_eq hN L (J + 2) (J + 1) σ0.le 0 m2
    rw [Matrix.add_apply, e, crB_G_eq (cov_cut_f0 hN) hN (cov_f0_zero _) hm m1 (T := σ * L ^ (J + 1) / 2) (by positivity)]
    have tj : cov_Tj L σ (J + 1) = σ * L ^ (J + 1) / 2 := by simp [cov_Tj]
    rw [tj]; rfl
  refine ⟨⟨Cb, fun φ => ?_⟩, Real.exp (-u.re), Real.exp u.re * Cb, Real.exp_pos _, fun φ => ?_, fun ψ => ?_⟩
  · have := hCb φ
    rwa [ex, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
  · have a : ‖st_E (E.w (J + 1)) (fun ψ => Complex.exp (-st_VX (crit_V (V 0) : st_Pot L (J + 2)) univ ψ)) φ‖ ≤ Cb := by
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ζ => hCb _)).trans (le_of_eq ?_)
      simp
    rw [chain φ, eu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at a
    calc ‖Z φ‖ = Real.exp u.re * (Real.exp (-u.re) * ‖Z φ‖) := by rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left a (Real.exp_pos _).le
  · have a := congrFun (flB_E_add pw psd hmeas hCb) ψ
    rw [← cov, show st_E (E.w (J + 1)) (fun ψ => Complex.exp (-st_VX (crit_V (V 0) : st_Pot L (J + 2)) univ ψ)) = _ from funext chain] at a
    unfold st_E at a
    rw [integral_const_mul, eu] at a
    rw [← integral_complex_ofReal]
    simp only [← ex]
    exact a
end Rg
