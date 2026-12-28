import FixedCoupling.RgLsA28
import FixedCoupling.RgStE5
import FixedCoupling.RgFlB4
/-!
Package S4b (first half), part 32: exactness, positivity, smoothness and parity of `Z₁` (fields `exact`, `pos`, `smooth`, `even` of `sh_LastStep'`).
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section gauss
variable {L N : ℕ} [NeZero L]
/-- Two integrations in one, for functions `≥ 0`. -/
theorem lsA_E_add {S₁ S₂ : st_Cov L N} (h1 : S₁.PosSemidef) (h2 : S₂.PosSemidef) {f : st_Fld L N → ℝ} (hf : Continuous f) (f0 : ∀ φ, 0 ≤ f φ)
    (i1 : ∀ φ, Integrable (fun ζ => (f (φ + WithLp.ofLp ζ) : ℂ)) (st_P S₁)) (φ : st_Fld L N) (i2 : Integrable (fun ζ => st_E S₁ (fun φ => (f φ : ℂ)) (φ + WithLp.ofLp ζ)) (st_P S₂)) :
    st_E (S₁ + S₂) (fun φ => (f φ : ℂ)) φ = st_E S₂ (st_E S₁ fun φ => (f φ : ℂ)) φ := by
  have hF : Continuous fun φ => (f φ : ℂ) := Complex.continuous_ofReal.comp hf
  have hm : Continuous fun p : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => (f (φ + WithLp.ofLp p) : ℂ) :=
    hF.comp (continuous_const.add (PiLp.continuous_ofLp 2 _))
  have ha : Continuous fun p : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) × EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => p.1 + p.2 := continuous_add
  have e : ∀ x y : EuclideanSpace ℝ (norm_Site 4 (L ^ N)), φ + WithLp.ofLp (x + y) = φ + WithLp.ofLp y + WithLp.ofLp x := fun x y => by rw [WithLp.ofLp_add]; abel
  have hi : Integrable (fun p : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) × EuclideanSpace ℝ (norm_Site 4 (L ^ N)) =>
      (f (φ + WithLp.ofLp (p.1 + p.2)) : ℂ)) ((st_P S₁).prod (st_P S₂)) := by
    refine (integrable_prod_iff' (hm.comp ha).aestronglyMeasurable).2 ⟨ae_of_all _ fun y => ?_, ?_⟩
    · refine (i1 (φ + WithLp.ofLp y)).congr (ae_of_all _ fun x => ?_)
      simp only [Function.comp_apply, e]
    · refine i2.norm.congr (ae_of_all _ fun y => ?_)
      simp only [Function.comp_apply, e, st_E, Complex.norm_real, Real.norm_of_nonneg (f0 _)]
      rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => f0 _)]
  unfold st_E st_P
  rw [← cov_gauss_add h1 h2, integral_map ha.measurable.aemeasurable hm.aestronglyMeasurable, integral_prod_symm _ hi]
  exact integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => by simp only [e]))
lemma lsA_E_even {S : st_Cov L N} (hS : S.PosSemidef) {F : st_Fn L N} (h : ∀ φ, F (-φ) = F φ) (φ : st_Fld L N) : st_E S F (-φ) = st_E S F φ := by
  have := stE_inv_neg hS fun ζ => F (-φ + ζ)
  refine this.symm.trans (integral_congr_ae (ae_of_all _ fun ζ => ?_))
  change F (-φ + -WithLp.ofLp ζ) = _
  rw [← neg_add, h]
end gauss

variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} {C a s δ g G lam A₁ τ₀ : ℝ}
variable (H : lsA_Bd E m V K C a s δ g G lam A₁ τ₀) (hl : E.q.l₀ ≠ 0) (hτ : 16 ≤ τ₀)
include H hτ
lemma lsA_Z_t1 : lsA_T1 (lsA_pJ E) (mom_ga (sh_Γ E m)) fun χ ζ => st_Z (E.w E.J) V K (χ + ζ) := by
  have h := lsA_circ_t1 H hτ univ
  have e : (fun χ ζ : E.Fld => st_Z (E.w E.J) V K (χ + ζ)) = fun χ ζ => circ (st_G E.L E.N E.J) (fun b => st_I (E.w E.J) V b (χ + ζ)) (fun X => K X (χ + ζ)) univ := by
    funext χ ζ; rw [st_Z, ← st_circ_eval (st_I (E.w E.J) V) K]
  rw [e]; exact h
lemma lsA_Z_cont : Continuous (st_Z (E.w E.J) V K) := by
  have : st_Z (E.w E.J) V K = fun φ : E.Fld => circ (st_G E.L E.N E.J) (fun b => st_I (E.w E.J) V b φ) (fun X => K X φ) univ := by
    funext φ; rw [st_Z, ← st_circ_eval (st_I (E.w E.J) V) K]
  rw [this]; unfold circ
  exact (ContDiff.sum fun X _ => (contDiff_prod fun b _ => lsA_I_sm H.pr b).mul (lsA_ext_smooth H.pr.Kad.smooth X)).continuous
lemma lsA_Z1_eq : st_E (sh_Γ E m) (st_Z (E.w E.J) V K) = fun χ => ∫ ζ, st_Z (E.w E.J) V K (χ + ζ) ∂(mom_ga (sh_Γ E m)) := funext fun χ => lsA_ga_E _ _ (lsA_Z_cont H hτ) χ
theorem lsA_Z1_smooth : ContDiff ℝ ∞ (sh_Z1 E m V K) := by
  have h := ((lsA_Z_t1 H hτ).ex lsA_pJ_cont).2.1
  rw [← lsA_Z1_eq H hτ] at h
  exact Complex.reCLM.contDiff.comp h

theorem lsA_exact {C₀ B g' : ℝ} {V₀ : E.Pot} (O : sh_One E C₀ B δ g' G (E.w E.J) V₀ V K) (hr : ∀ x S, (V₀ x S).im = 0) (hw : (E.w E.J).PosSemidef) :
    (∃ c : ℝ, ∀ χ, st_E (E.w (E.J + m)) (fun ψ => Complex.exp (-st_VX V₀ univ ψ)) χ = (Real.exp c * sh_Z1 E m V K χ : ℝ)) ∧ (∀ χ, 0 < sh_Z1 E m V K χ) ∧
      (∀ χ, sh_Z1 E m V K (-χ) = sh_Z1 E m V K χ) ∧ ∀ χ, st_E (sh_Γ E m) (st_Z (E.w E.J) V K) χ = (sh_Z1 E m V K χ : ℂ) := by
  obtain ⟨u, hu, hex⟩ := O.exact
  set f : E.Fld → ℝ := fun φ => Real.exp (-(st_VX V₀ univ φ).re) with hf
  have c0 : Continuous fun φ => (st_VX V₀ univ φ).re := Complex.continuous_re.comp (stD_VX_smooth V₀ univ).continuous
  have cf : Continuous f := Real.continuous_exp.comp c0.neg
  have hF : (fun ψ : E.Fld => Complex.exp (-st_VX V₀ univ ψ)) = fun ψ => (f ψ : ℂ) := by
    funext ψ
    have : st_VX V₀ univ ψ = ((st_VX V₀ univ ψ).re : ℂ) := Complex.ext rfl (by simpa using st_q_im.1 (st_q_VX (fun x S => st_q_im.2 (hr x S)) univ ψ))
    rw [hf]; push_cast; rw [← this]
  have i1 : ∀ φ, Integrable (fun ζ => (f (φ + WithLp.ofLp ζ) : ℂ)) (st_P (E.w E.J)) := fun φ => by
    refine (O.int φ).congr (ae_of_all _ fun ζ => ?_)
    exact congrFun hF (φ + WithLp.ofLp ζ)
  rw [hF] at hex
  set F : E.Fld → ℝ := fun φ => ∫ ζ, f (φ + WithLp.ofLp ζ) ∂(st_P (E.w E.J)) with hFd
  have eF : ∀ φ, st_E (E.w E.J) (fun ψ => (f ψ : ℂ)) φ = (F φ : ℂ) := fun φ => integral_complex_ofReal
  have i1r : ∀ φ, Integrable (fun ζ => f (φ + WithLp.ofLp ζ)) (st_P (E.w E.J)) := fun φ => by simpa using (i1 φ).re
  have F0 : ∀ φ, 0 < F φ := fun φ => by
    rw [hFd]; simp only
    rw [integral_pos_iff_support_of_nonneg (fun ζ => (Real.exp_pos _).le) (i1r φ)]
    have : Function.support (fun ζ : EuclideanSpace ℝ E.Site => f (φ + WithLp.ofLp ζ)) = Set.univ := Set.eq_univ_of_forall fun ζ => (Real.exp_pos _).ne'
    rw [this]; simp
  have uz : Complex.exp (-u) = (Real.exp (-u.re) : ℂ) := by
    have : u = (u.re : ℂ) := Complex.ext rfl (by simpa using hu)
    conv_lhs => rw [this]
    push_cast; rfl
  have eZ : ∀ φ, st_Z (E.w E.J) V K φ = ((Real.exp u.re * F φ : ℝ) : ℂ) := fun φ => by
    have := hex φ
    rw [eF, uz] at this
    have h1 : ((Real.exp u.re : ℝ) : ℂ) * (Real.exp (-u.re) : ℝ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    calc _ = ((Real.exp u.re : ℝ) : ℂ) * (Real.exp (-u.re) : ℝ) * st_Z (E.w E.J) V K φ := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, ← this]; push_cast; rfl
  have iZ : ∀ χ, Integrable (fun ζ => st_Z (E.w E.J) V K (χ + ζ)) (mom_ga (sh_Γ E m)) := ((lsA_Z_t1 H hτ).ex lsA_pJ_cont).1
  have iF : ∀ χ, Integrable (fun ζ => Real.exp u.re * F (χ + ζ)) (mom_ga (sh_Γ E m)) := fun χ => by
    have := (iZ χ).re
    refine this.congr (ae_of_all _ fun ζ => ?_)
    simp only [eZ]; exact Complex.ofReal_re _
  have cF : Continuous F := by
    have h1 : F = fun φ => Real.exp (-u.re) * (st_Z (E.w E.J) V K φ).re := by
      funext φ; rw [eZ, Complex.ofReal_re, ← mul_assoc, ← Real.exp_add]; simp
    rw [h1]; exact continuous_const.mul (Complex.continuous_re.comp (lsA_Z_cont H hτ))
  have eZ1 : ∀ χ, st_E (sh_Γ E m) (st_Z (E.w E.J) V K) χ = ((∫ ζ, Real.exp u.re * F (χ + ζ) ∂(mom_ga (sh_Γ E m)) : ℝ) : ℂ) := fun χ => by
    rw [lsA_Z1_eq H hτ, ← integral_complex_ofReal]; exact integral_congr_ae (ae_of_all _ fun ζ => eZ _)
  have e1 : ∀ χ, sh_Z1 E m V K χ = ∫ ζ, Real.exp u.re * F (χ + ζ) ∂(mom_ga (sh_Γ E m)) := fun χ => by rw [sh_Z1, eZ1, Complex.ofReal_re]
  refine ⟨⟨-u.re, fun χ => ?_⟩, fun χ => ?_, fun χ => ?_, fun χ => by rw [eZ1, e1]⟩
  · rw [sh_w_add, hF, lsA_E_add hw H.pr.psd cf (fun φ => (Real.exp_pos _).le) i1 χ]
    · have : st_E (E.w E.J) (fun φ => (f φ : ℂ)) = fun φ => (F φ : ℂ) := funext eF
      have cF' : Continuous fun φ => (F φ : ℂ) := Complex.continuous_ofReal.comp cF
      rw [this, lsA_ga_E _ _ cF', integral_complex_ofReal, e1, integral_const_mul, ← mul_assoc, ← Real.exp_add]; simp
    · have h1 : Integrable (fun ζ => (F (χ + ζ) : ℂ)) (mom_ga (sh_Γ E m)) := by
        have := (iF χ).const_mul (Real.exp (-u.re))
        refine (this.ofReal (𝕜 := ℂ)).congr (ae_of_all _ fun ζ => ?_)
        simp only []
        rw [← mul_assoc, ← Real.exp_add]; simp
      rw [mom_ga_eq] at h1
      have h2 := (integrable_map_measure ((Complex.continuous_ofReal.comp cF).comp (continuous_const.add continuous_id)).aestronglyMeasurable (by fun_prop)).1 h1
      refine h2.congr (ae_of_all _ fun ζ => ?_)
      exact (eF _).symm
  · rw [e1, integral_pos_iff_support_of_nonneg (fun ζ => (mul_pos (Real.exp_pos _) (F0 _)).le) (iF χ)]
    have : Function.support (fun ζ : E.Fld => Real.exp u.re * F (χ + ζ)) = Set.univ := Set.eq_univ_of_forall fun ζ => (mul_pos (Real.exp_pos _) (F0 _)).ne'
    rw [this]; simp
  · have ev : ∀ φ, st_Z (E.w E.J) V K (-φ) = st_Z (E.w E.J) V K φ := fun φ => by
      have h1 : ∀ φ : E.Fld, (f (-φ) : ℂ) = (f φ : ℂ) := fun φ => by
        have hv : st_VX V₀ univ (-φ) = st_VX V₀ univ φ := by
          simp only [st_VX, Finset.sum_apply]; exact sum_congr rfl fun y _ => (stA_Vx_reg V₀ y).even φ
        simp only [hf, hv]
      have h2 := lsA_E_even hw (F := fun φ => (f φ : ℂ)) h1 φ
      rw [eF, eF] at h2
      have h3 : F (-φ) = F φ := by exact_mod_cast h2
      rw [eZ, eZ, h3]
    rw [sh_Z1, lsA_E_even H.pr.psd ev, sh_Z1]
end Rg
