import FixedCoupling.RgStH1b
import FixedCoupling.RgStG4b
import FixedCoupling.RgStD1b
import FixedCoupling.RgStA1
import FixedCoupling.RgStC1
/-!
# Package 7: tools for 7p, 7a, 7d
`stG_T_shift`, `stG_prod_iSup`, `stG_seg_exp` (the increment of an exponential in the Taylor norm, with interpolation), `stG_T_pol` (change of the
seminorm for polynomials), `stG_Phi_back` (scale `j+1` against scale `j`), `stG_VbT` (rough continuous bound of `V(b)`).
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

section gen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem stG_T_shift (p : Seminorm ℝ E) (F : E → ℂ) (ζ φ : E) : norm_T p (fun ψ => F (ψ + ζ)) φ = norm_T p F (φ + ζ) := by
  simp only [norm_T, norm_A, norm_D, iteratedFDeriv_comp_add_right]

theorem stG_prod_iSup {ι I : Type*} [Nonempty I] (s : Finset ι) (f : ι → I → ℝ≥0∞) : ∏ i ∈ s, ⨆ t, f i t ≤ ⨆ t : ι → I, ∏ i ∈ s, f i (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    refine (mul_le_mul_right ih _).trans ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun u => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun t => ?_
    refine le_trans ?_ (le_iSup _ (Function.update t a u))
    rw [prod_insert ha, Function.update_self]
    refine mul_le_mul_right (le_of_eq (prod_congr rfl fun i hi => ?_)) _
    rw [Function.update_of_ne (by rintro rfl; exact ha hi)]

theorem stG_T_pol {p p' : Seminorm ℝ E} {θ : ℝ≥0} (h1 : 1 ≤ θ) (h : p ≤ θ • p') {F : E → ℂ} {k : ℕ} (hF : mom_pol (k + 1) F) (φ : E) :
    norm_T p' F φ ≤ (θ : ℝ≥0∞) ^ k * norm_T p F φ := by
  have hθ : θ ≠ 0 := by rintro rfl; simp at h1
  have h1' : (1 : ℝ≥0∞) ≤ θ := by exact_mod_cast h1
  rw [norm_T, norm_T, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  by_cases hn : n ≤ k
  · refine (norm_A_scale hθ h F n φ).trans ?_
    gcongr
  · have : iteratedFDeriv ℝ n F φ = 0 := (stA_pol_mono (not_le.1 hn) hF).2 φ
    simp [norm_A, norm_D, this]

variable [FiniteDimensional ℝ E]
/-- The increment of an exponential, with the interpolation inside the norm. -/
theorem stG_seg_exp (p : Seminorm ℝ E) {a b : E → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {Ra Rb : E → ℝ} (ca : Continuous Ra) (cb : Continuous Rb)
    (h0 : ∀ φ, 0 ≤ Ra φ) (h0' : ∀ φ, 0 ≤ Rb φ) (h1 : ∀ φ, norm_T p a φ ≤ ENNReal.ofReal (Ra φ)) (h2 : ∀ φ, norm_T p b φ ≤ ENNReal.ofReal (Rb φ)) (φ : E) :
    norm_T p (fun ψ => Complex.exp (-b ψ) - Complex.exp (-a ψ)) φ ≤
      ⨆ t : unitInterval, norm_T p (fun ψ => (b ψ - a ψ) * Complex.exp (-((1 - (t : ℝ) : ℝ) * a ψ + ((t : ℝ) : ℂ) * b ψ))) φ := by
  set F : ℝ → E → ℂ := fun t ψ => Complex.exp (-((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ)) with hF
  set F' : ℝ → E → ℂ := fun t ψ => -((b ψ - a ψ) * Complex.exp (-((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ))) with hF'
  have sG : ∀ t : ℝ, ContDiff ℝ ∞ fun ψ => ((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ) := fun t =>
    (contDiff_const.mul ha).add (contDiff_const.mul hb)
  have sm : ∀ t : ℝ, ContDiff ℝ ∞ (F' t) := fun t => ((hb.sub ha).mul (Complex.contDiff_exp.comp (sG t).neg)).neg
  have cont : Continuous fun φ => (Ra φ + Rb φ) * Real.exp (Ra φ + Rb φ) := by fun_prop
  have bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ, norm_T p (F' t) φ ≤ ENNReal.ofReal ((Ra φ + Rb φ) * Real.exp (Ra φ + Rb φ)) := by
    intro t ht φ
    have hs : 0 ≤ Ra φ + Rb φ := add_nonneg (h0 φ) (h0' φ)
    have k1 : norm_T p (fun ψ => b ψ - a ψ) φ ≤ ENNReal.ofReal (Ra φ + Rb φ) := by
      refine (norm_sub_T_le p hb ha φ).trans ?_
      rw [add_comm, ENNReal.ofReal_add (h0 φ) (h0' φ)]; exact add_le_add (h1 φ) (h2 φ)
    have ce : ∀ (c : ℝ) (G : E → ℂ) (R : ℝ), 0 ≤ c → c ≤ 1 → ContDiff ℝ ∞ G → norm_T p G φ ≤ ENNReal.ofReal R → norm_T p (fun ψ => (c : ℂ) * G ψ) φ ≤ ENNReal.ofReal R := by
      intro c G R hc hc' hG hR
      rw [sd_T_csmul p hG]
      refine le_trans ?_ hR
      calc _ ≤ 1 * norm_T p G φ := by gcongr; rw [← ofReal_norm, ENNReal.ofReal_le_one, Complex.norm_real, Real.norm_of_nonneg hc]; exact hc'
        _ = _ := one_mul _
    have k2 : norm_T p (fun ψ => ((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ)) φ ≤ ENNReal.ofReal (Ra φ + Rb φ) := by
      refine (norm_T_add_le p (contDiff_const.mul ha) (contDiff_const.mul hb) φ).trans ?_
      rw [ENNReal.ofReal_add (h0 φ) (h0' φ)]
      exact add_le_add (ce _ _ _ (by linarith [ht.2]) (by linarith [ht.1]) ha (h1 φ)) (ce _ _ _ ht.1 ht.2 hb (h2 φ))
    have k3 : norm_T p (fun ψ => -((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ)) φ ≤ ENNReal.ofReal (Ra φ + Rb φ) := (norm_T_neg p _ φ).trans_le k2
    have k4 := norm_T_exp p (sG t).neg φ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top k3)
    rw [show F' t = fun ψ => -((b ψ - a ψ) * Complex.exp (-((1 - t : ℝ) * a ψ + (t : ℂ) * b ψ))) from rfl, norm_T_neg]
    refine (norm_T_mul_le p (hb.sub ha) (Complex.contDiff_exp.comp (sG t).neg) φ).trans ?_
    rw [ENNReal.ofReal_mul hs]
    refine mul_le_mul' k1 (k4.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    have := ENNReal.toReal_le_of_le_ofReal hs k3
    have := Complex.re_le_norm (-((1 - t : ℝ) * a φ + (t : ℂ) * b φ))
    linarith
  have key := stH_seg p (F := F) (F' := F') cont (fun φ t _ => by
    have h : HasDerivAt (fun t : ℝ => -((1 - t : ℝ) * a φ + (t : ℂ) * b φ)) (-(b φ - a φ)) t := by
      have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have := ((h3.mul_const (b φ - a φ)).const_add (a φ)).neg
      rw [one_mul] at this
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [Pi.neg_apply]; push_cast; ring
    have := h.cexp
    refine this.congr_deriv ?_
    simp only [hF']; ring) (fun t _ => sm t) bd φ
  have e : (fun ψ => Complex.exp (-b ψ) - Complex.exp (-a ψ)) = F 1 - F 0 := by
    funext ψ; simp only [hF, Pi.sub_apply]; congr 2 <;> · push_cast; ring_nf
  rw [e]
  refine key.trans ?_
  calc _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ⨆ t : unitInterval, norm_T p (fun ψ => (b ψ - a ψ) * Complex.exp (-((1 - (t : ℝ) : ℝ) * a ψ + ((t : ℝ) : ℂ) * b ψ))) φ := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        refine le_trans (le_of_eq ?_) (le_iSup _ (⟨t, ht.1.le, ht.2⟩ : unitInterval))
        exact norm_T_neg p _ φ
    _ = _ := by simp
end gen

theorem stG_Phi_back {M : ℕ} [NeZero M] {h h' : ℝ≥0} (hh : h ≠ 0) (hh' : h' ≠ 0) (R : ℝ≥0) {l : ℝ≥0} (hl : 1 ≤ l) (P : ℕ) :
    (norm_Phi h' (l * R) P : Seminorm ℝ (norm_Site 4 M → ℝ)) ≤ (l ^ P * (h / h')) • norm_Phi h R P := by
  intro f
  rw [smul_apply, NNReal.smul_def, smul_eq_mul]
  have h0 : 0 ≤ norm_Phi h R P f := apply_nonneg _ _
  refine (norm_Phi_le_iff hh' f (by positivity)).2 fun q hq w x => ?_
  have h1 := (norm_Phi_le_iff hh f h0).1 le_rfl q hq w x
  have h2 : (h' : ℝ) ≠ 0 := by exact_mod_cast hh'
  have h3 : (l : ℝ) ^ q ≤ l ^ P := pow_le_pow_right₀ (by exact_mod_cast hl) hq
  calc ((l * R : ℝ≥0) : ℝ) ^ q * |norm_diffs w f x| = (l : ℝ) ^ q * ((R : ℝ) ^ q * |norm_diffs w f x|) := by push_cast; ring
    _ ≤ l ^ P * (norm_Phi h R P f * h) := by gcongr
    _ = _ := by push_cast; field_simp

theorem stG_PhiY_cont {M : ℕ} [NeZero M] (h R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site 4 M)) : Continuous (norm_PhiY h R P Y) :=
  ((norm_PhiY h R P Y).convexOn.locallyLipschitz).continuous
theorem stG_ph_cont (E : st_Env) (s : Bool) (Y : Set E.Site) : Continuous (E.ph s Y) := stG_PhiY_cont _ _ _ _
theorem stG_php_cont (E : st_Env) (s : Bool) (Y : Set E.Site) : Continuous (E.php s Y) := stG_PhiY_cont _ _ _ _
theorem stG_Vb_smooth {L N j : ℕ} [NeZero L] (A : st_Pot L N) (b : st_Blk L N j) : ContDiff ℝ ∞ (st_Vb A b) := stC_VX_contDiff A _

end Rg
