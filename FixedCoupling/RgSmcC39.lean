import FixedCoupling.RgBxF0
import FixedCoupling.RgShDef
import FixedCoupling.SphSolve
/-!
# The other modes, part C39: the equation `-Δ G + M² G = f` on the sphere, `0 < M² ≤ 2`
`smc_reso`: for smooth `f` there is a smooth solution. As in `SphSolve`, with `1 - s K`, `s = 2 - M²`, `‖s K‖ ≤ s/2 < 1`, in place of `1 - S`. `smc_sob`: the form `sh_soboB` in terms of solutions.
-/
open MeasureTheory Filter Topology FlatTriviality
set_option linter.unusedVariables false
namespace Rg
open DSTriviality.S4

lemma smc_grN : ‖grC‖ ≤ 1 / 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
lemma smc_sgN {s : ℝ} (s0 : 0 ≤ s) (s2 : s < 2) : ‖s • grC‖ < 1 := by
  refine (ContinuousLinearMap.opNorm_smul_le s grC).trans_lt ?_
  rw [Real.norm_eq_abs, abs_of_nonneg s0]
  nlinarith [smc_grN, norm_nonneg grC]

section
variable {s : ℝ} (s0 : 0 ≤ s) (s2 : s < 2)
/-- `(1 - sK)⁻¹ K`. -/
noncomputable def smc_sl : C(S4, ℝ) →L[ℝ] C(S4, ℝ) := (↑(Units.oneSub (s • grC) (smc_sgN s0 s2))⁻¹ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) * grC
lemma smc_sl_eq (f : C(S4, ℝ)) : smc_sl s0 s2 f - (s • grC) (smc_sl s0 s2 f) = grC f := by
  have : (1 - s • grC) * smc_sl s0 s2 = grC := (Units.oneSub (s • grC) (smc_sgN s0 s2)).mul_inv_cancel_left grC
  exact congrArg (fun T : C(S4, ℝ) →L[ℝ] C(S4, ℝ) => T f) this
include s0 s2 in
lemma smc_sl_inj {f g : C(S4, ℝ)} (h : f - (s • grC) f = g - (s • grC) g) : f = g := by
  have i : (↑(Units.oneSub (s • grC) (smc_sgN s0 s2))⁻¹ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) * (1 - s • grC) = 1 := (Units.oneSub (s • grC) (smc_sgN s0 s2)).inv_mul
  have a := fun f => congrArg (fun T : C(S4, ℝ) →L[ℝ] C(S4, ℝ) => T f) i
  have b := congrArg (↑(Units.oneSub (s • grC) (smc_sgN s0 s2))⁻¹ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) h
  exact (a f).symm.trans (b.trans (a g))
lemma smc_gr_turn (R : E5 ≃ₗᵢ[ℝ] E5) (g : C(S4, ℝ)) : grC (turn R g) = turn R (grC g) := by ext q; exact gr_turn R g q
lemma smc_sl_turn (R : E5 ≃ₗᵢ[ℝ] E5) (g : C(S4, ℝ)) : smc_sl s0 s2 (turn R g) = turn R (smc_sl s0 s2 g) := by
  apply smc_sl_inj s0 s2
  rw [smc_sl_eq]
  have e : (s • grC) (turn R (smc_sl s0 s2 g)) = turn R ((s • grC) (smc_sl s0 s2 g)) := by
    change s • grC (turn R _) = _
    rw [smc_gr_turn]; rfl
  rw [e]
  have : turn R (smc_sl s0 s2 g) - turn R ((s • grC) (smc_sl s0 s2 g)) = turn R (smc_sl s0 s2 g - (s • grC) (smc_sl s0 s2 g)) := rfl
  rw [this, smc_sl_eq, smc_gr_turn]
end

lemma smc_ev_smooth (Λ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) (b : S4) {n : ℕ} {Φ : (E5 →L[ℝ] E5) × E5 → ℝ} (h : ContDiff ℝ n Φ) : ContDiff ℝ n fun A : E5 →L[ℝ] E5 => Λ (slice inc Φ h.continuous A) b := by
  have s : ContDiff ℝ n (slice inc Φ h.continuous) := slice_smooth inc n Φ h
  have t : ContDiff ℝ n fun g : C(S4, ℝ) => Λ g b := ((ContinuousMap.evalCLM ℝ b).comp Λ).contDiff
  exact t.comp s

lemma smc_hx_smooth {Λ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)} (hΛ : ∀ (R : E5 ≃ₗᵢ[ℝ] E5) g, Λ (turn R g) = turn R (Λ g)) {n : ℕ} {f : E5 → ℝ} (hf : ContDiff ℝ n f) {x : E5} (h : x ≠ 0) : ContDiffAt ℝ n (hx (Λ (res f hf.continuous))) x := by
  obtain ⟨b, hb⟩ : ∃ b : S4, (b : E5) ≠ ‖x‖⁻¹ • x := ⟨anti (nr x h), anti_ne (nr x h)⟩
  have pf : ContDiff ℝ n fun z : (E5 →L[ℝ] E5) × E5 => f (z.1 z.2) := hf.comp (contDiff_fst.clm_apply contDiff_snd)
  set G : E5 → ℝ := fun y => Λ (slice inc (fun z : (E5 →L[ℝ] E5) × E5 => f (z.1 z.2)) pf.continuous (rhoL b (‖y‖⁻¹ • y))) b
  have g : ContDiffAt ℝ n G x := by
    have r : ContDiffAt ℝ n (fun y : E5 => rhoL b (‖y‖⁻¹ • y)) x := rho_nr b h hb
    exact (smc_ev_smooth Λ b pf).contDiffAt.comp x r
  refine g.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with y hy
  have hy : y ≠ 0 := hy
  have e : slice inc (fun z : (E5 →L[ℝ] E5) × E5 => f (z.1 z.2)) pf.continuous (rhoL b (‖y‖⁻¹ • y)) = turn (rho b (nr y hy)) (res f hf.continuous) := by
    ext p
    exact congrArg f (rho_eq _ _ _).symm
  change hx _ y = Λ _ b
  rw [e, hΛ, hx, dite_eq_left hy]
  change _ = Λ (res f hf.continuous) (tm (rho b (nr y hy)) b)
  rw [tm_rho]

lemma smc_hc_smooth {Λ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)} (hΛ : ∀ (R : E5 ≃ₗᵢ[ℝ] E5) g, Λ (turn R g) = turn R (Λ g)) {n : ℕ} {f : E5 → ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n (hc (Λ (res f hf.continuous))) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases h : x = 0
  · subst h
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E5) (ε := 1 / 2) (by norm_num)] with y hy
    have : ‖y‖ < 1 / 2 := by simpa using hy
    unfold hc
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y]), zero_mul]
  · refine ContDiffAt.mul ?_ (smc_hx_smooth hΛ hf h)
    exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).contDiffAt

/-- **The resolvent.** -/
theorem smc_reso {M2 : ℝ} (h0 : 0 < M2) (h2 : M2 ≤ 2) {f : R5 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ∃ G : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ p : S4, f p = -sphLap G p + M2 * G p := by
  have s0 : 0 ≤ 2 - M2 := by linarith
  have s2 : 2 - M2 < 2 := by linarith
  set f0 := res f hf.continuous with hf0
  set h := smc_sl s0 s2 f0 with hh
  have s : ContDiff ℝ (⊤ : ℕ∞) (hc h) := contDiff_iff_forall_nat_le.2 fun m hm => smc_hc_smooth (smc_sl_turn s0 s2) (hf.of_le (by exact_mod_cast hm))
  have sm2 : ContDiff ℝ 2 (hc h) := by first | exact_mod_cast contDiff_infty.1 s 2 | exact s.of_le (by norm_num) | exact s.of_le (by simp)
  refine ⟨hc h, s, fun p => ?_⟩
  let w : C(S4, ℝ) := ⟨fun p => -sphLap (hc h) p + 2 * hc h p, (lap_cont sm2).neg.add (continuous_const.mul (sm2.continuous.comp continuous_subtypeVal))⟩
  let d : C(S4, ℝ) := w - (f0 + (2 - M2) • h)
  have k : ∀ q, gr d q = 0 := fun q => by
    have a : gr w q = h q := (green_all sm2 q).2.trans (hc_sph h q)
    have b : h q - (2 - M2) * grC h q = grC f0 q := congrArg (fun g : C(S4, ℝ) => g q) (smc_sl_eq s0 s2 f0)
    have e : grC d q = grC w q - (grC f0 q + (2 - M2) * grC h q) := by
      simp only [d, map_sub, map_add, map_smul]; rfl
    change grC d q = 0
    rw [e]
    change gr w q - _ = 0
    rw [a, ← b]; ring
  have := gr_inj d k p
  change (-sphLap (hc h) p + 2 * hc h p) - (f p + (2 - M2) * h p) = 0 at this
  rw [hc_sph] at this ⊢
  linarith

/-- The bilinear form of two solutions. -/
theorem smc_sob {M2 : ℝ} (hM : 0 ≤ M2) {h h' : C(S4, ℝ)} {G G' : R5 → ℝ} (hG : ContDiff ℝ 2 G) (hG' : ContDiff ℝ 2 G') (e : ∀ p : S4, h p = -sphLap G p + M2 * G p) (e' : ∀ p : S4, h' p = -sphLap G' p + M2 * G' p) :
    sh_soboB M2 h h' = ∫ p : S4, G p * h' p ∂area := by
  have a1 := bx_sobo_eq hM hG
  have a2 := bx_sobo_eq hM hG'
  have a3 := bx_sobo_eq hM (hG.add hG')
  have f1 : (fun p : S4 => -sphLap G p + M2 * G p) = h := funext fun p => (e p).symm
  have f2 : (fun p : S4 => -sphLap G' p + M2 * G' p) = h' := funext fun p => (e' p).symm
  have f3 : (fun p : S4 => -sphLap (fun x => G x + G' x) p + M2 * (G p + G' p)) = fun p => h p + h' p := funext fun p => by
    rw [lap_add hG hG', e p, e' p]; ring
  have cG := c_sph hG
  have cG' := c_sph hG'
  have s := lap_symm hG hG'
  have lG : Continuous fun p : S4 => sphLap G p := lap_cont hG
  have lG' : Continuous fun p : S4 => sphLap G' p := lap_cont hG'
  change bx_sobo M2 (fun p : S4 => -sphLap (fun x => G x + G' x) p + M2 * (G p + G' p)) = ∫ p : S4, (G p + G' p) * (-sphLap (fun x => G x + G' x) p + M2 * (G p + G' p)) ∂area at a3
  have f3' := fun p : S4 => congrFun f3 p
  have f1' := fun p : S4 => congrFun f1 p
  have f2' := fun p : S4 => congrFun f2 p
  simp only [f3'] at a3
  rw [f1] at a1
  rw [f2] at a2
  simp only [f1'] at a1
  simp only [f2'] at a2
  unfold sh_soboB
  change (bx_sobo M2 (fun p => h p + h' p) - bx_sobo M2 h - bx_sobo M2 h') / 2 = _
  rw [a1, a2, a3]
  have t1 : ∫ p : S4, (G p + G' p) * (h p + h' p) ∂area = ∫ p : S4, G p * h p ∂area + ∫ p : S4, G p * h' p ∂area + (∫ p : S4, G' p * h p ∂area + ∫ p : S4, G' p * h' p ∂area) := by
    rw [← int_ad (by fun_prop) (by fun_prop), ← int_ad (by fun_prop) (by fun_prop), ← int_ad (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  have t2 : ∫ p : S4, G' p * h p ∂area = ∫ p : S4, G p * h' p ∂area := by
    have u1 : ∀ p : S4, G' p * h p = G' p * -sphLap G p + M2 * (G p * G' p) := fun p => by rw [e p]; ring
    have u2 : ∀ p : S4, G p * h' p = G p * -sphLap G' p + M2 * (G p * G' p) := fun p => by rw [e' p]; ring
    simp only [u1, u2]
    rw [int_ad (g := fun p : S4 => G' p * -sphLap G p) (by fun_prop) (by fun_prop), int_ad (g := fun p : S4 => G p * -sphLap G' p) (by fun_prop) (by fun_prop), s]
  rw [t1, t2]; ring
end Rg
