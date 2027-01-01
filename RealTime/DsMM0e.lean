import RealTime.DsMM0c
import RealTime.DsMThConc

/-!
# The limit `M² → 0` in real time

`mass_spread`: as `M² → 0` the one-particle norm `‖U(s) k V - k V‖²` converges to `spread`, `2r Re (W0(V, V) - W0(V, V moved by s))`, and `spread_late`: this grows linearly, with the rate `r/(4π²)`.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m r : ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : (sphereM m r).T → K}

lemma time_mv {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s : ℝ) {V : Fin 5 → ℂ} (hV : Tube .dS V) : Tube .dS (mv (time Λ s) V) := iso_tube (time_isom l s) hV

lemma nrm_sq (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {V : Fin 5 → ℂ} (hV : Tube .dS V) : ‖k V‖ ^ 2 = r * (FM m (formC .dS V (bar V))).re := by
  have a := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (k V)
  rw [P.k_inner _ _ hV hV, dSW_eq] at a
  have b := congrArg Complex.re a
  rw [Complex.re_ofReal_mul] at b
  rw [b]; norm_cast

/-- The mean square at mass `M`. -/
lemma dif_sq (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {V : Fin 5 → ℂ} (hV : Tube .dS V) (s : ℝ) :
    ‖U (time Λ s) (k V) - k V‖ ^ 2 = 2 * r * (FM m (formC .dS V (bar V)) - FM m (formC .dS (mv (time Λ s) V) (bar V))).re := by
  have tV := time_mv l s hV
  have n : ‖U (time Λ s) (k V)‖ = ‖k V‖ := by
    have := P.U_unitary _ (time_isom l s) (k V) (k V)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have : ‖U (time Λ s) (k V)‖ ^ 2 = ‖k V‖ ^ 2 := by exact_mod_cast this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), n, nrm_sq P hV, (P.U_k _ V (time_isom l s) hV).2, P.k_inner _ _ hV tV, dSW_eq, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.sub_re]
  ring

/-- **The massless limit of the change of the field**, in the same way for all realisations. -/
theorem mass_spread (r : ℝ) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {V : Fin 5 → ℂ} (hV : Tube .dS V) (s : ℝ) :
    Tendsto (fun m : ℝ => 2 * r * (FM m (formC .dS V (bar V)) - FM m (formC .dS (mv (time Λ s) V) (bar V))).re) (𝓝[>] 0) (𝓝 (spread r Λ V s)) := by
  have a := FM_zero (form_cut hV hV)
  have b := FM_zero (form_cut hV (time_mv l s hV))
  have t := ((Complex.continuous_re.tendsto _).comp (a.sub b)).const_mul (2 * r)
  refine t.congr fun m => ?_
  simp only [Function.comp, sub_sub_sub_cancel_right]; rfl

/-- The logarithmic growth of `W0` along `e^s`. -/
lemma W0_log {b : ℝ → ℂ} {A : ℂ} (hA : A ≠ 0) (hb : Tendsto (fun s => (Real.exp (-s) : ℂ) * b s) atTop (𝓝 A)) : Tendsto (fun s : ℝ => (W0 (b s)).re / s) atTop (𝓝 (-(1 / (8 * Real.pi ^ 2)))) := by
  have pi0 := Real.pi_pos
  have t1 : Tendsto (fun s : ℝ => (Real.exp (-s) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
    rw [ofReal_zero] at this; exact this
  have c1 : Tendsto (fun s : ℝ => (Real.exp (-s) : ℂ) * (1 - b s)) atTop (𝓝 (-A)) := by
    have := t1.sub hb
    rw [zero_sub] at this
    exact this.congr fun s => by ring
  have nA : -A ≠ 0 := neg_ne_zero.2 hA
  have i0 : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  -- the pole
  have p1 : Tendsto (fun s : ℝ => (1 / (1 - b s)).re) atTop (𝓝 0) := by
    have := (t1.div c1 nA)
    rw [zero_div] at this
    have := (Complex.continuous_re.tendsto _).comp this
    rw [Complex.zero_re] at this
    refine this.congr fun s => ?_
    have e : (Real.exp (-s) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
    simp only [Function.comp, Pi.div_apply]
    congr 1
    conv_lhs => rw [← mul_one (Real.exp (-s) : ℂ), mul_assoc, one_mul]
    exact mul_div_mul_left _ _ e
  -- the logarithm
  have n1 : Tendsto (fun s : ℝ => Real.log ‖(Real.exp (-s) : ℂ) * (1 - b s)‖) atTop (𝓝 (Real.log ‖-A‖)) := (c1.norm).log (norm_ne_zero_iff.2 nA)
  have l1 : Tendsto (fun s : ℝ => (Complex.log ((1 - b s) / 2)).re / s) atTop (𝓝 1) := by
    have h := (((n1.sub_const (Real.log 2)).mul i0).add_const 1)
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [c1.eventually_ne nA, eventually_gt_atTop 0] with s hs s0
    have z : 1 - b s ≠ 0 := right_ne_zero_of_mul hs
    rw [Complex.log_re, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 z), Real.log_exp, Real.log_div (norm_ne_zero_iff.2 z) (by norm_num), Complex.norm_ofNat]
    field_simp; ring
  have T := (((p1.mul i0).sub l1).sub (i0.const_mul (7 / 3))).div_const (8 * Real.pi ^ 2)
  rw [zero_mul, mul_zero, sub_zero, zero_sub, neg_div] at T
  refine T.congr fun s => ?_
  have e : (W0 (b s)).re = ((1 / (1 - b s)).re - (Complex.log ((1 - b s) / 2)).re - 7 / 3) / (8 * Real.pi ^ 2) := by
    unfold W0
    rw [show 8 * (Real.pi : ℂ) ^ 2 = ((8 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, Complex.sub_re, Complex.sub_re]
    congr 2; norm_num
  rw [e]; ring

/-- The point of the observer. -/
lemma time_form {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (V : Fin 5 → ℂ) (s : ℝ) : formC .dS (mv (time Λ s) V) (bar V) = formC .dS (mv (boost s) (mv Λ⁻¹ V)) (bar (mv Λ⁻¹ V)) := by
  obtain ⟨m, a, b⟩ := inv_isom l
  have e : Λ⁻¹ * time Λ s = boost s * Λ⁻¹ := by unfold time; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, b, Matrix.one_mul]
  have c : bar (mv Λ⁻¹ V) = mv Λ⁻¹ (bar V) := by
    funext i; simp [bar, mv, Matrix.mulVec, dotProduct, map_sum]
  rw [c, ← mv_mul, ← e, mv_mul, iso_formC m]

/-- **The random walk of the massless field.** -/
theorem spread_late (r : ℝ) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {V : Fin 5 → ℂ} (hV : Tube .dS V) : Tendsto (fun s : ℝ => spread r Λ V s / s) atTop (𝓝 (r / (4 * Real.pi ^ 2))) := by
  obtain ⟨m, a, b⟩ := inv_isom l
  have tV := iso_tube m hV
  have sl := Complex.slitPlane_ne_zero (late_slit tV tV)
  have h := W0_log (neg_ne_zero.1 sl) (boost_late (mv Λ⁻¹ V) (mv Λ⁻¹ V))
  have i0 : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have t := ((i0.const_mul (W0 (formC .dS V (bar V))).re).sub h).const_mul (2 * r)
  have v : 2 * r * ((W0 (formC .dS V (bar V))).re * 0 - -(1 / (8 * Real.pi ^ 2))) = r / (4 * Real.pi ^ 2) := by ring
  rw [v] at t
  refine t.congr fun s => ?_
  unfold spread
  rw [time_form l, Complex.sub_re]; ring

end RealTime.DsM.Th
