module

public import DSTriviality.ConeDense

/-!
# Plane waves at complex points of Minkowski space

`Tb w` says that `w ∈ ℂ⁴` lies in the forward tube, `Im w₀ > |Im w⃗|`.  There the plane wave `phc w p = exp(i(w₀|p| - w⃗·p))` is square integrable on the light cone, and
the inner product of two of them is `2π/((w⃗ - v̄⃗)² - (w₀ - v̄₀)²)` (`phc_ip`).  These vectors are used for the curved spaces, which are conformal to parts of Minkowski space.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace ComplexConjugate

namespace DSTriviality.Mink

open Flat FlatTriviality OS

/-- `∫ e^{-τ|p| + (u + ix)·p} d³p/2|p|` for `|u| < Re τ`: the function `2π/(τ² - (u + ix)²)`. -/
theorem cone_kernC {τ : ℂ} (u x : P) (ht : ‖u‖ < τ.re) :
    Integrable (fun p => Complex.exp (-τ * ‖p‖ + ⟪u, p⟫ + Complex.I * ⟪x, p⟫)) cone ∧
      (τ ^ 2 - (‖u‖ ^ 2 - ‖x‖ ^ 2 + 2 * Complex.I * ⟪u, x⟫)) * ∫ p, Complex.exp (-τ * ‖p‖ + ⟪u, p⟫ + Complex.I * ⟪x, p⟫) ∂cone = 2 * Real.pi := by
  have pi0 := Real.pi_pos
  set a := τ.re with ha
  set b := τ.im with hb
  have te : τ = a + b * Complex.I := (Complex.re_add_im τ).symm
  set μ : Measure P := cone.withDensity fun p => ENNReal.ofReal (Real.exp (-a * ‖p‖ + ⟪u, p⟫)) with hμ
  set X : P → ℝ := fun p => ⟪x, p⟫ - b * ‖p‖ with hX
  have mX : Measurable X := by simp only [hX]; fun_prop
  have dm : Measurable fun p : P => ENNReal.ofReal (Real.exp (-a * ‖p‖ + ⟪u, p⟫)) := by fun_prop
  have fin : ∀ᵐ p ∂cone, ENNReal.ofReal (Real.exp (-a * ‖p‖ + ⟪u, p⟫)) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have I1 : ∀ F : P → ℂ, ∫ p, F p ∂μ = ∫ p, ((Real.exp (-a * ‖p‖ + ⟪u, p⟫) : ℝ) : ℂ) * F p ∂cone := fun F => by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul dm fin]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  set δ : ℝ := (a - ‖u‖) / (2 * (‖x‖ + |b| + 1)) with hδ
  have n0 : 0 < 2 * (‖x‖ + |b| + 1) := by positivity
  have d0 : 0 < δ := div_pos (sub_pos.2 ht) n0
  have small : ∀ s : ℝ, |s| < δ → ‖u + s • x‖ < a + s * b := fun s hs => by
    have h0 := norm_add_le u (s • x)
    rw [norm_smul, Real.norm_eq_abs] at h0
    have h1 := (lt_div_iff₀ n0).1 hs
    have h2 : -(|s| * |b|) ≤ s * b := by rw [← abs_mul]; exact neg_abs_le _
    nlinarith [abs_nonneg s, abs_nonneg b, norm_nonneg x]
  have ee : ∀ (s : ℝ) p, Real.exp (-(a + s * b) * ‖p‖ + ⟪u + s • x, p⟫) = Real.exp (-a * ‖p‖ + ⟪u, p⟫) * Real.exp (s * X p) := fun s p => by
    rw [← Real.exp_add, inner_add_left, real_inner_smul_left]; congr 1; simp only [hX]; ring
  have int : ∀ s : ℝ, |s| < δ → Integrable (fun p => Real.exp (s * X p)) μ := fun s hs => by
    rw [hμ, integrable_withDensity_iff_integrable_smul₀' dm.aemeasurable fin]
    refine (cone_exp_int (small s hs)).1.congr (ae_of_all _ fun p => ?_)
    simp only [ee, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have sub : Set.Ioo (-δ) δ ⊆ interior (ProbabilityTheory.integrableExpSet X μ) := isOpen_Ioo.subset_interior_iff.2 fun s hs => int s (abs_lt.2 hs)
  have z0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet X μ) := sub ⟨by linarith, d0⟩
  set S : Set ℂ := {z | z.re ∈ interior (ProbabilityTheory.integrableExpSet X μ)} with hS
  have So : IsOpen S := isOpen_interior.preimage Complex.continuous_re
  have Sc : IsPreconnected S := by
    have : Convex ℝ (interior (ProbabilityTheory.integrableExpSet X μ)) := ProbabilityTheory.convex_integrableExpSet.interior
    exact (this.is_linear_preimage (f := Complex.re) Complex.reLm.isLinear).isPreconnected
  set q : ℂ → ℂ := fun z => (a + z * b) ^ 2 - (‖u‖ ^ 2 + 2 * z * ⟪u, x⟫ + z ^ 2 * ‖x‖ ^ 2) with hq
  have A : AnalyticOnNhd ℂ (fun z : ℂ => q z * ProbabilityTheory.complexMGF X μ z) S := by
    refine DifferentiableOn.analyticOnNhd (DifferentiableOn.mul (by simp only [hq]; fun_prop) fun z hz => ?_) So
    exact (ProbabilityTheory.hasDerivAt_complexMGF hz).differentiableAt.differentiableWithinAt
  have real : ∀ s : ℝ, |s| < δ → q s * ProbabilityTheory.complexMGF X μ s = 2 * Real.pi := fun s hs => by
    have k := small s hs
    have e := (cone_exp_int k).2
    have p : 0 < (a + s * b) ^ 2 - ‖u + s • x‖ ^ 2 := by nlinarith [norm_nonneg (u + s • x)]
    have : ProbabilityTheory.complexMGF X μ s = ((2 * Real.pi / ((a + s * b) ^ 2 - ‖u + s • x‖ ^ 2) : ℝ) : ℂ) := by
      rw [ProbabilityTheory.complexMGF, I1, ← e, ← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [ee]; push_cast; rfl
    rw [this]
    have n : (((a + s * b) ^ 2 - ‖u + s • x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    have n2 : q s = (((a + s * b) ^ 2 - ‖u + s • x‖ ^ 2 : ℝ) : ℂ) := by
      rw [@norm_add_sq ℝ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
      simp only [hq, RCLike.re_to_real]; push_cast; ring
    rw [n2, Complex.ofReal_div, mul_div_cancel₀ _ n]; push_cast; ring
  have fr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), q z * ProbabilityTheory.complexMGF X μ z = 2 * Real.pi := by
    have t : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto 0; rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using hs
    refine t.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) d0)] with s hs
    exact real s (by simpa using hs)
  have at0 : (0 : ℂ) ∈ S := by simpa [hS] using z0
  have atI : Complex.I ∈ S := by simpa [hS] using z0
  have E := A.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const Sc at0 fr atI
  have pt : ∀ p : P, Complex.exp (-τ * ‖p‖ + ⟪u, p⟫ + Complex.I * ⟪x, p⟫) = ((Real.exp (-a * ‖p‖ + ⟪u, p⟫) : ℝ) : ℂ) * Complex.exp (Complex.I * X p) := fun p => by
    rw [te, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [hX]; push_cast; ring
  refine ⟨(cone_exp_int ht).1.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun p => ?_), ?_⟩
  · rw [Complex.norm_exp]; simp [ha]
  · simp only at E
    have q' : q Complex.I = τ ^ 2 - (‖u‖ ^ 2 - ‖x‖ ^ 2 + 2 * Complex.I * ⟪u, x⟫) := by
      simp only [hq]; rw [Complex.I_sq, te]; ring
    rw [← E, ProbabilityTheory.complexMGF, I1, q']
    simp only [← pt]

/-- The spatial parts of the real and of the imaginary part. -/
noncomputable def spr (w : Fin 4 → ℂ) : P := sp fun i => (w i).re
noncomputable def spi (w : Fin 4 → ℂ) : P := sp fun i => (w i).im

/-- The forward tube. -/
def Tb (w : Fin 4 → ℂ) : Prop := ‖spi w‖ < (w 0).im

/-- The complex Lorentz square. -/
def Qc (w : Fin 4 → ℂ) : ℂ := w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2

/-- The plane wave at a complex point. -/
noncomputable def phc (w : Fin 4 → ℂ) (p : P) : ℂ := Complex.exp (Complex.I * (w 0 * ‖p‖ - (w 1 * p 0 + w 2 * p 1 + w 3 * p 2)))

lemma phc_c2 (w : Fin 4 → ℂ) : Continuous (phc w) := by unfold phc; fun_prop
lemma phc_c1 (p : P) : Continuous fun w => phc w p := by unfold phc; fun_prop

lemma phc_real (x : Fin 4 → ℝ) (p : P) : phc (fun i => (x i : ℂ)) p = ph x p := by
  unfold phc ph; congr 2
  rw [real_inner_comm, inner_sp]; push_cast; ring

/-- The product of two plane waves. -/
lemma phc_mul (v w : Fin 4 → ℂ) (p : P) : conj (phc v p) * phc w p = Complex.exp (-(-Complex.I * (w 0 - conj (v 0))) * ‖p‖ + ⟪spi v + spi w, p⟫ + Complex.I * ⟪spr v - spr w, p⟫) := by
  unfold phc
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [real_inner_comm, inner_add_right, real_inner_comm p (spr v - spr w), inner_sub_right]
  unfold spi spr
  simp only [inner_sp]
  have e : ∀ i, w i = (w i).re + (w i).im * Complex.I := fun i => (Complex.re_add_im _).symm
  have e' : ∀ i, conj (v i) = (v i).re - (v i).im * Complex.I := fun i => by
    apply Complex.ext <;> simp
  simp only [map_mul, map_sub, map_add, Complex.conj_I, Complex.conj_ofReal, e']
  push_cast
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  generalize (w 0).re = a0 at e0 ⊢
  generalize (w 0).im = b0 at e0 ⊢
  generalize (w 1).re = a1 at e1 ⊢
  generalize (w 1).im = b1 at e1 ⊢
  generalize (w 2).re = a2 at e2 ⊢
  generalize (w 2).im = b2 at e2 ⊢
  generalize (w 3).re = a3 at e3 ⊢
  generalize (w 3).im = b3 at e3 ⊢
  rw [e0, e1, e2, e3]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem phc_int {v w : Fin 4 → ℂ} (hv : Tb v) (hw : Tb w) : Integrable (fun p => conj (phc v p) * phc w p) cone ∧
    -Qc (fun i => w i - conj (v i)) * ∫ p, conj (phc v p) * phc w p ∂cone = 2 * Real.pi := by
  have h : ‖spi v + spi w‖ < (-Complex.I * (w 0 - conj (v 0))).re := by
    refine (norm_add_le _ _).trans_lt ?_
    unfold Tb at hv hw
    simp; linarith
  have k := cone_kernC (spi v + spi w) (spr v - spr w) h
  simp only [← phc_mul] at k
  refine ⟨k.1, ?_⟩
  rw [← k.2]
  congr 1
  have n1 : (‖spi v + spi w‖ : ℂ) ^ 2 = ((v 1).im + (w 1).im) ^ 2 + ((v 2).im + (w 2).im) ^ 2 + ((v 3).im + (w 3).im) ^ 2 := by
    unfold spi; rw [← sp_add]; exact_mod_cast sp_norm _
  have n2 : (‖spr v - spr w‖ : ℂ) ^ 2 = ((v 1).re - (w 1).re) ^ 2 + ((v 2).re - (w 2).re) ^ 2 + ((v 3).re - (w 3).re) ^ 2 := by
    unfold spr; rw [← sp_sub]; exact_mod_cast sp_norm _
  have n3 : ((⟪spi v + spi w, spr v - spr w⟫ : ℝ) : ℂ) = ((v 1).im + (w 1).im) * ((v 1).re - (w 1).re) + ((v 2).im + (w 2).im) * ((v 2).re - (w 2).re) + ((v 3).im + (w 3).im) * ((v 3).re - (w 3).re) := by
    unfold spi spr; rw [← sp_add, ← sp_sub, PiLp.inner_apply, Fin.sum_univ_three]
    simp [sp]; ring
  rw [n1, n2, n3]
  have e : ∀ i, w i = (w i).re + (w i).im * Complex.I := fun i => (Complex.re_add_im _).symm
  have e' : ∀ i, conj (v i) = (v i).re - (v i).im * Complex.I := fun i => by
    apply Complex.ext <;> simp
  simp only [Qc, e']
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  generalize (w 0).re = a0 at e0 ⊢
  generalize (w 0).im = b0 at e0 ⊢
  generalize (w 1).re = a1 at e1 ⊢
  generalize (w 1).im = b1 at e1 ⊢
  generalize (w 2).re = a2 at e2 ⊢
  generalize (w 2).im = b2 at e2 ⊢
  generalize (w 3).re = a3 at e3 ⊢
  generalize (w 3).im = b3 at e3 ⊢
  rw [e0, e1, e2, e3]
  linear_combination (-(a0 - (v 0).re + (b0 + (v 0).im) * Complex.I) ^ 2 + ((v 1).im + b1) ^ 2 + ((v 2).im + b2) ^ 2 + ((v 3).im + b3) ^ 2 : ℂ) * Complex.I_sq

lemma Qc_ne {v w : Fin 4 → ℂ} (hv : Tb v) (hw : Tb w) : Qc (fun i => w i - conj (v i)) ≠ 0 := fun h => by
  have := (phc_int hv hw).2
  rw [h, neg_zero, zero_mul] at this
  have pi0 := Real.pi_pos
  exact (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by exact_mod_cast this.symm)

end DSTriviality.Mink
