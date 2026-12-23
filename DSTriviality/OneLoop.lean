import DSTriviality.LightFields
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.LinearCombination

/-!
# Light fields with a one-loop mass counterterm

The parts of the proof of Theorem 4 that do not need analysis on the sphere.  `ℓ = λ^(1/4)`, `s / ℓ` is
the constant mode, `p` the value of the other modes at a point and `G` their free variance.

Two inputs are not proved here and appear as hypotheses where they are used: the Brascamp-Lieb
inequality and the rotation invariance of the regularised theory.
-/

open MeasureTheory Filter Topology Real
open scoped Matrix

namespace DSTriviality

/-! ## Algebra of the counterterm -/

/-- With bare mass `κ √λ - 3 λ G` the potential splits into the action of the constant mode, a constant, a term
linear in `p` (which integrates to zero), and Wick-ordered powers of `p`. -/
theorem oneloop_split (ℓ κ s p G : ℝ) (h : ℓ ≠ 0) :
    ℓ ^ 4 / 4 * (s / ℓ + p) ^ 4 + (κ * ℓ ^ 2 - 3 * ℓ ^ 4 * G) / 2 * (s / ℓ + p) ^ 2
      = (s ^ 4 / 4 + κ * s ^ 2 / 2) + (κ * ℓ ^ 2 * G / 2 - 3 / 4 * ℓ ^ 4 * G ^ 2)
        + ℓ * (s ^ 3 + κ * s) * p
        + ((3 / 2 * s ^ 2 + κ / 2) * ℓ ^ 2 * (p ^ 2 - G) + ℓ ^ 3 * s * (p ^ 3 - 3 * G * p)
          + ℓ ^ 4 / 4 * (p ^ 4 - 6 * G * p ^ 2 + 3 * G ^ 2)) := by
  field_simp
  ring

/-- Lower bound on the second derivative of the potential: this is all that convexity needs. -/
theorem oneloop_hessian (ℓ κ φ G : ℝ) :
    -(3 * ℓ ^ 4 * G + max (-κ) 0 * ℓ ^ 2) ≤ 3 * ℓ ^ 4 * φ ^ 2 + (κ * ℓ ^ 2 - 3 * ℓ ^ 4 * G) := by
  have h1 : 0 ≤ (max (-κ) 0 + κ) * ℓ ^ 2 :=
    mul_nonneg (by linarith [le_max_left (-κ) 0]) (sq_nonneg _)
  have h2 : 0 ≤ 3 * ℓ ^ 4 * φ ^ 2 := by positivity
  linarith

/-! ## The covariance cascade -/

section cascade
variable {ι : Type*}

lemma psd_smul {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef :=
  hA.smul hc

/-- The matrix with all entries `1`. -/
def ones (ι : Type*) : Matrix ι ι ℝ := Matrix.of fun _ _ => 1

/-- `G` is the free covariance, `R k` the second-moment matrix of the `k`-th Wick power and `m k` its
(constant) mean.  `bl k` is what Brascamp-Lieb gives.  The conclusion bounds the covariances
of the second and third Wick powers by Hadamard powers of `G`. -/
theorem cascade {G R₁ R₂ R₃ : Matrix ι ι ℝ} {γ m₂ m₃ : ℝ} (hγ : 0 ≤ γ) (hG : G.PosSemidef)
    (bl₁ : (γ • G - R₁).PosSemidef)
    (bl₂ : ((4 * γ) • (G ⊙ R₁) - (R₂ - m₂ ^ 2 • ones ι)).PosSemidef)
    (bl₃ : ((9 * γ) • (G ⊙ R₂) - (R₃ - m₃ ^ 2 • ones ι)).PosSemidef) :
    ((4 * γ ^ 2) • (G ⊙ G) - (R₂ - m₂ ^ 2 • ones ι)).PosSemidef ∧
    ((9 * γ * m₂ ^ 2) • G + (36 * γ ^ 3) • (G ⊙ G ⊙ G) - (R₃ - m₃ ^ 2 • ones ι)).PosSemidef := by
  have a : ((4 * γ ^ 2) • (G ⊙ G) - (R₂ - m₂ ^ 2 • ones ι)).PosSemidef := by
    have := (psd_smul (hG.hadamard bl₁) (by positivity : 0 ≤ 4 * γ)).add bl₂
    convert this using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul]
    ring
  refine ⟨a, ?_⟩
  have := (psd_smul (hG.hadamard a) (by positivity : 0 ≤ 9 * γ)).add bl₃
  convert this using 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul,
    ones, Matrix.of_apply]
  ring

end cascade

/-- The bound on the variance of the interaction refers to itself with a small coefficient. -/
theorem variance_closure {v m c : ℝ} (hv : 0 ≤ v) (hc : c ≤ 1 / 2) (h : v ≤ m + c * v) : v ≤ 2 * m := by
  nlinarith

/-! ## Gaussianity from approximate integration by parts -/

/-- If the characteristic function satisfies `f' = -σ² u f + e` with `|e| ≤ ε`, it is within `ε |u|` of a
Gaussian one. -/
theorem stein_gaussian {f e : ℝ → ℂ} {σ ε : ℝ}
    (hf : ∀ u, HasDerivAt f (-((σ ^ 2 * u : ℝ) : ℂ) * f u + e u) u) (he : ∀ u, ‖e u‖ ≤ ε) (u : ℝ) :
    ‖f u - (exp (-(σ ^ 2 * u ^ 2 / 2)) : ℝ) * f 0‖ ≤ ε * |u| := by
  set E : ℝ → ℝ := fun t => exp (σ ^ 2 * t ^ 2 / 2)
  have hE : ∀ t, HasDerivAt E (σ ^ 2 * t * E t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => σ ^ 2 * t ^ 2 / 2) (σ ^ 2 * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (σ ^ 2)).div_const 2
      convert this using 1
      simp; ring
    have := h1.exp
    convert this using 1
    simp only [E]; ring
  have hF : ∀ t, HasDerivAt (fun t => (E t : ℂ) * f t) ((E t : ℂ) * e t) t := fun t => by
    have := (hE t).ofReal_comp.mul (hf t)
    convert this using 1
    push_cast; ring
  have hmono : ∀ t ∈ Set.uIcc 0 u, E t ≤ E u := fun t ht => by
    have : t ^ 2 ≤ u ^ 2 := by
      rw [sq_le_sq]
      have := Set.abs_sub_left_of_mem_uIcc ht
      simpa using this
    simp only [E]
    gcongr
  have hε : 0 ≤ ε := (norm_nonneg _).trans (he 0)
  have key := (convex_uIcc (0:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => (E t : ℂ) * f t) (f' := fun t => (E t : ℂ) * e t) (C := E u * ε)
    (fun t _ => (hF t).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_mul (hmono t ht) (he t) (norm_nonneg _) (exp_pos _).le)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have e0 : E 0 = 1 := by simp [E]
  have ei : (exp (-(σ ^ 2 * u ^ 2 / 2)) : ℝ) * E u = 1 := by
    simp only [E]; rw [← exp_add]; simp
  have eq : f u - (exp (-(σ ^ 2 * u ^ 2 / 2)) : ℝ) * f 0
      = (exp (-(σ ^ 2 * u ^ 2 / 2)) : ℝ) * ((E u : ℂ) * f u - (E 0 : ℂ) * f 0) := by
    have ei' : ((exp (-(σ ^ 2 * u ^ 2 / 2)) : ℝ) : ℂ) * (E u : ℂ) = 1 := by exact_mod_cast ei
    rw [e0, Complex.ofReal_one]
    linear_combination (-(f u)) * ei'
  rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  calc _ ≤ exp (-(σ ^ 2 * u ^ 2 / 2)) * (E u * ε * ‖u - 0‖) := by gcongr
    _ = (exp (-(σ ^ 2 * u ^ 2 / 2)) * E u) * (ε * |u|) := by rw [sub_zero, Real.norm_eq_abs]; ring
    _ = _ := by rw [ei, one_mul]

/-! ## The law of the constant mode -/

lemma tilt_int {V : ℝ} (hV : 0 < V) (κ : ℝ) :
    Integrable (fun s : ℝ => exp (-(V * (s ^ 4 / 4 + κ * s ^ 2 / 2)) + V / 8 * (1 + s ^ 4))) := by
  -- compare with a Gaussian
  have g : Integrable (fun s : ℝ => exp (V / 8 + (1 + V * |κ| / 2) ^ 2 * (2 / V)) * exp (-1 * s ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  refine g.mono' (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  refine exp_le_exp.mpr ?_
  have h1 : V * (-(κ * s ^ 2)) ≤ V * (|κ| * s ^ 2) := by
    gcongr
    nlinarith [neg_abs_le κ, sq_nonneg s]
  have h2 : 0 ≤ (V * s ^ 2 / 4 - (1 + V * |κ| / 2)) ^ 2 * (2 / V) := by positivity
  have h3 : (V * s ^ 2 / 4 - (1 + V * |κ| / 2)) ^ 2 * (2 / V)
      = V * s ^ 4 / 8 - s ^ 2 * (1 + V * |κ| / 2) + (1 + V * |κ| / 2) ^ 2 * (2 / V) := by
    field_simp; ring
  nlinarith

/-- **From an effective potential to the quartic law.**  If the density of the constant mode is
`exp(-V(s⁴/4 + κ s²/2) + ρ_n(s))` up to a factor, with `|ρ_n(s)| ≤ ε_n (1 + s⁴)` and `ε_n → 0`, its law converges to
the quartic one on all bounded measurable functions. -/
theorem tilted_law {V : ℝ} (hV : 0 < V) (κ : ℝ) (ρ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (hm : ∀ n, Measurable (ρ n)) (hρ : ∀ n s, |ρ n s| ≤ ε n * (1 + s ^ 4)) (hε : Tendsto ε atTop (𝓝 0))
    (F : ℝ → ℝ) (hF : Measurable F) (hF1 : ∀ s, |F s| ≤ 1) :
    Tendsto (fun n => (∫ s, F s * exp (-(V * (s ^ 4 / 4 + κ * s ^ 2 / 2)) + ρ n s))
        / ∫ s, exp (-(V * (s ^ 4 / 4 + κ * s ^ 2 / 2)) + ρ n s)) atTop
      (𝓝 ((∫ s, F s * exp (-(V * (s ^ 4 / 4 + κ * s ^ 2 / 2))))
        / ∫ s, exp (-(V * (s ^ 4 / 4 + κ * s ^ 2 / 2))))) := by
  have small : ∀ᶠ n in atTop, ε n ≤ V / 8 := hε.eventually_le_const (by positivity)
  have lim : ∀ s, Tendsto (fun n => ρ n s) atTop (𝓝 0) := fun s => by
    refine squeeze_zero_norm (fun n => hρ n s) ?_
    simpa using hε.mul_const (1 + s ^ 4)
  have key : ∀ F : ℝ → ℝ, Measurable F → (∀ s, |F s| ≤ 1) →
      Tendsto (fun n => ∫ s, F s * exp (-(V * (s ^ 4 / 4 + κ * s ^ 2 / 2)) + ρ n s)) atTop
        (𝓝 (∫ s, F s * exp (-(V * (s ^ 4 / 4 + κ * s ^ 2 / 2))))) := fun F hF hF1 => by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (tilt_int hV κ) ?_
    · refine Eventually.of_forall fun n => ?_
      have := hm n
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [small] with n hn
      refine ae_of_all _ fun s => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      have h4 : 0 ≤ 1 + s ^ 4 := by positivity
      calc _ ≤ 1 * exp (-(V * (s ^ 4 / 4 + κ * s ^ 2 / 2)) + V / 8 * (1 + s ^ 4)) := by
            gcongr
            · exact hF1 s
            · exact (le_abs_self _).trans ((hρ n s).trans (by gcongr))
        _ = _ := one_mul _
    · refine ae_of_all _ fun s => ?_
      have := ((lim s).const_add (-(V * (s ^ 4 / 4 + κ * s ^ 2 / 2)))).rexp.const_mul (F s)
      simpa using this
  have pos : 0 < ∫ s, exp (-(V * (s ^ 4 / 4 + κ * s ^ 2 / 2))) := by
    refine integral_exp_pos ((tilt_int hV κ).mono' (by fun_prop) (ae_of_all _ fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  have k1 := key (fun _ => 1) measurable_const (by simp)
  simp only [one_mul] at k1
  exact (key F hF hF1).div k1 pos.ne'

end DSTriviality
