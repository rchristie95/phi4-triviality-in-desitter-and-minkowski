import RealTime.DsMRep
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Oscillating integrals

`Jo a g s q p = ∫ g(x) (-i(x₀ + s))^a exp(i(x₀ q - x⃗·p)) dx` for a test function `g` and `Im s ≥ 0`, where `x₀ + s` stays away from `0` on the support of `g`.
Two partial integrations in `x₀` give `|Jo| ≤ C/(1 + q²)` with `C` uniform in `s` (`Jo_bd`).
-/

open MeasureTheory Filter Topology DSTriviality.Mink
open scoped RealInnerProductSpace ComplexConjugate ContDiff

namespace RealTime.DsM

/-- Test functions on Minkowski space. -/
def Tf (g : (Fin 4 → ℝ) → ℝ) : Prop := ContDiff ℝ ∞ g ∧ HasCompactSupport g

/-- The derivative in `x₀`. -/
noncomputable def d0 (g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := fderiv ℝ g x (Pi.single 0 1)

noncomputable def pw (a : ℝ) (s : ℂ) (x : Fin 4 → ℝ) : ℂ := (-Complex.I * (x 0 + s)) ^ (a : ℂ)

noncomputable def Ex (q : ℝ) (p : P) (x : Fin 4 → ℝ) : ℂ := Complex.exp (Complex.I * (x 0 * q - (x 1 * p 0 + x 2 * p 1 + x 3 * p 2)))

noncomputable def Jo (a : ℝ) (g : (Fin 4 → ℝ) → ℝ) (s : ℂ) (q : ℝ) (p : P) : ℂ := ∫ x, (g x : ℂ) * (pw a s x * Ex q p x)

/-- `x₀ + s` stays away from `0` on the support. -/
def Ok (g : (Fin 4 → ℝ) → ℝ) (s : ℂ) (δ B : ℝ) : Prop := 0 ≤ s.im ∧ ∀ x ∈ tsupport g, δ ≤ ‖(x 0 : ℂ) + s‖ ∧ ‖(x 0 : ℂ) + s‖ ≤ B

variable {g : (Fin 4 → ℝ) → ℝ} {s : ℂ} {δ B a q : ℝ} {p : P}

lemma Tf.d0 (h : Tf g) : Tf (d0 g) := by
  refine ⟨?_, (h.2.fderiv ℝ).comp_left (g := fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) (by simp)⟩
  exact (h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma d0_supp : tsupport (d0 g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  have : fderiv ℝ g x ≠ 0 := fun k => hx (by simp [RealTime.DsM.d0, k])
  exact support_fderiv_subset ℝ this

lemma Ok.d0 (h : Ok g s δ B) : Ok (d0 g) s δ B := ⟨h.1, fun x hx => h.2 x (d0_supp hx)⟩

lemma Tf.int (h : Tf g) : Integrable g := h.1.continuous.integrable_of_hasCompactSupport h.2

lemma Ex_norm (x) : ‖Ex q p x‖ = 1 := by
  unfold Ex
  rw [show Complex.I * (x 0 * q - (x 1 * p 0 + x 2 * p 1 + x 3 * p 2)) = ((x 0 * q - (x 1 * p 0 + x 2 * p 1 + x 3 * p 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma Ex_cont (q p) : Continuous (Ex q p) := by unfold Ex; fun_prop

lemma pw_meas (a s) : Measurable (pw a s) := by unfold pw; fun_prop

lemma pw_norm (a s x) : ‖pw a s x‖ = ‖(x 0 : ℂ) + s‖ ^ a := by
  unfold pw; rw [Complex.norm_cpow_real, norm_mul, norm_neg, Complex.norm_I, one_mul]

lemma two_side {a t : ℝ} (d : 0 < δ) (h1 : δ ≤ t) (h2 : t ≤ B) : t ^ a ≤ δ ^ a + B ^ a := by
  have t0 := d.trans_le h1
  have b0 := t0.trans_le h2
  rcases le_total 0 a with h | h
  · exact (Real.rpow_le_rpow t0.le h2 h).trans (by have := Real.rpow_nonneg d.le a; linarith)
  · exact (Real.rpow_le_rpow_of_nonpos d h1 h).trans (by have := Real.rpow_nonneg b0.le a; linarith)

lemma gpw_le (d : 0 < δ) (o : Ok g s δ B) (a : ℝ) (x) : ‖(g x : ℂ) * pw a s x‖ ≤ (δ ^ a + B ^ a) * ‖g x‖ := by
  rw [norm_mul, Complex.norm_real, pw_norm, mul_comm]
  by_cases k : g x = 0
  · simp [k]
  · obtain ⟨h1, h2⟩ := o.2 x (subset_tsupport _ k)
    exact mul_le_mul_of_nonneg_right (two_side d h1 h2) (norm_nonneg _)

lemma Jo_le1 (d : 0 < δ) (o : Ok g s δ B) (a : ℝ) (q p) (x) : ‖(g x : ℂ) * (pw a s x * Ex q p x)‖ ≤ (δ ^ a + B ^ a) * ‖g x‖ := by
  rw [← mul_assoc, norm_mul _ (Ex q p x), Ex_norm, mul_one]; exact gpw_le d o a x

lemma Jo_int (h : Tf g) (d : 0 < δ) (o : Ok g s δ B) (a : ℝ) (q p) : Integrable fun x => (g x : ℂ) * (pw a s x * Ex q p x) := by
  refine (h.int.norm.const_mul (δ ^ a + B ^ a)).mono' ?_ (ae_of_all _ (Jo_le1 d o a q p))
  exact ((Complex.measurable_ofReal.comp h.1.continuous.measurable).mul ((pw_meas a s).mul (Ex_cont q p).measurable)).aestronglyMeasurable

lemma Jo_le (h : Tf g) (d : 0 < δ) (o : Ok g s δ B) (a : ℝ) (q p) : ‖Jo a g s q p‖ ≤ (δ ^ a + B ^ a) * ∫ x, ‖g x‖ := by
  unfold Jo; rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (h.int.norm.const_mul _) (ae_of_all _ (Jo_le1 d o a q p))

lemma slit_of {z : ℂ} (h : 0 ≤ z.im) (n : z ≠ 0) : -Complex.I * z ∈ Complex.slitPlane := by
  rcases h.lt_or_eq with h | h
  · exact Or.inl (by simpa using h)
  · refine Or.inr ?_
    have : z.re ≠ 0 := fun k => n (Complex.ext k h.symm)
    simpa using this

/-- One partial integration. -/
lemma Jo_ibp (h : Tf g) (d : 0 < δ) (o : Ok g s δ B) (a q : ℝ) (p) :
    Complex.I * q * Jo a g s q p = -Jo a (d0 g) s q p + Complex.I * a * Jo (a - 1) g s q p := by
  have sl : ∀ x ∈ tsupport g, -Complex.I * (x 0 + s) ∈ Complex.slitPlane := fun x hx => by
    refine slit_of (by simpa using o.1) fun k => ?_
    have := (o.2 x hx).1; rw [k, norm_zero] at this; linarith
  set e0 : (Fin 4 → ℝ) := Pi.single 0 1 with he
  have main : ∀ x ∈ tsupport g, HasLineDerivAt ℝ (fun x => pw a s x * Ex q p x) (-Complex.I * a * (pw (a - 1) s x * Ex q p x) + Complex.I * q * (pw a s x * Ex q p x)) x e0 := fun x hx => by
    have l1 : HasDerivAt (fun t : ℂ => -Complex.I * (x 0 + t + s)) (-Complex.I) 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).const_add (x 0 : ℂ)).add_const s).const_mul (-Complex.I)
    have l2 : HasDerivAt (fun t : ℂ => Complex.I * ((x 0 + t) * q - (x 1 * p 0 + x 2 * p 1 + x 3 * p 2))) (Complex.I * q) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℂ)).const_add (x 0 : ℂ)).mul_const (q : ℂ)).sub_const (x 1 * p 0 + x 2 * p 1 + x 3 * p 2 : ℂ)).const_mul Complex.I
    have l3 := (l1.cpow_const (c := (a : ℂ)) (by simpa using sl x hx)).mul l2.cexp
    have l4 := HasDerivAt.comp_ofReal (z := 0) (by simpa only [Complex.ofReal_zero] using l3)
    unfold HasLineDerivAt
    refine (l4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [pw, Ex, he]
    · simp only [pw, Ex, add_zero]; push_cast; ring
  have Dg : ∀ x, HasLineDerivAt ℝ (fun x => (g x : ℂ)) (d0 g x : ℂ) x e0 := fun x => by
    have := ((h.1.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt e0
    exact HasDerivAt.ofReal_comp this
  have I1 := Jo_int h.d0 d o.d0 a q p
  have I2 := Jo_int h d o a q p
  have I3 := Jo_int h d o (a - 1) q p
  have I4 : Integrable fun x => (g x : ℂ) * (-Complex.I * a * (pw (a - 1) s x * Ex q p x) + Complex.I * q * (pw a s x * Ex q p x)) :=
    ((I3.const_mul (-Complex.I * a)).add (I2.const_mul (Complex.I * q))).congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  have sup : tsupport (fun x => (g x : ℂ)) ⊆ tsupport g := closure_mono fun x hx => fun k => hx (by simp [k])
  have k := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (Fin 4 → ℝ))) (B := ContinuousLinearMap.mul ℝ ℂ) (v := e0)
    (f := fun x => (g x : ℂ)) (f' := fun x => (d0 g x : ℂ)) (g := fun x => pw a s x * Ex q p x) (by simpa using I1) (by simpa using I4) (by simpa using I2) (fun x _ => Dg x) fun x hx => main x (sup hx)
  simp only [ContinuousLinearMap.mul_apply'] at k
  have e : ∫ x, (g x : ℂ) * (-Complex.I * a * (pw (a - 1) s x * Ex q p x) + Complex.I * q * (pw a s x * Ex q p x)) = -Complex.I * a * Jo (a - 1) g s q p + Complex.I * q * Jo a g s q p := by
    unfold Jo
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (I3.const_mul _) (I2.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  rw [e] at k
  change _ = -Jo a (d0 g) s q p at k
  linear_combination k

/-- The constant of the bound. -/
noncomputable def CJ (g : (Fin 4 → ℝ) → ℝ) (δ B : ℝ) : ℝ :=
  (δ ^ (3 / 2 : ℝ) + B ^ (3 / 2 : ℝ)) * (∫ x, ‖g x‖) + (δ ^ (3 / 2 : ℝ) + B ^ (3 / 2 : ℝ)) * (∫ x, ‖d0 (d0 g) x‖) + 3 * ((δ ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ)) * ∫ x, ‖d0 g x‖) +
    3 / 4 * ((δ ^ (-(1 / 2) : ℝ) + B ^ (-(1 / 2) : ℝ)) * ∫ x, ‖g x‖)

/-- **The uniform bound.** -/
theorem Jo_bd (h : Tf g) (d : 0 < δ) (o : Ok g s δ B) (q p) : ‖Jo (3 / 2) g s q p‖ ≤ CJ g δ B * (1 + q ^ 2)⁻¹ := by
  have e1 := Jo_ibp h d o (3 / 2) q p
  have e2 := Jo_ibp h.d0 d o.d0 (3 / 2) q p
  have e3 := Jo_ibp h d o (1 / 2) q p
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num] at e1 e2
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num] at e3
  have b0 := Jo_le h d o (3 / 2) q p
  have b1 := Jo_le h.d0.d0 d o.d0.d0 (3 / 2) q p
  have b2 := Jo_le h.d0 d o.d0 (1 / 2) q p
  have b3 := Jo_le h d o (-(1 / 2)) q p
  set J0 := Jo (3 / 2) g s q p
  set J1 := Jo (3 / 2) (d0 (d0 g)) s q p
  set J2 := Jo (1 / 2) (d0 g) s q p
  set J3 := Jo (-(1 / 2)) g s q p
  have e : ((q ^ 2 : ℝ) : ℂ) * J0 = -J1 + 3 * Complex.I * J2 + 3 / 4 * J3 := by
    push_cast at e1 e2 e3 ⊢
    linear_combination (-Complex.I * q) * e1 + e2 - (3 / 2 * Complex.I) * e3 + (q ^ 2 * J0 - 3 / 4 * J3) * Complex.I_sq
  have n : q ^ 2 * ‖J0‖ ≤ ‖J1‖ + 3 * ‖J2‖ + 3 / 4 * ‖J3‖ := by
    have := congrArg norm e
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg q)] at this
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_neg _).le ?_)) ?_) <;> simp
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  unfold CJ
  nlinarith

/-- Translation in `x₀`. -/
lemma Jo_shift (g : (Fin 4 → ℝ) → ℝ) (c a q : ℝ) (p) : Complex.exp (Complex.I * (c * q)) * Jo a g (c : ℂ) q p = Jo a (fun x => g (x - Pi.single 0 c)) 0 q p := by
  unfold Jo
  rw [← integral_const_mul]
  conv_rhs => rw [← integral_add_right_eq_self (μ := (volume : Measure (Fin 4 → ℝ))) _ (Pi.single 0 c)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [add_sub_cancel_right, pw, Ex, Pi.add_apply, Pi.single_eq_same, add_zero, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne]
  rw [show (Complex.I * (((x 0 + c : ℝ) : ℂ) * q - (x 1 * p 0 + x 2 * p 1 + x 3 * p 2))) = Complex.I * (c * q) + Complex.I * (x 0 * q - (x 1 * p 0 + x 2 * p 1 + x 3 * p 2)) by push_cast; ring, Complex.exp_add]
  push_cast; ring

end RealTime.DsM
