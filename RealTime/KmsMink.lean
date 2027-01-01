import RealTime.KmsCone
import DSTriviality.BridgeLorentz

/-!
# The Bisognano–Wichmann property for the wedge of Minkowski space

`wm h z` is the continuation of `U(Λ(s)) φ(h)Ω` to `s = z` in the strip `0 ≤ Im z ≤ π`, for `h` supported in the wedge `x₁ ≥ |x₀|`.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix

namespace RealTime.Kms

open DSTriviality.Mink

lemma boostM_lor (s : ℝ) : Lor (boostM s) := by
  have h := Real.cosh_sq s
  refine ⟨?_, Real.cosh_pos s⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [boostM, DSTriviality.Mink.eta, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith

lemma boostM_add (s t : ℝ) : boostM (s + t) = boostM s * boostM t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boostM, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_add, Real.sinh_add] <;> ring

lemma boostM_zero : boostM 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boostM]

lemma boostM_inv (s : ℝ) : (boostM s)⁻¹ = boostM (-s) := Matrix.inv_eq_left_inv (by rw [← boostM_add, neg_add_cancel, boostM_zero])

/-- The one-parameter group of boosts on the one-particle space. -/
lemma boostM_grp : UGroup fun s => U 0 (boostM s) where
  iso s x y := U_iso (boostM_lor s) 0 x y
  zero := by rw [boostM_zero, U_one]
  add s t := by rw [U_mul (boostM_lor s) (boostM_lor t), Matrix.mulVec_zero, add_zero, boostM_add]

/-- The momentum `Λ(z)ᵀ p` for complex `z`. -/
noncomputable def qm (z : ℂ) (p : P) : Fin 4 → ℂ :=
  ![Complex.cosh z * ‖p‖ - Complex.sinh z * p 0, Complex.sinh z * ‖p‖ - Complex.cosh z * p 0, -(p 1 : ℂ), -(p 2 : ℂ)]

lemma qm_zero (p : P) : qm 0 p = q0 p := by funext i; fin_cases i <;> simp [qm, q0]

lemma bst_boost (t : ℝ) (p : P) : bst (boostM (-t)) p 0 = -(Real.sinh t * ‖p‖) + Real.cosh t * p 0 ∧ bst (boostM (-t)) p 1 = p 1 ∧ bst (boostM (-t)) p 2 = p 2 ∧
    ‖bst (boostM (-t)) p‖ = Real.cosh t * ‖p‖ - Real.sinh t * p 0 := by
  have h := sh_bst (boostM_lor (-t)) p
  have e : boostM (-t) *ᵥ sh p = ![Real.cosh t * ‖p‖ - Real.sinh t * p 0, -(Real.sinh t * ‖p‖) + Real.cosh t * p 0, p 1, p 2] := by
    funext i; fin_cases i <;> simp [boostM, sh, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  rw [e] at h
  exact ⟨by simpa [sh] using congrFun h 1, by simpa [sh] using congrFun h 2, by simpa [sh] using congrFun h 3, by simpa [sh] using congrFun h 0⟩

lemma qm_shift (z : ℂ) (t : ℝ) (p : P) : qm z (bst (boostM (-t)) p) = qm (z + t) p := by
  obtain ⟨h1, h2, h3, h0⟩ := bst_boost t p
  funext i
  fin_cases i <;> simp only [qm, h0, h1, h2, h3, Complex.cosh_add, Complex.sinh_add, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> push_cast <;> ring

/-- `h` lives in the wedge `x₁ ≥ |x₀|`. -/
def InW (h : 𝓢(R4, ℝ)) : Prop := ∀ x, cr h x ≠ 0 → |x 0| ≤ x 1

lemma inW_supp {h : 𝓢(R4, ℝ)} (w : InW h) {x : Fin 4 → ℝ} (hx : x ∈ tsupport (co h)) : |x 0| ≤ x 1 := by
  have c : IsClosed {x : Fin 4 → ℝ | |x 0| ≤ x 1} := isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (fun y hy => w y hy) c hx

/-- **The imaginary part is in the forward cone.** -/
lemma qm_good {h : 𝓢(R4, ℝ)} (w : InW h) {z : ℂ} (hz : z ∈ strip Real.pi) (p : P) : Good (co h) (qm z p) := by
  intro x hx
  have wx := abs_le.1 (inW_supp w hx)
  have sn : 0 ≤ Real.sin z.im := Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2
  have pa := abs_le.1 (p_abs p)
  have c1 : (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
    conv_lhs => rw [← re_add_im z, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    rw [← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
    simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have c2 : (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
    conv_lhs => rw [← re_add_im z, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    rw [← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
    simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have e : ∑ i, (qm z p i).im * x i = Real.sin z.im * ((Real.sinh z.re * ‖p‖ - Real.cosh z.re * p 0) * x 0 + (Real.cosh z.re * ‖p‖ - Real.sinh z.re * p 0) * x 1) := by
    simp [qm, Fin.sum_univ_four, c1, c2]; ring
  rw [e]
  refine mul_nonneg sn ?_
  have a1 : 0 ≤ (Real.cosh z.re + Real.sinh z.re) * (‖p‖ - p 0) := by rw [Real.cosh_add_sinh]; exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have a2 : 0 ≤ (Real.cosh z.re - Real.sinh z.re) * (‖p‖ + p 0) := by rw [Real.cosh_sub_sinh]; exact mul_nonneg (Real.exp_pos _).le (by linarith)
  nlinarith [mul_nonneg a1 (by linarith : 0 ≤ x 1 + x 0), mul_nonneg a2 (by linarith : 0 ≤ x 1 - x 0)]

lemma qm_low (R : ℝ) : ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ strip Real.pi, |z.re| ≤ R → ∀ p, κ * (1 + ‖p‖) ^ 2 ≤ 1 + ∑ i, ‖qm z p i‖ ^ 2 := by
  refine ⟨Real.exp (-(2 * R)) / 2, by positivity, fun z _ hR p => ?_⟩
  set m := Real.exp (-(2 * R)) with hm
  have R0 : 0 ≤ R := (abs_nonneg _).trans hR
  have m0 : 0 < m := Real.exp_pos _
  have m1 : m ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hR' := abs_le.1 hR
  have s1 : qm z p 0 + qm z p 1 = cexp z * ((‖p‖ - p 0 : ℝ) : ℂ) := by have := Complex.cosh_add_sinh z; simp [qm]; linear_combination ((‖p‖ : ℂ) - p 0) * this
  have s2 : qm z p 0 - qm z p 1 = cexp (-z) * ((‖p‖ + p 0 : ℝ) : ℂ) := by have := Complex.cosh_sub_sinh z; simp [qm]; linear_combination ((‖p‖ : ℂ) + p 0) * this
  have par := parallelogram_law_with_norm ℝ (qm z p 0) (qm z p 1)
  have n1 : ‖qm z p 0 + qm z p 1‖ ^ 2 = Real.exp (2 * z.re) * (‖p‖ - p 0) ^ 2 := by
    rw [s1, norm_mul, norm_exp, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, ← Real.exp_natCast_mul]; norm_num
  have n2 : ‖qm z p 0 - qm z p 1‖ ^ 2 = Real.exp (-(2 * z.re)) * (‖p‖ + p 0) ^ 2 := by
    rw [s2, norm_mul, norm_exp, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, ← Real.exp_natCast_mul]; norm_num
  have l1 : m * (‖p‖ - p 0) ^ 2 ≤ ‖qm z p 0 + qm z p 1‖ ^ 2 := by
    rw [n1]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (sq_nonneg _)
  have l2 : m * (‖p‖ + p 0) ^ 2 ≤ ‖qm z p 0 - qm z p 1‖ ^ 2 := by
    rw [n2]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (sq_nonneg _)
  have l3 : m * ‖p‖ ^ 2 ≤ ‖qm z p 0‖ ^ 2 + ‖qm z p 1‖ ^ 2 := by nlinarith [mul_nonneg m0.le (sq_nonneg (p 0))]
  rw [Fin.sum_univ_four]
  nlinarith [sq_nonneg ‖qm z p 2‖, sq_nonneg ‖qm z p 3‖, mul_nonneg m0.le (sq_nonneg (1 - ‖p‖))]

/-- The continuation of `U(Λ(s)) φ(h)Ω`. -/
noncomputable def wm (h : 𝓢(R4, ℝ)) : ℂ → OneP := vec cone (lam h (fun _ => (c0 : ℂ)) qm)

lemma wm_fam {h : 𝓢(R4, ℝ)} (w : InW h) : Fam cone Real.pi (lam h (fun _ => (c0 : ℂ)) qm) :=
  fam_lap h (differentiable_const _) (fun p i => by
    have a := Complex.differentiable_cosh
    have b := Complex.differentiable_sinh
    fin_cases i
    · exact (a.mul_const _).sub (b.mul_const _)
    · exact (b.mul_const _).sub (a.mul_const _)
    · exact differentiable_const _
    · exact differentiable_const _) (fun z i => by fin_cases i <;> simp [qm] <;> fun_prop) (fun z hz p => qm_good w hz p) qm_low

lemma wm_ae {h : 𝓢(R4, ℝ)} (w : InW h) {z : ℂ} (hz : z ∈ strip Real.pi) : wm h z =ᵐ[cone] fun p => c0 * lap (co h) (qm z p) := vec_ae ((wm_fam w).mem hz)

lemma wm_zero {h : 𝓢(R4, ℝ)} (w : InW h) : wm h 0 = wv h := by
  refine Lp.ext ((wm_ae w ⟨le_rfl, Real.pi_pos.le⟩).trans ?_)
  filter_upwards [wv_ae h] with p hp
  rw [hp, wf_lap, qm_zero]

/-- **The orbit in the strip.** -/
theorem wm_orbit {h : 𝓢(R4, ℝ)} (w : InW h) : Orbit (fun s => U 0 (boostM s)) Real.pi (wm h) where
  cont := (wm_fam w).cont_vec
  holo := (wm_fam w).holo_vec
  shift z hz t := by
    have hz' : z + t ∈ strip Real.pi := by simpa [strip] using hz
    refine Lp.ext ((wm_ae w hz').trans ?_)
    have a := (cone_inv (boostM_lor t).inv).quasiMeasurePreserving.ae (wm_ae w hz)
    filter_upwards [U_ae (boostM_lor t) 0 (wm h z), a] with p h1 h2
    rw [h1, h2, ph_zero, one_mul, boostM_inv, qm_shift]

/-- The rotation by `π` in the plane `(x₂, x₃)`. -/
def rotM : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, -1, -1]

lemma rotM_lor : Lor rotM := by
  refine ⟨?_, by simp [rotM]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotM, DSTriviality.Mink.eta]

lemma rotM_bst (p : P) : bst rotM p 0 = p 0 ∧ bst rotM p 1 = -p 1 ∧ bst rotM p 2 = -p 2 ∧ ‖bst rotM p‖ = ‖p‖ := by
  have h := sh_bst rotM_lor p
  have e : rotM *ᵥ sh p = ![‖p‖, p 0, -p 1, -p 2] := by funext i; fin_cases i <;> simp [rotM, sh, Matrix.mulVec_diagonal]
  rw [e] at h
  exact ⟨by simpa [sh] using congrFun h 1, by simpa [sh] using congrFun h 2, by simpa [sh] using congrFun h 3, by simpa [sh] using congrFun h 0⟩

lemma qm_top (s : ℝ) (p : P) (i : Fin 4) : qm (I * Real.pi + s) p i = -conj (qm s (bst rotM p) i) := by
  obtain ⟨h1, h2, h3, h0⟩ := rotM_bst p
  have a : Complex.cosh (I * Real.pi + s) = -Complex.cosh s := by rw [Complex.cosh_add, mul_comm I, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp
  have b : Complex.sinh (I * Real.pi + s) = -Complex.sinh s := by rw [Complex.sinh_add, mul_comm I, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp
  have a' : conj (Complex.cosh s) = Complex.cosh s := by rw [← ofReal_cosh, conj_ofReal]
  have b' : conj (Complex.sinh s) = Complex.sinh s := by rw [← ofReal_sinh, conj_ofReal]
  fin_cases i <;> simp only [qm, h0, h1, h2, h3, a, b, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_sub, map_mul, map_neg, a', b', conj_ofReal] <;> push_cast <;> ring

/-- **The upper boundary**: inner products are reversed. -/
theorem wm_top {h g : 𝓢(R4, ℝ)} (w : InW h) (v : InW g) (s : ℝ) :
    inner ℂ (wm h (I * Real.pi)) (U 0 (boostM s) (wm g (I * Real.pi))) = inner ℂ (U 0 (boostM s) (wv g)) (wv h) := by
  have pi0 := Real.pi_pos.le
  have i0 : I * (Real.pi : ℂ) ∈ strip Real.pi := ⟨by simpa using pi0, by simp⟩
  have i1 : I * (Real.pi : ℂ) + s ∈ strip Real.pi := ⟨by simpa using pi0, by simp⟩
  have o0 : (0 : ℂ) ∈ strip Real.pi := ⟨le_rfl, pi0⟩
  have o1 : (s : ℂ) ∈ strip Real.pi := ⟨by simp, by simpa using pi0⟩
  have e : U 0 (boostM s) (wv g) = wm g s := by rw [← wm_zero v, ← (wm_orbit v).shift 0 o0 s, zero_add]
  rw [← (wm_orbit v).shift _ i0 s, e, ← wm_zero w, ip_eq, ip_eq]
  have mp := cone_inv rotM_lor
  have emb : ∀ F : P → ℂ, AEStronglyMeasurable F cone → ∫ p, F (bst rotM p) ∂cone = ∫ p, F p ∂cone := fun F hF => by
    have := integral_map mp.measurable.aemeasurable (f := F) (by rw [mp.map_eq]; exact hF)
    rw [mp.map_eq] at this; exact this.symm
  have m : AEStronglyMeasurable (fun p => conj (wm g s p) * wm h 0 p) cone :=
    (continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)
  rw [← emb _ m]
  refine integral_congr_ae ?_
  filter_upwards [wm_ae w i0, wm_ae v i1, mp.quasiMeasurePreserving.ae (wm_ae v o1), mp.quasiMeasurePreserving.ae (wm_ae w o0)] with p h1 h2 h3 h4
  have t1 : lap (co h) (qm (I * Real.pi) p) = conj (lap (co h) (qm 0 (bst rotM p))) := lap_conj _ fun i => by have := qm_top 0 p i; simpa using this
  have t2 : lap (co g) (qm (I * Real.pi + s) p) = conj (lap (co g) (qm s (bst rotM p))) := lap_conj _ fun i => qm_top s p i
  rw [h1, h2, h3, h4, t1, t2]
  simp only [map_mul, conj_ofReal, Complex.conj_conj]; ring

/-- **The KMS condition for one particle in the wedge.** -/
theorem mink_kms {h g : 𝓢(R4, ℝ)} (w : InW h) (v : InW g) :
    IsKMS (2 * Real.pi) (fun s => inner ℂ (wv h) (U 0 (boostM s) (wv g))) (fun s => inner ℂ (U 0 (boostM s) (wv g)) (wv h)) := by
  refine (isKMS_of_vectors boostM_grp (wm_orbit w) (wm_orbit v) Real.pi_pos).congr (fun s => ?_) fun s => wm_top w v s
  rw [wm_zero w, wm_zero v]

end RealTime.Kms
