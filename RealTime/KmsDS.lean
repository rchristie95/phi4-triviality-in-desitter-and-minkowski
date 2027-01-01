import RealTime.KmsCone
import DSTriviality.CurvPart

/-!
# The static patch of de Sitter space

In the coordinates `x = (-1, X₁, X₂, X₃)/(X₀ + X₄)`, in which de Sitter space is conformal to a part of Minkowski space, the static patch `X₄ > |X₀|` is the backward light cone
`x₀ < -|x⃗|` and the boosts of the plane `(X₀, X₄)` are the dilations `x ↦ e^{-s}x`.  For a test function `f` in the patch `wd` is the continuation of `U(boost s) φ(f)Ω` to the strip
`0 ≤ Im s ≤ π`.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix RealInnerProductSpace

namespace RealTime.Kms

open DSTriviality.Mink
open FlatTriviality hiding cone

lemma boost_isom (s : ℝ) : Isom .dS (boost s) := by
  have h := Real.cosh_sq s
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [boost, gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn] <;> linarith
  · change 0 < boost s 0 0
    simpa [boost] using Real.cosh_pos s

lemma boost_add (s t : ℝ) : boost (s + t) = boost s * boost t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boost, Matrix.mul_apply, Fin.sum_univ_five, Real.cosh_add, Real.sinh_add] <;> ring

lemma boost_zero : boost 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [boost]

lemma boost_grp {N : ℝ} (hN : 0 < N) : UGroup fun s => US N .dS (boost s) where
  iso s x y := US_iso hN (boost_isom s) x y
  zero := by rw [boost_zero, US_one hN]
  add s t := by rw [US_mul hN (boost_isom s) (boost_isom t), boost_add]

lemma boost_lc (t : ℝ) (Z : Fin 5 → ℂ) : lc .dS (mv (boost t) Z) = Real.exp t * lc .dS Z := by
  have : (Real.exp t : ℂ) = Complex.cosh t + Complex.sinh t := by rw [Complex.cosh_add_sinh, ofReal_exp]
  rw [this]
  have k := Complex.cosh_add_sinh t
  simp [lc, mv, boost, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; linear_combination (Z 0 + Z 4) * k

lemma boost_ch (t : ℝ) (Z : Fin 5 → ℂ) (i : Fin 4) : ch .dS (mv (boost t) Z) i = Real.exp (-t) * ch .dS Z i := by
  have e : ∀ a : ℂ, a / (Real.exp t * lc .dS Z) = Real.exp (-t) * (a / lc .dS Z) := fun a => by rw [Real.exp_neg, ofReal_inv, div_mul_eq_div_div, div_right_comm, div_eq_inv_mul]
  have m : ∀ j : Fin 5, j ≠ 0 → j ≠ 4 → mv (boost t) Z j = Z j := fun j h0 h4 => by
    fin_cases j <;> simp_all [mv, boost, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases i <;> simp only [ch, boost_lc, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e]
  · rw [m 1 (by decide) (by decide)]
  · rw [m 2 (by decide) (by decide)]
  · rw [m 3 (by decide) (by decide)]

/-- The momentum `e^{-z}p`. -/
noncomputable def qd (z : ℂ) (p : P) : Fin 4 → ℂ := fun i => cexp (-z) * q0 p i

/-- The support of `h` is in the closed backward light cone. -/
def InC (h : 𝓢(R4, ℝ)) : Prop := ∀ x, cr h x ≠ 0 → ‖sp x‖ ≤ -x 0

lemma qd_good {h : 𝓢(R4, ℝ)} (w : InC h) {z : ℂ} (hz : z ∈ strip Real.pi) (p : P) : Good (co h) (qd z p) := by
  intro x hx
  have wx : ‖sp x‖ ≤ -x 0 := by
    have c : IsClosed {x : Fin 4 → ℝ | ‖sp x‖ ≤ -x 0} := isClosed_le (by have := sp_cont; fun_prop) (by fun_prop)
    exact closure_minimal (fun y hy => w y hy) c hx
  have sn : 0 ≤ Real.sin z.im := Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2
  have e0 : (cexp (-z)).im = -(Real.exp (-z.re) * Real.sin z.im) := by rw [exp_im]; simp
  have ip : ⟪p, sp x⟫ = p 0 * x 1 + p 1 * x 2 + p 2 * x 3 := inner_sp p x
  have cs := abs_le.1 (abs_real_inner_le_norm p (sp x))
  have e : ∑ i, (qd z p i).im * x i = Real.exp (-z.re) * Real.sin z.im * (⟪p, sp x⟫ - ‖p‖ * x 0) := by
    rw [ip]; simp [qd, q0, Fin.sum_univ_four, e0]; ring
  rw [e]
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le sn) ?_
  nlinarith [norm_nonneg p, cs.1, mul_le_mul_of_nonneg_left wx (norm_nonneg p)]

lemma q0_sq (p : P) : ∑ i, ‖q0 p i‖ ^ 2 = 2 * ‖p‖ ^ 2 := by
  have := p_sq p
  simp [q0, Fin.sum_univ_four]; linarith

lemma qd_low (R : ℝ) : ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ strip Real.pi, |z.re| ≤ R → ∀ p, κ * (1 + ‖p‖) ^ 2 ≤ 1 + ∑ i, ‖qd z p i‖ ^ 2 := by
  refine ⟨Real.exp (-(2 * R)) / 2, by positivity, fun z _ hR p => ?_⟩
  have R0 : 0 ≤ R := (abs_nonneg _).trans hR
  have hR' := abs_le.1 hR
  have m0 : 0 < Real.exp (-(2 * R)) := Real.exp_pos _
  have m1 : Real.exp (-(2 * R)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e : ∑ i, ‖qd z p i‖ ^ 2 = Real.exp (-(2 * z.re)) * (2 * ‖p‖ ^ 2) := by
    rw [← q0_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [qd, norm_mul, norm_exp, mul_pow, ← Real.exp_natCast_mul]; simp
  have l : Real.exp (-(2 * R)) * (2 * ‖p‖ ^ 2) ≤ Real.exp (-(2 * z.re)) * (2 * ‖p‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by positivity)
  rw [e]
  nlinarith [mul_nonneg m0.le (sq_nonneg (1 - ‖p‖)), mul_nonneg m0.le (sq_nonneg ‖p‖)]

variable {N : ℝ}

/-- The continuation of `U(boost s) φ(f)Ω`. -/
noncomputable def wd (N : ℝ) (h : 𝓢(R4, ℝ)) : ℂ → OneP := vec cone (lam h (fun z => cn N * cexp (-z)) qd)

lemma wd_fam {h : 𝓢(R4, ℝ)} (w : InC h) : Fam cone Real.pi (lam h (fun z => cn N * cexp (-z)) qd) :=
  fam_lap h (by fun_prop) (fun p i => by unfold qd; fun_prop) (fun z i => by unfold qd; fin_cases i <;> simp [q0] <;> fun_prop) (fun z hz p => qd_good w hz p) qd_low

lemma wd_ae {h : 𝓢(R4, ℝ)} (w : InC h) {z : ℂ} (hz : z ∈ strip Real.pi) : wd N h z =ᵐ[cone] fun p => cn N * cexp (-z) * lap (co h) (qd z p) := vec_ae ((wd_fam w).mem hz)

/-- The inner product with the vector of a complex point. -/
lemma kc_fun {Z : Fin 5 → ℂ} (hZ : Tube .dS Z) {φ : OneP} {F : P → ℂ} (h : φ =ᵐ[cone] F) :
    inner ℂ (kc N .dS Z) φ = conj ((cn N : ℂ) * (lc .dS Z)⁻¹) * ∫ p, conj (phc (ch .dS Z) p) * F p ∂cone := by
  rw [kc, inner_smul_left, ip_eq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [kpt_ae (ch_tube hZ), h] with p h1 h2
  rw [h1, h2]

lemma exp_dil (z : ℂ) (t : ℝ) : cexp (-(z + t)) = cexp (-z) * Real.exp (-t) := by rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

lemma qd_dil (z : ℂ) (t : ℝ) (p : P) : qd z (Real.exp (-t) • p) = qd (z + t) p := by
  have n : q0 (Real.exp (-t) • p) = fun i => (Real.exp (-t) : ℂ) * q0 p i := by
    funext i
    fin_cases i <;> simp [q0, norm_smul]
  funext i
  simp only [qd, exp_dil, n]; ring

lemma phc_dil (w w' : Fin 4 → ℂ) (t : ℝ) (h : ∀ i, w' i = Real.exp t * w i) (p : P) : phc w' (Real.exp (-t) • p) = phc w p := by
  have ee : (Real.exp t : ℂ) * Real.exp (-t) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
  generalize Real.exp t = a at *
  have b0 := (Real.exp_pos (-t)).le
  generalize Real.exp (-t) = b at *
  have m : ∀ x y : ℂ, (a : ℂ) * x * (b * y) = x * y := fun x y => by linear_combination (x * y) * ee
  unfold phc
  simp only [h, norm_smul, Real.norm_of_nonneg b0, PiLp.smul_apply, smul_eq_mul, ofReal_mul, m]

lemma wd_shift (hN : 0 < N) {h : 𝓢(R4, ℝ)} (w : InC h) {z : ℂ} (hz : z ∈ strip Real.pi) (t : ℝ) : wd N h (z + t) = US N .dS (boost t) (wd N h z) := by
  have hz' : z + t ∈ strip Real.pi := by simpa [strip] using hz
  rw [← sub_eq_zero]
  refine kc_orth (S := .dS) hN fun Z hZ => ?_
  have hB := boost_isom (-t)
  have hZ' := iso_tube hB hZ
  have adj := (boost_grp hN).adj t (kc N .dS Z) (wd N h z)
  rw [inner_sub_right, sub_eq_zero, ← adj, US_kc hN hB hZ, kc_fun hZ' (wd_ae w hz), cone_scale _ (Real.exp_pos (-t)), boost_lc, kc_fun hZ (wd_ae w hz')]
  have l0 := lc_ne hZ
  have e1 := fun p : P => phc_dil (ch .dS Z) (ch .dS (mv (boost (-t)) Z)) t (fun i => by rw [boost_ch, neg_neg]) p
  have e2 := fun p : P => qd_dil z t p
  simp only [e1, e2, exp_dil]
  have pull : ∀ c : ℂ, ∫ p, conj (phc (ch .dS Z) p) * (cn N * c * lap (co h) (qd (z + t) p)) ∂cone = c * ∫ p, conj (phc (ch .dS Z) p) * (cn N * lap (co h) (qd (z + t) p)) ∂cone := fun c => by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
  rw [pull, pull]
  have x0 : (Real.exp (-t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have l1 : conj (lc .dS Z) ≠ 0 := (map_ne_zero _).2 l0
  simp only [map_mul, map_inv₀, conj_ofReal]
  field_simp

/-- **The orbit in the strip.** -/
theorem wd_orbit (hN : 0 < N) {h : 𝓢(R4, ℝ)} (w : InC h) : Orbit (fun s => US N .dS (boost s)) Real.pi (wd N h) where
  cont := (wd_fam w).cont_vec
  holo := (wd_fam w).holo_vec
  shift _ hz t := wd_shift hN w hz t

/-- At `z = 0` it is the vector of the test function. -/
lemma wd_zero (hN : 0 < N) {f : TestFn} (hf : InCh .dS f.1) {h : 𝓢(R4, ℝ)} (hh : ∀ x, cr h x = hch .dS f.1 x) (w : InC h) : wd N h 0 = wS N .dS f := by
  symm
  refine (wS_eq hN (v := (cn N : ℂ) • (wf_mem h).toLp (wf h)) fun Z hZ => wS_chart hN hf hh hZ).trans ?_
  refine Lp.ext ((Lp.coeFn_smul _ _).trans ?_)
  filter_upwards [(wf_mem h).coeFn_toLp, wd_ae (N := N) w (z := 0) ⟨le_rfl, Real.pi_pos.le⟩] with p h1 h2
  rw [Pi.smul_apply, h1, h2, smul_eq_mul, wf_lap]
  simp only [neg_zero, Complex.exp_zero, mul_one]
  congr 2
  funext i; simp [qd]

/-- **The upper boundary**: inner products are reversed. -/
theorem wd_top (hN : 0 < N) {h g : 𝓢(R4, ℝ)} (w : InC h) (v : InC g) (s : ℝ) :
    inner ℂ (wd N h (I * Real.pi)) (US N .dS (boost s) (wd N g (I * Real.pi))) = inner ℂ (US N .dS (boost s) (wd N g 0)) (wd N h 0) := by
  have pi0 := Real.pi_pos.le
  have i0 : I * (Real.pi : ℂ) ∈ strip Real.pi := ⟨by simpa using pi0, by simp⟩
  have i1 : I * (Real.pi : ℂ) + s ∈ strip Real.pi := ⟨by simpa using pi0, by simp⟩
  have o0 : (0 : ℂ) ∈ strip Real.pi := ⟨le_rfl, pi0⟩
  have o1 : (0 : ℂ) + s ∈ strip Real.pi := ⟨by simp, by simpa using pi0⟩
  rw [← wd_shift hN v i0 s, ← wd_shift hN v o0 s, ip_eq, ip_eq]
  refine integral_congr_ae ?_
  have ex : ∀ s : ℝ, cexp (-(I * Real.pi + s)) = -cexp (-(0 + (s : ℂ))) := fun s => by
    rw [neg_add, Complex.exp_add, zero_add, show -(I * (Real.pi : ℂ)) = -(Real.pi * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have cj : ∀ s : ℝ, conj (cexp (-(0 + (s : ℂ)))) = cexp (-(0 + (s : ℂ))) := fun s => by rw [← Complex.exp_conj]; simp
  have t : ∀ (k : 𝓢(R4, ℝ)) (s : ℝ) p, lap (co k) (qd (I * Real.pi + s) p) = conj (lap (co k) (qd (0 + s) p)) := fun k s p => lap_conj _ fun i => by
    simp only [qd, ex, map_mul, cj]
    have : conj (q0 p i) = q0 p i := by fin_cases i <;> simp [q0]
    rw [this]; ring
  have ex0 := ex 0
  have t0 := fun p => t h 0 p
  have cj0 := cj 0
  simp only [ofReal_zero, add_zero] at ex0 t0 cj0
  filter_upwards [wd_ae w i0, wd_ae v i1, wd_ae v o1, wd_ae w o0] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4, t, t0, ex, ex0]
  simp only [map_mul, map_neg, conj_ofReal, Complex.conj_conj, cj, cj0]; ring

/-- The support in the chart. -/
lemma patch_chart {f : (Fin 5 → ℝ) → ℝ} (hf : ∀ X ∈ tsupport f, |X 0| < X 4) {h : 𝓢(R4, ℝ)} (hh : ∀ x, cr h x = hch .dS f x) : InC h := fun x hx => by
  rw [hh, hch] at hx
  have a := abs_lt.1 (hf _ (subset_tsupport _ (left_ne_zero_of_mul hx)))
  have r : rel .dS x ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hx)
  have x0 : x 0 ≠ 0 := fun k => r (by simp [rel, k])
  simp only [rhc, Matrix.cons_val] at a
  have s1 : 0 < -1 / x 0 := by linarith [a.1]
  have n : x 0 < 0 := by
    by_contra k
    exact absurd s1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (not_lt.1 k)))
  have s2 : 0 < -x 0 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / x 0 := by linarith [a.2]
  have s3 := mul_neg_of_pos_of_neg s2 n
  rw [add_mul, div_mul_cancel₀ _ x0] at s3
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  rw [sp_norm]; nlinarith

end RealTime.Kms
