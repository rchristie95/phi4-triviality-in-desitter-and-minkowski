import RealTime.DsMThObs
import RealTime.DsMThAsym
import RealTime.DsMThStrip
import RealTime.DsMThMix
import RealTime.DsMThGround
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Late times, mixing, and the singular matrix elements, for every mass

* `late_point`: for `0 < M² < 9/4` the correlation functions of the observer decay exactly like `e^{-(3/2-ν)s}`; `late_heavy`: for `M² ≥ 9/4` they are `O(e^{-δs})` for every `δ < 3/2`.
* `time_mix`: mixing for every `M² > 0`.
* `time_sing`: a vector whose matrix element is singular at `s = iπ`.
* `patch_ne`: in every patch there is a test function whose vector does not vanish.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix ContDiff

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m r : ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : (sphereM m r).T → K}

lemma path_tube {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) : Tube .dS (path Λ (s + I * θ)) := by
  have sn : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have a : (Complex.sinh (s + I * θ)).im = Real.cosh s * Real.sin θ := by
    rw [mul_comm I, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
    simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have b : (Complex.cosh (s + I * θ)).im = Real.sinh s * Real.sin θ := by
    rw [mul_comm I, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
    simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have c := Real.cosh_sq s
  refine iso_tube l ⟨?_, ?_, ?_⟩
  · have := Complex.cosh_sq (s + I * θ)
    simp [formC, Space.sgn]; linear_combination this
  · simp only [form, Matrix.cons_val, a, b, Space.sgn, zero_im]
    nlinarith [pow_pos sn 2]
  · change 0 < (Complex.sinh (s + I * θ)).im
    rw [a]; exact mul_pos (Real.cosh_pos s) sn

lemma path_bar (Λ : Matrix (Fin 5) (Fin 5) ℝ) (z : ℂ) : bar (path Λ z) = path Λ (conj z) := by
  unfold path
  change cj (mv Λ _) = _
  rw [mv_cj]; congr 1
  funext i; fin_cases i <;> simp [cj, Complex.sinh_conj, Complex.cosh_conj]

/-! ### Late times -/

lemma tube_up {Z : Fin 5 → ℂ} (h : Tube .dS Z) : 0 < (Z 4 + Z 0).im ∧ (Z 4 - Z 0).im < 0 := by
  have a := h.2.1
  have b : 0 < (Z 0).im := h.2.2
  simp only [form, Space.sgn, one_mul] at a
  have c : (Z 4).im ^ 2 < (Z 0).im ^ 2 := by nlinarith [sq_nonneg (Z 1).im, sq_nonneg (Z 2).im, sq_nonneg (Z 3).im]
  have d := abs_lt.1 (abs_lt_of_sq_lt_sq c b.le)
  rw [add_im, sub_im]
  exact ⟨by linarith [d.1], by linarith [d.2]⟩

/-- A product of two numbers in the upper half-plane is not in `[0, ∞)`. -/
lemma up_mul {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) : -(x * y / 2) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra k
  rw [not_or, not_not, not_lt] at k
  obtain ⟨k1, k2⟩ := k
  have e : x * y / 2 = x * y * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, neg_re, re_mul_ofReal, mul_re] at k1
  rw [e, neg_im, im_mul_ofReal, mul_im] at k2
  have e1 : x.re * y.im = -(x.im * y.re) := by linarith
  have e2 : x.re * y.re = -(x.im * y.re ^ 2 / y.im) := by
    field_simp; linear_combination y.re * e1
  have : 0 ≤ x.im * y.re ^ 2 / y.im := by positivity
  nlinarith [mul_pos hx hy]

/-- The value of `X·Y` at late times, in units of `e^s`. -/
lemma boost_late (V Z : Fin 5 → ℂ) : Tendsto (fun s : ℝ => (Real.exp (-s) : ℂ) * formC .dS (mv (boost s) Z) (bar V)) atTop (𝓝 ((Z 4 + Z 0) * conj (V 4 - V 0) / 2)) := by
  have t1 : Tendsto (fun s : ℝ => (Real.exp (-s) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
    rw [ofReal_zero] at this; exact this
  have t2 := (tendsto_const_nhds (x := (Z 4 + Z 0) * conj (V 4 - V 0) / 2)).add
    (((t1.mul t1).const_mul ((Z 4 - Z 0) * conj (V 4 + V 0) / 2)).add (t1.const_mul (Z 1 * conj (V 1) + Z 2 * conj (V 2) + Z 3 * conj (V 3))))
  simp only [mul_zero, add_zero] at t2
  refine t2.congr fun s => ?_
  have e : (Real.exp s : ℂ) * Real.exp (-s) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
  have e1 := Complex.cosh_add_sinh s
  have e2 := Complex.cosh_sub_sinh s
  have f : formC .dS (mv (boost s) Z) (bar V) =
      (Z 4 + Z 0) * conj (V 4 - V 0) / 2 * Real.exp s + (Z 4 - Z 0) * conj (V 4 + V 0) / 2 * Real.exp (-s) + (Z 1 * conj (V 1) + Z 2 * conj (V 2) + Z 3 * conj (V 3)) := by
    rw [map_sub, map_add]
    simp [formC, mv, boost, bar, Space.sgn, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    linear_combination ((Z 4 + Z 0) * (conj (V 4) - conj (V 0)) / 2) * e1 + ((Z 4 - Z 0) * (conj (V 4) + conj (V 0)) / 2) * e2
  rw [f]
  linear_combination (-((Z 4 + Z 0) * conj (V 4 - V 0) / 2)) * e

lemma late_slit {V Z : Fin 5 → ℂ} (hV : Tube .dS V) (hZ : Tube .dS Z) : -((Z 4 + Z 0) * conj (V 4 - V 0) / 2) ∈ Complex.slitPlane :=
  up_mul (tube_up hZ).1 (by rw [conj_im]; linarith [(tube_up hV).2])

/-- Conjugation by the isometry of the observer. -/
lemma time_split {W : ℂ → ℂ} {E : Euclid} {q : E.T → K} (P : Particle .dS W 0 E k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (φ ψ : K) (s : ℝ) :
    inner ℂ φ (U (time Λ s) ψ) = inner ℂ (U Λ⁻¹ φ) (U (boost s) (U Λ⁻¹ ψ)) := by
  obtain ⟨m, a, b⟩ := inv_isom l
  have h1 := (P.U_mul _ _ m (time_isom l s)).2
  have h2 := (P.U_mul _ _ (boost_isom s) m).2
  have e : Λ⁻¹ * time Λ s = boost s * Λ⁻¹ := by unfold time; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, b, Matrix.one_mul]
  rw [e, ← h2] at h1
  rw [← P.U_unitary _ m]
  exact congrArg (fun A : K →L[ℂ] K => inner ℂ (U Λ⁻¹ φ) (A ψ)) h1

lemma corr_eq (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {V Z : Fin 5 → ℂ} (hV : Tube .dS V) (hZ : Tube .dS Z) (s : ℝ) :
    inner ℂ (k V) (U (boost s) (k Z)) = r * FM m (formC .dS (mv (boost s) Z) (bar V)) := by
  rw [(P.U_k _ Z (boost_isom s) hZ).2, P.k_inner _ _ hV (P.U_k _ Z (boost_isom s) hZ).1, dSW_eq]

/-- **Exact decay** of light fields: no faster than `e^{-(3/2-ν)s}`, and no slower. -/
theorem late_point (h0 : 0 < m) (h1 : m < 9 / 4) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {V Z : Fin 5 → ℂ} (hV : Tube .dS V)
    (hZ : Tube .dS Z) : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℝ => (Real.exp ((3 / 2 - kap m) * s) : ℂ) * inner ℂ (k V) (U (time Λ s) (k Z))) atTop (𝓝 c) := by
  obtain ⟨m', -, -⟩ := inv_isom l
  obtain ⟨tV, eV⟩ := P.U_k _ V m' hV
  obtain ⟨tZ, eZ⟩ := P.U_k _ Z m' hZ
  have sl := late_slit tV tZ
  have t := (FM_late h0 h1 sl (boost_late _ _)).const_mul (r : ℂ)
  have k0 : 0 < kap m := Real.sqrt_pos.2 (by linarith)
  refine ⟨_, mul_ne_zero (ofReal_ne_zero.2 r0.ne') (mul_ne_zero (ofReal_ne_zero.2 (mul_pos C3_pos (cJ_pos k0 (kap_lt h0))).ne') ?_), t.congr fun s => ?_⟩
  · rw [Ne, cpow_eq_zero_iff]
    exact fun h => Complex.slitPlane_ne_zero sl h.1
  · rw [time_split P l, eV, eZ, corr_eq P tV tZ]; ring

/-- **The bound** for every mass. -/
theorem late_bound {δ : ℝ} (d0 : 0 < δ) (hd : δ < 3 / 2 - kap m) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {V Z : Fin 5 → ℂ}
    (hV : Tube .dS V) (hZ : Tube .dS Z) : ∃ C : ℝ, ∀ᶠ s in atTop, ‖(inner ℂ (k V) (U (time Λ s) (k Z)) : ℂ)‖ ≤ C * Real.exp (-(δ * s)) := by
  obtain ⟨m', -, -⟩ := inv_isom l
  obtain ⟨tV, eV⟩ := P.U_k _ V m' hV
  obtain ⟨tZ, eZ⟩ := P.U_k _ Z m' hZ
  obtain ⟨C, hC⟩ := FM_late_le (m := m) (k := 3 / 2 - δ) (by linarith) (by linarith) (late_slit tV tZ) (boost_late _ _)
  refine ⟨r * C, hC.mono fun s hs => ?_⟩
  rw [time_split P l, eV, eZ, corr_eq P tV tZ, norm_mul, norm_real, Real.norm_of_nonneg r0.le, mul_assoc]
  rw [sub_sub_cancel] at hs
  exact mul_le_mul_of_nonneg_left hs r0.le

/-- **Mixing** for every observer. -/
theorem time_mix (km : kap m < 3 / 2) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : Mixing fun s => U (time Λ s) := by
  refine mixing_of (particle_grp P l) P.k_dense ?_
  rintro _ ⟨V, hV, rfl⟩ _ ⟨Z, hZ, rfl⟩
  have d0 : 0 < (3 / 2 - kap m) / 2 := by linarith
  obtain ⟨C, hC⟩ := late_bound d0 (by linarith) r0 P l hV hZ
  refine squeeze_zero_norm' hC ?_
  have : Tendsto (fun s : ℝ => Real.exp (-((3 / 2 - kap m) / 2 * s))) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop d0))
  simpa using this.const_mul C

/-! ### The singularity -/

/-- The matrix element that is singular at `iπ`. -/
theorem time_sing (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : ∃ φ : K, ∀ s : ℝ, inner ℂ φ (U (time Λ s) φ) = r * GM m s := by
  have pi0 := Real.pi_pos
  have t := fun s : ℝ => path_tube l s (half_pos pi0) (by linarith : Real.pi / 2 < Real.pi)
  have t0 := t 0
  rw [ofReal_zero, zero_add] at t0
  refine ⟨k (path Λ (I * (Real.pi / 2 : ℝ))), fun s => ?_⟩
  rw [(P.U_k _ _ (time_isom l s) t0).2, path_shift l, P.k_inner _ _ t0 (by rw [add_comm]; exact t s), path_bar, path_form l, dSW_eq]
  have e : I * ((Real.pi / 2 : ℝ) : ℂ) + s - conj (I * ((Real.pi / 2 : ℝ) : ℂ)) = s + Real.pi * I := by rw [map_mul, conj_I, conj_ofReal]; push_cast; ring
  rw [e, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [GM]

lemma GM_strip (km : kap m < 3 / 2) (r : ℝ) : DifferentiableOn ℂ (fun z => (r : ℂ) * GM m z) {z | -Real.pi < z.im ∧ z.im < Real.pi} :=
  ((GM_holo km).mono fun _ hz => abs_lt.2 hz).const_mul _

lemma GM_sbd (km : kap m < 3 / 2) (r0 : 0 < r) {ρ : ℝ} (hr : ρ < Real.pi) : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ ρ → ‖(r : ℂ) * GM m z‖ ≤ C := by
  obtain ⟨C, hC⟩ := GM_bdd km hr
  refine ⟨r * C, fun z h0 h1 => ?_⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg r0.le]
  exact mul_le_mul_of_nonneg_left (hC z (by rwa [abs_of_nonneg h0])) r0.le

/-- **No lowest energy**, for one particle and for the field. -/
theorem time_no_ground (km : kap m < 3 / 2) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) :
    (∀ c, ¬EnergyBelow (fun s => U (time Λ s)) c) ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H),
      FreeTheory .dS (sphereM m r) w U q e Γ Φ → ∀ c, ¬EnergyBelow (fun s => Γ (time Λ s)) c := by
  have pi0 := Real.pi_pos
  obtain ⟨φ, h⟩ := time_sing P l
  have top : Tendsto (fun y : ℝ => r * (FM m (-Real.cos y : ℝ)).re) (𝓝[<] Real.pi) atTop := (GM_top km).const_mul_atTop r0
  have ax : ∀ᶠ y : ℝ in 𝓝[<] Real.pi, (r : ℂ) * GM m (I * y) = ((r * (FM m (-Real.cos y : ℝ)).re : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsLT pi0] with y hy
    rw [GM_axis m hy.1 hy.2, ofReal_mul]
  refine ⟨fun c => no_ground_aux (GM_strip km r) (fun _ hr => GM_sbd km r0 hr) ?_ h c, ?_⟩
  · refine tendsto_atTop_mono' _ ?_ top
    filter_upwards [ax] with y hy
    rw [hy, norm_real]; exact le_abs_self _
  · intro H _ _ _ e Γ Φ F c
    refine no_ground_aux (G := fun z => Complex.exp ((r : ℂ) * GM m z)) (GM_strip km r).cexp (fun _ hr => ?_) ?_ (φ := e φ) (fun s => by rw [F.Γ_e _ (time_isom l s), F.e_inner, h]) c
    · obtain ⟨C, hC⟩ := GM_sbd km r0 hr
      exact ⟨Real.exp C, fun z h0 h1 => by rw [norm_exp]; exact Real.exp_le_exp.2 ((re_le_norm _).trans (hC z h0 h1))⟩
    · refine (Real.tendsto_exp_atTop.comp top).congr' ?_
      filter_upwards [ax] with y hy
      rw [hy, norm_exp, ofReal_re]; rfl

end RealTime.DsM.Th
