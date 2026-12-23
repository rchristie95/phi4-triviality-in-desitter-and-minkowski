module

public import DSTriviality.ConePoinc
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The one-particle vectors of the field in real time

For a real Schwartz function `h` on Minkowski space, `wf h p = ∫ h(x) e^{i(x₀|p| - x·p)} dx` is the vector created by the smeared field from the vacuum:
square integrable (`wf_mem`), covariant under the Poincaré group (`wv_cov`), with the massless two-point function (`two_point`),
and with real inner products at spacelike separation (`spacelike`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace ComplexConjugate Matrix SchwartzMap ContDiff

namespace DSTriviality.Mink

open Flat FlatTriviality OS

/-- Minkowski space as a Euclidean vector space (for Schwartz functions). -/
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- A Schwartz function in coordinates. -/
noncomputable def cr (h : 𝓢(R4, ℝ)) (x : Fin 4 → ℝ) : ℝ := h (WithLp.toLp 2 x)

lemma cr_cont (h : 𝓢(R4, ℝ)) : Continuous (cr h) := h.continuous.comp (PiLp.continuous_toLp 2 _)

lemma cr_int (h : 𝓢(R4, ℝ)) : Integrable (cr h) :=
  ((PiLp.volume_preserving_toLp (Fin 4)).integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding).2 h.integrable

/-- `∫ h(x) e^{i(x₀|p| - x·p)} dx`. -/
noncomputable def wf (h : 𝓢(R4, ℝ)) (p : P) : ℂ := ∫ x, (cr h x : ℂ) * ph x p

lemma wf_cont (h : 𝓢(R4, ℝ)) : Continuous (wf h) := by
  have c : Continuous fun x => (cr h x : ℂ) := Complex.continuous_ofReal.comp (cr_cont h)
  refine continuous_of_dominated (bound := fun x => ‖cr h x‖) (fun p => (c.mul (ph_c1 p)).aestronglyMeasurable) (fun p => ae_of_all _ fun x => ?_) (cr_int h).norm
    (ae_of_all _ fun x => continuous_const.mul (ph_c2 x))
  rw [norm_mul, ph_norm, mul_one, Complex.norm_real]

/-- The momentum on the light cone as an argument of the Fourier transform. -/
noncomputable def qv (p : P) : R4 := WithLp.toLp 2 ![-(2 * Real.pi)⁻¹ * ‖p‖, (2 * Real.pi)⁻¹ * p 0, (2 * Real.pi)⁻¹ * p 1, (2 * Real.pi)⁻¹ * p 2]

lemma qv_norm (p : P) : (2 * Real.pi)⁻¹ * ‖p‖ ≤ ‖qv p‖ := by
  have := PiLp.norm_apply_le (qv p) 0
  have pi0 := Real.pi_pos
  refine le_trans (le_of_eq ?_) this
  simp only [qv, Matrix.cons_val_zero, Real.norm_eq_abs]
  rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]

lemma qv_ph (x : Fin 4 → ℝ) (p : P) : ((Real.fourierChar (-⟪WithLp.toLp 2 x, qv p⟫) : Circle) : ℂ) = ph x p := by
  have pi0 := Real.pi_pos
  rw [Real.fourierChar_apply, ph_lip]
  congr 1
  rw [mul_comm]; congr 2
  simp only [PiLp.inner_apply, Fin.sum_univ_four, qv, lip, sh]
  simp
  field_simp; ring

lemma wf_fourier (h : 𝓢(R4, ℝ)) : ∃ F : 𝓢(R4, ℂ), ∀ p, wf h p = F (qv p) := by
  let hc : 𝓢(R4, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM h
  refine ⟨FourierTransform.fourier hc, fun p => ?_⟩
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, wf]
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Circle.smul_def, qv_ph, smul_eq_mul]
  rw [mul_comm]; rfl

lemma dec_int : Integrable (fun p : P => (1 + ‖p‖) ^ (-4 : ℝ)) cone := by
  have c : Continuous fun p : P => (1 + ‖p‖) ^ (-4 : ℝ) := by
    refine Continuous.rpow_const (by fun_prop) fun p => Or.inl (by positivity)
  refine ⟨c.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => by positivity)]
  have B : cone (Metric.closedBall 0 1) < ⊤ := (isCompact_closedBall (0 : P) 1).measure_lt_top
  have I : ∫⁻ p : P, ENNReal.ofReal ((1 + ‖p‖) ^ (-4 : ℝ)) < ⊤ := by
    have := (integrable_one_add_norm (E := P) (μ := volume) (r := 4) (by simp; norm_num)).2
    rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => by positivity)] at this
  rw [← lintegral_add_compl _ (Metric.isClosed_closedBall (x := (0 : P)) (ε := 1)).measurableSet]
  refine ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (setLIntegral_mono measurable_const (g := fun _ => 1) fun p _ => ?_) (by simpa using B), ?_⟩
  · exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg p]) (by norm_num))
  · unfold cone
    rw [restrict_withDensity (Metric.isClosed_closedBall.measurableSet.compl), lintegral_withDensity_eq_lintegral_mul _ cone_dens c.measurable.ennreal_ofReal]
    refine lt_of_le_of_lt ((setLIntegral_mono c.measurable.ennreal_ofReal fun p hp => ?_).trans (setLIntegral_le_lintegral _ _)) I
    have hp : 1 < ‖p‖ := by simpa using hp
    refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)
    rw [div_le_one (by positivity)]; linarith

/-- Square integrability. -/
lemma wf_mem (h : 𝓢(R4, ℝ)) : MemLp (wf h) 2 cone := by
  have m := (wf_cont h).aestronglyMeasurable (μ := cone)
  refine (memLp_two_iff_integrable_sq_norm m).2 ?_
  obtain ⟨F, hF⟩ := wf_fourier h
  obtain ⟨A, A0, hA⟩ := F.decay 0 0
  obtain ⟨B, B0, hB⟩ := F.decay 2 0
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at hA hB
  have pi0 := Real.pi_pos
  set k : ℝ := 2 * A + 2 * (2 * Real.pi) ^ 2 * B with hk
  have b : ∀ p, (1 + ‖p‖) ^ 2 * ‖wf h p‖ ≤ k := fun p => by
    have a1 := hA (qv p)
    have a2 := hB (qv p)
    rw [← hF] at a1 a2
    have a3 : ‖p‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖qv p‖ ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have := mul_le_mul_of_nonneg_left (qv_norm p) (by positivity : 0 ≤ 2 * Real.pi)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
    have a4 : ‖p‖ ^ 2 * ‖wf h p‖ ≤ (2 * Real.pi) ^ 2 * B := by
      calc _ ≤ (2 * Real.pi) ^ 2 * ‖qv p‖ ^ 2 * ‖wf h p‖ := mul_le_mul_of_nonneg_right a3 (norm_nonneg _)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a2 (by positivity)
    have a5 : (1 + ‖p‖) ^ 2 ≤ 2 + 2 * ‖p‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖p‖)]
    calc _ ≤ (2 + 2 * ‖p‖ ^ 2) * ‖wf h p‖ := mul_le_mul_of_nonneg_right a5 (norm_nonneg _)
      _ ≤ k := by rw [hk]; linarith
  refine (dec_int.const_mul (k ^ 2)).mono' (m.norm.pow 2) (ae_of_all _ fun p => ?_)
  have q : 0 < 1 + ‖p‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg q.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖wf h p‖ ^ 2 * (1 + ‖p‖) ^ 4 = ((1 + ‖p‖) ^ 2 * ‖wf h p‖) ^ 2 := by ring
    _ ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) (b p) 2

/-- The one-particle vector of the smeared field `φ(h)Ω`. -/
noncomputable def wv (h : 𝓢(R4, ℝ)) : OneP := (c0 : ℂ) • (wf_mem h).toLp (wf h)

lemma wv_ae (h : 𝓢(R4, ℝ)) : wv h =ᵐ[cone] fun p => (c0 : ℂ) * wf h p := by
  unfold wv
  filter_upwards [Lp.coeFn_smul (c0 : ℂ) ((wf_mem h).toLp (wf h)), (wf_mem h).coeFn_toLp] with p a b
  rw [a, Pi.smul_apply, b, smul_eq_mul]

lemma wv_ip (h g : 𝓢(R4, ℝ)) : inner ℂ (wv h) (wv g) = ((c0 * c0 : ℝ) : ℂ) * ∫ p, conj (wf h p) * wf g p ∂cone := by
  rw [ip_eq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [wv_ae h, wv_ae g] with p a b
  rw [a, b, map_mul, Complex.conj_ofReal]; push_cast; ring

/-! ### Covariance -/

variable {Λ : Matrix (Fin 4) (Fin 4) ℝ}

lemma Lor.vol (h : Lor Λ) : MeasurePreserving (fun x : Fin 4 → ℝ => Λ *ᵥ x) volume volume := by
  have dt : |Λ.det| = 1 := by
    have := congrArg Matrix.det h.1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    have e : eta.det ≠ 0 := by rw [eta, Matrix.det_diagonal]; simp [Fin.prod_univ_four]
    have : Λ.det * Λ.det = 1 := mul_right_cancel₀ e (by linarith)
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg Λ.det) two_ne_zero).1 (by rw [sq_abs, sq]; exact this)
  refine ⟨by fun_prop, ?_⟩
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi h.det.ne_zero
  rw [abs_inv, dt, inv_one, ENNReal.ofReal_one, one_smul] at this
  exact this

/-- **Covariance under the Poincaré group.** -/
theorem wv_cov (l : Lor Λ) (a : Fin 4 → ℝ) {h h' : 𝓢(R4, ℝ)} (e : ∀ x : Fin 4 → ℝ, h' (WithLp.toLp 2 (Λ *ᵥ x + a)) = h (WithLp.toLp 2 x)) : U a Λ (wv h) = wv h' := by
  have k : ∀ p, wf h' p = ph a p * wf h (bst Λ⁻¹ p) := fun p => by
    have em : MeasurableEmbedding fun x : Fin 4 → ℝ => Λ *ᵥ x := by
      refine Continuous.measurableEmbedding (by fun_prop) ?_
      exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 l.det)
    unfold wf
    rw [← integral_add_right_eq_self (μ := (volume : Measure (Fin 4 → ℝ))) (fun x => (cr h' x : ℂ) * ph x p) a,
      ← l.vol.integral_comp em (fun x => (cr h' (x + a) : ℂ) * ph (x + a) p), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [cr, e, ph_add, ph_bst l]; ring
  refine Lp.ext ?_
  filter_upwards [U_ae l a (wv h), wv_ae h', (cone_inv l.inv).quasiMeasurePreserving.ae (wv_ae h)] with p h1 h2 h3
  rw [h1, h2, h3, k]; ring

/-! ### The two-point function -/

/-- The massless two-point function `1/(|x - y|² - (x₀ - y₀ - iε)²)`. -/
noncomputable def wker (ε : ℝ) (x y : Fin 4 → ℝ) : ℂ := 1 / (((ε : ℂ) + Complex.I * ((x 0 - y 0 : ℝ) : ℂ)) ^ 2 + (‖sp x - sp y‖ : ℂ) ^ 2)

lemma ph_reg (ε : ℝ) (x y : Fin 4 → ℝ) (p : P) : ((Real.exp (-ε * ‖p‖) : ℝ) : ℂ) * (conj (ph x p) * ph y p)
    = Complex.exp (-((ε : ℂ) + Complex.I * ((x 0 - y 0 : ℝ) : ℂ)) * ‖p‖ + Complex.I * ⟪sp x - sp y, p⟫) := by
  unfold ph
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add, inner_sub_left]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma wreg (h g : 𝓢(R4, ℝ)) {ε : ℝ} (e0 : 0 < ε) :
    ∫ p, ((Real.exp (-ε * ‖p‖) : ℝ) : ℂ) * (conj (wf h p) * wf g p) ∂cone = 2 * Real.pi * ∫ z : PP, ((cr h z.1 * cr g z.2 : ℝ) : ℂ) * wker ε z.1 z.2 := by
  have : SFinite cone := by unfold cone; infer_instance
  set G : P → PP → ℂ := fun p z => ((cr h z.1 * cr g z.2 : ℝ) : ℂ) * Complex.exp (-((ε : ℂ) + Complex.I * ((z.1 0 - z.2 0 : ℝ) : ℂ)) * ‖p‖ + Complex.I * ⟪sp z.1 - sp z.2, p⟫) with hG
  have hc := cr_cont h
  have gc := cr_cont g
  have sc := sp_cont
  have Gc : Continuous (Function.uncurry G) := by simp only [hG]; unfold Function.uncurry; fun_prop
  have I : Integrable (Function.uncurry G) (cone.prod vp) := by
    have b : Integrable (fun w : P × PP => Real.exp (-ε * ‖w.1‖) * (|cr h w.2.1| * |cr g w.2.2|)) (cone.prod vp) :=
      (cone_dec e0).mul_prod ((cr_int h).abs.mul_prod (cr_int g).abs)
    refine b.mono' Gc.aestronglyMeasurable (ae_of_all _ fun w => le_of_eq ?_)
    obtain ⟨p, x, y⟩ := w
    simp only [Function.uncurry, hG]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs, abs_mul, mul_comm]
    congr 2; simp
  have e : ∀ p, ((Real.exp (-ε * ‖p‖) : ℝ) : ℂ) * (conj (wf h p) * wf g p) = ∫ z, G p z ∂vp := fun p => by
    unfold wf
    rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hG, ← ph_reg, map_mul, Complex.conj_ofReal]; push_cast; ring
  simp only [e]
  rw [integral_integral_swap I, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hG]
  rw [integral_const_mul, cone_kern' (by simpa using e0)]
  unfold wker; ring

lemma exp_lim2 (r : ℝ) (c : ℂ) : Tendsto (fun t : ℝ => ((Real.exp (-t * r) : ℝ) : ℂ) * c) (𝓝[>] 0) (𝓝 c) := by
  have k := (by fun_prop : Continuous fun t : ℝ => ((Real.exp (-t * r) : ℝ) : ℂ) * c).tendsto 0
  simp only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] at k
  exact k.mono_left nhdsWithin_le_nhds

lemma wlim (h g : 𝓢(R4, ℝ)) : Tendsto (fun ε : ℝ => ∫ p, ((Real.exp (-ε * ‖p‖) : ℝ) : ℂ) * (conj (wf h p) * wf g p) ∂cone) (𝓝[>] 0) (𝓝 (∫ p, conj (wf h p) * wf g p ∂cone)) := by
  have I : Integrable (fun p => conj (wf h p) * wf g p) cone := ((wf_mem g).integrable_mul (wf_mem h).star).congr (ae_of_all _ fun p => mul_comm _ _)
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖conj (wf h p) * wf g p‖) (Eventually.of_forall fun t => ?_) ?_ I.norm (ae_of_all _ fun p => ?_)
  · exact (by fun_prop : Continuous fun p : P => ((Real.exp (-t * ‖p‖) : ℝ) : ℂ)).aestronglyMeasurable.mul I.1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun p => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by have := Set.mem_Ioi.1 ht; nlinarith [norm_nonneg p]))
  · exact exp_lim2 _ _

lemma c0_two : c0 * c0 * (2 * Real.pi) = N0⁻¹ := by
  have n : 0 < N0 := box_int_pos
  have := c0_sq
  field_simp; linarith

/-- **The two-point function in real time.** -/
theorem two_point (h g : 𝓢(R4, ℝ)) : Tendsto (fun ε : ℝ => (N0 : ℂ)⁻¹ * ∫ z : PP, ((cr h z.1 * cr g z.2 : ℝ) : ℂ) * wker ε z.1 z.2) (𝓝[>] 0) (𝓝 (inner ℂ (wv h) (wv g))) := by
  rw [wv_ip]
  refine ((wlim h g).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [wreg h g hε, ← Complex.ofReal_inv, ← c0_two]; push_cast; ring

/-- **At spacelike separation** the inner product is real and given by `1/(|x - y|² - (x₀ - y₀)²)`. -/
theorem spacelike {h g : 𝓢(R4, ℝ)} (hh : HasCompactSupport h) (hg : HasCompactSupport g)
    (s : ∀ x y : Fin 4 → ℝ, WithLp.toLp 2 x ∈ tsupport h → WithLp.toLp 2 y ∈ tsupport g → Q (x - y) < 0) :
    inner ℂ (wv h) (wv g) = ((N0⁻¹ * ∫ z : PP, cr h z.1 * cr g z.2 * (1 / -Q (z.1 - z.2)) : ℝ) : ℂ) := by
  have Qc : Continuous Q := by unfold Q; fun_prop
  have hoc := PiLp.continuous_ofLp 2 fun _ : Fin 4 => ℝ
  set K : Set PP := ((WithLp.ofLp : R4 → Fin 4 → ℝ) '' tsupport h) ×ˢ ((WithLp.ofLp : R4 → Fin 4 → ℝ) '' tsupport g) with hK
  have Kc : IsCompact K := (hh.isCompact.image hoc).prod (hg.isCompact.image hoc)
  have inK : ∀ z : PP, cr h z.1 * cr g z.2 ≠ 0 → z ∈ K := fun z hz =>
    ⟨⟨_, subset_tsupport _ (left_ne_zero_of_mul hz), rfl⟩, ⟨_, subset_tsupport _ (right_ne_zero_of_mul hz), rfl⟩⟩
  have neg : ∀ z ∈ K, Q (z.1 - z.2) < 0 := by
    rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩; exact s _ _ hx hy
  obtain ⟨γ, γ0, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ z ∈ K, γ ≤ -Q (z.1 - z.2) := by
    rcases K.eq_empty_or_nonempty with k | k
    · exact ⟨1, one_pos, fun z hz => by rw [k] at hz; exact hz.elim⟩
    · obtain ⟨z0, h0, m⟩ := Kc.exists_isMinOn k (f := fun z : PP => -Q (z.1 - z.2)) (by fun_prop)
      exact ⟨_, by have := neg z0 h0; linarith, fun z hz => m hz⟩
  have den : ∀ (ε : ℝ) (z : PP), (((ε : ℂ) + Complex.I * ((z.1 0 - z.2 0 : ℝ) : ℂ)) ^ 2 + (‖sp z.1 - sp z.2‖ : ℂ) ^ 2) = ((ε ^ 2 - Q (z.1 - z.2) : ℝ) : ℂ) + ((2 * ε * (z.1 0 - z.2 0) : ℝ) : ℂ) * Complex.I := fun ε z => by
    have n := sp_norm (z.1 - z.2)
    rw [← Complex.ofReal_pow ‖sp z.1 - sp z.2‖, ← sp_sub, n]
    simp only [Q, Pi.sub_apply]
    push_cast
    linear_combination ((z.1 0 : ℂ) - z.2 0) ^ 2 * Complex.I_sq
  have L : Tendsto (fun ε : ℝ => ∫ z : PP, ((cr h z.1 * cr g z.2 : ℝ) : ℂ) * wker ε z.1 z.2) (𝓝[>] 0) (𝓝 (∫ z : PP, ((cr h z.1 * cr g z.2 * (1 / -Q (z.1 - z.2)) : ℝ) : ℂ))) := by
    have I : Integrable (fun z : PP => |cr h z.1| * |cr g z.2|) vp := (cr_int h).abs.mul_prod (cr_int g).abs
    have hc := cr_cont h
    have gc := cr_cont g
    have sc := sp_cont
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |cr h z.1| * |cr g z.2| * (1 / γ)) (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ae_of_all _ fun z => ?_) (I.mul_const _) (ae_of_all _ fun z => ?_)
    · refine (Continuous.aestronglyMeasurable (by fun_prop)).mul (Measurable.aestronglyMeasurable ?_)
      unfold wker
      have := sc.measurable
      fun_prop
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      by_cases k : cr h z.1 * cr g z.2 = 0
      · rw [← abs_mul, k]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have a := hγ z (inK z k)
        unfold wker
        rw [den, norm_div, norm_one]
        refine one_div_le_one_div_of_le γ0 ?_
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        refine le_trans ?_ (le_abs_self _); nlinarith [sq_nonneg ε]
    · by_cases k : cr h z.1 * cr g z.2 = 0
      · simp only [k, Complex.ofReal_zero, zero_mul]; exact tendsto_const_nhds
      · have a := hγ z (inK z k)
        have ne : ((-Q (z.1 - z.2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (γ0.trans_le a).ne'
        have c : Tendsto (fun ε : ℝ => ((ε ^ 2 - Q (z.1 - z.2) : ℝ) : ℂ) + ((2 * ε * (z.1 0 - z.2 0) : ℝ) : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 ((-Q (z.1 - z.2) : ℝ) : ℂ)) := by
          have := (by fun_prop : Continuous fun ε : ℝ => ((ε ^ 2 - Q (z.1 - z.2) : ℝ) : ℂ) + ((2 * ε * (z.1 0 - z.2 0) : ℝ) : ℂ) * Complex.I).tendsto 0
          refine (this.mono_left nhdsWithin_le_nhds).trans (le_of_eq ?_)
          congr 1; simp
        have := (c.inv₀ ne).const_mul ((cr h z.1 * cr g z.2 : ℝ) : ℂ)
        refine (this.congr fun ε => ?_).trans (le_of_eq ?_)
        · unfold wker; rw [den, one_div]
        · congr 1; push_cast; rw [one_div]
  have := tendsto_nhds_unique (two_point h g) (L.const_mul _)
  rw [this, integral_complex_ofReal]; push_cast; rfl

end DSTriviality.Mink
