import RealTime.LatBump
import RealTime.GapConf2
import DSTriviality.BridgeLorentz

/-!
# The one-particle vector of the field at time zero

`kp f`: the one-particle vector of a Euclidean test function at positive times, for the covariance `massless`.
`kp_ten`: `kp (bump ε ⊗ h) → ψ` in `L²(d³p/2|p|)` if `ψ` is the vector of the field at time zero (`IsSharp h ψ`).  `exists_sharp`: this vector exists if the norms of `kp (bump ε ⊗ h)` are bounded.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Flat DSTriviality.OS
open scoped ComplexConjugate

/-- The one-particle vectors for `freeCov`. -/
noncomputable def kn : Test → OnePart := Mink.nk

lemma kn_add {f g : Test} (hf : PosTime f) (hg : PosTime g) : kn (f + g) = kn f + kn g := Mink.nk_add hf hg
lemma kn_ip {f g : Test} (hf : PosTime f) (hg : PosTime g) : inner ℂ (kn f) (kn g) = (freeCov (timeRefl f) g : ℂ) := Mink.nk_inner hf hg
lemma kn_ae {f : Test} (hf : PosTime f) : kn f =ᵐ[cone] fun p => ((√(2 * Real.pi * cubeInt))⁻¹ : ℝ) * ∫ y, (f y : ℂ) * waveIm y p := Mink.one_particle.k_eq f hf
lemma ip_eq (χ ψ : OnePart) : inner ℂ χ ψ = ∫ p, conj (χ p) * ψ p ∂cone := Mink.ip_eq χ ψ
lemma ip_int (χ ψ : OnePart) : Integrable (fun p => conj (χ p) * ψ p) cone := Mink.ip_int χ ψ

/-- The one-particle vectors for the covariance `massless`. -/
noncomputable def kp (f : Test) : OnePart := kn (√unit • f)

lemma kp_ps (c : ℝ) {f : Test} (hf : PosTime f) : PosTime (c • f) := fun y hy => hf y (by
  rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul] at hy; exact right_ne_zero_of_mul hy)

lemma free_smul (c : ℝ) (f g : Test) : freeCov (c • f) (c • g) = c ^ 2 * freeCov f g := by
  rw [free_euclid.smul, OS.smul_r free_euclid]; ring

lemma refl_smul (c : ℝ) (f : Test) : timeRefl (c • f) = c • timeRefl f := by ext y; rfl

lemma unit_sq (f g : Test) : freeCov (√unit • f) (√unit • g) = Gap.massless f g := by
  rw [free_smul, Real.sq_sqrt Gap.unit_pos.le, Gap.massless_eq]

lemma kp_ip {f g : Test} (hf : PosTime f) (hg : PosTime g) : inner ℂ (kp f) (kp g) = (Gap.massless (timeRefl f) g : ℂ) := by
  unfold kp; rw [kn_ip (kp_ps _ hf) (kp_ps _ hg), refl_smul, unit_sq]

lemma kp_add {f g : Test} (hf : PosTime f) (hg : PosTime g) : kp (f + g) = kp f + kp g := by
  unfold kp
  rw [show √unit • (f + g) = √unit • f + √unit • g by ext y; simp [mul_add], kn_add (kp_ps _ hf) (kp_ps _ hg)]

lemma unit_c : √unit * (√(2 * Real.pi * cubeInt))⁻¹ = (√(2 * Real.pi))⁻¹ ^ 3 := by
  have p := Real.pi_pos
  have n : 0 < cubeInt := box_int_pos
  have h1 : unit = cubeInt / (4 * Real.pi ^ 2) := by unfold unit cubeInt; ring
  have a : 0 ≤ √unit * (√(2 * Real.pi * cubeInt))⁻¹ := by positivity
  refine (pow_left_inj₀ a (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt Gap.unit_pos.le, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm 3 2, pow_mul, inv_pow, Real.sq_sqrt (by positivity), h1]
  field_simp; ring

lemma kp_ae {f : Test} (hf : PosTime f) : kp f =ᵐ[cone] fun p => (((√(2 * Real.pi))⁻¹ ^ 3 : ℝ) : ℂ) * ∫ y, (f y : ℂ) * waveIm y p := by
  have := kn_ae (kp_ps √unit hf)
  filter_upwards [this] with p hp
  change kn (√unit • f) p = _
  rw [hp, ← unit_c, Complex.ofReal_mul, mul_comm (√unit : ℂ), mul_assoc (((√(2 * Real.pi * cubeInt))⁻¹ : ℝ) : ℂ), ← integral_const_mul (√unit : ℂ) fun y => (f y : ℂ) * waveIm y p]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]; push_cast; ring

/-! ### The Fourier transform of a product -/

/-- The damping factor. -/
noncomputable def dmp (ε r : ℝ) : ℝ := ∫ t, bump ε t * Real.exp (-t * r)

/-- The Fourier transform on space. -/
noncomputable def four (h : Test3) (p : Mom) : ℂ := ∫ x : Fin 3 → ℝ, (h x : ℂ) * Complex.exp (-Complex.I * ((∑ i, x i * p i : ℝ) : ℂ))

lemma dmp_le {ε : ℝ} (ε0 : 0 < ε) {r : ℝ} (r0 : 0 ≤ r) : 0 ≤ dmp ε r ∧ dmp ε r ≤ 1 ∧ 1 - ε * r ≤ dmp ε r := by
  have c : Continuous fun t => bump ε t * Real.exp (-t * r) := (bump_cont ε).mul (by fun_prop)
  have i : Integrable fun t => bump ε t * Real.exp (-t * r) := c.integrable_of_hasCompactSupport (bump_supp ε).mul_right
  refine ⟨integral_nonneg fun t => mul_nonneg (bump_nonneg _ _) (Real.exp_pos _).le, ?_, ?_⟩
  · rw [← bump_one ε0]
    refine integral_mono i (bump_int ε) fun t => ?_
    by_cases b : bump ε t = 0
    · simp [b]
    · refine mul_le_of_le_one_right (bump_nonneg _ _) (Real.exp_le_one_iff.2 ?_)
      have := (bump_ne b).1; nlinarith
  · have : 1 - ε * r = ∫ t, bump ε t * (1 - ε * r) := by rw [integral_mul_const, bump_one ε0, one_mul]
    rw [this]
    refine integral_mono ((bump_int ε).mul_const _) i fun t => ?_
    by_cases b : bump ε t = 0
    · simp [b]
    · refine mul_le_mul_of_nonneg_left ?_ (bump_nonneg _ _)
      have := (bump_ne b).2
      have := Real.add_one_le_exp (-t * r)
      nlinarith

lemma ten_four (ε : ℝ) (h : Test3) (p : Mom) : ∫ y, (ten ε h y : ℂ) * waveIm y p = (dmp ε ‖p‖ : ℂ) * four h p := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  rw [← mp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have e : ∀ z : ℝ × (Fin 3 → ℝ), (ten ε h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm z) : ℂ) * waveIm ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm z) p =
      ((bump ε z.1 * Real.exp (-z.1 * ‖p‖) : ℝ) : ℂ) * ((h z.2 : ℂ) * Complex.exp (-Complex.I * ((∑ i, z.2 i * p i : ℝ) : ℂ))) := fun z => by
    have e0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm z = (Fin.cons z.1 z.2 : Fin 4 → ℝ) := by
      exact Fin.insertNth_zero (α := fun _ => ℝ) z.1 z.2
    rw [e0, ten_apply, Fin.cons_zero, Fin.tail_cons]
    have s : ⟪spatial (Fin.cons z.1 z.2 : Fin 4 → ℝ), p⟫ = ∑ i, z.2 i * p i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : spatial (Fin.cons z.1 z.2 : Fin 4 → ℝ) i = z.2 i := by fin_cases i <;> rfl
      rw [this]; simp [mul_comm]
    rw [waveIm, s, Fin.cons_zero, sub_eq_add_neg, Complex.exp_add]
    push_cast; ring_nf
  simp only [e]
  refine (integral_prod_mul (fun t : ℝ => ((bump ε t * Real.exp (-t * ‖p‖) : ℝ) : ℂ)) fun x : Fin 3 → ℝ => (h x : ℂ) * Complex.exp (-Complex.I * ((∑ i, x i * p i : ℝ) : ℂ))).trans ?_
  rw [dmp, four, integral_complex_ofReal]

lemma dmp_lim (r : ℝ) (r0 : 0 ≤ r) : Tendsto (fun ε => dmp ε r) (𝓝[>] 0) (𝓝 1) := by
  have l : Tendsto (fun ε : ℝ => 1 - ε * r) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun ε : ℝ => 1 - ε * r) (𝓝 0) (𝓝 (1 - 0 * r)) := (by fun_prop : Continuous fun ε : ℝ => 1 - ε * r).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_ <;>
  · filter_upwards [self_mem_nhdsWithin] with ε ε0
    first | exact (dmp_le ε0 r0).2.2 | exact (dmp_le ε0 r0).2.1

lemma norm_sq_int (φ : OnePart) : ‖φ‖ ^ 2 = ∫ p, ‖φ p‖ ^ 2 ∂cone := by
  have h := ip_eq φ φ
  rw [inner_self_eq_norm_sq_to_K] at h
  have e : ∀ p, (starRingEnd ℂ) (φ p) * φ p = ((‖φ p‖ ^ 2 : ℝ) : ℂ) := fun p => by rw [Complex.conj_mul']; push_cast; rfl
  simp only [e] at h
  rw [integral_complex_ofReal] at h
  refine Complex.ofReal_injective (Eq.trans ?_ h)
  push_cast; rfl

lemma sq_int (φ : OnePart) : Integrable (fun p => ‖φ p‖ ^ 2) cone := (ip_int φ φ).norm.congr (ae_of_all _ fun p => by simp only [norm_mul, RCLike.norm_conj, sq])

/-- **The field at time zero as a limit of smeared fields**, in the one-particle space. -/
theorem kp_ten {h : Test3} {ψ : OnePart} (H : IsSharp h ψ) : Tendsto (fun ε => kp (ten ε h)) (𝓝[>] 0) (𝓝 ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ ε : ℝ, ‖kp (ten ε h) - ψ‖ ^ 2 = ∫ p, (1 - dmp ε ‖p‖) ^ 2 * ‖ψ p‖ ^ 2 ∂cone := fun ε => by
    rw [norm_sq_int]
    refine integral_congr_ae ?_
    filter_upwards [kp_ae (ten_pos ε h), H, Lp.coeFn_sub (kp (ten ε h)) ψ] with p h1 h2 h3
    rw [h3, Pi.sub_apply, h1, ten_four]
    have h2 : ψ p = (((√(2 * Real.pi))⁻¹ ^ 3 : ℝ) : ℂ) * four h p := h2
    rw [h2]
    have : ∀ c d f : ℂ, c * (d * f) - c * f = -((1 - d) * (c * f)) := fun _ _ _ => by ring
    rw [this, norm_neg, norm_mul, mul_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have t : Tendsto (fun ε => ∫ p, (1 - dmp ε ‖p‖) ^ 2 * ‖ψ p‖ ^ 2 ∂cone) (𝓝[>] 0) (𝓝 (∫ _, (0 : ℝ) ∂cone)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖ψ p‖ ^ 2) ?_ ?_ (sq_int ψ) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε ε0
      have i := (sq_int (kp (ten ε h) - ψ)).1
      refine i.congr ?_
      filter_upwards [kp_ae (ten_pos ε h), H, Lp.coeFn_sub (kp (ten ε h)) ψ] with p h1 h2 h3
      rw [h3, Pi.sub_apply, h1, ten_four]
      have h2 : ψ p = (((√(2 * Real.pi))⁻¹ ^ 3 : ℝ) : ℂ) * four h p := h2
      rw [h2]
      have : ∀ c d f : ℂ, c * (d * f) - c * f = -((1 - d) * (c * f)) := fun _ _ _ => by ring
      rw [this, norm_neg, norm_mul, mul_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · filter_upwards [self_mem_nhdsWithin] with ε ε0
      refine ae_of_all _ fun p => ?_
      obtain ⟨d1, d2, -⟩ := dmp_le ε0 (norm_nonneg p)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      nlinarith
    · refine ae_of_all _ fun p => ?_
      have := (((dmp_lim ‖p‖ (norm_nonneg p)).const_sub 1).pow 2).mul_const (‖ψ p‖ ^ 2)
      simpa using this
  rw [integral_zero] at t
  have t := t.sqrt
  simp only [← e, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at t
  exact t

/-- **Existence**, if the norms are bounded. -/
theorem exists_sharp {h : Test3} {C ε₀ : ℝ} (e0 : 0 < ε₀) (hC : ∀ ε, 0 < ε → ε ≤ ε₀ → ‖kp (ten ε h)‖ ≤ C) : ∃ ψ, IsSharp h ψ := by
  set F : Mom → ℂ := fun p => (((√(2 * Real.pi))⁻¹ ^ 3 : ℝ) : ℂ) * four h p with hF
  have fc : Continuous F := by
    refine continuous_const.mul ?_
    have hi : Integrable fun x : Fin 3 → ℝ => |h x| := (h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport).abs
    have hc : Continuous fun x => (h x : ℂ) := Complex.continuous_ofReal.comp h.continuous
    refine continuous_of_dominated (bound := fun x => |h x|) (fun p => ?_) (fun p => ae_of_all _ fun x => ?_) hi (ae_of_all _ fun x => ?_)
    · exact (hc.mul (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [Complex.norm_exp]; simp
    · fun_prop
  have m : MemLp F 2 cone := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    set s : ℕ → ℝ := fun n => ε₀ / (n + 1) with hs
    have sp : ∀ n, 0 < s n := fun n => by rw [hs]; positivity
    have sl : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε₀
      rw [mul_zero] at this; exact this.congr fun n => by rw [hs]; ring, Eventually.of_forall sp⟩
    have b := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := cone) (f := fun n => fun p => (dmp (s n) ‖p‖ : ℂ) * F p) (fun n => ?_) F fc.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    · refine b.trans_lt (lt_of_le_of_lt (b := ENNReal.ofReal C) ?_ ENNReal.ofReal_lt_top)
      refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
      rw [eLpNorm_congr_ae (g := kp (ten (s n) h)) ?_]
      · rw [← Lp.eNorm_def, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (hC _ (sp n) ?_)
        rw [hs]; exact div_le_self e0.le (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      · filter_upwards [kp_ae (ten_pos (s n) h)] with p hp
        rw [hp, ten_four, hF]; ring
    · refine (Lp.aestronglyMeasurable (kp (ten (s n) h))).congr ?_
      filter_upwards [kp_ae (ten_pos (s n) h)] with p hp
      rw [hp, ten_four, hF]; ring
    · have := ((Complex.continuous_ofReal.tendsto _).comp ((dmp_lim ‖p‖ (norm_nonneg p)).comp sl)).mul_const (F p)
      simpa using this
  exact ⟨m.toLp, m.coeFn_toLp⟩

end RealTime.Lat
