module

public import DSTriviality.ConeSpace

/-!
# Operators on the one-particle space

`wop m g ψ = m · (ψ ∘ g)` on `L²(d³p/2|p|)` for `|m| ≤ 1` and `g` preserving the measure; density of the functions `kk f` (`nk_dense`);
the time evolution of the one-particle space is multiplication by `e^{-z|p|}` (`one_evolution`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace ComplexConjugate CompactlySupported

namespace DSTriviality.Mink

open Flat FlatTriviality OS

/-- The one-particle space. -/
noncomputable abbrev OneP := Lp ℂ 2 cone

/-- Conditions on multiplier and map. -/
structure Ok (m : P → ℂ) (g : P → P) : Prop where
  mm : Measurable m
  le : ∀ p, ‖m p‖ ≤ 1
  mp : MeasurePreserving g cone cone

lemma wop_mem {m : P → ℂ} {g : P → P} (h : Ok m g) (ψ : OneP) : MemLp (fun p => m p * ψ (g p)) 2 cone := by
  have a := (Lp.memLp ψ).comp_measurePreserving h.mp
  refine a.of_le (h.mm.aestronglyMeasurable.mul a.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (h.le p)

open Classical in
/-- `ψ ↦ m · (ψ ∘ g)`. -/
noncomputable def wop (m : P → ℂ) (g : P → P) : OneP →L[ℂ] OneP := if h : Ok m g then
  LinearMap.mkContinuous
    { toFun := fun ψ => (wop_mem h ψ).toLp
      map_add' := fun ψ χ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [h.mp.quasiMeasurePreserving.ae (Lp.coeFn_add ψ χ)] with p hp
        simp only [hp, Pi.add_apply]; ring
      map_smul' := fun c ψ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [h.mp.quasiMeasurePreserving.ae (Lp.coeFn_smul c ψ)] with p hp
        simp only [hp, Pi.smul_apply, smul_eq_mul]; ring } 1 fun ψ => by
    change ‖(wop_mem h ψ).toLp‖ ≤ 1 * ‖ψ‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top ψ) ?_
    rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ) h.mp]
    refine eLpNorm_mono (wop_mem h ψ).aestronglyMeasurable fun p => ?_
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (h.le p)
  else 0

variable {m m' : P → ℂ} {g g' : P → P}

lemma wop_ae (h : Ok m g) (ψ : OneP) : wop m g ψ =ᵐ[cone] fun p => m p * ψ (g p) := by
  have : wop m g ψ = (wop_mem h ψ).toLp := by unfold wop; rw [dite_eq_left h]; rfl
  rw [this]; exact MemLp.coeFn_toLp _

lemma wop_le (h : Ok m g) (ψ : OneP) : ‖wop m g ψ‖ ≤ ‖ψ‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top ψ) ?_
  rw [eLpNorm_congr_ae (wop_ae h ψ), ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ) h.mp]
  refine eLpNorm_mono (wop_mem h ψ).aestronglyMeasurable fun p => ?_
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (h.le p)

lemma Ok.mul (h : Ok m g) (h' : Ok m' g') : Ok (fun p => m p * m' (g p)) (g' ∘ g) where
  mm := h.mm.mul (h'.mm.comp h.mp.measurable)
  le p := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h.le p)).trans (h'.le _)
  mp := h'.mp.comp h.mp

lemma wop_mul (h : Ok m g) (h' : Ok m' g') : wop m g * wop m' g' = wop (fun p => m p * m' (g p)) (g' ∘ g) := by
  ext1 ψ
  refine Lp.ext ?_
  change wop m g (wop m' g' ψ) =ᵐ[cone] _
  filter_upwards [wop_ae h (wop m' g' ψ), wop_ae (h.mul h') ψ, h.mp.quasiMeasurePreserving.ae (wop_ae h' ψ)] with p a b c
  rw [a, b, c]; simp only [Function.comp]; ring

lemma ip_eq (χ ψ : OneP) : inner ℂ χ ψ = ∫ p, conj (χ p) * ψ p ∂cone := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [RCLike.inner_apply]; exact mul_comm _ _

lemma ip_int (χ ψ : OneP) : Integrable (fun p => conj (χ p) * ψ p) cone :=
  (L2.integrable_inner (𝕜 := ℂ) χ ψ).congr (ae_of_all _ fun p => by simp only [RCLike.inner_apply]; exact mul_comm _ _)

lemma wop_iso (h : Ok m g) (u : ∀ p, ‖m p‖ = 1) (χ ψ : OneP) : inner ℂ (wop m g χ) (wop m g ψ) = inner ℂ χ ψ := by
  have a : inner ℂ (wop m g χ) (wop m g ψ) = ∫ p, conj (χ (g p)) * ψ (g p) ∂cone := by
    rw [ip_eq]
    refine integral_congr_ae ?_
    filter_upwards [wop_ae h χ, wop_ae h ψ] with p a b
    have : conj (m p) * m p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, u]; simp
    rw [a, b, map_mul]
    linear_combination (conj (χ (g p)) * ψ (g p)) * this
  have b := (ip_int χ ψ).1
  have e := integral_map h.mp.aemeasurable (f := fun p => conj (χ p) * ψ p) (by rw [h.mp.map_eq]; exact b)
  rw [h.mp.map_eq] at e
  rw [a, ip_eq, e]

/-! ### The vectors of the test functions -/

/-- The normalisation. -/
noncomputable def c0 : ℝ := (√(2 * Real.pi * N0))⁻¹

lemma c0_pos : 0 < c0 := by
  have := Real.pi_pos
  have n : 0 < N0 := box_int_pos
  unfold c0; positivity

lemma c0_sq : c0 * c0 * (2 * Real.pi * N0) = 1 := by
  have := Real.pi_pos
  have n : 0 < N0 := box_int_pos
  have h : √(2 * Real.pi * N0) * √(2 * Real.pi * N0) = 2 * Real.pi * N0 := Real.mul_self_sqrt (by positivity)
  have q : 0 < √(2 * Real.pi * N0) := Real.sqrt_pos.2 (by positivity)
  unfold c0
  rw [← mul_inv, h, inv_mul_cancel₀ (by positivity)]

open Classical in
/-- The one-particle vector of `f`. -/
noncomputable def nk (f : Test) : OneP := if h : PosTime f then (c0 : ℂ) • (kk_mem h).toLp (kk f) else 0

lemma nk_ae {f : Test} (h : PosTime f) : nk f =ᵐ[cone] fun p => (c0 : ℂ) * kk f p := by
  unfold nk; rw [dite_eq_left h]
  filter_upwards [Lp.coeFn_smul (c0 : ℂ) ((kk_mem h).toLp (kk f)), (kk_mem h).coeFn_toLp] with p a b
  rw [a, Pi.smul_apply, b, smul_eq_mul]

theorem nk_inner {f g : Test} (hf : PosTime f) (hg : PosTime g) : inner ℂ (nk f) (nk g) = (freeCov (timeRefl f) g : ℂ) := by
  rw [ip_eq]
  have : ∫ p, conj (nk f p) * nk g p ∂cone = ∫ p, ((c0 * c0 : ℝ) : ℂ) * (conj (kk f p) * kk g p) ∂cone := by
    refine integral_congr_ae ?_
    filter_upwards [nk_ae hf, nk_ae hg] with p a b
    rw [a, b, map_mul, Complex.conj_ofReal]; push_cast; ring
  rw [this, integral_const_mul, kk_inner hf hg, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, c0_sq, one_mul]

/-! ### Density -/

/-- An integrable function whose Fourier transform vanishes is zero. -/
lemma fourier_inj {h : P → ℂ} (hi : Integrable h) (z : ∀ w : P, ∫ p, Complex.exp (Complex.I * ⟪w, p⟫) * h p = 0) : ∀ᵐ p : P, h p = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable fun φ φc φs => ?_
  have cs : HasCompactSupport fun p => (φ p : ℂ) := φs.comp_left Complex.ofReal_zero
  let Φ : SchwartzMap P ℂ := cs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp φc)
  let χ : SchwartzMap P ℂ := FourierTransform.fourierInv Φ
  have e : FourierTransform.fourier χ = Φ := FourierTransform.fourier_fourierInv_eq Φ
  have k := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure P)) (ν := (volume : Measure P)) (L := innerₗ P) (f := fun p => χ p) (g := h) Real.continuous_fourierChar (by exact continuous_inner) χ.integrable hi
  have a : ∀ p, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ P) (fun p => χ p) p = φ p := fun p => by
    have := congrArg (fun F : SchwartzMap P ℂ => F p) e
    simp only [SchwartzMap.fourier_coe] at this
    exact this
  have b : ∀ p, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ P).flip h p = 0 := fun p => by
    rw [← z (-(2 * Real.pi) • p)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [LinearMap.flip_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    rw [real_inner_smul_left]
    simp only [innerₗ_apply_apply]
    push_cast; ring
  simp only [a, b, smul_zero, integral_zero] at k
  exact k

/-- The first unit vector. -/
noncomputable def e0 : Fin 4 → ℝ := timeVec 1

/-- A small bump at `e0`. -/
noncomputable def bp (n : ℕ) : Test := ⟨⟨fun y => max 0 (1 / ((n : ℝ) + 2) - ‖y - e0‖), by fun_prop⟩, by
  refine HasCompactSupport.intro (isCompact_closedBall e0 1) fun y hy => ?_
  have h1 : 1 < ‖y - e0‖ := by simpa [dist_eq_norm] using hy
  have h2 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact max_eq_left (by linarith)⟩

lemma bp_app (n : ℕ) (y) : bp n y = max 0 (1 / ((n : ℝ) + 2) - ‖y - e0‖) := rfl

lemma bp_near {n : ℕ} {y} (h : bp n y ≠ 0) : ‖y - e0‖ < 1 / ((n : ℝ) + 2) := by
  by_contra k; exact h (by rw [bp_app]; exact max_eq_left (by linarith [not_lt.1 k]))

lemma bp_pos (n : ℕ) : PosTime (bp n) := fun y h => by
  have a := bp_near h
  have b : |y 0 - 1| ≤ ‖y - e0‖ := by have := norm_le_pi_norm (y - e0) 0; simpa [e0, timeVec] using this
  have c : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith [(abs_lt.1 (b.trans_lt (a.trans_le c))).1]

lemma bp_ne (p : P) : ∃ n, kk (bp n) p ≠ 0 := by
  have c := pw_c1 p
  have l : 0 < (pw e0 p).re := by rw [e0, pw_time, Complex.ofReal_re]; exact Real.exp_pos _
  obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.1 (((Complex.continuous_re.comp c).tendsto e0).eventually (lt_mem_nhds l))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ε0
  refine ⟨n, fun k => ?_⟩
  have fc : Continuous fun y => bp n y := (bp n).continuous
  have cc : Continuous fun y => (bp n y : ℂ) * pw y p := (Complex.continuous_ofReal.comp fc).mul c
  have cs : HasCompactSupport fun y => (bp n y : ℂ) * pw y p := ((bp n).hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right
  have re : (kk (bp n) p).re = ∫ y, bp n y * (pw y p).re := by
    have := integral_re (cc.integrable_of_hasCompactSupport (μ := volume) cs)
    unfold kk
    refine (this.symm).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    exact Complex.re_ofReal_mul _ _
  have near : ∀ y, bp n y ≠ 0 → 0 < (pw y p).re := fun y hy => h (by
    rw [dist_eq_norm]
    refine (bp_near hy).trans (lt_of_le_of_lt ?_ hn)
    exact one_div_le_one_div_of_le (by positivity) (by linarith))
  have pos : 0 < ∫ y, bp n y * (pw y p).re := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := e0) (fc.mul (Complex.continuous_re.comp c)) (bp n).hasCompactSupport.mul_right (fun y => ?_) ?_
    · by_cases hy : bp n y = 0
      · simp [hy]
      · exact mul_nonneg (le_max_left _ _) (near y hy).le
    · refine mul_ne_zero ?_ l.ne'
      rw [bp_app, sub_self, norm_zero, sub_zero, max_eq_right (by positivity)]; positivity
  rw [← re, k] at pos
  exact lt_irrefl _ pos

lemma cone_ac : (volume : Measure P) ≪ cone := by
  refine withDensity_absolutelyContinuous' cone_dens.aemeasurable ?_
  filter_upwards [ae_ne0] with p hp
  have := norm_pos_iff.2 hp
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- Position vectors at time zero. -/
noncomputable def emb (w : P) : Fin 4 → ℝ := ![0, w 0, w 1, w 2]

lemma sp_emb (w : P) : sp (emb w) = w := by ext i; fin_cases i <;> simp [sp, emb]

lemma pw_emb (w : P) (p : P) : conj (pw (emb w) p) = Complex.exp (Complex.I * ⟪w, p⟫) := by
  rw [pw, sp_emb, ← Complex.exp_conj]; congr 1; simp [emb]

/-- **The vectors `nk f` span a dense subspace.** -/
theorem nk_dense : Dense (Submodule.span ℂ (nk '' {f | PosTime f}) : Set OneP) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  have o : ∀ f, PosTime f → ∫ p, conj (kk f p) * ψ p ∂cone = 0 := fun f hf => by
    have a := (Submodule.mem_orthogonal _ _).1 hψ (nk f) (Submodule.subset_span ⟨f, hf, rfl⟩)
    rw [ip_eq] at a
    have b : ∫ p, conj (nk f p) * ψ p ∂cone = ∫ p, (c0 : ℂ) * (conj (kk f p) * ψ p) ∂cone := by
      refine integral_congr_ae ?_
      filter_upwards [nk_ae hf] with p hp
      rw [hp, map_mul, Complex.conj_ofReal, mul_assoc]
    rw [b, integral_const_mul] at a
    exact (mul_eq_zero.1 a).resolve_left (by exact_mod_cast c0_pos.ne')
  have z : ∀ n, ∀ᵐ p : P, conj (kk (bp n) p) * ψ p = 0 := fun n => by
    have hf := bp_pos n
    have I : Integrable (fun p => conj (kk (bp n) p) * ψ p) cone := ((Lp.memLp ψ).integrable_mul (kk_mem hf).star).congr (ae_of_all _ fun p => mul_comm _ _)
    have fin : ∀ᵐ p : P, ENNReal.ofReal (1 / (2 * ‖p‖)) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have J := (integrable_withDensity_iff_integrable_smul₀' cone_dens.aemeasurable fin).1 I
    have K := fourier_inj J fun w => by
      have a := o (shift (emb w) (bp n)) (pos_shift (by simp [emb]) hf)
      unfold cone at a
      rw [integral_withDensity_eq_integral_toReal_smul cone_dens fin] at a
      rw [← a]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [kk_shift, map_mul, pw_emb, Complex.real_smul]
      exact (mul_left_comm _ _ _).trans (congrArg _ (mul_assoc _ _ _).symm)
    filter_upwards [K, ae_ne0] with p hp h0
    refine (smul_eq_zero.1 hp).resolve_left ?_
    have := norm_pos_iff.2 h0
    rw [ENNReal.toReal_ofReal (by positivity)]; positivity
  refine Lp.ext ?_
  have : ∀ᵐ p : P, ψ p = 0 := by
    filter_upwards [ae_all_iff.2 z] with p hp
    obtain ⟨n, hn⟩ := bp_ne p
    exact (mul_eq_zero.1 (hp n)).resolve_left ((map_ne_zero _).2 hn)
  have : ∀ᵐ p ∂cone, ψ p = 0 := (withDensity_absolutelyContinuous _ _).ae_le this
  filter_upwards [this, Lp.coeFn_zero ℂ 2 cone] with p a b
  rw [a, b]; rfl

end DSTriviality.Mink
