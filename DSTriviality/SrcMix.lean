module

public import DSTriviality.SrcCum

/-!
# Adding a multiple of `X²` is averaging over a uniform source

`X = ∑ w_x φ_x`.  The state with couplings `M + δ w wᵀ` is the average, over a random number `s`, of the states with couplings `M` in the source `s w` (`mix`).
The law of `s` is symmetric (`mixL_neg`).  Further: evenness of the states, and the mean `m(s)` and variance `V(s)` of `X` in the source `s w`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {ρ : Measure ℝ} (hρ : Law ρ)
include hρ

/-! ### Reflection of the field -/

lemma free_neg (f : (ι → ℝ) → ℂ) : ∫ φ, f (-φ) ∂free ι ρ = ∫ φ, f φ ∂free ι ρ := by
  have := hρ.fin
  have mp : MeasurePreserving (fun φ : ι → ℝ => -φ) (free ι ρ) (free ι ρ) := measurePreserving_pi (fun _ => ρ) (fun _ => ρ) fun _ => hρ.even
  exact mp.integral_comp (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding f

omit hρ in
lemma pair_neg (M : Matrix ι ι ℝ) (φ : ι → ℝ) : PhiFour.pair M (-φ) = PhiFour.pair M φ := by
  unfold PhiFour.pair; congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Pi.neg_apply]; ring

omit hρ in
lemma cl_neg (h : ι → ℂ) (φ : ι → ℝ) : cl h (-φ) = cl (-h) φ := by
  unfold cl; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.neg_apply]; push_cast; ring

omit hρ in
lemma lin_neg (h φ : ι → ℝ) : lin h (-φ) = lin (-h) φ := by
  unfold lin; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.neg_apply]; ring

lemma Zc0_neg (M : Matrix ι ι ℝ) (h : ι → ℂ) : Zc (st ρ M 0) (-h) = Zc (st ρ M 0) h := by
  unfold Zc st
  rw [integral_tilted, integral_tilted, ← free_neg hρ]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [pair_neg, cl_neg, neg_neg, lin_neg, neg_zero]

lemma Zc_neg (M : Matrix ι ι ℝ) (H : ι → ℝ) (h : ι → ℂ) : Zc (st ρ M (-H)) h = Zc (st ρ M H) (-h) := by
  have e1 : (fun x => (((-H) x : ℝ) : ℂ)) + h = -((fun x => (H x : ℂ)) + -h) := by ext x; simp [add_comm]
  have e2 : (fun x => (((-H) x : ℝ) : ℂ)) = -(fun x => (H x : ℂ)) := by ext x; simp
  rw [Zc_shift hρ M (-H) h, Zc_shift hρ M H (-h), e1, e2, Zc0_neg hρ, Zc0_neg hρ]

lemma cu_neg (M : Matrix ι ι ℝ) (H : ι → ℝ) (k : ι → ℂ) (n : ℕ) : cu (st ρ M (-H)) k n = cu (st ρ M H) (-k) n := by
  unfold cu
  have : (fun z : ℂ => Zc (st ρ M (-H)) (z • k)) = fun z : ℂ => Zc (st ρ M H) (z • -k) := by
    ext z; rw [Zc_neg hρ, smul_neg]
  rw [this]

/-! ### The partition function, mean and variance along a uniform source -/

omit hρ in
/-- The partition function in the source `s w`. -/
noncomputable def zs (ρ : Measure ℝ) (M : Matrix ι ι ℝ) (w : ι → ℝ) (s : ℝ) : ℝ := ∫ φ, exp (PhiFour.pair M φ + lin (s • w) φ) ∂free ι ρ

omit hρ in
/-- The mean of `X` in the source `s w`. -/
noncomputable def mX (ρ : Measure ℝ) (M : Matrix ι ι ℝ) (w : ι → ℝ) (s : ℝ) : ℝ := ∫ φ, lin w φ ∂st ρ M (s • w)

omit hρ in
/-- The variance of `X` in the source `s w`. -/
noncomputable def vX (ρ : Measure ℝ) (M : Matrix ι ι ℝ) (w : ι → ℝ) (s : ℝ) : ℝ := vr (st ρ M (s • w)) w

lemma zs_pos (M : Matrix ι ι ℝ) (w : ι → ℝ) (s : ℝ) : 0 < zs ρ M w s := zz_pos hρ M _

lemma zs_neg (M : Matrix ι ι ℝ) (w : ι → ℝ) (s : ℝ) : zs ρ M w (-s) = zs ρ M w s := by
  have := free_neg hρ (ι := ι) fun φ => ((exp (PhiFour.pair M φ + lin (s • w) φ) : ℝ) : ℂ)
  rw [integral_complex_ofReal, integral_complex_ofReal] at this
  have := Complex.ofReal_injective this
  unfold zs
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only; rw [pair_neg, lin_neg, neg_smul]

lemma zs_deriv (M : Matrix ι ι ℝ) (w : ι → ℝ) (s : ℝ) : HasDerivAt (fun s => log (zs ρ M w s)) (mX ρ M w s) s := by
  have b := num_deriv hρ M 0 w (Tm.const 1) s
  simp only [one_mul, zero_add] at b
  refine (b.log (zs_pos hρ M w s).ne').congr_deriv ?_
  unfold mX; rw [st_val]

lemma zs_cont (M : Matrix ι ι ℝ) (w : ι → ℝ) : Continuous (zs ρ M w) := by
  have b := num_deriv hρ M 0 w (Tm.const 1)
  simp only [one_mul, zero_add] at b
  exact continuous_iff_continuousAt.2 fun s => (b s).continuousAt

lemma mX_deriv (M : Matrix ι ι ℝ) (w : ι → ℝ) (s : ℝ) : HasDerivAt (mX ρ M w) (vX ρ M w s) s := by
  have := mean_deriv hρ M 0 w s
  simp only [zero_add] at this
  exact this

lemma mX_zero (M : Matrix ι ι ℝ) (w : ι → ℝ) : mX ρ M w 0 = 0 := by
  have a := zs_deriv hρ M w 0
  have b : HasDerivAt (fun s => log (zs ρ M w s)) (-mX ρ M w 0) 0 := by
    have c : HasDerivAt (fun s => log (zs ρ M w s)) (mX ρ M w 0) (-(0:ℝ)) := by rw [neg_zero]; exact a
    have := c.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
    have e : (fun s => log (zs ρ M w s)) ∘ Neg.neg = fun s => log (zs ρ M w s) := by ext s; simp only [Function.comp, zs_neg hρ]
    rw [e] at this
    simpa using this
  have := a.unique b
  linarith

lemma vX_cont (M : Matrix ι ι ℝ) (w : ι → ℝ) : Continuous (vX ρ M w) := by
  unfold vX vr
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => Continuous.mul continuous_const ?_
  have := cv_deriv hρ M 0 w x y
  simp only [zero_add] at this
  exact continuous_iff_continuousAt.2 fun s => (this s).continuousAt

section ferro
variable (h4 : Four ρ) {M : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) {w : ι → ℝ} (w0 : ∀ x, 0 ≤ w x)
include h4 h0

/-- Variances decrease when the source increases and the observable decreases. -/
lemma vr_mono {H H' k k' : ι → ℝ} (n0 : ∀ x, 0 ≤ H x) (hH : ∀ x, H x ≤ H' x) (k0 : ∀ x, 0 ≤ k x) (hk : ∀ x, k x ≤ k' x) : vr (st ρ M H') k ≤ vr (st ρ M H) k' := by
  unfold vr
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  exact mul_le_mul (mul_le_mul (hk x) (hk y) (k0 y) ((k0 x).trans (hk x))) (ghs_cov hρ h4 h0 n0 hH x y) (cv_nonneg hρ h0 (fun x => (n0 x).trans (hH x)) x y)
    (mul_nonneg ((k0 x).trans (hk x)) ((k0 y).trans (hk y)))

omit h4 in
lemma vr_nonneg {H k : ι → ℝ} (n0 : ∀ x, 0 ≤ H x) (k0 : ∀ x, 0 ≤ k x) : 0 ≤ vr (st ρ M H) k :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (k0 x) (k0 y)) (cv_nonneg hρ h0 n0 x y)

include w0
lemma vX_anti {s t : ℝ} (s0 : 0 ≤ s) (st' : s ≤ t) : vX ρ M w t ≤ vX ρ M w s :=
  vr_mono hρ h4 h0 (fun x => mul_nonneg s0 (w0 x)) (fun x => mul_le_mul_of_nonneg_right st' (w0 x)) w0 fun _ => le_rfl

omit h4 in
lemma vX_nonneg {s : ℝ} (s0 : 0 ≤ s) : 0 ≤ vX ρ M w s := vr_nonneg hρ h0 (fun x => mul_nonneg s0 (w0 x)) w0

lemma mX_concave : ConcaveOn ℝ (Set.Ici 0) (mX ρ M w) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (fun s _ => (mX_deriv hρ M w s).continuousAt.continuousWithinAt) (fun s _ => (mX_deriv hρ M w s).differentiableAt.differentiableWithinAt) ?_
  intro s hs t _ hst
  rw [interior_Ici] at hs
  rw [(mX_deriv hρ M w s).deriv, (mX_deriv hρ M w t).deriv]
  exact vX_anti hρ h4 h0 w0 (le_of_lt hs) hst

lemma mX_ge {s k : ℝ} (s0 : 0 ≤ s) (k0 : 0 < k) (sk : s ≤ k) : s / k * mX ρ M w k ≤ mX ρ M w s := by
  have c := (mX_concave hρ h4 h0 w0).2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 k0.le) (show 0 ≤ 1 - s / k by rw [sub_nonneg, div_le_one k0]; exact sk) (show 0 ≤ s / k by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mX_zero hρ, div_mul_cancel₀ _ k0.ne'] at c
  exact c

omit h4 in
lemma mX_mono {s t : ℝ} (s0 : 0 ≤ s) (hst : s ≤ t) : mX ρ M w s ≤ mX ρ M w t := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (mX_deriv hρ M w s).continuousAt.continuousWithinAt) (fun s _ => (mX_deriv hρ M w s).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_) (Set.mem_Ici.2 s0) (Set.mem_Ici.2 (s0.trans hst)) hst
  rw [interior_Ici] at hs
  rw [(mX_deriv hρ M w s).deriv]
  exact vX_nonneg hρ h0 w0 (le_of_lt hs)

lemma mX_ge_vX {s : ℝ} (s0 : 0 < s) : s * vX ρ M w s ≤ mX ρ M w s := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (mX ρ M w) (vX ρ M w) s0 (fun s _ => (mX_deriv hρ M w s).continuousAt.continuousWithinAt) fun s _ => mX_deriv hρ M w s
  rw [mX_zero hρ, sub_zero, sub_zero, eq_div_iff s0.ne'] at e
  have := vX_anti hρ h4 h0 w0 hc.1.le hc.2.le
  nlinarith

end ferro

/-! ### The mixture -/

omit hρ in
/-- The added coupling. -/
lemma pair_add_sq (M : Matrix ι ι ℝ) (w : ι → ℝ) (δ : ℝ) (φ : ι → ℝ) : PhiFour.pair (M + δ • Matrix.of fun x y => w x * w y) φ = PhiFour.pair M φ + δ / 2 * lin w φ ^ 2 := by
  have : lin w φ ^ 2 = ∑ x, ∑ y, w x * w y * φ x * φ y := by
    rw [sq]; unfold lin; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e : ∑ x, ∑ y, (M + δ • Matrix.of fun x y => w x * w y) x y * φ x * φ y = ∑ x, ∑ y, M x y * φ x * φ y + δ * ∑ x, ∑ y, w x * w y * φ x * φ y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring
  rw [this]
  unfold PhiFour.pair
  rw [e]; ring

omit hρ in
lemma gauss_sq {δ : ℝ} (d0 : 0 < δ) (X : ℝ) (s : ℝ) : exp (-(1 / (2 * δ)) * s ^ 2) * exp (s * X) = exp (δ / 2 * X ^ 2) * exp (-(1 / (2 * δ)) * (s - δ * X) ^ 2) := by
  rw [← exp_add, ← exp_add]; congr 1; field_simp; ring

omit hρ in
lemma gauss_int {δ : ℝ} (d0 : 0 < δ) (X : ℝ) : Integrable fun s : ℝ => exp (-(1 / (2 * δ)) * s ^ 2) * exp (s * X) := by
  simp only [gauss_sq d0]
  exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * δ))).comp_sub_right (δ * X)).const_mul _

omit hρ in
/-- The normalisation. -/
noncomputable def gc (δ : ℝ) : ℝ := ∫ s : ℝ, exp (-(1 / (2 * δ)) * s ^ 2)

omit hρ in
lemma gc_pos {δ : ℝ} (d0 : 0 < δ) : 0 < gc δ := integral_exp_pos (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * δ)))

omit hρ in
lemma gauss_val {δ : ℝ} (d0 : 0 < δ) (X : ℝ) : ∫ s : ℝ, exp (-(1 / (2 * δ)) * s ^ 2) * exp (s * X) = gc δ * exp (δ / 2 * X ^ 2) := by
  simp only [gauss_sq d0]
  have h : ∫ s : ℝ, exp (-(1 / (2 * δ)) * (s - δ * X) ^ 2) = gc δ := integral_sub_right_eq_self (fun s : ℝ => exp (-(1 / (2 * δ)) * s ^ 2)) (δ * X)
  rw [integral_const_mul, h, mul_comm]

omit hρ in
/-- The density of the random source, not normalised. -/
noncomputable def dn (ρ : Measure ℝ) (M : Matrix ι ι ℝ) (w : ι → ℝ) (δ s : ℝ) : ℝ := exp (-(1 / (2 * δ)) * s ^ 2) * zs ρ M w s

lemma dn_pos (M : Matrix ι ι ℝ) (w : ι → ℝ) (δ s : ℝ) : 0 < dn ρ M w δ s := mul_pos (exp_pos _) (zs_pos hρ M w s)

lemma dn_cont (M : Matrix ι ι ℝ) (w : ι → ℝ) (δ : ℝ) : Continuous (dn ρ M w δ) := (by fun_prop : Continuous fun s : ℝ => exp (-(1 / (2 * δ)) * s ^ 2)).mul (zs_cont hρ M w)

lemma dn_neg (M : Matrix ι ι ℝ) (w : ι → ℝ) (δ s : ℝ) : dn ρ M w δ (-s) = dn ρ M w δ s := by unfold dn; rw [zs_neg hρ, neg_sq]

/-- Fubini's theorem for the source and the field. -/
lemma mix_raw (M : Matrix ι ι ℝ) (w : ι → ℝ) {δ : ℝ} (d0 : 0 < δ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) :
    Integrable (fun s : ℝ => exp (-(1 / (2 * δ)) * s ^ 2) * ∫ φ, f φ * exp (PhiFour.pair M φ + lin (s • w) φ) ∂free ι ρ) ∧
    ∫ s : ℝ, exp (-(1 / (2 * δ)) * s ^ 2) * ∫ φ, f φ * exp (PhiFour.pair M φ + lin (s • w) φ) ∂free ι ρ
      = gc δ * ∫ φ, f φ * exp (PhiFour.pair (M + δ • Matrix.of fun x y => w x * w y) φ + lin 0 φ) ∂free ι ρ := by
  have := hρ.fin
  set P : Matrix ι ι ℝ := M + δ • Matrix.of fun x y => w x * w y
  set F : (ι → ℝ) × ℝ → ℝ := fun p => f p.1 * exp (PhiFour.pair M p.1) * (exp (-(1 / (2 * δ)) * p.2 ^ 2) * exp (p.2 * lin w p.1)) with hF
  have l0 : ∀ φ : ι → ℝ, lin 0 φ = 0 := fun φ => by unfold lin; simp
  have Fm : Measurable F := by
    have a1 : Measurable fun p : (ι → ℝ) × ℝ => f p.1 := hf.1.comp measurable_fst
    have a2 : Measurable fun p : (ι → ℝ) × ℝ => PhiFour.pair M p.1 := (measurable_pair M).comp measurable_fst
    have a3 : Measurable fun p : (ι → ℝ) × ℝ => lin w p.1 := (lin_meas w).comp measurable_fst
    exact (a1.mul a2.exp).mul ((by fun_prop : Measurable fun p : (ι → ℝ) × ℝ => exp (-(1 / (2 * δ)) * p.2 ^ 2)).mul (measurable_snd.mul a3).exp)
  have Fi : Integrable F ((free ι ρ).prod volume) := by
    refine (integrable_prod_iff Fm.aestronglyMeasurable).2 ⟨ae_of_all _ fun φ => ?_, ?_⟩
    · have := (gauss_int d0 (lin w φ)).const_mul (f φ * exp (PhiFour.pair M φ))
      simp only [hF]
      exact this
    have e : ∀ φ : ι → ℝ, ∫ s, ‖F (φ, s)‖ = gc δ * (|f φ| * exp (PhiFour.pair P φ + lin 0 φ)) := fun φ => by
      have : ∀ s, ‖F (φ, s)‖ = |f φ| * exp (PhiFour.pair M φ) * (exp (-(1 / (2 * δ)) * s ^ 2) * exp (s * lin w φ)) := fun s => by
        simp only [hF, Real.norm_eq_abs, abs_mul, abs_exp]
      simp only [this]
      rw [integral_const_mul, gauss_val d0, pair_add_sq, l0, add_zero, exp_add]; ring
    simp only [e]
    exact (Tm.int (nsq_int hρ) (hf.abs.mul (tm_exp_lin P 0))).const_mul _
  have e1 : ∀ s : ℝ, ∫ φ, F (φ, s) ∂free ι ρ = exp (-(1 / (2 * δ)) * s ^ 2) * ∫ φ, f φ * exp (PhiFour.pair M φ + lin (s • w) φ) ∂free ι ρ := fun s => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [hF]; rw [lin_smul, exp_add]; ring
  constructor
  · have := Fi.integral_prod_right
    simpa only [e1] using this
  · simp only [← e1]
    rw [← integral_integral_swap (f := fun φ s => F (φ, s)) Fi, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [hF]
    rw [integral_const_mul, gauss_val d0, pair_add_sq, l0, add_zero, exp_add]; ring

lemma dn_int (M : Matrix ι ι ℝ) (w : ι → ℝ) {δ : ℝ} (d0 : 0 < δ) : Integrable (dn ρ M w δ) := by
  have := (mix_raw hρ M w d0 (Tm.const 1)).1
  simp only [one_mul] at this
  exact this

omit hρ in
/-- The law of the random source. -/
noncomputable def mixL (ρ : Measure ℝ) (M : Matrix ι ι ℝ) (w : ι → ℝ) (δ : ℝ) : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (dn ρ M w δ s / ∫ t, dn ρ M w δ t)

lemma dn_tot (M : Matrix ι ι ℝ) (w : ι → ℝ) {δ : ℝ} (d0 : 0 < δ) : 0 < ∫ t, dn ρ M w δ t :=
  integral_pos_of_integrable_nonneg_ne_zero (dn_cont hρ M w δ) (dn_int hρ M w d0) (fun s => (dn_pos hρ M w δ s).le) (dn_pos hρ M w δ 0).ne'

lemma mixL_int (M : Matrix ι ι ℝ) (w : ι → ℝ) {δ : ℝ} (d0 : 0 < δ) (g : ℝ → ℝ) : ∫ s, g s ∂mixL ρ M w δ = (∫ s, g s * dn ρ M w δ s) / ∫ t, dn ρ M w δ t := by
  unfold mixL
  rw [integral_withDensity_eq_integral_toReal_smul ((dn_cont hρ M w δ).measurable.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [ENNReal.toReal_ofReal (div_nonneg (dn_pos hρ M w δ s).le (dn_tot hρ M w d0).le), smul_eq_mul]; ring

lemma mixL_prob (M : Matrix ι ι ℝ) (w : ι → ℝ) {δ : ℝ} (d0 : 0 < δ) : IsProbabilityMeasure (mixL ρ M w δ) := by
  refine ⟨?_⟩
  unfold mixL
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ((dn_int hρ M w d0).div_const _)
    (ae_of_all _ fun s => div_nonneg (dn_pos hρ M w δ s).le (dn_tot hρ M w d0).le), integral_div, div_self (dn_tot hρ M w d0).ne', ENNReal.ofReal_one]

/-- The law of the source is symmetric. -/
lemma mixL_neg (M : Matrix ι ι ℝ) (w : ι → ℝ) (δ : ℝ) : MeasurePreserving (fun s : ℝ => -s) (mixL ρ M w δ) (mixL ρ M w δ) := by
  refine ⟨measurable_neg, ?_⟩
  have m : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg _
  unfold mixL
  ext A hA
  rw [Measure.map_apply measurable_neg hA, withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA]
  have := m.setLIntegral_comp_preimage hA (f := fun s : ℝ => ENNReal.ofReal (dn ρ M w δ s / ∫ t, dn ρ M w δ t)) ((dn_cont hρ M w δ).measurable.div_const _).ennreal_ofReal
  simpa only [dn_neg hρ] using this

/-- **The state with `(δ/2) X²` added is an average of states in uniform sources.** -/
theorem mix (M : Matrix ι ι ℝ) (w : ι → ℝ) {δ : ℝ} (d0 : 0 < δ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) :
    ∫ φ, f φ ∂st ρ (M + δ • Matrix.of fun x y => w x * w y) 0 = ∫ s, (∫ φ, f φ ∂st ρ M (s • w)) ∂mixL ρ M w δ := by
  rw [mixL_int hρ M w d0]
  have a := (mix_raw hρ M w d0 hf).2
  have b := (mix_raw hρ M w d0 (Tm.const 1)).2
  simp only [one_mul] at b
  have c : ∀ s, (∫ φ, f φ ∂st ρ M (s • w)) * dn ρ M w δ s = exp (-(1 / (2 * δ)) * s ^ 2) * ∫ φ, f φ * exp (PhiFour.pair M φ + lin (s • w) φ) ∂free ι ρ := fun s => by
    have z := (zs_pos hρ M w s).ne'
    rw [st_val]; unfold dn; unfold zs at z ⊢; field_simp
  simp only [c]
  rw [a, show ∫ t, dn ρ M w δ t = _ from b, st_val, mul_div_mul_left _ _ (gc_pos d0).ne']

/-- A tail bound. -/
lemma mixL_tail (M : Matrix ι ι ℝ) (w : ι → ℝ) {δ : ℝ} (d0 : 0 < δ) {a q : ℝ} (a0 : 0 ≤ a) (q0 : 0 ≤ q) (hq : ∀ s ∈ Set.Icc 0 a, dn ρ M w δ s ≤ q * dn ρ M w δ (s + a)) :
    (mixL ρ M w δ).real {s | |s| ≤ a} ≤ q := by
  set d := dn ρ M w δ with hd
  have dc : Continuous d := dn_cont hρ M w δ
  have di : Integrable d := dn_int hρ M w d0
  have T := dn_tot hρ M w d0
  have ii : ∀ a b, IntervalIntegrable d volume a b := fun a b => dc.intervalIntegrable a b
  have S : {s : ℝ | |s| ≤ a} = Set.Icc (-a) a := by ext s; simp [abs_le]
  have ms : MeasurableSet {s : ℝ | |s| ≤ a} := by rw [S]; exact measurableSet_Icc
  have e : (mixL ρ M w δ).real {s | |s| ≤ a} = (∫ s in (-a)..a, d s) / ∫ t, d t := by
    have h1 := mixL_int hρ M w d0 ({s : ℝ | |s| ≤ a}.indicator fun _ => 1)
    rw [integral_indicator_const _ ms, smul_eq_mul, mul_one] at h1
    rw [h1, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, ← S, ← integral_indicator ms]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases h : s ∈ {s : ℝ | |s| ≤ a}
    · simp only [Set.indicator_of_mem h, one_mul]; rfl
    · simp only [Set.indicator_of_notMem h, zero_mul]
  have ev : ∀ u v : ℝ, ∫ s in u..v, d s = ∫ s in (-v)..(-u), d s := fun u v => by
    rw [← intervalIntegral.integral_comp_neg]
    simp only [hd, dn_neg hρ]
  have h1 : ∫ s in (0:ℝ)..a, d s ≤ q * ∫ s in a..(2 * a), d s := by
    have : ∫ s in a..(2 * a), d s = ∫ s in (0:ℝ)..a, d (s + a) := by
      rw [intervalIntegral.integral_comp_add_right d a]; congr 1 <;> ring
    rw [this, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on a0 (ii _ _) ((dc.comp (by fun_prop : Continuous fun s : ℝ => s + a)).const_mul q |>.intervalIntegrable _ _) hq
  have h2 := ev 0 a
  rw [neg_zero] at h2
  have h3 := ev a (2 * a)
  have h4 := intervalIntegral.integral_add_adjacent_intervals (ii (-a) 0) (ii 0 a)
  have h5 := intervalIntegral.integral_add_adjacent_intervals (ii (-(2 * a)) (-a)) (ii (-a) a)
  have h6 := intervalIntegral.integral_add_adjacent_intervals (ii (-(2 * a)) a) (ii a (2 * a))
  have h7 : ∫ s in (-(2 * a))..(2 * a), d s ≤ ∫ t, d t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral di (ae_of_all _ fun s => (dn_pos hρ M w δ s).le)
  have h8 : 0 ≤ ∫ s in (-a)..a, d s := intervalIntegral.integral_nonneg (by linarith) fun s _ => (dn_pos hρ M w δ s).le
  rw [e, div_le_iff₀ T]
  nlinarith

end DSTriviality.Src
