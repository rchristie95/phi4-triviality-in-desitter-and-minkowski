import DSTriviality.QuarticTilt

/-!
# The limit law of `Y` (claim B of Theorem 6)

`quartic_limit`: let `a n` be offsets with `⟨Y²⟩ → T`.  Then the law of `Y` converges to `∝ exp(-V y⁴/4 - c y²/2)`, where `c` is the number for
which this law has second moment `T`.  If the offset is lowered by `θ √λ`, then `c` is replaced by `c + θ V`.  The convergence holds for all
continuous observables of exponential growth, so in particular for all moments.
-/

open MeasureTheory Filter Topology Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Propagator QuarticLaw

universe u

/-! ### The quartic laws -/

/-- Expectation under the density `∝ exp(-V y⁴/4 - c y²/2)`. -/
noncomputable def qav (V c : ℝ) (f : ℝ → ℝ) : ℝ := (∫ y, f y * q V c y) / ∫ y, q V c y

lemma gr_pow (k : ℕ) : Model.Gr (fun y => y ^ k) k.factorial 1 := by
  refine ⟨by positivity, zero_le_one, fun y => ?_⟩
  have h := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) k
  rw [div_le_iff₀ (by positivity)] at h
  have h2 : exp |y| ≤ exp (1 * y) + exp (-1 * y) := by
    have a := exp_pos (1 * y)
    have b := exp_pos (-1 * y)
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · rw [one_mul] at *; linarith
    · rw [show -y = -1 * y by ring]; linarith
  rw [abs_pow]
  calc _ ≤ exp |y| * k.factorial := h
    _ ≤ (exp (1 * y) + exp (-1 * y)) * k.factorial := by gcongr
    _ = _ := by ring

lemma gr_exp (z : ℝ) : Model.Gr (fun y => exp (z * y)) 1 |z| := by
  refine ⟨zero_le_one, abs_nonneg z, fun y => ?_⟩
  rw [abs_of_pos (exp_pos _), one_mul]
  have a := exp_pos (|z| * y)
  have b := exp_pos (-|z| * y)
  rcases abs_cases z with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e] at a b ⊢; linarith
  · rw [e] at a b ⊢; rw [neg_neg] at b ⊢; linarith

lemma gr_one : Model.Gr (fun _ => (1:ℝ)) 1 0 := ⟨zero_le_one, le_rfl, fun y => by simp⟩

@[fun_prop] lemma q_cont (V c : ℝ) : Continuous (q V c) := by unfold q; fun_prop

lemma q_int {V : ℝ} (V0 : 0 < V) (c : ℝ) {f : ℝ → ℝ} (cf : Continuous f) {C g : ℝ} (hf : Model.Gr f C g) :
    Integrable fun y => f y * q V c y := by
  obtain ⟨M, M0, hM⟩ := gr_bd hf one_pos 0
  have gi : Integrable fun y : ℝ => exp (-1 * y ^ 2) := integrable_exp_neg_mul_sq one_pos
  refine (gi.const_mul (exp ((2 - c / 2) ^ 2 / V) * M)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  have h1 : q V c y ≤ exp ((2 - c / 2) ^ 2 / V) * (exp (-(1 * y ^ 2)) * exp (-1 * y ^ 2)) := by
    unfold q
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have a : 0 ≤ (V / 2 * y ^ 2 - (2 - c / 2)) ^ 2 / V := by positivity
    have b : (V / 2 * y ^ 2 - (2 - c / 2)) ^ 2 / V = V / 4 * y ^ 4 - (2 - c / 2) * y ^ 2 + (2 - c / 2) ^ 2 / V := by field_simp; ring
    linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (q_pos V c y)]
  have h2 := hM y
  rw [pow_zero, one_mul] at h2
  calc _ ≤ |f y| * (exp ((2 - c / 2) ^ 2 / V) * (exp (-(1 * y ^ 2)) * exp (-1 * y ^ 2))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = exp ((2 - c / 2) ^ 2 / V) * (|f y| * exp (-(1 * y ^ 2))) * exp (-1 * y ^ 2) := by ring
    _ ≤ _ := by gcongr

lemma q_int1 {V : ℝ} (V0 : 0 < V) (c : ℝ) : Integrable (q V c) := by simpa using q_int V0 c continuous_const gr_one

lemma q_tot {V : ℝ} (V0 : 0 < V) (c : ℝ) : 0 < ∫ y, q V c y := by
  have h := q_int1 V0 c
  unfold q at h ⊢
  exact integral_exp_pos h

/-- The second moment is strictly decreasing in `c`. -/
lemma qav_anti {V : ℝ} (V0 : 0 < V) {c c' : ℝ} (h : c < c') : qav V c' (fun y => y ^ 2) < qav V c fun y => y ^ 2 := by
  set S := qav V c fun y => y ^ 2 with hS
  have i2 : ∀ c, Integrable fun y : ℝ => y ^ 2 * q V c y := fun c => q_int V0 c (by fun_prop) (gr_pow 2)
  have i1 := q_int1 V0
  have Z := q_tot V0 c
  have Z' := q_tot V0 c'
  have e0 : ∫ y, (y ^ 2 - S) * q V c y = 0 := by
    simp only [sub_mul]
    rw [integral_sub (i2 c) ((i1 c).const_mul S), integral_const_mul, hS, qav, div_mul_cancel₀ _ Z.ne', sub_self]
  set t := (c' - c) / 2 with ht
  have t0 : 0 < t := by rw [ht]; linarith
  have e1 : ∀ y : ℝ, (y ^ 2 - S) * q V c' y = (y ^ 2 - S) * q V c y * exp (-(t * y ^ 2)) := fun y => by
    unfold q; rw [mul_assoc, ← exp_add]; congr 2; rw [ht]; ring
  have j : ∀ c, Integrable fun y : ℝ => (y ^ 2 - S) * q V c y := fun c => by
    simp only [sub_mul]; exact (i2 c).sub ((i1 c).const_mul S)
  have key : 0 < ∫ y, ((y ^ 2 - S) * q V c y * exp (-(t * S)) - (y ^ 2 - S) * q V c' y) := by
    have eq : ∀ y : ℝ, (y ^ 2 - S) * q V c y * exp (-(t * S)) - (y ^ 2 - S) * q V c' y
        = q V c y * ((y ^ 2 - S) * (exp (-(t * S)) - exp (-(t * y ^ 2)))) := fun y => by rw [e1]; ring
    have nn : ∀ y : ℝ, 0 ≤ (y ^ 2 - S) * (exp (-(t * S)) - exp (-(t * y ^ 2))) := fun y => by
      rcases le_total S (y ^ 2) with h | h
      · exact mul_nonneg (by linarith) (sub_nonneg.2 (exp_le_exp.2 (by nlinarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.2 (exp_le_exp.2 (by nlinarith)))
    have I := ((j c).mul_const (exp (-(t * S)))).sub (j c')
    simp only [Pi.sub_def, eq] at I ⊢
    refine integral_pos_of_integrable_nonneg_ne_zero (x := |S| + 1) (by fun_prop) I (fun y => mul_nonneg (q_pos _ _ _).le (nn y)) ?_
    have p : S < (|S| + 1) ^ 2 := by nlinarith [le_abs_self S, abs_nonneg S]
    exact (mul_pos (q_pos _ _ _) (mul_pos (by linarith) (sub_pos.2 (exp_lt_exp.2 (by nlinarith))))).ne'
  rw [integral_sub ((j c).mul_const _) (j c'), integral_mul_const, e0, zero_mul, zero_sub, neg_pos] at key
  simp only [sub_mul] at key
  rw [integral_sub (i2 c') ((i1 c').const_mul S), integral_const_mul] at key
  rw [qav, div_lt_iff₀ Z']; linarith

/-! ### Tightness -/

namespace Model
variable {B κ V1 V2 s1 s2 : ℝ} (D : Model.{u} B κ V1 V2 s1 s2)

lemma gibbs_int' {p : (D.ι → ℝ) → ℝ} (hp : Tame p) : Integrable p D.gibbs := by
  have Z := part_pos (b := D.b) D.hl' D.K
  unfold gibbs
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have : ∀ χ, (ENNReal.ofReal (weight (fun x => D.lam * D.m x) D.b D.K χ / ∫ χ, weight (fun x => D.lam * D.m x) D.b D.K χ)).toReal • p χ
      = p χ * weight (fun x => D.lam * D.m x) D.b D.K χ / ∫ χ, weight (fun x => D.lam * D.m x) D.b D.K χ := fun χ => by
    rw [ENNReal.toReal_ofReal (div_nonneg (weight_pos' _ _ _ χ).le Z.le), smul_eq_mul]; ring
  simp only [this]
  exact (tame_int D.hl' D.K hp).div_const _

lemma law_tail (hs : D.s ≤ s2) {r : ℝ} (r0 : 0 < r) : (D.law : Measure ℝ) {x | r < ‖x‖} ≤ ENNReal.ofReal (s2 / r ^ 2) := by
  have i : Integrable (fun y : ℝ => y ^ 2) (D.law : Measure ℝ) := by
    change Integrable _ (D.gibbs.map D.Y)
    rw [integrable_map_measure (by fun_prop) D.tame_Y.1.aemeasurable]
    exact D.gibbs_int' D.tame_Y2
  have h := mul_meas_ge_le_integral_of_nonneg (μ := (D.law : Measure ℝ)) (f := fun y : ℝ => y ^ 2) (ae_of_all _ fun y => sq_nonneg y) i (r ^ 2)
  rw [D.law_int (by fun_prop)] at h
  have h' : (D.law : Measure ℝ).real {x | r ^ 2 ≤ x ^ 2} ≤ s2 / r ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact h.trans hs
  calc _ ≤ (D.law : Measure ℝ) {x | r ^ 2 ≤ x ^ 2} := measure_mono fun x hx => by
        have : r < |x| := hx
        have := pow_le_pow_left₀ r0.le this.le 2
        rwa [sq_abs] at this
    _ = ENNReal.ofReal ((D.law : Measure ℝ).real {x | r ^ 2 ≤ x ^ 2}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h'

end Model

lemma tight {B κ V1 V2 s1 s2 : ℝ} (D : ℕ → Model.{u} B κ V1 V2 s1 s2) (hs : ∀ n, (D n).s ≤ s2) :
    ∃ ρ : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (D (φ n)).law) atTop (𝓝 ρ) := by
  have T : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ Set.range fun n => (D n).law} := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have z : Tendsto (fun r : ℝ => ENNReal.ofReal (s2 / r ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z (.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop 0] with r r0
    refine iSup₂_le ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact (D n).law_tail (hs n) r0
  obtain ⟨ρ, -, φ, hφ, h⟩ := (isCompact_closure_of_isTightMeasureSet T).tendsto_subseq fun n => subset_closure (Set.mem_range_self n)
  exact ⟨ρ, φ, hφ, h⟩

/-! ### Subsequences -/

section seq
variable {B κ V1 V2 S s2 V : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) (hS : 0 < S) (D : ℕ → Model.{u} B κ V1 V2 S s2)
  (h1 : Tendsto (fun n => (D n).lam) atTop (𝓝 0)) (h2 : Tendsto (fun n => (D n).lam * Qq (D n).m (D n).G0) atTop (𝓝 0))
  (h3 : Tendsto (fun n => (D n).e) atTop (𝓝 0)) (h4 : Tendsto (fun n => (D n).lam ^ 2 * Q2 (D n).m (D n).G0) atTop (𝓝 0))
include B0 k0 hV1 hS h1 h2 h3 h4

/-- Far down `s ≤ (2/V₁)/θ`. -/
lemma far_low : ∀ᶠ θ in atTop, ∀ᶠ n in atTop, 0 ≤ (D n).A - θ * √(D n).lam → (D n).sA ((D n).A - θ * √(D n).lam) ≤ Model.ww V1 / θ := by
  have w0 : 0 < Model.ww V1 := by unfold Model.ww; positivity
  have hr : Tendsto (fun n => √(D n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  have V20 : 0 < V2 := hV1.trans_le ((D 0).vol1.trans (D 0).vol2)
  have z : Tendsto (fun θ : ℝ => Model.ww V1 / θ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have z' : Tendsto (fun θ : ℝ => Model.ww V1 * (Model.C1 B V1 V2 * s2) * (Model.ww V1 / θ)) atTop (𝓝 0) := by simpa using z.const_mul (Model.ww V1 * (Model.C1 B V1 V2 * s2))
  filter_upwards [eventually_gt_atTop 0, z.eventually_le_const one_pos, z.eventually_le_const hS,
    z'.eventually_le_const (by positivity : 0 < V1 ^ 2 / 4)] with θ θ0 c1 c2 c3
  set σ := Model.ww V1 / θ with hσ
  have σ0 : 0 < σ := by positivity
  set L := σ ^ 2 * min 1 (V1 ^ 2 / (2 * (Model.ww V1 * V2))) with hL
  have L0 : 0 < L := by positivity
  have L1 : L ≤ σ ^ 2 := mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have L2 : Model.ww V1 * V2 * L ≤ V1 ^ 2 * σ ^ 2 / 2 := by
    calc _ ≤ Model.ww V1 * V2 * (σ ^ 2 * (V1 ^ 2 / (2 * (Model.ww V1 * V2)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) (by positivity)
      _ = _ := by field_simp
  filter_upwards [hr.eventually_le_const σ0, hr.eventually_le_const (mul_pos σ0 hV1), h2.eventually_le_const (by positivity : 0 < σ ^ 2),
    h4.eventually_le_const (by positivity : 0 < σ ^ 2), ev_l2 B0 k0 hV1 σ0 D h1 h2 h3 (half_pos L0)] with n a1 a2 a3 a4 a5 pos
  have r0 : 0 < √(D n).lam := Real.sqrt_pos.2 (D n).hl
  obtain ⟨-, -, -, -, sl, sr, -⟩ := (D n).basic B0 hV1 hS
  have z0 : (D n).sA 0 ≤ σ := ((D n).sA_zero hV1).trans (by rw [div_le_iff₀ hV1]; exact a2)
  obtain ⟨A1, ⟨b0, b1⟩, hA1⟩ := intermediate_value_Icc (D n).A0 (D n).sA_cont.continuousOn ⟨z0, c2.trans (sl.trans_eq (D n).sA_self.symm)⟩
  have h := (D n).size_le (L := L) b0 b1 hA1 B0 hV1 (c2.trans sl) sr (fun E e1 e2 e3 => by have := a5 E e1 e2 e3; linarith)
    ⟨σ0, c1, a1, a3, a4, L1, L2, c3⟩
  have e : Model.ww V1 = θ * σ := by rw [hσ]; field_simp
  rw [e] at h
  have h' := le_of_mul_le_mul_right h σ0
  rw [div_le_iff₀ r0] at h'
  exact ((D n).sA_mono pos (by linarith)).trans hA1.le

/-- **Subsequences.** -/
lemma sub_lim (cjn : ∀ n, ∀ a, 0 ≤ a → a ≤ (D n).A → CJN (fun x => (D n).lam * (D n).m x) (D n).b ((D n).KA a))
    (hV : Tendsto (fun n => (D n).V) atTop (𝓝 V)) {δ : ℝ} (δ0 : 0 < δ) (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n - δ * √(D n).lam)
    (hb1 : ∀ n, b n + δ * √(D n).lam ≤ (D n).A) (hsb : ∀ n, S ≤ (D n).sA (b n - δ * √(D n).lam)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c, ∀ θ, 0 < θ → ∀ f : ℝ → ℝ, Continuous f → ∀ C g, Model.Gr f C g →
      Tendsto (fun n => (D (φ n)).aA (b (φ n) - θ * √(D (φ n)).lam) fun χ => f ((D (φ n)).Y χ)) atTop (𝓝 (qav V (c + θ * V) f)) := by
  have r0 : ∀ n, 0 < √(D n).lam := fun n => Real.sqrt_pos.2 (D n).hl
  have p0 : ∀ n, 0 ≤ b n := fun n => by have := hb0 n; have := mul_pos δ0 (r0 n); linarith
  have pA : ∀ n, b n ≤ (D n).A := fun n => by have := hb1 n; have := mul_pos δ0 (r0 n); linarith
  have Sb : ∀ n, S ≤ (D n).sA (b n) := fun n => (hsb n).trans ((D n).sA_mono (hb0 n) (by have := mul_pos δ0 (r0 n); linarith))
  have top : ∀ n t, 0 ≤ t → t ≤ (D n).A → (D n).sA t ≤ s2 := fun n t h0 h1 =>
    ((D n).sA_mono h0 h1).trans (by rw [(D n).sA_self, (D n).s_eq]; exact (D n).s2')
  have VV1 : V1 ≤ V := ge_of_tendsto' hV fun n => (D n).vol1
  have V0 : 0 < V := hV1.trans_le VV1
  set E : ℕ → Model.{u} B κ V1 V2 S s2 := fun n => (D n).re (b n) (p0 n) ((pA n).trans (D n).A3) (Sb n) (top n _ (p0 n) (pA n)) with hE
  have Es : ∀ n, (E n).s = (D n).sA (b n) := fun n => (E n).s_eq
  obtain ⟨ρ, φ, hφ, hρ⟩ := tight E fun n => (Es n).trans_le (top n _ (p0 n) (pA n))
  have φt := hφ.tendsto_atTop
  have var : Tendsto (fun n => (E n).cov (E n).X (E n).X) atTop (𝓝 0) :=
    (step_three B0 k0 hV1 hS D cjn h1 h2 h3 h4 δ0 b hb0 hb1 hsb).1
  have tl : ∀ θ, 0 < θ → ∀ f : ℝ → ℝ, Continuous f → ∀ C g, Model.Gr f C g →
      Tendsto (fun n => (D (φ n)).aA (b (φ n) - θ * √(D (φ n)).lam) fun χ => f ((D (φ n)).Y χ)) atTop
        (𝓝 ((∫ y, f y * w V θ y ∂(ρ : Measure ℝ)) / ∫ y, w V θ y ∂(ρ : Measure ℝ))) := fun θ θ0 f cf C g hf =>
    tilt_lim B0 k0 hV1 hS (fun n => E (φ n)) (h1.comp φt) (h2.comp φt) (h3.comp φt) (hV.comp φt) (var.comp φt) hρ θ0 cf hf
  refine ⟨φ, hφ, ?_⟩
  have N0e : ∀ θ, N V (ρ : Measure ℝ) 0 θ = ∫ y, w V θ y ∂(ρ : Measure ℝ) := fun θ => by simp [N]
  -- the facts at `θ`
  have facts : ∀ θ, 0 < θ → 0 < mo V ρ 2 θ ∧ 0 ≤ 3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ ∧ 3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ ≤ 6 * V * mo V ρ 2 θ ^ 4
      ∧ 6 * V * mo V ρ 2 θ ^ 4 - 54 * V ^ 2 * mo V ρ 2 θ ^ 6 ≤ 3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ
      ∧ 0 ≤ mo V ρ 6 θ - 15 * mo V ρ 2 θ * mo V ρ 4 θ + 30 * mo V ρ 2 θ ^ 3
      ∧ ∀ z : ℝ, mo V ρ 2 θ / 2 * z ^ 2 - (3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ) / 24 * z ^ 4 ≤ Real.log (Mg V ρ θ z)
        ∧ Real.log (Mg V ρ θ z) ≤ mo V ρ 2 θ / 2 * z ^ 2 - (3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ) / 24 * z ^ 4
          + (mo V ρ 6 θ - 15 * mo V ρ 2 θ * mo V ρ 4 θ + 30 * mo V ρ 2 θ ^ 3) / 720 * z ^ 6
        ∧ Real.log (Mg V ρ θ z) ≤ mo V ρ 2 θ / 2 * z ^ 2 := fun θ θ0 => by
    obtain ⟨σ, σ0, -, low⟩ := ev_low B0 hV1 hS E h1 θ0.le
    obtain ⟨M, hM⟩ := eventually_atTop.1 (φt.eventually low)
    set g : ℕ → ℕ := fun k => φ (k + M) with hg
    have gt : Tendsto g atTop atTop := φt.comp (tendsto_add_atTop_nat M)
    have lo : ∀ k, 0 ≤ b (g k) - θ * √(D (g k)).lam ∧ σ ≤ (D (g k)).sA (b (g k) - θ * √(D (g k)).lam) := fun k =>
      hM (k + M) (Nat.le_add_left _ _) (b (g k)) (p0 _) le_rfl (Sb _)
    have hi : ∀ k, b (g k) - θ * √(D (g k)).lam ≤ (D (g k)).A := fun k => by
      have := pA (g k); have := mul_pos θ0 (r0 (g k)); linarith
    set F : ℕ → Model.{u} B κ V1 V2 σ s2 := fun k => (D (g k)).re (b (g k) - θ * √(D (g k)).lam) (lo k).1 ((hi k).trans (D _).A3) (lo k).2
      (top _ _ (lo k).1 (hi k)) with hF
    have mt : ∀ k, Tendsto (fun j => (F j).ev fun χ => (F j).Y χ ^ k) atTop (𝓝 (mo V ρ k θ)) := fun k => by
      have := (tl θ θ0 (fun y => y ^ k) (by fun_prop) _ _ (gr_pow k)).comp (tendsto_add_atTop_nat M)
      unfold mo; rw [N0e]; exact this
    have et : ∀ z, Tendsto (fun j => (F j).ev fun χ => exp (z * (F j).Y χ)) atTop (𝓝 (Mg V ρ θ z)) := fun z => by
      have := (tl θ θ0 (fun y => exp (z * y)) (by fun_prop) _ _ (gr_exp z)).comp (tendsto_add_atTop_nat M)
      unfold Mg; rw [N0e]; exact this
    have st : Tendsto (fun j => (F j).s) atTop (𝓝 (mo V ρ 2 θ)) := mt 2
    have ut : Tendsto (fun j => (F j).u) atTop (𝓝 (3 * mo V ρ 2 θ ^ 2 - mo V ρ 4 θ)) := ((st.pow 2).const_mul 3).sub (mt 4)
    have kt : Tendsto (fun j => (F j).ev (fun χ => (F j).Y χ ^ 6) - 15 * (F j).s * (F j).ev (fun χ => (F j).Y χ ^ 4) + 30 * (F j).s ^ 3) atTop
        (𝓝 (mo V ρ 6 θ - 15 * mo V ρ 2 θ * mo V ρ 4 θ + 30 * mo V ρ 2 θ ^ 3)) :=
      ((mt 6).sub ((st.const_mul 15).mul (mt 4))).add ((st.pow 3).const_mul 30)
    have Vt : Tendsto (fun j => (F j).V) atTop (𝓝 V) := hV.comp gt
    obtain ⟨-, -, ε, hε, H⟩ := steps_one_two B0 k0 hV1 σ0 F (h1.comp gt) (h2.comp gt) (h3.comp gt)
    have s0 : 0 < mo V ρ 2 θ := σ0.trans_le (ge_of_tendsto' st fun j => ((F j).basic B0 hV1 σ0).2.2.2.2.1)
    refine ⟨s0, ge_of_tendsto' ut fun j => (F j).u_nonneg hV1, ?_, ?_, ge_of_tendsto' kt fun j => ((F j).newmanY hV1).1, fun z => ?_⟩
    · have := ((Vt.const_mul 6).mul (st.pow 4)).add hε
      rw [add_zero] at this
      exact le_of_tendsto_of_tendsto' ut this fun j => (H j).1
    · have := (((Vt.const_mul 6).mul (st.pow 4)).sub (((Vt.pow 2).const_mul 54).mul (st.pow 6))).sub hε
      rw [sub_zero] at this
      exact le_of_tendsto_of_tendsto' this ut fun j => (H j).2
    · have Mp : 0 < Mg V ρ θ z := by
        have l : Real.exp 0 ≤ Mg V ρ θ z ∨ 0 < Mg V ρ θ z := by
          right
          refine div_pos ?_ (N0_pos V0 (ρ : Measure ℝ) θ0)
          have e : (fun y => exp (z * y) * w V θ y) = fun y => exp (z * y + -(θ * V / 2 * y ^ 2)) := by ext y; unfold w; rw [exp_add]
          rw [e]
          refine integral_exp_pos ((integrable_const (exp (z ^ 2 / (4 * (θ * V / 2))))).mono' (by fun_prop) (ae_of_all _ fun y => ?_))
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          refine exp_le_exp.2 ?_
          have a0 : 0 < θ * V / 2 := by positivity
          have h1 : 0 ≤ (z - 2 * (θ * V / 2) * y) ^ 2 / (4 * (θ * V / 2)) := by positivity
          have h2 : (z - 2 * (θ * V / 2) * y) ^ 2 / (4 * (θ * V / 2)) = z ^ 2 / (4 * (θ * V / 2)) - z * y + θ * V / 2 * y ^ 2 := by field_simp; ring
          linarith
        rcases l with l | l
        · exact (exp_pos _).trans_le l
        · exact l
      have lt := (Real.continuousAt_log Mp.ne').tendsto.comp (et z)
      have t1 := ((st.div_const 2).mul_const (z ^ 2))
      have t2 := ((ut.div_const 24).mul_const (z ^ 4))
      have t3 := ((kt.div_const 720).mul_const (z ^ 6))
      exact ⟨le_of_tendsto_of_tendsto' (t1.sub t2) lt fun j => (((F j).newmanY hV1).2 z).1,
        le_of_tendsto_of_tendsto' lt ((t1.sub t2).add t3) fun j => (((F j).newmanY hV1).2 z).2.1,
        le_of_tendsto_of_tendsto' lt t1 fun j => (((F j).newmanY hV1).2 z).2.2⟩
  have lim : Tendsto (mo V ρ 2) atTop (𝓝 0) := by
    have w0 : 0 < Model.ww V1 := by unfold Model.ww; positivity
    have z : Tendsto (fun θ : ℝ => Model.ww V1 / θ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with θ θ0; exact (facts θ θ0).1.le
    · filter_upwards [far_low B0 k0 hV1 hS E h1 h2 h3 h4, eventually_gt_atTop 0] with θ hθ θ0
      obtain ⟨σ, σ0, -, low⟩ := ev_low B0 hV1 hS E h1 θ0.le
      have t := tl θ θ0 (fun y => y ^ 2) (by fun_prop) _ _ (gr_pow 2)
      have e : mo V ρ 2 θ = (∫ y, y ^ 2 * w V θ y ∂(ρ : Measure ℝ)) / ∫ y, w V θ y ∂(ρ : Measure ℝ) := by unfold mo; rw [N0e]; rfl
      rw [e]
      refine le_of_tendsto t ?_
      filter_upwards [φt.eventually hθ, φt.eventually low] with n h5 h6
      rw [← (D (φ n)).sA_eq]
      exact h5 (h6 (b (φ n)) (p0 _) le_rfl (Sb _)).1
  have sel : Sel V (ρ : Measure ℝ) := ⟨V0, fun θ h => (facts θ h).1, fun θ h => (facts θ h).2.1, fun θ h => (facts θ h).2.2.1,
    fun θ h => (facts θ h).2.2.2.1, fun θ h => (facts θ h).2.2.2.2.1, fun θ h => (facts θ h).2.2.2.2.2, lim⟩
  obtain ⟨c, Z, Z0, hc⟩ := sel.quartic
  refine ⟨c, fun θ θ0 f cf C g hf => ?_⟩
  have conv : ∀ f : ℝ → ℝ, ∫ y, f y * w V θ y ∂(ρ : Measure ℝ) = (∫ y, f y * q V (c + θ * V) y) / Z := fun f => by
    rw [hc, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (div_nonneg (q_pos _ _ _).le Z0.le), smul_eq_mul]
    have : q V (c + θ * V) y = q V c y * w V θ y := by unfold q w; rw [← exp_add]; congr 1; ring
    rw [this]; ring
  have h := tl θ θ0 f cf C g hf
  have c1 := conv fun _ => 1
  simp only [one_mul] at c1
  rw [conv, c1, div_div_div_cancel_right₀ Z0.ne'] at h
  exact h

lemma quartic_limit' (cjn : ∀ n, ∀ a, 0 ≤ a → a ≤ (D n).A → CJN (fun x => (D n).lam * (D n).m x) (D n).b ((D n).KA a))
    (hV : Tendsto (fun n => (D n).V) atTop (𝓝 V)) {δ : ℝ} (δ0 : 0 < δ) (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n + δ * √(D n).lam ≤ (D n).A) (hsl : ∀ n, S ≤ (D n).sA (a n)) {T : ℝ} (hsa : Tendsto (fun n => (D n).sA (a n)) atTop (𝓝 T)) :
    ∃ c, qav V c (fun y => y ^ 2) = T ∧ (∀ c', qav V c' (fun y => y ^ 2) = T → c' = c) ∧
      ∀ θ, -δ < θ → ∀ f : ℝ → ℝ, Continuous f → ∀ C g, Model.Gr f C g →
        Tendsto (fun n => (D n).aA (a n - θ * √(D n).lam) fun χ => f ((D n).Y χ)) atTop (𝓝 (qav V (c + θ * V) f)) := by
  have r0 : ∀ n, 0 < √(D n).lam := fun n => Real.sqrt_pos.2 (D n).hl
  have VV1 : V1 ≤ V := ge_of_tendsto' hV fun n => (D n).vol1
  have V0 : 0 < V := hV1.trans_le VV1
  have uniq : ∀ {c c'}, qav V c (fun y => y ^ 2) = T → qav V c' (fun y => y ^ 2) = T → c' = c := fun {c c'} e e' => by
    rcases lt_trichotomy c' c with h | h | h
    · have := qav_anti V0 h; linarith
    · exact h
    · have := qav_anti V0 h; linarith
  -- subsequences
  have sub : ∀ η, 0 < η → η < δ → ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c, qav V c (fun y => y ^ 2) = T ∧
      ∀ θ, -η < θ → ∀ f : ℝ → ℝ, Continuous f → ∀ C g, Model.Gr f C g →
        Tendsto (fun n => (D (ns (φ n))).aA (a (ns (φ n)) - θ * √(D (ns (φ n))).lam) fun χ => f ((D (ns (φ n))).Y χ)) atTop
          (𝓝 (qav V (c + θ * V) f)) := fun η η0 ηδ ns hns => by
    set δ' := min η (δ - η) with hδ'
    have d0 : 0 < δ' := lt_min η0 (by linarith)
    have dl : ∀ n, δ' * √(D n).lam ≤ η * √(D n).lam := fun n => mul_le_mul_of_nonneg_right (min_le_left _ _) (r0 n).le
    have dr : ∀ n, δ' * √(D n).lam ≤ (δ - η) * √(D n).lam := fun n => mul_le_mul_of_nonneg_right (min_le_right _ _) (r0 n).le
    obtain ⟨φ, hφ, c, h⟩ := sub_lim B0 k0 hV1 hS (fun n => D (ns n)) (h1.comp hns) (h2.comp hns) (h3.comp hns) (h4.comp hns)
      (fun n => cjn (ns n)) (hV.comp hns) d0 (fun n => a (ns n) + η * √(D (ns n)).lam) (fun n => by have := ha0 (ns n); have := dl (ns n); linarith)
      (fun n => by have := ha1 (ns n); have := dr (ns n); linarith)
      (fun n => (hsl (ns n)).trans ((D (ns n)).sA_mono (ha0 _) (by have := dl (ns n); linarith)))
    have h' : ∀ θ, -η < θ → ∀ f : ℝ → ℝ, Continuous f → ∀ C g, Model.Gr f C g →
        Tendsto (fun n => (D (ns (φ n))).aA (a (ns (φ n)) - θ * √(D (ns (φ n))).lam) fun χ => f ((D (ns (φ n))).Y χ)) atTop
          (𝓝 (qav V (c + η * V + θ * V) f)) := fun θ hθ f cf C g hf => by
      have := h (θ + η) (by linarith) f cf C g hf
      rw [show c + (θ + η) * V = c + η * V + θ * V by ring] at this
      refine this.congr fun n => ?_
      rw [show a (ns (φ n)) + η * √(D (ns (φ n))).lam - (θ + η) * √(D (ns (φ n))).lam = a (ns (φ n)) - θ * √(D (ns (φ n))).lam by ring]
    refine ⟨φ, hφ, c + η * V, ?_, h'⟩
    have := h' 0 (by linarith) (fun y => y ^ 2) (by fun_prop) _ _ (gr_pow 2)
    simp only [zero_mul, sub_zero, add_zero, ← Model.sA_eq] at this
    exact tendsto_nhds_unique this (hsa.comp (hns.comp hφ.tendsto_atTop))
  obtain ⟨-, -, c, hc, -⟩ := sub (δ / 2) (by linarith) (by linarith) id tendsto_id
  refine ⟨c, hc, fun c' => uniq hc, fun θ hθ f cf C g hf => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨φ, -, c', hc', h⟩ := sub (max (δ / 2) ((δ - θ) / 2)) (lt_max_of_lt_left (by linarith)) (max_lt (by linarith) (by linarith)) ns hns
  refine ⟨φ, ?_⟩
  rw [← uniq hc hc']
  exact h θ (by have := le_max_right (δ / 2) ((δ - θ) / 2); linarith) f cf C g hf

/-- **The quartic limit law** (claim B). -/
theorem quartic_limit (cjn : ∀ n, ∀ a, 0 ≤ a → a ≤ (D n).A → CJN (fun x => (D n).lam * (D n).m x) (D n).b ((D n).KA a))
    (hV : Tendsto (fun n => (D n).V) atTop (𝓝 V)) {δ : ℝ} (δ0 : 0 < δ) (a : ℕ → ℝ) (ha0 : ∀ᶠ n in atTop, 0 ≤ a n)
    (ha1 : ∀ᶠ n in atTop, a n + δ * √(D n).lam ≤ (D n).A) (hsl : ∀ᶠ n in atTop, S ≤ (D n).sA (a n)) {T : ℝ}
    (hsa : Tendsto (fun n => (D n).sA (a n)) atTop (𝓝 T)) :
    ∃ c, qav V c (fun y => y ^ 2) = T ∧ (∀ c', qav V c' (fun y => y ^ 2) = T → c' = c) ∧
      ∀ θ, -δ < θ → ∀ f : ℝ → ℝ, Continuous f → ∀ C g, Model.Gr f C g →
        Tendsto (fun n => (D n).aA (a n - θ * √(D n).lam) fun χ => f ((D n).Y χ)) atTop (𝓝 (qav V (c + θ * V) f)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha0.and (ha1.and hsl))
  have t := tendsto_add_atTop_nat N
  obtain ⟨c, h, h', h''⟩ := quartic_limit' B0 k0 hV1 hS (fun n => D (n + N)) (h1.comp t) (h2.comp t) (h3.comp t) (h4.comp t) (fun n => cjn _)
    (hV.comp t) δ0 (fun n => a (n + N)) (fun n => (hN _ (Nat.le_add_left _ _)).1) (fun n => (hN _ (Nat.le_add_left _ _)).2.1)
    (fun n => (hN _ (Nat.le_add_left _ _)).2.2) (hsa.comp t)
  exact ⟨c, h, h', fun θ hθ f cf C g hf =>
    (tendsto_add_atTop_iff_nat (f := fun n => (D n).aA (a n - θ * √(D n).lam) fun χ => f ((D n).Y χ)) N).1 (h'' θ hθ f cf C g hf)⟩

end seq

end DSTriviality.PhiFour
