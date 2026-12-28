import Mathlib

/-!
# Step 5 of the proof of Proposition `prop:step` of `small_coupling_revised.tex`: (one), (two)

* `Rg.lat_taylor1`, `lat_taylor2`, `lat_taylor3` : the formulas
  `A_k = ((-1)^k/(k-1)!) ∫₀¹ (1-t)^(k-1) δV^k e^(-tδV) dt` for `k = 1, 2, 3`, times a constant `c`
  (in the text `c = e^(-U)`, and `e^(-U) e^(-tδV) = e^(-A_t)`).
* `Rg.lat_dIsplit` : equation (dIsplit).
* `Rg.lat_one` : equation (one), with the four terms of `E₁`.
* `Rg.lat_two` : equation (two), with the terms of `E₂`.

Setting, and differences from the text. The functions of `φ` with the norm of `T(φ)` are replaced by
an arbitrary commutative real Banach algebra `𝒜`, and `E₊` is the Bochner integral over a probability
space `(Ω, μ)`. So `v b = θV̂(b)` and `w b = θW_V̂(b)` are random elements of `𝒜`, and `U b`, `P b`,
`Wu b = W₊[U](b)`, `Wp b = W₊[E₊θV̂](b)` are constants. Hypotheses, in the structure `lat_Step`:
* `E₊ v b = U b + P b`, which is the definition of `U`;
* (pert), summed over the sites of the block `b` (proved in `RgLat3`);
* bounds by one random variable `ξ ≥ 1` with `E₊ ξ⁶ ≤ M`: `‖δV(b)‖ ≤ ε ξ`, `‖e^(-A_t(b))‖ ≤ ξ`,
  `‖θW(b)‖ ≤ ε² ξ`. `ξ` and `M` contain all regulators; in the text they come from (dV), from
  Lemma `lem:segment` and from (T3).
The factors `e^(-U)` of `E₁`, `E₂` stand inside the expectation here.
-/

open MeasureTheory Finset
open NormedSpace (exp)

namespace Rg

variable {𝒜 : Type*} [NormedCommRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

theorem lat_exp_mul (x y : 𝒜) : exp (x + y) = exp x * exp y := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ 𝒜
  exact NormedSpace.exp_add_of_commute (Commute.all x y)

theorem lat_exp_cont : Continuous (exp : 𝒜 → 𝒜) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ 𝒜
  exact NormedSpace.exp_continuous

theorem lat_exp_deriv (x : 𝒜) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (-(s • x))) (-(x * exp (-(t • x)))) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-x) t
  simp only [smul_neg] at h
  rw [mul_neg, mul_comm] at h
  exact h

theorem lat_path_cont (c x : 𝒜) (k : ℕ) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous fun t : ℝ => f t • (c * x ^ k * exp (-(t • x))) :=
  hf.smul (continuous_const.mul (lat_exp_cont.comp (by fun_prop)))

theorem lat_taylor1 (c x : 𝒜) :
    c * (exp (-x) - 1) = -∫ t in (0:ℝ)..1, c * x ^ 1 * exp (-(t • x)) := by
  have h : ∀ t : ℝ, HasDerivAt (fun s : ℝ => c * exp (-(s • x))) (-(c * x ^ 1 * exp (-(t • x)))) t := by
    intro t
    convert (lat_exp_deriv x t).const_mul c using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h t)
    (Continuous.intervalIntegrable (by
      have := lat_path_cont c x 1 (fun _ => 1) continuous_const
      simpa using this.neg) _ _)
  rw [intervalIntegral.integral_neg] at hi
  rw [hi]
  simp only [one_smul, zero_smul, neg_zero, NormedSpace.exp_zero]
  ring

theorem lat_taylor2 (c x : 𝒜) :
    c * (exp (-x) - 1 + x) = ∫ t in (0:ℝ)..1, (1 - t) • (c * x ^ 2 * exp (-(t • x))) := by
  have h : ∀ t : ℝ, HasDerivAt (fun s : ℝ => c * exp (-(s • x)) - (1 - s) • (c * x * exp (-(s • x))))
      ((1 - t) • (c * x ^ 2 * exp (-(t • x)))) t := by
    intro t
    have h1 := (lat_exp_deriv x t).const_mul c
    have h2 := (lat_exp_deriv x t).const_mul (c * x)
    have h3 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert h1.sub (h3.smul h2) using 1
    simp only [neg_smul, one_smul, mul_neg, smul_neg]
    have : c * x * (x * exp (-(t • x))) = c * x ^ 2 * exp (-(t • x)) := by ring
    rw [this]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((lat_path_cont c x 2 (fun t => 1 - t) (by fun_prop)).intervalIntegrable _ _)]
  simp only [one_smul, zero_smul, neg_zero, NormedSpace.exp_zero, sub_self, sub_zero]
  ring

theorem lat_taylor3 (c x : 𝒜) :
    c * (exp (-x) - 1 + x - (1 / 2 : ℝ) • x ^ 2) =
      -((1 / 2 : ℝ) • ∫ t in (0:ℝ)..1, (1 - t) ^ 2 • (c * x ^ 3 * exp (-(t • x)))) := by
  have h : ∀ t : ℝ, HasDerivAt (fun s : ℝ => c * exp (-(s • x)) - (1 - s) • (c * x * exp (-(s • x)))
      + ((1 / 2 : ℝ) * (1 - s) ^ 2) • (c * x ^ 2 * exp (-(s • x))))
      (-((1 / 2 : ℝ) • ((1 - t) ^ 2 • (c * x ^ 3 * exp (-(t • x)))))) t := by
    intro t
    have h1 := (lat_exp_deriv x t).const_mul c
    have h2 := (lat_exp_deriv x t).const_mul (c * x)
    have h2' := (lat_exp_deriv x t).const_mul (c * x ^ 2)
    have h3 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h4 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * (1 - s) ^ 2) (-(1 - t)) t := by
      convert (h3.pow 2).const_mul (1 / 2 : ℝ) using 1
      push_cast; ring
    convert (h1.sub (h3.smul h2)).add (h4.smul h2') using 1
    simp only [neg_smul, one_smul, mul_neg, smul_neg]
    have e1 : c * x * (x * exp (-(t • x))) = c * x ^ 2 * exp (-(t • x)) := by ring
    have e2 : c * x ^ 2 * (x * exp (-(t • x))) = c * x ^ 3 * exp (-(t • x)) := by ring
    rw [e1, e2, smul_smul]; ring
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      (((((lat_path_cont c x 3 (fun t => (1 - t) ^ 2) (by fun_prop)).const_smul
        (1 / 2 : ℝ)).neg)).intervalIntegrable _ _)]
  simp only [one_smul, zero_smul, neg_zero, NormedSpace.exp_zero, sub_self, sub_zero]
  have e : c * ((1 / 2 : ℝ) • x ^ 2) = (1 / 2 : ℝ) • (c * x ^ 2) := mul_smul_comm _ _ _
  rw [mul_sub, e]
  norm_num
  ring

/-- The bounds that follow from the three formulas. -/
theorem lat_taylor_bound (c x : 𝒜) {B : ℝ} (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖c * exp (-(t • x))‖ ≤ B) :
    ‖c * (exp (-x) - 1)‖ ≤ ‖x‖ * B ∧ ‖c * (exp (-x) - 1 + x)‖ ≤ 1 / 2 * ‖x‖ ^ 2 * B ∧
      ‖c * (exp (-x) - 1 + x - (1 / 2 : ℝ) • x ^ 2)‖ ≤ 1 / 6 * ‖x‖ ^ 3 * B := by
  have key : ∀ k : ℕ, 0 < k → ∀ t ∈ Set.Ioc (0:ℝ) 1, ‖c * x ^ k * exp (-(t • x))‖ ≤ ‖x‖ ^ k * B := by
    intro k hk t ht
    have e : c * x ^ k * exp (-(t • x)) = x ^ k * (c * exp (-(t • x))) := by ring
    rw [e]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul (norm_pow_le' x hk) (hB t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [lat_taylor1, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖x‖ ^ 1 * B) fun t ht => ?_).trans
      (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact key 1 one_pos t ht
  · rw [lat_taylor2]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t : ℝ => (1 - t) * (‖x‖ ^ 2 * B))
      zero_le_one ?_ (by apply Continuous.intervalIntegrable; fun_prop)).trans (le_of_eq ?_)
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
      exact mul_le_mul_of_nonneg_left (key 2 two_pos t ht) (by linarith [ht.2])
    · rw [intervalIntegral.integral_mul_const]
      have : ∫ t in (0:ℝ)..1, (1 - t) = 1 / 2 := by
        rw [intervalIntegral.integral_sub (by simp) (by simp)]; norm_num
      rw [this]; ring
  · rw [lat_taylor3, norm_neg, norm_smul]
    have h := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t : ℝ => (1 - t) ^ 2 • (c * x ^ 3 * exp (-(t • x))))
      (g := fun t : ℝ => (1 - t) ^ 2 * (‖x‖ ^ 3 * B)) zero_le_one (μ := volume)
      (Filter.Eventually.of_forall fun t ht => by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (key 3 (by norm_num) t ht) (by positivity))
      (by apply Continuous.intervalIntegrable; fun_prop)
    have h2 : ∫ t in (0:ℝ)..1, (1 - t) ^ 2 * (‖x‖ ^ 3 * B) = 1 / 3 * (‖x‖ ^ 3 * B) := by
      rw [intervalIntegral.integral_mul_const]
      have : ∫ t in (0:ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
        have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun s : ℝ => s ^ 2) 1
        rw [this]; norm_num [integral_pow]
      rw [this]
    rw [h2] at h
    have h3 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [h3]
    linarith

/-- Equation (dIsplit): `δI = -∫₀¹ δV e^(-A_t) dt + θ(e^(-V̂) W) - e^(-U) W₊[U]`,
`δI = e^(-V̂)(1+W) - e^(-U)(1+W₊[U])`, `A_t = (1-t)U + tV̂`. -/
theorem lat_dIsplit (V U W Wu : 𝒜) :
    exp (-V) * (1 + W) - exp (-U) * (1 + Wu) =
      -(∫ t in (0:ℝ)..1, (V - U) * exp (-((1 - t) • U + t • V))) + exp (-V) * W - exp (-U) * Wu := by
  have h := lat_taylor1 (exp (-U)) (V - U)
  have e : ∀ t : ℝ, exp (-U) * (V - U) ^ 1 * exp (-(t • (V - U))) =
      (V - U) * exp (-((1 - t) • U + t • V)) := by
    intro t
    have : -((1 - t) • U + t • V) = -U + -(t • (V - U)) := by module
    rw [this, lat_exp_mul]; ring
  simp only [e] at h
  rw [← h]
  have : exp (-V) = exp (-U) * exp (-(V - U)) := by rw [← lat_exp_mul]; congr 1; abel
  rw [this]; ring

/-! ### (one) and (two) -/

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- `Cov₊[f;g]`. -/
noncomputable def lat_cov (μ : Measure Ω) (f g : Ω → 𝒜) : 𝒜 :=
  (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ

/-- `δI(b) = θÎ(b) - Ĩ(b)`. -/
noncomputable def lat_dI (v w : ι → Ω → 𝒜) (U Wu : ι → 𝒜) (b : ι) (ω : Ω) : 𝒜 :=
  exp (-v b ω) * (1 + w b ω) - exp (-U b) * (1 + Wu b)

/-- `e^(-U) A₂`. -/
noncomputable def lat_A2 (v : ι → Ω → 𝒜) (U : ι → 𝒜) (b : ι) (ω : Ω) : 𝒜 :=
  exp (-U b) * (exp (-(v b ω - U b)) - 1 + (v b ω - U b))

/-- `e^(-U) A₃`. -/
noncomputable def lat_A3 (v : ι → Ω → 𝒜) (U : ι → 𝒜) (b : ι) (ω : Ω) : 𝒜 :=
  exp (-U b) * (exp (-(v b ω - U b)) - 1 + (v b ω - U b) - (1 / 2 : ℝ) • (v b ω - U b) ^ 2)

/-- `e^(-U) (e^(-δV) - 1) θW`. -/
noncomputable def lat_ew (v w : ι → Ω → 𝒜) (U : ι → 𝒜) (b : ι) (ω : Ω) : 𝒜 :=
  exp (-U b) * (exp (-(v b ω - U b)) - 1) * w b ω

/-- The inputs of Step 5. -/
structure lat_Step (μ : Measure Ω) (Λ : Finset ι) (v w : ι → Ω → 𝒜) (U P Wu Wp : ι → 𝒜)
    (ξ : Ω → ℝ) (ε M : ℝ) : Prop where
  mv : ∀ b ∈ Λ, AEStronglyMeasurable (v b) μ
  mw : ∀ b ∈ Λ, AEStronglyMeasurable (w b) μ
  one_le : ∀ ω, 1 ≤ ξ ω
  int : Integrable (fun ω => ξ ω ^ 6) μ
  mom : ∫ ω, ξ ω ^ 6 ∂μ ≤ M
  mξ : AEStronglyMeasurable ξ μ
  ε0 : 0 ≤ ε
  /-- `U = E₊θV̂ - P`. -/
  hU : ∀ b ∈ Λ, ∫ ω, v b ω ∂μ = U b + P b
  /-- (pert), summed over the sites of `b`. -/
  pert : ∀ b ∈ Λ, ∫ ω, w b ω ∂μ + (1 / 2 : ℝ) • lat_cov μ (v b) (fun ω => ∑ b' ∈ Λ, v b' ω) - P b = Wp b
  /-- (dV). -/
  dV : ∀ b ∈ Λ, ∀ ω, ‖v b ω - U b‖ ≤ ε * ξ ω
  /-- Lemma `lem:segment`: `e^(-A_t) = e^(-U) e^(-tδV)`. -/
  seg : ∀ b ∈ Λ, ∀ ω, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖exp (-U b) * exp (-(t • (v b ω - U b)))‖ ≤ ξ ω
  hw : ∀ b ∈ Λ, ∀ ω, ‖w b ω‖ ≤ ε ^ 2 * ξ ω

namespace lat_Step

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {Λ : Finset ι} {v w : ι → Ω → 𝒜}
  {U P Wu Wp : ι → 𝒜} {ξ : Ω → ℝ} {ε M : ℝ}

omit [CompleteSpace 𝒜] [IsProbabilityMeasure μ] in
theorem bd (S : lat_Step μ Λ v w U P Wu Wp ξ ε M) {f : Ω → 𝒜} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : 0 ≤ C) {n : ℕ} (hn : n ≤ 6) (h : ∀ ω, ‖f ω‖ ≤ C * ξ ω ^ n) :
    Integrable f μ ∧ ‖∫ ω, f ω ∂μ‖ ≤ C * M := by
  have h2 : ∀ ω, ‖f ω‖ ≤ C * ξ ω ^ 6 := fun ω =>
    (h ω).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (S.one_le ω) hn) hC)
  refine ⟨(S.int.const_mul C).mono' hf (Filter.Eventually.of_forall h2), ?_⟩
  refine (norm_integral_le_of_norm_le (S.int.const_mul C) (Filter.Eventually.of_forall h2)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left S.mom hC

variable (S : lat_Step μ Λ v w U P Wu Wp ξ ε M)
include S

omit [CompleteSpace 𝒜] [IsProbabilityMeasure μ] in
theorem md {b : ι} (hb : b ∈ Λ) : AEStronglyMeasurable (fun ω => v b ω - U b) μ :=
  (S.mv b hb).sub aestronglyMeasurable_const

omit [CompleteSpace 𝒜] [IsProbabilityMeasure μ] in
theorem id {b : ι} (hb : b ∈ Λ) : Integrable (fun ω => v b ω - U b) μ :=
  (S.bd (S.md hb) S.ε0 (n := 1) (by norm_num) (by simpa using S.dV b hb)).1

omit [CompleteSpace 𝒜] [IsProbabilityMeasure μ] in
theorem idd {b b' : ι} (hb : b ∈ Λ) (hb' : b' ∈ Λ) :
    Integrable (fun ω => (v b ω - U b) * (v b' ω - U b')) μ := by
  have h0 := S.ε0
  refine (S.bd ((S.md hb).mul (S.md hb')) (C := ε ^ 2) (by positivity) (n := 2) (by norm_num)
    fun ω => ?_).1
  refine (norm_mul_le _ _).trans ?_
  have hx : 0 ≤ ξ ω := zero_le_one.trans (S.one_le ω)
  calc _ ≤ (ε * ξ ω) * (ε * ξ ω) := mul_le_mul (S.dV b hb ω) (S.dV b' hb' ω) (norm_nonneg _) (by positivity)
    _ = _ := by ring

omit [CompleteSpace 𝒜] in
theorem iv {b : ι} (hb : b ∈ Λ) : Integrable (v b) μ := by
  have := (S.id hb).add (integrable_const (U b))
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp

/-- `E₊ δV = P`. -/
theorem Ed {b : ι} (hb : b ∈ Λ) : ∫ ω, (v b ω - U b) ∂μ = P b := by
  rw [integral_sub (S.iv hb) (integrable_const _), S.hU b hb]; simp

theorem cov_eq {b b' : ι} (hb : b ∈ Λ) (hb' : b' ∈ Λ) :
    lat_cov μ (v b) (v b') = ∫ ω, (v b ω - U b) * (v b' ω - U b') ∂μ - P b * P b' := by
  have e : ∀ ω, v b ω * v b' ω = (v b ω - U b) * (v b' ω - U b') + (v b ω - U b) * U b'
      + (v b' ω - U b') * U b + U b * U b' := fun ω => by ring
  unfold lat_cov
  simp only [e]
  have i1 := S.idd hb hb'
  have i2 := (S.id hb).mul_const (U b')
  have i3 := (S.id hb').mul_const (U b)
  have i12 : Integrable (fun ω => (v b ω - U b) * (v b' ω - U b') + (v b ω - U b) * U b') μ := i1.add i2
  have i123 : Integrable (fun ω => (v b ω - U b) * (v b' ω - U b') + (v b ω - U b) * U b'
      + (v b' ω - U b') * U b) μ := i12.add i3
  rw [integral_add i123 (integrable_const _), integral_add i12 i3, integral_add i1 i2, integral_mul_const_of_integrable (S.id hb),
    integral_mul_const_of_integrable (S.id hb'), S.Ed hb, S.Ed hb', S.hU b hb, S.hU b' hb']
  simp only [integral_const, probReal_univ, one_smul]
  ring

omit [CompleteSpace 𝒜] in
theorem ivv {b b' : ι} (hb : b ∈ Λ) (hb' : b' ∈ Λ) : Integrable (fun ω => v b ω * v b' ω) μ := by
  have e : ∀ ω, v b ω * v b' ω = (v b ω - U b) * (v b' ω - U b') + (v b ω - U b) * U b'
      + (v b' ω - U b') * U b + U b * U b' := fun ω => by ring
  simp only [e]
  exact (((S.idd hb hb').add ((S.id hb).mul_const (U b'))).add
    ((S.id hb').mul_const (U b))).add (integrable_const _)

omit [CompleteSpace 𝒜] in
theorem cov_sum {b : ι} (hb : b ∈ Λ) {T : Finset ι} (hT : T ⊆ Λ) :
    lat_cov μ (v b) (fun ω => ∑ b' ∈ T, v b' ω) = ∑ b' ∈ T, lat_cov μ (v b) (v b') := by
  unfold lat_cov
  simp only [mul_sum]
  rw [integral_finsetSum _ fun b' h => S.ivv hb (hT h), integral_finsetSum _ fun b' h => S.iv (hT h),
    mul_sum, sum_sub_distrib]

omit [IsProbabilityMeasure μ] in
theorem mA3 {b : ι} (hb : b ∈ Λ) : AEStronglyMeasurable (lat_A3 v U b) μ := by
  have h := S.md hb
  exact aestronglyMeasurable_const.mul (((((lat_exp_cont.comp_aestronglyMeasurable h.neg).sub
    aestronglyMeasurable_const).add h)).sub ((h.pow 2).const_smul _))

omit [IsProbabilityMeasure μ] in
theorem mA2 {b : ι} (hb : b ∈ Λ) : AEStronglyMeasurable (lat_A2 v U b) μ := by
  have h := S.md hb
  exact aestronglyMeasurable_const.mul (((lat_exp_cont.comp_aestronglyMeasurable h.neg).sub
    aestronglyMeasurable_const).add h)

omit [IsProbabilityMeasure μ] in
theorem mew {b : ι} (hb : b ∈ Λ) : AEStronglyMeasurable (lat_ew v w U b) μ := by
  have h := S.md hb
  exact (aestronglyMeasurable_const.mul ((lat_exp_cont.comp_aestronglyMeasurable h.neg).sub
    aestronglyMeasurable_const)).mul (S.mw b hb)

omit [IsProbabilityMeasure μ] in
theorem bA3 {b : ι} (hb : b ∈ Λ) (ω : Ω) : ‖lat_A3 v U b ω‖ ≤ 1 / 6 * ε ^ 3 * ξ ω ^ 4 := by
  have hx : 0 ≤ ξ ω := zero_le_one.trans (S.one_le ω)
  refine (lat_taylor_bound _ _ (S.seg b hb ω)).2.2.trans ?_
  have := pow_le_pow_left₀ (norm_nonneg _) (S.dV b hb ω) 3
  calc _ ≤ 1 / 6 * (ε * ξ ω) ^ 3 * ξ ω := by gcongr
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
theorem bA2 {b : ι} (hb : b ∈ Λ) (ω : Ω) : ‖lat_A2 v U b ω‖ ≤ 1 / 2 * ε ^ 2 * ξ ω ^ 3 := by
  have hx : 0 ≤ ξ ω := zero_le_one.trans (S.one_le ω)
  refine (lat_taylor_bound _ _ (S.seg b hb ω)).2.1.trans ?_
  have := pow_le_pow_left₀ (norm_nonneg _) (S.dV b hb ω) 2
  calc _ ≤ 1 / 2 * (ε * ξ ω) ^ 2 * ξ ω := by gcongr
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
theorem bew {b : ι} (hb : b ∈ Λ) (ω : Ω) : ‖lat_ew v w U b ω‖ ≤ ε ^ 3 * ξ ω ^ 3 := by
  have hx : 0 ≤ ξ ω := zero_le_one.trans (S.one_le ω)
  have h0 := S.ε0
  refine (norm_mul_le _ _).trans ?_
  have h1 := (lat_taylor_bound _ _ (S.seg b hb ω)).1
  have h2 := S.dV b hb ω
  calc _ ≤ (ε * ξ ω * ξ ω) * (ε ^ 2 * ξ ω) :=
        mul_le_mul (h1.trans (by gcongr)) (S.hw b hb ω) (norm_nonneg _) (by positivity)
    _ = _ := by ring

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] S in
theorem dI_eq (b : ι) (ω : Ω) : lat_dI v w U Wu b ω =
    exp (-U b) * (-(v b ω - U b) + (1 / 2 : ℝ) • (v b ω - U b) ^ 2 + w b ω - Wu b)
      + lat_A3 v U b ω + lat_ew v w U b ω := by
  have h : exp (-v b ω) = exp (-U b) * exp (-(v b ω - U b)) := by
    rw [← lat_exp_mul]; congr 1; abel
  rw [lat_dI, h, lat_A3, lat_ew]
  ring

/-- **Equation (one).** `E₊ δI(b) = e^(-U(b)) (-½ Cov₊[θV̂(b);θV̂(Λ\b)] + W₊[E₊θV̂](b) - W₊[U](b)
+ ½ P(b)²) + E₊ e^(-U) A₃ + E₊ e^(-U)(e^(-δV)-1) θW`. -/
theorem _root_.Rg.lat_one [DecidableEq ι] {b : ι} (hb : b ∈ Λ) :
    ∫ ω, lat_dI v w U Wu b ω ∂μ =
      exp (-U b) * (-((1 / 2 : ℝ) • lat_cov μ (v b) (fun ω => ∑ b' ∈ Λ.erase b, v b' ω))
        + (Wp b - Wu b) + (1 / 2 : ℝ) • P b ^ 2)
      + ∫ ω, lat_A3 v U b ω ∂μ + ∫ ω, lat_ew v w U b ω ∂μ := by
  have h0 := S.ε0
  have i3 := (S.bd (S.mA3 hb) (by positivity) (by norm_num) (S.bA3 hb)).1
  have ie := (S.bd (S.mew hb) (by positivity) (by norm_num) (S.bew hb)).1
  have iw := (S.bd (S.mw b hb) (by positivity : 0 ≤ ε ^ 2) (n := 1) (by norm_num)
    (by simpa using S.hw b hb)).1
  have i1 : Integrable (fun ω => -(v b ω - U b)) μ := (S.id hb).neg
  have i2 : Integrable (fun ω => (1 / 2 : ℝ) • (v b ω - U b) ^ 2) μ := by
    simp only [pow_two]; exact (S.idd hb hb).smul (1 / 2 : ℝ)
  have i12 : Integrable (fun ω => -(v b ω - U b) + (1 / 2 : ℝ) • (v b ω - U b) ^ 2) μ := i1.add i2
  have i123 : Integrable (fun ω => -(v b ω - U b) + (1 / 2 : ℝ) • (v b ω - U b) ^ 2 + w b ω) μ :=
    i12.add iw
  have ii : Integrable (fun ω => -(v b ω - U b) + (1 / 2 : ℝ) • (v b ω - U b) ^ 2 + w b ω - Wu b) μ :=
    i123.sub (integrable_const _)
  have ij : Integrable (fun ω => exp (-U b) * (-(v b ω - U b) + (1 / 2 : ℝ) • (v b ω - U b) ^ 2 + w b ω - Wu b)
      + lat_A3 v U b ω) μ := (ii.const_mul _).add i3
  simp only [dI_eq]
  rw [integral_add ij ie, integral_add (ii.const_mul _) i3,
    integral_const_mul_of_integrable ii]
  congr 3
  rw [integral_sub i123 (integrable_const _), integral_add i12 iw,
    integral_add i1 i2, integral_neg, S.Ed hb, integral_smul]
  have hc := S.cov_eq hb hb
  have hs := S.cov_sum hb (Finset.Subset.refl Λ)
  have he := S.cov_sum hb (erase_subset b Λ)
  have hp := S.pert b hb
  rw [← add_sum_erase _ _ hb, ← he] at hs
  rw [hs, hc] at hp
  simp only [← pow_two] at hp
  simp only [integral_const, probReal_univ, one_smul]
  rw [← hp]
  module

/-- The function `r(b) = e^(-U)(A₂ + e^(-δV) θW - W₊[U])` that replaces `-δV` in `E₂`. -/
noncomputable def _root_.Rg.lat_r (v w : ι → Ω → 𝒜) (U Wu : ι → 𝒜) (b : ι) (ω : Ω) : 𝒜 :=
  lat_A2 v U b ω + exp (-U b) * exp (-(v b ω - U b)) * w b ω - exp (-U b) * Wu b

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] S in
theorem dI_eq2 (b : ι) (ω : Ω) :
    lat_dI v w U Wu b ω = -(exp (-U b) * (v b ω - U b)) + lat_r v w U Wu b ω := by
  have h : exp (-v b ω) = exp (-U b) * exp (-(v b ω - U b)) := by
    rw [← lat_exp_mul]; congr 1; abel
  rw [lat_dI, h, lat_r, lat_A2]
  ring

/-- The part of `E₂` without `P(b)P(b')`, inside the expectation. -/
noncomputable def _root_.Rg.lat_E2 (v w : ι → Ω → 𝒜) (U Wu : ι → 𝒜) (b b' : ι) (ω : Ω) : 𝒜 :=
  -(exp (-U b) * (v b ω - U b)) * lat_r v w U Wu b' ω
    - lat_r v w U Wu b ω * (exp (-U b') * (v b' ω - U b')) + lat_r v w U Wu b ω * lat_r v w U Wu b' ω

omit [IsProbabilityMeasure μ] in
theorem br {K : ℝ} (hK : 1 ≤ K) (hKU : ∀ b ∈ Λ, ‖exp (-U b)‖ ≤ K) (hKW : ∀ b ∈ Λ, ‖Wu b‖ ≤ K * ε ^ 2)
    {b : ι} (hb : b ∈ Λ) (ω : Ω) : ‖lat_r v w U Wu b ω‖ ≤ 3 * K ^ 2 * ε ^ 2 * ξ ω ^ 3 := by
  have hx1 := S.one_le ω
  have hx : 0 ≤ ξ ω := zero_le_one.trans hx1
  have h0 := S.ε0
  have h1 := S.bA2 hb ω
  have h2 : ‖exp (-U b) * exp (-(v b ω - U b)) * w b ω‖ ≤ ε ^ 2 * ξ ω ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    have := S.seg b hb ω 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul] at this
    calc _ ≤ ξ ω * (ε ^ 2 * ξ ω) := mul_le_mul this (S.hw b hb ω) (norm_nonneg _) hx
      _ = _ := by ring
  have h3 : ‖exp (-U b) * Wu b‖ ≤ K ^ 2 * ε ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ K * (K * ε ^ 2) := mul_le_mul (hKU b hb) (hKW b hb) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h4 : ‖lat_r v w U Wu b ω‖ ≤ 1 / 2 * ε ^ 2 * ξ ω ^ 3 + ε ^ 2 * ξ ω ^ 2 + K ^ 2 * ε ^ 2 :=
    (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  have k1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have x3 : 1 ≤ ξ ω ^ 3 := one_le_pow₀ hx1
  have x23 : ξ ω ^ 2 ≤ ξ ω ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have e2 : 0 ≤ ε ^ 2 := by positivity
  have p1 : 1 ≤ K ^ 2 * ξ ω ^ 3 := one_le_mul_of_one_le_of_one_le k1 x3
  have p2 : ξ ω ^ 3 ≤ K ^ 2 * ξ ω ^ 3 := le_mul_of_one_le_left (by positivity) k1
  have p3 : K ^ 2 ≤ K ^ 2 * ξ ω ^ 3 := le_mul_of_one_le_right (by positivity) x3
  have q : 1 / 2 * ξ ω ^ 3 + ξ ω ^ 2 + K ^ 2 ≤ 3 * (K ^ 2 * ξ ω ^ 3) := by
    have : 0 ≤ ξ ω ^ 3 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left q e2
  linarith

omit [IsProbabilityMeasure μ] in
theorem mr {b : ι} (hb : b ∈ Λ) : AEStronglyMeasurable (lat_r v w U Wu b) μ := by
  have h := S.md hb
  exact ((S.mA2 hb).add ((aestronglyMeasurable_const.mul
    (lat_exp_cont.comp_aestronglyMeasurable h.neg)).mul (S.mw b hb))).sub aestronglyMeasurable_const

omit [IsProbabilityMeasure μ] in
theorem mE2 {b b' : ι} (hb : b ∈ Λ) (hb' : b' ∈ Λ) : AEStronglyMeasurable (lat_E2 v w U Wu b b') μ :=
  (((aestronglyMeasurable_const.mul (S.md hb)).neg.mul (S.mr hb')).sub
    ((S.mr hb).mul (aestronglyMeasurable_const.mul (S.md hb')))).add ((S.mr hb).mul (S.mr hb'))

omit [IsProbabilityMeasure μ] in
theorem bE2 {K : ℝ} (hK : 1 ≤ K) (hKU : ∀ b ∈ Λ, ‖exp (-U b)‖ ≤ K)
    (hKW : ∀ b ∈ Λ, ‖Wu b‖ ≤ K * ε ^ 2) (hε : ε ≤ 1) {b b' : ι} (hb : b ∈ Λ) (hb' : b' ∈ Λ) (ω : Ω) :
    ‖lat_E2 v w U Wu b b' ω‖ ≤ 15 * K ^ 4 * ε ^ 3 * ξ ω ^ 6 := by
  have hx1 := S.one_le ω
  have hx : 0 ≤ ξ ω := zero_le_one.trans hx1
  have h0 := S.ε0
  have hd : ∀ b ∈ Λ, ‖exp (-U b) * (v b ω - U b)‖ ≤ K * (ε * ξ ω) := fun b hb =>
    (norm_mul_le _ _).trans (mul_le_mul (hKU b hb) (S.dV b hb ω) (norm_nonneg _) (by positivity))
  have r1 := S.br hK hKU hKW hb ω
  have r2 := S.br hK hKU hKW hb' ω
  have t1 : ‖-(exp (-U b) * (v b ω - U b)) * lat_r v w U Wu b' ω‖ ≤
      K * (ε * ξ ω) * (3 * K ^ 2 * ε ^ 2 * ξ ω ^ 3) := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_neg]
    exact mul_le_mul (hd b hb) r2 (norm_nonneg _) (by positivity)
  have t2 : ‖lat_r v w U Wu b ω * (exp (-U b') * (v b' ω - U b'))‖ ≤
      (3 * K ^ 2 * ε ^ 2 * ξ ω ^ 3) * (K * (ε * ξ ω)) :=
    (norm_mul_le _ _).trans (mul_le_mul r1 (hd b' hb') (norm_nonneg _) (by positivity))
  have t3 : ‖lat_r v w U Wu b ω * lat_r v w U Wu b' ω‖ ≤
      (3 * K ^ 2 * ε ^ 2 * ξ ω ^ 3) * (3 * K ^ 2 * ε ^ 2 * ξ ω ^ 3) :=
    (norm_mul_le _ _).trans (mul_le_mul r1 r2 (norm_nonneg _) (by positivity))
  have t : ‖lat_E2 v w U Wu b b' ω‖ ≤ _ :=
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add t1 t2)) t3)
  refine t.trans ?_
  have x4 : ξ ω ^ 4 ≤ ξ ω ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
  have k3 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have e4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one h0 hε (by norm_num)
  have a1 : K ^ 3 * ε ^ 3 * ξ ω ^ 4 ≤ K ^ 4 * ε ^ 3 * ξ ω ^ 6 := by gcongr
  have a2 : K ^ 4 * ε ^ 4 * ξ ω ^ 6 ≤ K ^ 4 * ε ^ 3 * ξ ω ^ 6 := by gcongr
  nlinarith

/-- **Equation (two).** For `b`, `b'` (in the text `b ≠ b'`),
`E₊[δI(b) δI(b')] = e^(-U(b)-U(b')) (Cov₊[θV̂(b);θV̂(b')] + P(b)P(b')) + E₊[the other terms]`. -/
theorem _root_.Rg.lat_two {K : ℝ} (hK : 1 ≤ K) (hKU : ∀ b ∈ Λ, ‖exp (-U b)‖ ≤ K)
    (hKW : ∀ b ∈ Λ, ‖Wu b‖ ≤ K * ε ^ 2) (hε : ε ≤ 1) {b b' : ι} (hb : b ∈ Λ) (hb' : b' ∈ Λ) :
    ∫ ω, lat_dI v w U Wu b ω * lat_dI v w U Wu b' ω ∂μ =
      exp (-U b) * exp (-U b') * (lat_cov μ (v b) (v b') + P b * P b')
      + ∫ ω, lat_E2 v w U Wu b b' ω ∂μ := by
  have h0 := S.ε0
  have e : ∀ ω, lat_dI v w U Wu b ω * lat_dI v w U Wu b' ω =
      exp (-U b) * exp (-U b') * ((v b ω - U b) * (v b' ω - U b')) + lat_E2 v w U Wu b b' ω := by
    intro ω; rw [dI_eq2, dI_eq2, lat_E2]; ring
  simp only [e]
  have i2 := (S.bd (S.mE2 hb hb') (by positivity) le_rfl (S.bE2 hK hKU hKW hε hb hb')).1
  rw [integral_add ((S.idd hb hb').const_mul _) i2, integral_const_mul_of_integrable (S.idd hb hb'),
    S.cov_eq hb hb']
  ring

end lat_Step

end Rg
