module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import DSTriviality.SeqLim
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak limits, exponential moments and quadratic forms

`gauss_mgf`: exponential moments of a Gaussian law on `ℝ^κ`.  `weak_exp`: weak convergence and bounded second moments of `g ≥ 0` give convergence of `∫ g`.  `tight_sub`: bounded second moments give a weakly convergent
subsequence.  `quad_fit`: a function that is asymptotically linear plus quadratic and lies between `0` and `C r²` on the axes is asymptotically quadratic.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

section gauss
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem gauss_mgf (μ : Measure (EuclideanSpace ℝ κ)) [IsGaussian μ] : ∃ (l : κ → ℝ) (S : κ → κ → ℝ), (∀ i j, S i j = S j i) ∧
    ∀ a : κ → ℝ, Integrable (fun x : EuclideanSpace ℝ κ => Real.exp (∑ i, a i * x i)) μ ∧ ∫ x, Real.exp (∑ i, a i * x i) ∂μ = Real.exp (∑ i, a i * l i + qf S a a / 2) := by
  have m2 : MemLp id 2 μ := IsGaussian.memLp_two_id
  have i1 : Integrable (fun x : EuclideanSpace ℝ κ => x) μ := IsGaussian.integrable_id
  refine ⟨fun i => (∫ x, x ∂μ) i, fun i j => covarianceBilin μ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1), fun i j => covarianceBilin_comm _ _, fun a => ?_⟩
  set A : EuclideanSpace ℝ κ := WithLp.toLp 2 a with hA
  set L : StrongDual ℝ (EuclideanSpace ℝ κ) := innerSL ℝ A with hL
  have Lx : ∀ x : EuclideanSpace ℝ κ, L x = ∑ i, a i * x i := fun x => by
    rw [hL, innerSL_apply_apply, PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [hA, mul_comm]
  have mL := IsGaussian.map_eq_gaussianReal (μ := μ) L
  have Lm : AEMeasurable L μ := L.continuous.measurable.aemeasurable
  have e1 : μ[L] = ∑ i, a i * (∫ x, x ∂μ) i := by rw [← Lx]; exact L.integral_comp_comm i1
  have e2 : Var[L; μ] = qf (fun i j => covarianceBilin μ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) a a := by
    have h1 := covarianceBilin_self m2 A
    have h2 : A = ∑ i, a i • EuclideanSpace.single i (1:ℝ) := by
      ext j; simp [hA, Finset.sum_apply, Pi.single_apply]
    have h3 : Var[L; μ] = covarianceBilin μ A A := h1.symm
    rw [h3, h2]; unfold qf
    have r : ∀ (T : EuclideanSpace ℝ κ →L[ℝ] ℝ), T (∑ i, a i • EuclideanSpace.single i (1:ℝ)) = ∑ i, a i * T (EuclideanSpace.single i 1) := fun T => by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    rw [r, Finset.sum_congr rfl fun i _ => by rw [covarianceBilin_comm, r]]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [covarianceBilin_comm]; ring
  have v0 : 0 ≤ Var[L; μ] := variance_nonneg _ _
  have ig : Integrable (fun y : ℝ => Real.exp y) (μ.map L) := by
    rw [mL]; simpa using integrable_exp_mul_gaussianReal (μ := μ[L]) (v := (Var[L; μ]).toNNReal) 1
  constructor
  · have := (integrable_map_measure (by fun_prop) Lm).1 ig
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp, Lx]
  · have h := integral_map Lm (f := fun y : ℝ => Real.exp y) (by fun_prop)
    simp only [Lx] at h
    rw [← h, mL]
    have := congrFun (mgf_id_gaussianReal (μ := μ[L]) (v := (Var[L; μ]).toNNReal)) 1
    unfold mgf at this
    simp only [id, one_mul, mul_one, one_pow, Real.coe_toNNReal _ v0] at this
    rw [this, e1, e2]

end gauss

section weak
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

theorem weak_exp {μ : ℕ → Measure E} {μ' : Measure E} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure μ'] (h : WeakLim μ μ') {g : E → ℝ} (gc : Continuous g) (g0 : ∀ x, 0 ≤ g x) {C : ℝ}
    (i1 : ∀ n, Integrable g (μ n)) (i2 : ∀ n, Integrable (fun x => g x ^ 2) (μ n)) (b : ∀ n, ∫ x, g x ^ 2 ∂μ n ≤ C) (j1 : Integrable g μ') (j2 : Integrable (fun x => g x ^ 2) μ') (b' : ∫ x, g x ^ 2 ∂μ' ≤ C) :
    Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 (∫ x, g x ∂μ')) := by
  have C0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg _).trans b'
  -- truncation
  have key : ∀ (K : ℝ), 0 < K → ∀ (m : Measure E) [IsProbabilityMeasure m], Integrable g m → Integrable (fun x => g x ^ 2) m → ∫ x, g x ^ 2 ∂m ≤ C → |∫ x, g x ∂m - ∫ x, min (g x) K ∂m| ≤ C / K := by
    intro K K0 m _ a1 a2 a3
    have a4 : Integrable (fun x => min (g x) K) m := a1.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (g0 x) K0.le)]; exact min_le_left _ _)
    rw [← integral_sub a1 a4, abs_of_nonneg (integral_nonneg fun x => sub_nonneg.2 (min_le_left _ _))]
    refine le_trans ?_ (div_le_div_of_nonneg_right a3 K0.le)
    rw [← integral_div]
    refine integral_mono (a1.sub a4) (a2.div_const _) fun x => ?_
    dsimp only [Pi.sub_apply]
    rw [le_div_iff₀ K0]
    rcases le_total (g x) K with c | c
    · rw [min_eq_left c, sub_self, zero_mul]; positivity
    · rw [min_eq_right c]; nlinarith [g0 x]
  rw [Metric.tendsto_atTop']
  intro ε e0
  set K := 4 * (C + 1) / ε
  have K0 : 0 < K := by positivity
  have CK : C / K ≤ ε / 4 := by
    rw [div_le_iff₀ K0, show ε / 4 * K = C + 1 by simp only [K]; field_simp]; linarith
  let G : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (g x) K) (by fun_prop) K fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (g0 x) K0.le)]; exact min_le_right _ _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (h G) (ε / 4) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n (le_of_lt hn)
  have h2 := key K K0 (μ n) (i1 n) (i2 n) (b n)
  have h3 := key K K0 μ' j1 j2 b'
  rw [Real.dist_eq] at h1 ⊢
  change |∫ x, min (g x) K ∂μ n - ∫ x, min (g x) K ∂μ'| < _ at h1
  rw [abs_lt] at h1 ⊢; rw [abs_le] at h2 h3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end weak

theorem tight_sub {κ : Type} [Fintype κ] {μ : ℕ → Measure (EuclideanSpace ℝ κ)} [∀ n, IsProbabilityMeasure (μ n)] {C : ℝ} (i : ∀ n, Integrable (fun x : EuclideanSpace ℝ κ => ‖x‖ ^ 2) (μ n)) (b : ∀ n, ∫ x, ‖x‖ ^ 2 ∂μ n ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ μ' : Measure (EuclideanSpace ℝ κ), IsProbabilityMeasure μ' ∧ WeakLim (fun n => μ (σ n)) μ' := by
  have C0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg _).trans (b 0)
  set ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ κ) := fun n => ⟨μ n, inferInstance⟩
  have t : IsTightMeasureSet {((m : ProbabilityMeasure (EuclideanSpace ℝ κ)) : Measure (EuclideanSpace ℝ κ)) | m ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε e0
    by_cases et : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun m _ => by rw [et]; exact le_top⟩
    have r0 : 0 < ε.toReal := ENNReal.toReal_pos e0.ne' et
    set K := (C + 1) / ε.toReal
    have K0 : 0 < K := by positivity
    refine ⟨Metric.closedBall 0 (√K), isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change μ n _ ≤ ε
    have m := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x : EuclideanSpace ℝ κ => sq_nonneg ‖x‖) (i n) K
    have s : (Metric.closedBall (0 : EuclideanSpace ℝ κ) (√K))ᶜ ⊆ {x | K ≤ ‖x‖ ^ 2} := fun x hx => by
      rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
      exact ((Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) hx)).1 hx).le
    refine (measure_mono s).trans ?_
    rw [← ENNReal.ofReal_toReal et, ← ENNReal.ofReal_toReal (measure_ne_top (μ n) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have m' : (μ n).real {x | K ≤ ‖x‖ ^ 2} ≤ C / K := by rw [le_div_iff₀ K0, mul_comm]; exact m.trans (b n)
    refine m'.trans ?_
    rw [div_le_iff₀ K0, show ε.toReal * K = C + 1 by simp only [K]; field_simp]; linarith
  obtain ⟨m, -, σ, hσ, h⟩ := (isCompact_closure_of_isTightMeasureSet t).tendsto_subseq (x := ν) fun n => subset_closure ⟨n, rfl⟩
  exact ⟨σ, hσ, m, inferInstance, weakLim_iff.2 h⟩

/-! ### Quadratic forms -/

section quad
variable {J : Type*} [Fintype J] [DecidableEq J]

lemma qf_smul (q : J → J → ℝ) (r : ℝ) (u : J → ℝ) : qf q (r • u) (r • u) = r ^ 2 * qf q u u := by
  unfold qf; simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The basis vectors. -/
def ee (j : J) : J → ℝ := Pi.single j 1

lemma qf_ee (q : J → J → ℝ) (i j : J) : qf q (ee i) (ee j) = q i j := by
  unfold qf ee
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp), Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (by simp)]; simp

lemma qf_pair (q : J → J → ℝ) (i j : J) : qf q (ee i + ee j) (ee i + ee j) - qf q (ee i) (ee i) - qf q (ee j) (ee j) = q i j + q j i := by
  have : ∀ a b c d : J → ℝ, qf q (a + b) (c + d) = qf q a c + qf q a d + qf q b c + qf q b d := fun a b c d => by
    unfold qf; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this, qf_ee, qf_ee, qf_ee, qf_ee]; ring

/-- The quadratic form read off from the values at `e_i`, `e_i + e_j`. -/
def pol (c : (J → ℝ) → ℝ) (i j : J) : ℝ := c (ee i + ee j) - c (ee i) - c (ee j)

lemma pol_symm (c : (J → ℝ) → ℝ) (i j : J) : pol c i j = pol c j i := by unfold pol; rw [add_comm]; ring

lemma ee_nonneg (j i : J) : 0 ≤ ee j i := by unfold ee; rw [Pi.single_apply]; split_ifs <;> norm_num
lemma ee_le (j i : J) : ee j i ≤ 1 := by unfold ee; rw [Pi.single_apply]; split_ifs <;> norm_num

theorem quad_fit {c : ℕ → (J → ℝ) → ℝ} {C : ℝ} (hc : ∀ n j (r : ℝ), 0 ≤ r → 0 ≤ c n (r • ee j) ∧ c n (r • ee j) ≤ C * r ^ 2)
    (h : ∀ R : ℝ, 0 < R → ∃ (l : ℕ → J → ℝ) (q : ℕ → J → J → ℝ), ∀ u : J → ℝ, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ R) → Tendsto (fun n => c n u - (∑ j, u j * l n j + qf (q n) u u)) atTop (𝓝 0))
    (u : J → ℝ) (u0 : ∀ j, 0 ≤ u j) : Tendsto (fun n => c n u - qf (pol (c n)) u u / 2) atTop (𝓝 0) := by
  set R := 2 + ∑ j, u j
  have us : 0 ≤ ∑ j, u j := Finset.sum_nonneg fun j _ => u0 j
  obtain ⟨l, q, H⟩ := h R (by positivity)
  have uR : ∀ j, u j ≤ R := fun j => (Finset.single_le_sum (fun i _ => u0 i) (Finset.mem_univ j)).trans (by simp only [R]; linarith)
  have se : ∀ n j, ∑ i, ee j i * l n i = l n j := fun n j => by
    unfold ee; rw [Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (by simp)]; simp
  -- the linear form tends to zero
  have lz : ∀ j, Tendsto (fun n => l n j) atTop (𝓝 0) := fun j => by
    have C0 : 0 ≤ C := by have := hc 0 j 1 zero_le_one; have := this.1.trans this.2; simpa using this
    rw [Metric.tendsto_atTop']
    intro ε e0
    set r := min (1 / 2) (ε / (8 * (C + 1)))
    have r0 : 0 < r := lt_min (by norm_num) (by positivity)
    have r1 : r ≤ 1 / 2 := min_le_left _ _
    have r2 : 4 * C * r ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (ε / (8 * (C + 1)))) (by positivity : 0 ≤ 4 * C)
      refine this.trans ?_
      rw [show 4 * C * (ε / (8 * (C + 1))) = ε / 2 * (C / (C + 1)) by field_simp; ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have a1 := H (r • ee j) (fun i => mul_nonneg r0.le (ee_nonneg j i)) fun i => by
      have := mul_le_mul r1 (ee_le j i) (ee_nonneg j i) (by norm_num)
      simp only [Pi.smul_apply, smul_eq_mul, R]; linarith
    have a2 := H (ee j) (ee_nonneg j) fun i => by have := ee_le j i; simp only [R]; linarith
    have a3 := a1.sub (a2.const_mul (r ^ 2))
    rw [mul_zero, sub_zero] at a3
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 a3 (r * (ε / 8)) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n (le_of_lt hn)
    rw [Real.dist_eq, sub_zero] at h1 ⊢
    have e : c n (r • ee j) - (∑ i, (r • ee j) i * l n i + qf (q n) (r • ee j) (r • ee j)) - r ^ 2 * (c n (ee j) - (∑ i, ee j i * l n i + qf (q n) (ee j) (ee j)))
        = c n (r • ee j) - r ^ 2 * c n (ee j) - r * (1 - r) * l n j := by
      have : ∑ i, (r • ee j) i * l n i = r * l n j := by
        rw [← se n j, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
      rw [this, se, qf_smul]; ring
    rw [e, abs_lt] at h1
    have b1 := hc n j r r0.le
    have b2 := hc n j 1 zero_le_one
    rw [one_smul, one_pow, mul_one] at b2
    have b3 := mul_le_mul_of_nonneg_left b2.2 (sq_nonneg r)
    have b4 := mul_nonneg (sq_nonneg r) b2.1
    have g : r * ((1 - r) * |l n j|) ≤ r * (C * r + ε / 8) := by
      rcases abs_cases (l n j) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> nlinarith [h1.1, h1.2, b1.1, b1.2]
    have g2 := le_of_mul_le_mul_left g r0
    have g3 : 1 / 2 * |l n j| ≤ (1 - r) * |l n j| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have pz : ∀ i j, Tendsto (fun n => pol (c n) i j - (q n i j + q n j i)) atTop (𝓝 0) := fun i j => by
    have a1 := H (ee i + ee j) (fun a => add_nonneg (ee_nonneg i a) (ee_nonneg j a)) fun a => by have := ee_le i a; have := ee_le j a; simp only [Pi.add_apply, R]; linarith
    have a2 := H (ee i) (ee_nonneg i) fun a => by have := ee_le i a; simp only [R]; linarith
    have a3 := H (ee j) (ee_nonneg j) fun a => by have := ee_le j a; simp only [R]; linarith
    have := (a1.sub a2).sub a3
    rw [sub_zero, sub_zero] at this
    refine this.congr fun n => ?_
    have e : ∑ a, (ee i + ee j) a * l n a = l n i + l n j := by
      rw [← se n i, ← se n j, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply]; ring
    have := qf_pair (q n) i j
    rw [e, se, se]; unfold pol; linarith
  have t1 : Tendsto (fun n => ∑ j, u j * l n j) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun j _ => (lz j).const_mul (u j)
    simpa using this
  have t2 : Tendsto (fun n => ∑ i, ∑ j, u i * u j * (pol (c n) i j - (q n i j + q n j i))) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => (pz i j).const_mul (u i * u j)
    simpa using this
  have := ((H u u0 uR).add t1).sub (t2.div_const 2)
  simp only [zero_div, add_zero, sub_zero] at this
  refine this.congr fun n => ?_
  have e : ∑ i, ∑ j, u i * u j * (pol (c n) i j - (q n i j + q n j i)) = qf (pol (c n)) u u - 2 * qf (q n) u u := by
    have s : ∑ i, ∑ j, u i * u j * q n j i = qf (q n) u u := by
      unfold qf; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have s' : ∑ i, ∑ j, u i * u j * (pol (c n) i j - (q n i j + q n j i)) = qf (pol (c n)) u u - qf (q n) u u - ∑ i, ∑ j, u i * u j * q n j i := by
      unfold qf; simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [s', s]; ring
  rw [e]; ring

/-- Monotone functions that converge pointwise on the orthant to a continuous function converge along convergent arguments. -/
lemma mono_lim {c : ℕ → (J → ℝ) → ℝ} (m : ∀ n u v, (∀ j, 0 ≤ u j) → (∀ j, u j ≤ v j) → c n u ≤ c n v) {φ : (J → ℝ) → ℝ} (φc : Continuous φ) (h : ∀ u, (∀ j, 0 ≤ u j) → Tendsto (fun n => c n u) atTop (𝓝 (φ u)))
    {u : ℕ → J → ℝ} (u0 : ∀ n j, 0 ≤ u n j) {v : J → ℝ} (hu : Tendsto u atTop (𝓝 v)) : Tendsto (fun n => c n (u n)) atTop (𝓝 (φ v)) := by
  have v0 : ∀ j, 0 ≤ v j := fun j => ge_of_tendsto' (tendsto_pi_nhds.1 hu j) fun n => u0 n j
  rw [Metric.tendsto_atTop']
  intro ε e0
  obtain ⟨δ, d0, hδ⟩ := Metric.continuous_iff.1 φc v (ε / 2) (by positivity)
  set a : J → ℝ := fun j => v j + δ / 2
  set b : J → ℝ := fun j => max (v j - δ / 2) 0
  have da : dist a v < δ := lt_of_le_of_lt ((dist_pi_le_iff (by positivity : 0 ≤ δ / 2)).2 fun j => by simp only [a]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]) (by linarith)
  have db : dist b v < δ := lt_of_le_of_lt ((dist_pi_le_iff (by positivity : 0 ≤ δ / 2)).2 fun j => by
    simp only [b]; rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [le_max_left (v j - δ / 2) 0], by linarith [max_le (show v j - δ / 2 ≤ v j + δ / 2 by linarith) (show 0 ≤ v j + δ / 2 by linarith [v0 j])]⟩) (by linarith)
  have h1 := Metric.tendsto_nhds.1 (h a fun j => by have := v0 j; simp only [a]; linarith) (ε / 2) (by positivity)
  have h2 := Metric.tendsto_nhds.1 (h b fun j => le_max_right _ _) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1.and h2).and (Metric.tendsto_nhds.1 hu (δ / 2) (by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨p1, p2⟩, p3⟩ := hN n (le_of_lt hn)
  have p4 := fun j => abs_lt.1 (((dist_le_pi_dist (u n) v j).trans_lt p3))
  have q1 := m n (u n) a (u0 n) fun j => by have := (p4 j).2; simp only [a]; linarith
  have q2 := m n b (u n) (fun j => le_max_right _ _) fun j => max_le (by linarith [(p4 j).1]) (u0 n j)
  have r1 := hδ a da
  have r2 := hδ b db
  rw [Real.dist_eq, abs_lt] at *
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, r1.1, r1.2, r2.1, r2.2]

end quad

end DSTriviality.Src
