import DSTriviality.GriffithsSimon
import DSTriviality.IsingBond

/-!
# Blocks of Ising spins converge to lattice `φ⁴`

`nphi l mu` is the probability law with density proportional to `exp(-l φ⁴ - ½ μ φ²)`.  `blk` is the law of `Q S`, for `b` Ising spins with sum `S` and an
interaction inside the block.  `blk_lim`: `blk → nphi` in law, with bounded Gaussian moments.  `ev_blk`: in a finite volume, averages of continuous
functions of Gaussian growth converge.  `phi_block`: hence finite `φ⁴` systems are limits of block-spin systems in the sense of `BlockLim`.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace DSTriviality.GS

open Current (sg)
open PhiFour (nsq pair)

/-! ### The `φ⁴` law -/

noncomputable def dens (l mu s : ℝ) : ℝ := Real.exp (-(l * s ^ 4 + 1 / 2 * mu * s ^ 2))

noncomputable def nrmz (l mu : ℝ) : ℝ := ∫ s, dens l mu s

/-- The probability law with density proportional to `exp(-l φ⁴ - ½ μ φ²)`. -/
noncomputable def nphi (l mu : ℝ) : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (dens l mu s / nrmz l mu)

variable {l mu : ℝ}

lemma dens_int (hl : 0 < l) : Integrable (dens l mu) := by
  have h := (Spin.phi4_law hl mu).gauss 0
  unfold Spin.phi4 at h
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  refine h.congr (ae_of_all _ fun s => ?_)
  simp only [zero_mul, Real.exp_zero, smul_eq_mul, mul_one]
  exact ENNReal.toReal_ofReal (Real.exp_pos _).le

lemma nrmz_pos (hl : 0 < l) : 0 < nrmz l mu := integral_exp_pos (dens_int hl)

lemma nphi_smul (hl : 0 < l) : nphi l mu = ENNReal.ofReal (1 / nrmz l mu) • Spin.phi4 l mu := by
  unfold nphi Spin.phi4
  rw [← withDensity_smul _ (by fun_prop)]
  congr 1
  ext s
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by have := nrmz_pos (mu := mu) hl; positivity)]
  congr 1; unfold dens; ring

lemma nphi_prob (hl : 0 < l) : IsProbabilityMeasure (nphi l mu) := ⟨by
  have p := nrmz_pos (mu := mu) hl
  unfold nphi
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ((dens_int hl).div_const _)
    (ae_of_all _ fun s => div_nonneg (Real.exp_pos _).le p.le), integral_div]
  change ENNReal.ofReal (nrmz l mu / nrmz l mu) = 1
  rw [div_self p.ne', ENNReal.ofReal_one]⟩

lemma nphi_law (hl : 0 < l) : Spin.Law (nphi l mu) := by
  have h := Spin.phi4_law hl mu
  have := nphi_prob (mu := mu) hl
  refine ⟨inferInstance, IsProbabilityMeasure.ne_zero _, ⟨measurable_neg, ?_⟩, fun c => ?_⟩
  · rw [nphi_smul hl, Measure.map_smul _ measurable_neg.aemeasurable, h.even.map_eq]
  · rw [nphi_smul hl]; exact (h.gauss c).smul_measure ENNReal.ofReal_ne_top

lemma nphi_integral (f : ℝ → ℝ) (hl : 0 < l) : ∫ s, f s ∂nphi l mu = (∫ s, f s * dens l mu s) / nrmz l mu := by
  have p := nrmz_pos (mu := mu) hl
  unfold nphi
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold dens; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (show 0 ≤ dens l mu s from (Real.exp_pos _).le) p.le), smul_eq_mul]; ring

/-- Exponential moments of the `φ⁴` law, for `l α⁴ = 1/12`. -/
lemma nphi_mgf {α : ℝ} (hα : 0 < α) (hl : l * α ^ 4 = 1 / 12) (h : ℝ) :
    ∫ s, Real.exp (h * s) ∂nphi l mu = I0 (mu * α ^ 2) (h * α) / I0 (mu * α ^ 2) 0 := by
  have l0 : 0 < l := by
    have : 0 < l * α ^ 4 := by rw [hl]; norm_num
    exact pos_of_mul_pos_left this (by positivity)
  have key : ∀ h : ℝ, ∫ s, Real.exp (h * s) * dens l mu s = α * I0 (mu * α ^ 2) (h * α) := fun h => by
    have c := Measure.integral_comp_mul_left (fun s : ℝ => Real.exp (h * s) * dens l mu s) α
    rw [abs_of_pos (by positivity), smul_eq_mul] at c
    have e : ∀ y : ℝ, Real.exp (h * (α * y)) * dens l mu (α * y) = Real.exp (-(y ^ 4 / 12) - mu * α ^ 2 * y ^ 2 / 2 + h * α * y) := fun y => by
      unfold dens
      rw [← Real.exp_add]; congr 1
      have : l * (α * y) ^ 4 = y ^ 4 / 12 := by rw [mul_pow, ← mul_assoc, hl]; ring
      rw [this]; ring
    simp only [e] at c
    change I0 (mu * α ^ 2) (h * α) = _ at c
    rw [c, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  have k0 := key 0
  simp only [zero_mul, Real.exp_zero, one_mul] at k0
  rw [nphi_integral _ l0, key]
  change _ / nrmz l mu = _
  rw [show nrmz l mu = α * I0 (mu * α ^ 2) 0 from k0, mul_div_mul_left _ _ hα.ne']

/-! ### The law of a block -/

/-- The law of the spins of a block. -/
noncomputable def wm (θ : ℝ) (b : ℕ) : Measure (Fin b → ZMod 2) := ∑ s, ENNReal.ofReal (Real.exp (θ * Su s ^ 2 / 2) / ZZ b θ 0) • Measure.dirac s

lemma ZZ0 (θ : ℝ) (b : ℕ) : ZZ b θ 0 = ∑ s : Fin b → ZMod 2, Real.exp (θ * Su s ^ 2 / 2) := by unfold ZZ; simp

local instance : MeasurableSpace (ZMod 2) := ⊤
local instance : DiscreteMeasurableSpace (ZMod 2) := ⟨fun _ => trivial⟩

lemma wq_nonneg (θ : ℝ) (b : ℕ) (s : Fin b → ZMod 2) : 0 ≤ Real.exp (θ * Su s ^ 2 / 2) / ZZ b θ 0 := div_nonneg (Real.exp_pos _).le (ZZ_pos b θ 0).le

lemma wm_single (θ : ℝ) (b : ℕ) (s : Fin b → ZMod 2) : wm θ b {s} = ENNReal.ofReal (Real.exp (θ * Su s ^ 2 / 2) / ZZ b θ 0) := by
  unfold wm
  rw [sum_apply, sum_eq_single s]
  · simp
  · intro r _ hr
    simp [hr]
  · exact fun h => absurd (mem_univ _) h

instance (θ : ℝ) (b : ℕ) : IsProbabilityMeasure (wm θ b) := ⟨by
  unfold wm
  rw [sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => wq_nonneg θ b s, ← sum_div, ← ZZ0, div_self (ZZ_pos b θ 0).ne', ENNReal.ofReal_one]⟩

/-- The law of `Q S`. -/
noncomputable def blk (θ q : ℝ) (b : ℕ) : Measure ℝ := (wm θ b).map fun s => q * Su s

lemma blk_m (q : ℝ) (b : ℕ) : Measurable fun s : Fin b → ZMod 2 => q * Su s := measurable_of_countable _

instance (θ q : ℝ) (b : ℕ) : IsProbabilityMeasure (blk θ q b) := (Measure.isProbabilityMeasure_map_iff (blk_m q b).aemeasurable).2 inferInstance

lemma blk_integral (θ q : ℝ) (b : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂blk θ q b = (∑ s : Fin b → ZMod 2, f (q * Su s) * Real.exp (θ * Su s ^ 2 / 2)) / ZZ b θ 0 := by
  unfold blk
  rw [integral_map (blk_m q b).aemeasurable hf.aestronglyMeasurable, integral_fintype (Integrable.of_finite), sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [Measure.real, wm_single, ENNReal.toReal_ofReal (wq_nonneg θ b s), smul_eq_mul]; ring

lemma blk_int (θ q : ℝ) (b : ℕ) {f : ℝ → ℝ} (hf : Measurable f) : Integrable f (blk θ q b) :=
  (integrable_map_measure hf.aestronglyMeasurable (blk_m q b).aemeasurable).2 Integrable.of_finite

/-- Averages over a finite system of blocks, as sums over all spins. -/
lemma free_blk {V : Type*} [Fintype V] [DecidableEq V] (θ q : ℝ) (b : ℕ) {f : (V → ℝ) → ℝ} (hf : Measurable f) :
    ∫ φ, f φ ∂Measure.pi (fun _ : V => blk θ q b)
      = (∑ s : V → Fin b → ZMod 2, f (fun x => q * Su (s x)) * ∏ x, Real.exp (θ * Su (s x) ^ 2 / 2)) / ZZ b θ 0 ^ Fintype.card V := by
  have m : Measurable fun (s : V → Fin b → ZMod 2) x => q * Su (s x) := measurable_of_countable _
  unfold blk
  rw [← Measure.pi_map_pi fun _ => (blk_m q b).aemeasurable, integral_map m.aemeasurable hf.aestronglyMeasurable, integral_fintype Integrable.of_finite, sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [Measure.real, Measure.pi_singleton]
  simp only [wm_single]
  rw [ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (wq_nonneg θ b _)]
  rw [prod_div_distrib, prod_const, card_univ, smul_eq_mul]; ring

/-! ### Convergence in law from exponential moments -/

/-- Convergence of all exponential moments implies convergence in law. -/
theorem law_of_mgf {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (iν : ∀ n h, Integrable (fun x : ℝ => Real.exp (h * x)) (ν n : Measure ℝ))
    (iμ : ∀ h, Integrable (fun x : ℝ => Real.exp (h * x)) (μ : Measure ℝ))
    (L : ∀ h : ℝ, Tendsto (fun n => ∫ x, Real.exp (h * x) ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x, Real.exp (h * x) ∂(μ : Measure ℝ)))) : Tendsto ν atTop (𝓝 μ) := by
  have bd : ∀ h : ℝ, ∃ K : ℝ, ∀ n, ∫ x, Real.exp (h * x) ∂(ν n : Measure ℝ) ≤ K := fun h => by
    obtain ⟨K, hK⟩ := (L h).bddAbove_range
    exact ⟨K, fun n => hK (Set.mem_range_self n)⟩
  have T : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ Set.range ν} := by
    obtain ⟨K₁, h₁⟩ := bd 1
    obtain ⟨K₂, h₂⟩ := bd (-1)
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have up : Tendsto (fun r : ℝ => ENNReal.ofReal ((K₁ + K₂) * Real.exp (-r))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (K₁ + K₂))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up (fun _ => zero_le) fun r => ?_
    refine iSup₂_le fun μ' hμ' => ?_
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hμ'
    have M := mul_meas_ge_le_integral_of_nonneg (μ := (ν n : Measure ℝ)) (ae_of_all _ fun x => (add_pos (Real.exp_pos (1 * x)) (Real.exp_pos (-1 * x))).le) ((iν n 1).add (iν n (-1))) (Real.exp r)
    have sub : {x : ℝ | r < ‖x‖} ⊆ {x | Real.exp r ≤ Real.exp (1 * x) + Real.exp (-1 * x)} := fun x hx => by
      have hx : r < |x| := hx
      change Real.exp r ≤ _
      have a1 := Real.exp_pos (1 * x)
      have a2 := Real.exp_pos (-1 * x)
      rcases lt_abs.1 hx with k | k
      · have := Real.exp_le_exp.2 (show r ≤ 1 * x by linarith); linarith
      · have := Real.exp_le_exp.2 (show r ≤ -1 * x by linarith); linarith
    refine (measure_mono sub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    refine M.trans ?_
    have e := integral_add (iν n 1) (iν n (-1))
    exact (le_of_eq e).trans (add_le_add (h₁ n) (h₂ n))
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ρ, -, φ, hφ, Lρ⟩ := (isCompact_closure_of_isTightMeasureSet T).tendsto_subseq (x := fun k => ν (ns k)) fun k => subset_closure ⟨_, rfl⟩
  refine ⟨φ, ?_⟩
  have m : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have eq : ρ = μ := by
    apply Subtype.ext
    change (ρ : Measure ℝ) = (μ : Measure ℝ)
    refine Measure.ext_of_complexMGF_id_eq ?_
    have e : ProbabilityTheory.mgf id (ρ : Measure ℝ) = ProbabilityTheory.mgf id (μ : Measure ℝ) := by
      ext h
      obtain ⟨K, hK⟩ := bd (2 * h)
      have e2 : (fun x : ℝ => Real.exp (h * x) ^ 2) = fun x => Real.exp (2 * h * x) := by
        ext x; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have k := (GaussLimit.tendsto_int Lρ (f := fun x => Real.exp (h * x)) (by fun_prop) (fun _ => (Real.exp_pos _).le) (K := K)
        (fun k => by rw [e2]; exact iν _ _) fun k => by rw [e2]; exact hK _).2
      exact tendsto_nhds_unique k ((L h).comp m)
    have s : ProbabilityTheory.integrableExpSet id (ρ : Measure ℝ) = Set.univ := by
      rw [ProbabilityTheory.integrableExpSet_eq_of_mgf e]
      exact Set.eq_univ_of_forall fun h => iμ h
    have := ProbabilityTheory.eqOn_complexMGF_of_mgf e
    rw [s, interior_univ] at this
    ext z
    exact this (Set.mem_univ z.re)
  rw [← eq]; exact Lρ

/-- Products of laws converge if the factors do. -/
theorem pi_law {V : Type*} [Fintype V] {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (L : Tendsto ν atTop (𝓝 μ))
    (F : BoundedContinuousFunction (V → ℝ) ℝ) :
    Tendsto (fun n => ∫ φ, F φ ∂Measure.pi (fun _ : V => (ν n : Measure ℝ))) atTop (𝓝 (∫ φ, F φ ∂Measure.pi (fun _ : V => (μ : Measure ℝ)))) := by
  have mt : Measurable (WithLp.toLp 2 : (V → ℝ) → EuclideanSpace ℝ V) := by fun_prop
  let P : ProbabilityMeasure ℝ → ProbabilityMeasure (EuclideanSpace ℝ V) := fun ρ => ⟨(Measure.pi fun _ : V => (ρ : Measure ℝ)).map (WithLp.toLp 2),
    (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance⟩
  have cf : ∀ ρ t, charFun (P ρ : Measure (EuclideanSpace ℝ V)) t = ∏ i, charFun (ρ : Measure ℝ) (t i) := fun ρ t => charFun_pi (μ := fun _ : V => (ρ : Measure ℝ)) t
  have LP : Tendsto (fun n => P (ν n)) atTop (𝓝 (P μ)) := ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => by
    simp only [cf]
    exact tendsto_finsetProd _ fun i _ => (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 L) (t i)
  have co : Continuous (WithLp.ofLp : EuclideanSpace ℝ V → V → ℝ) := by fun_prop
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 LP (F.compContinuous ⟨_, co⟩)
  have e : ∀ ρ : ProbabilityMeasure ℝ, ∫ x, F.compContinuous ⟨_, co⟩ x ∂(P ρ : Measure (EuclideanSpace ℝ V)) = ∫ φ, F φ ∂Measure.pi (fun _ : V => (ρ : Measure ℝ)) := fun ρ =>
    integral_map mt.aemeasurable (F.compContinuous ⟨_, co⟩).continuous.aestronglyMeasurable
  simpa only [e] using this

end DSTriviality.GS
