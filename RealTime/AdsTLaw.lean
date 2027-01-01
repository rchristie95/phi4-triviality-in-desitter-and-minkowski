import RealTime.AdsTLat

/-!
# Convergence in law

`law_limit`: if the covariances of the normalised lattice fields converge to `C`, then the fields converge in law to the Gaussian field with covariance `C`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Dom DSTriviality.Flat DSTriviality.OS
open DSTriviality.Phi4 (Cfg)

namespace RealTime.AdsT

/-! ### The smeared field is linear -/

lemma TA_add (S : ℝ) {L : ℕ} (hL : 0 < L) (f g : HTest) (φ : Site → ℝ) : TA S L (f + g).1 φ = TA S L f.1 φ + TA S L g.1 φ := by
  rw [TA_sum S hL, TA_sum S hL, TA_sum S hL, wt_add]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

lemma TA_smul (S : ℝ) {L : ℕ} (hL : 0 < L) (c : ℝ) (f : HTest) (φ : Site → ℝ) : TA S L (c • f).1 φ = c * TA S L f.1 φ := by
  rw [TA_sum S hL, TA_sum S hL, wt_smul, Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.sum, Finsupp.sum, mul_sum]
  exact sum_congr rfl fun x _ => by rw [smul_eq_mul]; ring

lemma TA_comb (S : ℝ) {L : ℕ} (hL : 0 < L) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → HTest) (φ : Site → ℝ) : TA S L (∑ i ∈ s, c i • f i).1 φ = ∑ i ∈ s, c i * TA S L (f i).1 φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := TA_smul S hL 0 0 φ
    rw [zero_smul, zero_mul] at this
    rw [sum_empty, sum_empty]; exact this
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, TA_add S hL, TA_smul S hL, ih]

/-! ### Laws on `ℝ^k` -/

/-- A law on `ℝ^k` is determined by the laws of the linear combinations of the coordinates. -/
lemma law_ext {k : ℕ} {ν ν' : ProbabilityMeasure (Fin k → ℝ)} (h : ∀ c : Fin k → ℝ, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = (ν' : Measure (Fin k → ℝ)).map fun x => ∑ i, c i * x i) : ν = ν' := by
  have p1 : IsProbabilityMeasure (ν : Measure (Fin k → ℝ)) := ν.2
  have p2 : IsProbabilityMeasure (ν' : Measure (Fin k → ℝ)) := ν'.2
  have q : (ν : Measure (Fin k → ℝ)) = (ν' : Measure (Fin k → ℝ)) := ?_
  · exact Subtype.ext q
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have e : (L : (Fin k → ℝ) → ℝ) = fun x => ∑ i, L (Pi.single i 1) * x i := funext fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : Pi.single i (x i) = x i • (Pi.single i 1 : Fin k → ℝ) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have a := charFunDual_eq_charFun_map_one (μ := (ν : Measure (Fin k → ℝ))) L
  have b := charFunDual_eq_charFun_map_one (μ := (ν' : Measure (Fin k → ℝ))) L
  rw [a, b, e, h]

section seq
variable {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K)

/-- Subsequences. -/
lemma seq_sub {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) {ns : ℕ → ℕ} (h : Tendsto ns atTop atTop) :
    SeqH (ρ ∘ ns) (ρ' ∘ ns) K (J ∘ ns) (M2 ∘ ns) (L ∘ ns) (μ ∘ ns) (σ ∘ ns) :=
  ⟨fun n => s.good _, fun n => s.J0 _, fun n => s.mass _, s.scale.comp h, fun n => s.flat _, fun n => s.ads _, fun g gc gs g0 => by
    obtain ⟨K, e, he, hK⟩ := s.est g gc gs g0
    exact ⟨K, e ∘ ns, he.comp h, h.eventually hK⟩⟩

include hK

/-- The law of a limit. -/
lemma law_gauss {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) {C : HTest → HTest → ℝ} (hC : HalfCov C)
    (lim : ∀ f : HTest, Tendsto (fun i => ∫ φ, TA (Sig (μ i) (L i)) (L i) f.1 φ ^ 2 ∂(σ i : Measure Cfg)) atTop (𝓝 (C f f))) {k : ℕ} (f : Fin k → HTest) {ν : ProbabilityMeasure (Fin k → ℝ)}
    (hν : ToLaw L μ σ (fun i => (f i).1) ν) (c : Fin k → ℝ) : (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 (C (∑ i, c i • f i) (∑ i, c i • f i)).toNNReal := by
  have mc : Measurable fun x : Fin k → ℝ => ∑ i, c i * x i := by fun_prop
  have : IsProbabilityMeasure ((ν : Measure (Fin k → ℝ)).map fun x => ∑ i, c i * x i) := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  set F := ∑ i, c i • f i with hF
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [charFun_gaussianReal, charFun_apply_real, integral_map mc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), Real.coe_toNNReal _ (hC.nonneg F)]
  let E : BoundedContinuousFunction (Fin k → ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)) (by fun_prop) 1 fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have l1 := hν E
  have l2 := (near_allH hK.le s (f := (u • F).1) ⟨(u • F).1.continuous, (u • F).1.hasCompactSupport, (u • F).2⟩).2
  have l3 : Tendsto (fun n => (Real.exp (-(∫ φ, TA (Sig (μ n) (L n)) (L n) (u • F).1 φ ^ 2 ∂(σ n : Measure Cfg)) / 2) : ℂ)) atTop (𝓝 (Real.exp (-(C (u • F) (u • F)) / 2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((lim (u • F)).neg.div_const 2))
  have l4 := l2.add l3
  rw [zero_add] at l4
  have e := tendsto_nhds_unique l1 (l4.congr' ?_)
  · have e1 : ∫ x, Complex.exp ((u : ℂ) * ((∑ i, c i * x i : ℝ) : ℂ) * Complex.I) ∂(ν : Measure (Fin k → ℝ)) = ∫ x, E x ∂(ν : Measure (Fin k → ℝ)) :=
      integral_congr_ae (ae_of_all _ fun x => by change _ = Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I); rw [Complex.ofReal_mul])
    rw [e1, e, hC.smul, smul_r hC, Complex.ofReal_exp]
    congr 1
    push_cast; ring
  · filter_upwards [s.scale.eventually_gt_atTop 0] with n hn
    rw [sub_add_cancel]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    change Complex.exp (Complex.I * (TA (Sig (μ n) (L n)) (L n) (u • F).1 φ : ℝ)) = Complex.exp ((u * ∑ i, c i * TA (Sig (μ n) (L n)) (L n) (f i).1 φ : ℝ) * Complex.I)
    rw [TA_smul _ hn, hF, TA_comb _ hn, mul_comm]

/-- **Convergence in law to the Gaussian field with covariance `C`.** -/
theorem law_limit {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) {C : HTest → HTest → ℝ} (hC : HalfCov C)
    (lim : ∀ f : HTest, Tendsto (fun i => ∫ φ, TA (Sig (μ i) (L i)) (L i) f.1 φ ^ 2 ∂(σ i : Measure Cfg)) atTop (𝓝 (C f f))) {k : ℕ} (f : Fin k → HTest) :
    ∃ ν : ProbabilityMeasure (Fin k → ℝ), ToLaw L μ σ (fun i => (f i).1) ν ∧
      ∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (v : ℝ) = ∑ i, ∑ j, c i * c j * C (f i) (f j) ∧ (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  have hf : ∀ i, Inside (f i).1 := fun i => ⟨(f i).1.continuous, (f i).1.hasCompactSupport, (f i).2⟩
  have G : ∀ {ts : ℕ → ℕ}, Tendsto ts atTop atTop → ∀ {ν : ProbabilityMeasure (Fin k → ℝ)}, ToLaw (L ∘ ts) (μ ∘ ts) (σ ∘ ts) (fun i => (f i).1) ν →
      ∀ c : Fin k → ℝ, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 (C (∑ i, c i • f i) (∑ i, c i • f i)).toNNReal := fun {ts} ht {ν} hν c =>
    law_gauss hK (seq_sub s ht) hC (fun f => (lim f).comp ht) f hν c
  obtain ⟨t, ν, tm, hν⟩ := exist_allH hK.le s hf
  have gν := G tm.tendsto_atTop hν
  refine ⟨ν, fun F => tendsto_of_subseq_tendsto fun ts hts => ?_, fun c => ⟨_, ?_, gν c⟩⟩
  · obtain ⟨t', ν', tm', hν'⟩ := exist_allH hK.le (seq_sub s hts) hf
    have : ν' = ν := law_ext fun c => by rw [gν c, G (hts.comp tm'.tendsto_atTop) hν' c]
    subst this
    exact ⟨t', hν' F⟩
  · rw [Real.coe_toNNReal _ (hC.nonneg _), sum_l hC]
    refine sum_congr rfl fun i _ => ?_
    rw [hC.smul, sum_r hC, mul_sum]
    exact sum_congr rfl fun j _ => by rw [smul_r hC]; ring

end seq

end RealTime.AdsT
