import RealTime.SpecMink
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Where the total momentum lies

`tot_fwd`: the total momentum is in the closed forward cone.  `tot_zero`: it is zero only if there are no particles.  `tot_light`: for two or more particles it is almost everywhere not on the light
cone.  `tot_hit`, `one_hit`: every open set that meets the forward cone (the light cone) contains the total momentum of two particles (the momentum of one) with positive measure.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

section
variable {X : Type*} [MeasurableSpace X]

lemma mk_emb (n : ℕ) : MeasurableEmbedding fun p : Fin n → X => (⟨n, p⟩ : Conf X) := ⟨fun p q h => by simpa using h, mk_meas n, fun S hS => by
  refine MeasurableSpace.measurableSet_iInf.2 fun m => ?_
  change MeasurableSet ((fun p : Fin m → X => (⟨m, p⟩ : Conf X)) ⁻¹' _)
  by_cases e : m = n
  · subst e; rwa [Set.preimage_image_eq _ fun p q h => by simpa using h]
  · convert MeasurableSet.empty
    ext p; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
    rintro ⟨q, _, hq⟩; exact e (congrArg Sigma.fst hq).symm⟩

lemma ae_cm {μ : Measure X} {q : Conf X → Prop} : (∀ᵐ y ∂cm μ, q y) ↔ ∀ n, ∀ᵐ p ∂Measure.pi fun _ : Fin n => μ, q ⟨n, p⟩ := by
  rw [cm, Measure.ae_sum_iff]
  refine forall_congr' fun n => ?_
  rw [cmn, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)), (mk_emb n).ae_map_iff]

lemma num_meas (S : Set ℕ) : MeasurableSet {y : Conf X | y.1 ∈ S} := (conf_meas (f := fun y : Conf X => y.1) fun _ => measurable_const) (MeasurableSet.of_discrete (s := S))
end

lemma four_light (p : Mom) : fourMom p ∈ Light := by
  refine ⟨by simp [fourMom], ?_⟩
  have := EuclideanSpace.norm_sq_eq p
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at this
  simp [lorentzSq, fourMom]; linarith

lemma light_fwd : Light ⊆ Forward := fun _ h => ⟨h.1, h.2.ge⟩

lemma mdot_nonneg {p q : Fin 4 → ℝ} (hp : p ∈ Forward) (hq : q ∈ Forward) : 0 ≤ mdot p q := by
  obtain ⟨p0, pp⟩ := hp; obtain ⟨q0, qq⟩ := hq
  unfold lorentzSq at pp qq
  have cs : (p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 ≤ (p 0 * q 0) ^ 2 := by
    have h1 : (p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 ≤ (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
      nlinarith [sq_nonneg (p 1 * q 2 - p 2 * q 1), sq_nonneg (p 1 * q 3 - p 3 * q 1), sq_nonneg (p 2 * q 3 - p 3 * q 2)]
    refine h1.trans ?_
    rw [mul_pow]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (sq_nonneg _)
  have := abs_le_of_sq_le_sq cs (mul_nonneg p0 q0)
  unfold mdot; linarith [(abs_le.1 this).2]

lemma sq_add' (p q : Fin 4 → ℝ) : lorentzSq (p + q) = lorentzSq p + lorentzSq q + 2 * mdot p q := by simp only [lorentzSq, mdot, Pi.add_apply]; ring

lemma fwd_add {p q : Fin 4 → ℝ} (hp : p ∈ Forward) (hq : q ∈ Forward) : p + q ∈ Forward := by
  refine ⟨add_nonneg hp.1 hq.1, ?_⟩
  rw [sq_add']; linarith [hp.2, hq.2, mdot_nonneg hp hq]

lemma sum_fwd {ι : Type*} (s : Finset ι) (f : ι → Mom) : ∑ i ∈ s, fourMom (f i) ∈ Forward := by
  induction s using Finset.cons_induction with
  | empty => simp [Forward, lorentzSq]
  | cons i s h ih => rw [Finset.sum_cons]; exact fwd_add (light_fwd (four_light _)) ih

lemma tot_fwd (y : Conf Mom) : tot y ∈ Forward := sum_fwd _ _

lemma lsq_cont : Continuous lorentzSq := by unfold lorentzSq; fun_prop
lemma fwd_closed : IsClosed Forward := (isClosed_le continuous_const (continuous_apply 0)).inter (isClosed_le continuous_const lsq_cont)
lemma light_closed : IsClosed Light := (isClosed_le continuous_const (continuous_apply 0)).inter (isClosed_eq lsq_cont continuous_const)

lemma four_zero {p : Mom} (h : fourMom p = 0) : p = 0 := by
  have := congrFun h 0; simpa [fourMom] using this

lemma cone_zero : ∀ᵐ p ∂FlatTriviality.cone, p ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (cone_null (measure_singleton (0 : Mom)))

/-- The total momentum is zero only if there are no particles. -/
lemma tot_zero : ∀ᵐ y ∂cm FlatTriviality.cone, tot y = 0 ↔ y.1 = 0 := by
  refine ae_cm.2 fun n => ?_
  rcases n with _ | n
  · exact ae_of_all _ fun p => by simp [tot]
  · filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) => FlatTriviality.cone) 0).ae cone_zero] with p hp
    refine iff_of_false (fun h => hp ?_) (by simp)
    have h0 := congrFun h 0
    have e : tot ⟨n + 1, p⟩ 0 = ∑ i, ‖p i‖ := by simp [tot, fourMom]
    rw [e, Pi.zero_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _] at h0
    exact norm_eq_zero.1 (h0 0 (Finset.mem_univ _))

lemma ray_null {a : Mom} (ha : a ≠ 0) : ∀ᵐ q ∂FlatTriviality.cone, ⟪a, q⟫_ℝ < ‖a‖ * ‖q‖ := by
  have : (volume : Measure Mom) (Submodule.span ℝ {a} : Set Mom) = 0 := by
    refine Measure.addHaar_submodule _ _ fun h => ?_
    have := finrank_span_singleton (K := ℝ) ha
    rw [h, finrank_top, finrank_euclideanSpace_fin] at this; omega
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (cone_null this)] with q hq
  refine lt_of_le_of_ne (real_inner_le_norm a q) fun h => hq ?_
  rw [inner_eq_norm_mul_iff_real] at h
  refine Submodule.mem_span_singleton.2 ⟨‖a‖⁻¹ * ‖q‖, ?_⟩
  rw [mul_smul, h, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha), one_smul]

lemma mdot_four (p q : Mom) : mdot (fourMom p) (fourMom q) = ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ := by
  simp only [mdot, fourMom, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp; ring

lemma two_light {p q : Mom} (h : ⟪p, q⟫_ℝ < ‖p‖ * ‖q‖) {r : Fin 4 → ℝ} (hr : r ∈ Forward) : fourMom p + (fourMom q + r) ∉ Light := fun l => by
  have f := l.2
  have t := four_light p
  have t' := four_light q
  have m := mdot_nonneg (fwd_add (light_fwd t) (light_fwd t')) hr
  rw [← add_assoc, sq_add', sq_add', t.2, t'.2, mdot_four] at f
  linarith [hr.2]

lemma pair_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {R : X → X → Prop} (m : MeasurableSet {z : X × X | R z.1 z.2}) (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, R a b) (n : ℕ) :
    ∀ᵐ p ∂Measure.pi fun _ : Fin (n + 2) => μ, R (p 0) (p 1) := by
  have mp := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 2) => X) (fun _ => μ) 0).quasiMeasurePreserving
  have h' : ∀ᵐ z ∂μ.prod (Measure.pi fun _ : Fin (n + 1) => μ), R z.1 (z.2 0) := by
    have m' : Measurable fun z : X × (Fin (n + 1) → X) => (z.1, z.2 0) := by fun_prop
    refine (Measure.ae_prod_iff_ae_ae (m' m)).2 ?_
    filter_upwards [h] with a ha
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) => μ) 0).ae ha
  exact mp.ae h'

lemma pair_ne (n : ℕ) : ∀ᵐ p ∂Measure.pi fun _ : Fin (n + 2) => FlatTriviality.cone, ⟪p 0, p 1⟫_ℝ < ‖p 0‖ * ‖p 1‖ :=
  pair_ae (R := fun a b => ⟪a, b⟫_ℝ < ‖a‖ * ‖b‖) (measurableSet_lt (by fun_prop) (by fun_prop)) (cone_zero.mono fun _ ha => ray_null ha) n

lemma tot_two {n : ℕ} (p : Fin (n + 2) → Mom) : tot ⟨n + 2, p⟩ = fourMom (p 0) + (fourMom (p 1) + ∑ i : Fin n, fourMom (p i.succ.succ)) := by
  simp only [tot, Fin.sum_univ_succ]; rfl

/-- **Two or more massless particles have positive mass.** -/
lemma tot_light : ∀ᵐ y ∂cm FlatTriviality.cone, tot y ∈ Light ↔ y.1 ≤ 1 := by
  refine ae_cm.2 fun n => ?_
  rcases n with _ | _ | n
  · exact ae_of_all _ fun p => by simp [tot, Light, lorentzSq]
  · exact ae_of_all _ fun p => iff_of_true (by simpa [tot] using four_light (p 0)) (by simp)
  · filter_upwards [pair_ne n] with p hp
    exact iff_of_false (fun h => two_light hp (sum_fwd (Finset.univ : Finset (Fin n)) fun i => p i.succ.succ) (tot_two p ▸ h)) (by simp)

lemma spatial_norm (q : Fin 4 → ℝ) : ‖spatial q‖ ^ 2 = q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [spatial, Fin.sum_univ_three]

lemma light_four {q : Fin 4 → ℝ} (h : q ∈ Light) : fourMom (spatial q) = q := by
  have e : ‖spatial q‖ = q 0 := (sq_eq_sq₀ (norm_nonneg _) h.1).1 (by rw [spatial_norm]; have := h.2; unfold lorentzSq at this; linarith)
  ext i; fin_cases i <;> simp [fourMom, e] <;> simp [spatial]

/-- Every vector of the forward cone is the sum of two light-like vectors. -/
lemma fwd_two {q : Fin 4 → ℝ} (h : q ∈ Forward) : ∃ p p' : Mom, fourMom p + fourMom p' = q := by
  have le : ‖spatial q‖ ≤ q 0 := (sq_le_sq₀ (norm_nonneg _) h.1).1 (by rw [spatial_norm]; have := h.2; unfold lorentzSq at this; linarith)
  obtain ⟨u, u1, hu⟩ : ∃ u : Mom, ‖u‖ = 1 ∧ ‖spatial q‖ • u = spatial q := by
    by_cases z : spatial q = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by rw [z]; simp⟩
    · exact ⟨‖spatial q‖⁻¹ • spatial q, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 z)], by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 z), one_smul]⟩
  set r := ‖spatial q‖
  have r0 : 0 ≤ r := norm_nonneg _
  refine ⟨((q 0 + r) / 2) • u, (-((q 0 - r) / 2)) • u, ?_⟩
  have n1 : ‖((q 0 + r) / 2) • u‖ = (q 0 + r) / 2 := by rw [norm_smul, u1, mul_one, Real.norm_of_nonneg (by linarith [h.1])]
  have n2 : ‖(-((q 0 - r) / 2)) • u‖ = (q 0 - r) / 2 := by rw [norm_smul, u1, mul_one, norm_neg, Real.norm_of_nonneg (by linarith)]
  have c : ∀ i, r * u i = spatial q i := fun i => by rw [← hu]; rfl
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  simp [spatial] at c0 c1 c2
  ext i; fin_cases i
  · change ‖((q 0 + r) / 2) • u‖ + ‖(-((q 0 - r) / 2)) • u‖ = q 0
    rw [n1, n2]; ring
  · simp [fourMom]; linarith
  · simp [fourMom]; linarith
  · simp [fourMom]; linarith

/-- The total momentum of two particles hits every open set that meets the forward cone. -/
lemma tot_hit {O : Set (Fin 4 → ℝ)} (o : IsOpen O) {q : Fin 4 → ℝ} (hq : q ∈ O) (hf : q ∈ Forward) : ¬ ∀ᵐ y ∂cm FlatTriviality.cone, tot y ∉ O := fun h => by
  have h2 := ae_cm.1 h 2
  have c : Continuous fun p : Fin 2 → Mom => fourMom (p 0) + fourMom (p 1) := (four_cont.comp (continuous_apply 0)).add (four_cont.comp (continuous_apply 1))
  obtain ⟨a, b, e⟩ := fwd_two hf
  refine (o.preimage c).measure_ne_zero (Measure.pi fun _ : Fin 2 => FlatTriviality.cone) ⟨![a, b], ?_⟩ ?_
  · change fourMom a + fourMom b ∈ O; rwa [e]
  · refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h2] with p hp
    simpa [tot] using hp

lemma one_hit {O : Set (Fin 4 → ℝ)} (o : IsOpen O) {q : Fin 4 → ℝ} (hq : q ∈ O) (hf : q ∈ Light) : ¬ ∀ᵐ p ∂FlatTriviality.cone, fourMom p ∉ O := fun h =>
  (o.preimage four_cont).measure_ne_zero FlatTriviality.cone ⟨spatial q, by change fourMom _ ∈ O; rwa [light_four hf]⟩ (measure_eq_zero_iff_ae_notMem.2 h)

/-- A square-integrable function without zeros. -/
lemma pos_vec {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] : ∃ φ : Lp ℂ 2 μ, ∀ᵐ x ∂μ, φ x ≠ 0 := by
  obtain ⟨g, g0, gm, gi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ (ε := 1) one_ne_zero
  have m : MemLp (fun x => ((√(g x) : ℝ) : ℂ)) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
    have : Integrable (fun x => (g x : ℝ)) μ := ⟨by fun_prop, by
      rw [HasFiniteIntegral]; simpa using gi.trans ENNReal.one_lt_top⟩
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact (Real.sq_sqrt (g x).2).symm
  refine ⟨m.toLp _, ?_⟩
  filter_upwards [m.coeFn_toLp] with x hx
  rw [hx, Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 (by exact_mod_cast g0 x)).ne'

end RealTime.Spec
