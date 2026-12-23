module

public import DSTriviality.NonZero
public import DSTriviality.Statement

/-!
# The one-page statement follows from the theorems of the project

`adc_ising`, `adc_phi`: the theorem `LimitsGaussian` of `Statement.lean`, written by the same other AI session.  `adc_ising_nonzero`, `adc_phi_nonzero`: the limits are not zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Current DSTriviality.Flat

namespace FlatTriviality

lemma nbr_iff (x y : Site) : nbr x y ↔ Spin.nn x y := by
  unfold nbr Spin.nn
  rw [Fin.sum_univ_four]
  simp only [Fin.exists_fin_succ, Fin.forall_fin_succ, IsEmpty.exists_iff, IsEmpty.forall_iff, or_false, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
  simp only [show (Fin.succ 2 : Fin 4) = 3 from rfl, show (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 4) = 3 from rfl, show (Fin.succ (Fin.succ 0) : Fin 4) = 2 from rfl]
  simp (decide := true) only [ne_eq, not_true_eq_false, not_false_eq_true, false_implies, true_implies, true_and, and_true]
  omega

lemma cube_eq (n : ℕ) : cube n = zb n := rfl

open Classical in
lemma pair_eq (J : ℝ≥0) (V : Finset Site) (K : Site → Site → ℝ) (hK : ∀ x y, K x y = fl J x y) (φ : V → ℝ) :
    Real.exp (PhiFour.pair (fun x y : V => K x y) φ) = boltz J V φ := by
  unfold PhiFour.pair boltz
  congr 1
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change K x y * φ x * φ y = _
  rw [hK]
  unfold fl
  simp only [nbr_iff]
  split_ifs <;> ring

lemma gibbs_ev (ρ : Measure ℝ) (J : ℝ≥0) (V : Finset Site) (K : Site → Site → ℝ) (hK : ∀ x y, K x y = fl J x y) (F : (Site → ℝ) → ℝ) :
    Spin.ev ρ (fun x y : V => K x y) (fun φ => F (fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0)) = gibbs ρ J V F := by
  unfold Spin.ev gibbs Spin.free
  simp only [pair_eq J V K hK]

lemma cp_flat (J : ℝ≥0) (x y : Site) : GS.cp J 0 1 x y = fl J x y := by simp [GS.cp, Spin.cpl, fl]
lemma bond_flat (J : ℝ≥0) (x y : Site) : bond J 0 1 x y = fl J x y := by simp [bond, Spin.cpl, fl]

lemma nphi_eq {l : ℝ} (hl : 0 < l) (b : ℝ) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ GS.nphi l (2 * b) = c • phiSpin l b := by
  have p := GS.nrmz_pos (mu := 2 * b) hl
  refine ⟨ENNReal.ofReal (1 / GS.nrmz l (2 * b)), (ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top, ?_⟩
  unfold GS.nphi phiSpin
  rw [← withDensity_smul _ (by fun_prop)]
  congr 1
  ext s
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold GS.dens
  rw [div_eq_mul_one_div, mul_comm]
  congr 2; ring

instance (l b : ℝ) : SigmaFinite (phiSpin l b) := by unfold phiSpin; infer_instance

lemma pi_smul' {V : Type*} [Fintype V] (ν : Measure ℝ) {c : ℝ≥0∞} [SigmaFinite ν] [SigmaFinite (c • ν)] :
    Measure.pi (fun _ : V => c • ν) = (c ^ Fintype.card V) • Measure.pi fun _ : V => ν := by
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

lemma gibbs_smul (ν : Measure ℝ) {c : ℝ≥0∞} [SigmaFinite ν] [SigmaFinite (c • ν)] (c0 : c ≠ 0) (hc : c ≠ ∞) (J : ℝ) (V : Finset Site) (F : (Site → ℝ) → ℝ) :
    gibbs (c • ν) J V F = gibbs ν J V F := by
  unfold gibbs
  rw [pi_smul' ν, integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
  refine mul_div_mul_left _ _ (ENNReal.toReal_ne_zero.2 ⟨pow_ne_zero _ c0, ENNReal.pow_ne_top hc⟩)

lemma gibbs_phi {l : ℝ} (hl : 0 < l) (b : ℝ) (J : ℝ) (V : Finset Site) (F : (Site → ℝ) → ℝ) :
    gibbs (GS.nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := by
  obtain ⟨c, c0, c1, e⟩ := nphi_eq hl b
  have := (GS.nphi_law (mu := 2 * b) hl).fin
  rw [e] at this
  rw [e, gibbs_smul _ c0 c1]

lemma ising_eq : Spin.ising 1 = isingSpin := rfl

/-- The two definitions of the critical coupling. -/
lemma sub_of {ρ : Measure ℝ} (hρ : Spin.Law ρ) (J : ℝ≥0) (h : Subcrit ρ J) : J ∈ Flat.Sub ρ := by
  obtain ⟨C, hC⟩ := h
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  unfold Flat.SS Spin.gInf
  rw [ENNReal.finsetSum_iSup_of_monotone fun y V W h => ENNReal.ofReal_le_ofReal (Spin.gV_mono hρ fl_nonneg h y 0)]
  refine iSup_le fun V => ?_
  have g0 := fun W a b => Spin.gV_nonneg hρ (K := fl J) fl_nonneg W a b
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => g0 V y 0]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hC ((V ∪ s ∪ {0}).sup nrm)))
  set n := (V ∪ s ∪ {0}).sup nrm
  have sb : V ∪ s ∪ {0} ⊆ zb n := fun x hx => mem_zb.2 (Finset.le_sup (f := nrm) hx)
  have z0 : (0 : Site) ∈ zb n := sb (by simp)
  have e : ∀ x ∈ zb n, gibbs ρ J (cube n) (fun φ => φ 0 * φ x) = Spin.gV ρ (fl J) (zb n) x 0 := fun x hx => by
    unfold Spin.gV Spin.G
    rw [dite_eq_left ⟨hx, z0⟩, cube_eq, ← gibbs_ev ρ J (zb n) (fl J) fun _ _ => rfl]
    congr 1
    ext φ
    simp only [z0, hx, dite_true]; ring
  refine le_trans ?_ (Finset.sum_congr rfl e).ge
  calc _ ≤ ∑ y ∈ s, Spin.gV ρ (fl J) (zb n) y 0 := Finset.sum_le_sum fun y _ => Spin.gV_mono hρ fl_nonneg (fun a ha => sb (by simp [ha])) y 0
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => sb (by simp [ha])) fun _ _ _ => g0 _ _ _

lemma le_Jc {ρ : Measure ℝ} (hρ : Spin.Law ρ) (bd : BddAbove (Flat.Sub ρ)) {J : ℝ} (h : AtMostCritical ρ J) : J.toNNReal ≤ Jc ρ := by
  by_contra k
  obtain ⟨J', h1, h2⟩ := exists_between (not_le.1 k)
  have : (J' : ℝ) < J := by have := NNReal.coe_lt_coe.2 h2; rwa [Real.coe_toNNReal _ h.1.le] at this
  exact absurd (le_csSup bd (sub_of hρ J' (h.2 J' J'.2 this))) (not_le.2 h1)

/-- **The restated theorem holds for φ⁴.** -/
theorem adc_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : LimitsGaussian (phiSpin l b) := by
  intro J hJ L hL μ hμ k f hc hs ν lim c
  have g : ∀ J V F, gibbs (GS.nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := gibbs_phi hl b
  have cr : ∀ n, AtMostCritical (GS.nphi l (2 * b)) (J n) := fun n => by
    have := hJ n
    unfold AtMostCritical Subcrit at this ⊢
    simpa only [g] using this
  refine phi_near_gaussian (J := fun n => (J n).toNNReal) (L := L) (μ := μ) (f := f) (ns := id) hl (2 * b) hL (fun n => Real.toNNReal_pos.2 (hJ n).1)
    (fun n => le_Jc (GS.nphi_law hl) (bdd_phi hl _) (cr n)) (fun n => ?_) hc hs tendsto_id (ρ := ν) (fun F => ?_) c
  · obtain ⟨m, hm, st⟩ := hμ n
    refine ⟨hl, m, hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun k => ?_⟩
    rw [Phi4.law_ev hl (zb (m k)) (F := F) (f := fun φ => F (fun x => if h : x ∈ zb (m k) then φ ⟨x, h⟩ else 0)) F.continuous.measurable fun φ => rfl,
      gibbs_ev _ _ _ _ (cp_flat _), g, Real.coe_toNNReal _ (hJ n).1.le]
    rfl
  · refine (lim F).congr fun n => integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [id]
    congr 1; ext i
    unfold phT T phSig Sig Flat.pt
    rw [one_div, inv_mul_eq_div]; rfl

/-- **The limits are not zero**, for φ⁴. -/
theorem adc_phi_nonzero {l : ℝ} (hl : 0 < l) (b : ℝ) : LimitsNonzero (phiSpin l b) := by
  intro J hJ L hL μ hμ k f hc hs ν lim c h0 h1
  have g : ∀ J V F, gibbs (GS.nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := gibbs_phi hl b
  have cr : ∀ n, AtMostCritical (GS.nphi l (2 * b)) (J n) := fun n => by
    have := hJ n
    unfold AtMostCritical Subcrit at this ⊢
    simpa only [g] using this
  refine phi_near_nonzero (J := fun n => (J n).toNNReal) (L := L) (μ := μ) (f := f) (ns := id) hl (2 * b) hL (fun n => Real.toNNReal_pos.2 (hJ n).1)
    (fun n => le_Jc (GS.nphi_law hl) (bdd_phi hl _) (cr n)) (fun n => ?_) hc hs tendsto_id (ρ := ν) (c := c) (fun F => ?_) h0 h1
  · obtain ⟨m, hm, st⟩ := hμ n
    refine ⟨hl, m, hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun k => ?_⟩
    rw [Phi4.law_ev hl (zb (m k)) (F := F) (f := fun φ => F (fun x => if h : x ∈ zb (m k) then φ ⟨x, h⟩ else 0)) F.continuous.measurable fun φ => rfl,
      gibbs_ev _ _ _ _ (cp_flat _), g, Real.coe_toNNReal _ (hJ n).1.le]
    rfl
  · refine (lim F).congr fun n => integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [id]
    congr 1; ext i
    unfold phT T phSig Sig Flat.pt
    rw [one_div, inv_mul_eq_div]; rfl

/-! ### Ising -/

def inc (σ : Conf) : Site → ℝ := fun x => (σ x : ℝ)

lemma inc_emb : Topology.IsClosedEmbedding inc := by
  have c : Continuous inc := by unfold inc; fun_prop
  exact c.isClosedEmbedding fun a b h => funext fun x => Subtype.ext (congrFun h x)

lemma law_inc (J : ℝ≥0) (V : Finset Site) (F : BoundedContinuousFunction (Site → ℝ) ℝ) :
    ∫ σ, F (inc σ) ∂(Current.law J 0 1 V : Measure Conf) = gibbs isingSpin J V F := by
  rw [Current.law_ev J 0 1 V (F := fun σ => F (inc σ)) (f := fun φ => F (fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0)) ?_ fun s => ?_,
    gibbs_ev _ _ _ _ (bond_flat _), ising_eq]
  · refine F.continuous.measurable.comp (measurable_pi_iff.2 fun x => ?_)
    by_cases h : x ∈ V
    · simp only [h, dite_true]; fun_prop
    · simp only [h, dite_false]; fun_prop
  · congr 1; ext x
    unfold inc Current.ext
    split_ifs <;> rfl

lemma ising_state {J : ℝ≥0} {μ : ProbabilityMeasure (Site → ℝ)} (h : State isingSpin J μ) :
    ∃ μ' : ProbabilityMeasure Conf, IsState J 0 1 μ' ∧ (μ : Measure (Site → ℝ)) = (μ' : Measure Conf).map inc := by
  obtain ⟨m, hm, st⟩ := h
  obtain ⟨μ', φ, hφ, k⟩ := CompactSpace.tendsto_subseq fun n => Current.law J 0 1 (zb (m n))
  refine ⟨μ', ⟨m ∘ φ, hm.comp hφ.tendsto_atTop, k⟩, ?_⟩
  have : IsProbabilityMeasure ((μ' : Measure Conf).map inc) := (Measure.isProbabilityMeasure_map_iff inc_emb.continuous.measurable.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [inc_emb.measurableEmbedding.integral_map]
  refine tendsto_nhds_unique ((st F).comp hφ.tendsto_atTop) ?_
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 k (F.compContinuous ⟨inc, inc_emb.continuous⟩)).congr fun n => ?_
  exact law_inc J _ F

/-- **The restated theorem holds for Ising.** -/
theorem adc_ising : LimitsGaussian isingSpin := by
  intro J hJ L hL μ hμ k f hc hs ν lim c
  choose μ' s e using fun n => ising_state (J := (J n).toNNReal) (μ := μ n) (by rw [Real.coe_toNNReal _ (hJ n).1.le]; exact hμ n)
  refine ising_near_gaussian (J := fun n => (J n).toNNReal) (L := L) (μ := μ') (f := f) (ns := id) hL (fun n => Real.toNNReal_pos.2 (hJ n).1)
    (fun n => le_Jc (Spin.ising_law 1) bdd_ising (hJ n)) s hc hs tendsto_id (ρ := ν) (fun F => ?_) c
  refine (lim F).congr fun n => ?_
  rw [e n, inc_emb.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [id]
  congr 1; ext i
  unfold isT T isSig Sig Flat.pt
  rw [e n, inc_emb.measurableEmbedding.integral_map, one_div, inv_mul_eq_div]; rfl

/-- **The limits are not zero**, for Ising. -/
theorem adc_ising_nonzero : LimitsNonzero isingSpin := by
  intro J hJ L hL μ hμ k f hc hs ν lim c h0 h1
  choose μ' s e using fun n => ising_state (J := (J n).toNNReal) (μ := μ n) (by rw [Real.coe_toNNReal _ (hJ n).1.le]; exact hμ n)
  refine ising_near_nonzero (J := fun n => (J n).toNNReal) (L := L) (μ := μ') (f := f) (ns := id) hL (fun n => Real.toNNReal_pos.2 (hJ n).1)
    (fun n => le_Jc (Spin.ising_law 1) bdd_ising (hJ n)) s hc hs tendsto_id (ρ := ν) (c := c) (fun F => ?_) h0 h1
  refine (lim F).congr fun n => ?_
  rw [e n, inc_emb.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [id]
  congr 1; ext i
  unfold isT T isSig Sig Flat.pt
  rw [e n, inc_emb.measurableEmbedding.integral_map, one_div, inv_mul_eq_div]; rfl

end FlatTriviality
