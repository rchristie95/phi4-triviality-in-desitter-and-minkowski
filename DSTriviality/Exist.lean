module

public import DSTriviality.Bridge

/-!
# States and scaling limits exist, and the critical coupling is positive and finite

This completes `Bridge.lean`: the hypotheses of the one-page statement can be met, and the limits it speaks of exist along subsequences.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Current DSTriviality.Flat

namespace FlatTriviality

/-! ### The critical coupling -/

/-- The converse of `sub_of`. -/
lemma of_sub {ρ : Measure ℝ} (hρ : Spin.Law ρ) {J : ℝ≥0} (h : J ∈ Flat.Sub ρ) : Subcrit ρ J := by
  refine ⟨(∑' x, Flat.SS ρ J x).toReal, fun n => (ENNReal.ofReal_le_iff_le_toReal h).1 ?_⟩
  have z0 : (0 : Site) ∈ zb n := mem_zb.2 (by simp [nrm_zero])
  have e : ∀ x ∈ cube n, gibbs ρ J (cube n) (fun φ => φ 0 * φ x) = Spin.gV ρ (fl J) (zb n) x 0 := fun x hx => by
    have hx : x ∈ zb n := hx
    unfold Spin.gV Spin.G
    rw [dite_eq_left ⟨hx, z0⟩, cube_eq, ← gibbs_ev ρ J (zb n) (fl J) fun _ _ => rfl]
    congr 1
    ext φ
    simp only [z0, hx, dite_true]; ring
  rw [Finset.sum_congr rfl e, ENNReal.ofReal_sum_of_nonneg fun y _ => Spin.gV_nonneg hρ (K := fl J) fl_nonneg _ y 0]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (_root_.sum_le_tsum (cube n))
  exact le_iSup (fun V => ENNReal.ofReal (Spin.gV ρ (fl J) V x 0)) (zb n)

lemma crit_of {ρ : Measure ℝ} (hρ : Spin.Law ρ) (hL : GS.LiebLaw ρ) (fin : ∀ J x, Flat.SS ρ J x ≠ ∞) (bd : BddAbove (Flat.Sub ρ)) : HasCriticalCoupling ρ := by
  refine ⟨Jc ρ, NNReal.coe_pos.2 (Jc_pos hρ hL fin bd), fun J => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun J' h0 h1 => ?_⟩⟩⟩
  · have := NNReal.coe_le_coe.2 (le_Jc hρ bd h)
    rwa [Real.coe_toNNReal _ h.1.le] at this
  · lift J' to ℝ≥0 using h0
    exact of_sub hρ (lt_Jc hρ hL fin bd (NNReal.coe_lt_coe.1 (h1.trans_le h.2)))

theorem crit_ising : HasCriticalCoupling isingSpin := crit_of (Spin.ising_law 1) GS.lieb_ising fin_ising bdd_ising

lemma crit_phi_iff {l : ℝ} (hl : 0 < l) (b J : ℝ) : AtMostCritical (GS.nphi l (2 * b)) J ↔ AtMostCritical (phiSpin l b) J := by
  unfold AtMostCritical Subcrit
  simp only [gibbs_phi hl b]

theorem crit_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : HasCriticalCoupling (phiSpin l b) := by
  obtain ⟨c, c0, h⟩ := crit_of (GS.nphi_law (mu := 2 * b) hl) (GS.lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)
  exact ⟨c, c0, fun J => (crit_phi_iff hl b J).symm.trans (h J)⟩

/-! ### States -/

lemma law_phi {l : ℝ} (hl : 0 < l) (b : ℝ) (J : ℝ≥0) (V : Finset Site) (F : BoundedContinuousFunction (Site → ℝ) ℝ) :
    ∫ φ, F φ ∂(Phi4.law (2 * b) J 0 1 hl V : Measure (Site → ℝ)) = gibbs (phiSpin l b) J V F := by
  rw [Phi4.law_ev hl V (F := F) (f := fun φ => F (fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0)) F.continuous.measurable fun φ => rfl,
    gibbs_ev _ _ _ _ (cp_flat _), gibbs_phi hl b]

lemma phi_state {l : ℝ} (hl : 0 < l) (b : ℝ) {J : ℝ≥0} {μ : ProbabilityMeasure (Site → ℝ)} :
    State (phiSpin l b) J μ ↔ Phi4.IsState l (2 * b) J 0 1 μ := by
  constructor
  · rintro ⟨m, hm, st⟩
    exact ⟨hl, m, hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun k => (law_phi hl b J _ F).symm⟩
  · rintro ⟨_, m, hm, st⟩
    exact ⟨m, hm, fun F => (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 st F).congr fun k => law_phi hl b J _ F⟩

theorem states_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : StatesExist (phiSpin l b) := fun J hJ => by
  lift J to ℝ≥0 using hJ
  obtain ⟨μ, h⟩ := Phi4.exists_state (l := l) (mu := 2 * b) (J := J) (t := 0) (a := 1) hl le_rfl
  exact ⟨μ, (phi_state hl b).2 h⟩

theorem states_ising : StatesExist isingSpin := fun J hJ => by
  lift J to ℝ≥0 using hJ
  obtain ⟨μ, m, hm, h⟩ := Current.exists_state J 0 1
  refine ⟨μ.map inc, m, hm, fun F => ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, inc_emb.measurableEmbedding.integral_map]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h (F.compContinuous ⟨inc, inc_emb.continuous⟩)).congr fun k => law_inc J _ F

/-! ### Limits -/

/-- **Scaling limits exist**, for `φ⁴`. -/
theorem limits_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : LimitsExist (phiSpin l b) := by
  intro J hJ L hL μ hμ k f hc hs
  obtain ⟨s, h1, ν, h2⟩ := phi_near_limits (J := fun n => (J n).toNNReal) (L := L) (μ := μ) (f := f) (ns := id) hl (2 * b) hL (fun n => Real.toNNReal_pos.2 (hJ n).1)
    (fun n => le_Jc (GS.nphi_law hl) (bdd_phi hl _) ((crit_phi_iff hl b _).2 (hJ n)))
    (fun n => (phi_state hl b).1 (by rw [Real.coe_toNNReal _ (hJ n).1.le]; exact hμ n)) hc hs tendsto_id
  refine ⟨s, h1, ν, fun F => (h2 F).congr fun n => integral_congr_ae (ae_of_all _ fun σ => ?_)⟩
  simp only [id]
  congr 1; ext i
  unfold phT T phSig Sig Flat.pt
  rw [one_div, inv_mul_eq_div]; rfl

/-- **Scaling limits exist**, for Ising. -/
theorem limits_ising : LimitsExist isingSpin := by
  intro J hJ L hL μ hμ k f hc hs
  choose μ' s e using fun n => ising_state (J := (J n).toNNReal) (μ := μ n) (by rw [Real.coe_toNNReal _ (hJ n).1.le]; exact hμ n)
  obtain ⟨r, h1, ν, h2⟩ := ising_near_limits (J := fun n => (J n).toNNReal) (L := L) (μ := μ') (f := f) (ns := id) hL (fun n => Real.toNNReal_pos.2 (hJ n).1)
    (fun n => le_Jc (Spin.ising_law 1) bdd_ising (hJ n)) s hc hs tendsto_id
  refine ⟨r, h1, ν, fun F => (h2 F).congr fun n => ?_⟩
  rw [e (r n), inc_emb.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [id]
  congr 1; ext i
  unfold isT T isSig Sig Flat.pt
  rw [e (r n), inc_emb.measurableEmbedding.integral_map, one_div, inv_mul_eq_div]; rfl

end FlatTriviality
