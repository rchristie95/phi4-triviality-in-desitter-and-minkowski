module

public import DSTriviality.StatementLawSeq
public import DSTriviality.BridgeAdS2

/-!
# Flat space and anti-de Sitter space, for `φ⁴` models that change with the spacing

The statements of `StatementLawSeq.lean`, from the general theorems in `BridgeAdS.lean` and `BridgeAdS2.lean`, and `W/S² → 0` for all couplings up to the critical one, uniformly in the
law (`w_all`, `phi_near_triv_seq` in `NearThm.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom

namespace FlatTriviality

/-- **Flat space, for `φ⁴` models that change with the spacing.** -/
theorem flat_seq : FlatSeq := by
  intro l b J hl hJ L hL μ hμ k f hc hs ν lim c
  have J0 : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (hJ n).1
  have Jl := fun n => crit_phi_le (hl n) (b n) (hJ n)
  have st := fun n => state_phi (hl n) (b n) (hJ n).1 (hμ n)
  have lim' : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (fun i => phT (μ (id m)) (L (id m)) (f i) σ) ∂(μ (id m) : Measure Phi4.Cfg)) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ)))) := fun F => by
    refine (lim F).congr fun n => integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [id]
    congr 1; ext i
    unfold phT T phSig Sig Flat.pt
    rw [one_div, inv_mul_eq_div]; rfl
  have cp := cSl_pos
  exact ⟨phi_gauss_of (mu := fun n => 2 * b n) hL hl (phi_near_triv_seq hl hL J0 Jl) J0 (by positivity) (fun n hn => phi_low (hl n) (J0 n) (Jl n) (st n) hn) st hc hs tendsto_id lim' c,
    fun h0 h1 => phi_near_nonzero_seq (mu := fun n => 2 * b n) hl hL J0 Jl st hc hs tendsto_id lim' h0 h1⟩

lemma seq_allH {K : ℝ → ℝ → Site → Site → ℝ} {l b J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqB K l b J M2 L μ σ) :
    SeqH (fun n => phiSpin (l n) (b n)) (fun n => GS.nphi (l n) (2 * b n)) K J M2 L μ σ :=
  ⟨fun n => good_phi (s.quartic n) (b n), fun n => (s.crit n).1.le, s.mass, s.scale, s.flat, s.ads, flat_phi_seqL s.quartic s.crit s.scale s.flat⟩

lemma low_phi_allH {K : ℝ → ℝ → Site → Site → ℝ} (hK : Le K) (hM : MassLe K) : AdsLowAll K := by
  intro B f hf f0 fn
  simp only [TA_TT hf]
  rcases lt_or_ge B (-2) with h | h
  · exact ⟨1, one_pos, 0, fun l b J M2 L μ σ _ _ h1 h2 => by linarith⟩
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_unif
  obtain ⟨c, p, L₀, H⟩ := low_coreH (C := cSl * (81 * C₁)) hK hM one_cSl h hf f0 fn
  refine ⟨c, p, L₀, fun l b J M2 L μ σ hl crit m1 m2 LL sμ sσ => ?_⟩
  have fa := F (GS.nphi_law (mu := 2 * b) hl) (GS.lieb_phi hl _) (fin_phi hl _) (Flat.bdd_phi hl _)
  exact H (good_phi hl b) (good2_phi hl b) (low_from (GS.nphi_law hl) (GS.lieb_phi hl _) (fin_phi hl _) (Flat.bdd_phi hl _) fa.C1' (crit_phi_le hl b crit)) crit m1 m2 LL sμ sσ

lemma ads_seq {K : ℝ → ℝ → Site → Site → ℝ} (hK : Le K) (hM : MassLe K) : AdsSeq K := by
  intro l b J M2 L μ σ s
  have G := seq_allH s
  refine ⟨fun f hf => near_allH hK G hf, fun k f hf => ⟨exist_allH hK G hf, fun ν lim c => (gauss_var hK G hf lim c).imp fun _ h => h.1⟩, fun B hB => ?_⟩
  have lo : ∀ {f : (Fin 4 → ℝ) → ℝ}, Inside f → (∀ y, 0 ≤ f y) → (∃ y, f y ≠ 0) → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ∫ φ, TT (Sig (μ n) (L n)) (L n) (ww f) φ ^ 2 ∂(σ n : Measure Phi4.Cfg) := fun {f} hf f0 fn => by
    obtain ⟨c, c0, L₀, h⟩ := low_phi_allH hK hM B f hf f0 fn
    simp only [TA_TT hf] at h
    exact ⟨c, c0, (s.scale.eventually_ge_atTop L₀).mono fun n hn => h _ _ _ _ _ _ _ (s.quartic n) (s.crit n) (s.mass n) (hB n) hn (s.flat n) (s.ads n)⟩
  refine ⟨fun f hf f0 fn u => ?_, fun k f hf ν lim c c0 cn => ?_⟩
  · obtain ⟨c, c0, h⟩ := lo hf f0 fn
    exact normal_allH hK G hf c0 h u
  · obtain ⟨d, d0, hd⟩ := lo (comb_inside hf c) c0 cn
    exact nonzero_allH hK G hf lim c d0 hd

/-- **Anti-de Sitter space, for `φ⁴` models that change with the spacing**, the mass in a site term. -/
theorem ads_seq_site : AdsSeq phiK := ads_seq le_phi mass_phi

/-- **Anti-de Sitter space, for `φ⁴` models that change with the spacing**, the mass in the couplings. -/
theorem ads_seq_bond : AdsSeq isingK := ads_seq le_ising mass_ising

/-- **One lower bound for all `φ⁴` models up to their critical couplings**, the mass in a site term. -/
theorem ads_low_site : AdsLowAll phiK := low_phi_allH le_phi mass_phi

/-- **One lower bound for all `φ⁴` models up to their critical couplings**, the mass in the couplings. -/
theorem ads_low_bond : AdsLowAll isingK := low_phi_allH le_ising mass_ising

/-- **One `φ⁴` law, the mass in the couplings**: limits are Gaussian. -/
theorem ads_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : Ads (phiSpin l b) isingK := ads_all (good_phi hl b) le_ising

/-- **One `φ⁴` law, the mass in the couplings**: the limits are not zero. -/
theorem ads2_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : Ads2 (phiSpin l b) isingK := ads2_all (good_phi hl b) (good2_phi hl b) le_ising mass_ising

end FlatTriviality
