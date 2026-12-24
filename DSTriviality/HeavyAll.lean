module

public import DSTriviality.StatementSphereAll
public import DSTriviality.BridgeSphere2
public import DSTriviality.UnifSmall

/-!
# The sphere with a heavier field, for `φ⁴` models that change with the spacing

The statements of `StatementSphereAll.lean`, from the general theorems in `BridgeSphere2.lean`, the constants common to all models (`facts_phi_unif`), and `W/S² → 0` for models that
change with the spacing (`phi_seq_small`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom

namespace FlatTriviality

lemma seq_all {K : ℝ → ℝ → ℝ → Site → Site → ℝ} {l b J a M2 : ℕ → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqA K l b J a M2 μ σ) :
    SeqG (fun n => phiSpin (l n) (b n)) (fun n => GS.nphi (l n) (2 * b n)) K J a M2 μ σ := by
  have e : J = fun n => ((Jc (GS.nphi (l n) (2 * b n)) : ℝ≥0) : ℝ) := funext fun n => (crit_nphi (s.quartic n) (b n) _).1 (s.crit n)
  refine ⟨fun n => good_phi (s.quartic n) (b n), fun n => (s.crit n).1.1.le, s.pos, s.lim, s.mass, s.flat, s.heavy, ?_, ?_⟩
  · obtain ⟨t₀, p, Sg, Tr⟩ := phi_seq_small
    refine flat_phi_seq (b := b) s.quartic s.pos (fun n => ?_) (Tr s.quartic s.lim (Eventually.of_forall fun n => ⟨s.pos n, le_rfl, by simpa using p.le⟩)).2
    have := s.flat n
    rwa [e] at this
  · refine (s.lim.eventually_le_const one_pos).mono fun n a1 => (up_phi (s.quartic n) (b n) (s.pos n) a1 ?_).1
    have := s.flat n
    rwa [e] at this

lemma low_phi_all {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (hK : LeS K) (hM : MassS K) : HeavyLowAll K := by
  intro T h h0 hp
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_unif
  obtain ⟨c, p, a₀, q, H⟩ := low_all (C := cSl * (81 * C₁)) hK hM one_cSl (mul_pos (by norm_num) cSl_pos : (0 : ℝ) < 500000000000 * cSl) T h h0 hp
  refine ⟨c, p, a₀, q, fun l b J a M2 μ σ hl crit a0 aa m1 m2 sμ sσ => ?_⟩
  have J0 := crit.1.1
  obtain rfl := (crit_nphi hl b J).1 crit
  have g2 := good2_phi hl b
  have f := F (GS.nphi_law (mu := 2 * b) hl) (GS.lieb_phi hl _) (fin_phi hl _) (Flat.bdd_phi hl _)
  refine H (good_phi hl b) g2.add g2.refl g2.fin J0 ?_ (fun a1 => ?_) a0 aa m1 m2 sσ
  · rw [Real.toNNReal_coe]
    exact low_from (GS.nphi_law hl) (GS.lieb_phi hl _) (fin_phi hl _) (Flat.bdd_phi hl _) f.C1' le_rfl
  · rw [Real.toNNReal_coe]
    exact up_phi hl b a0 a1 sμ

lemma heavy_seq {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (hK : LeS K) (hM : MassS K) : HeavySeq K := by
  intro l b J a M2 μ σ s
  have G := seq_all s
  refine ⟨fun h => near_all hK G h, fun k h => ⟨exist_all hK G h, fun ν lim c => (gauss_s hK G lim c).imp fun _ h => h.1⟩, fun T hT => ?_⟩
  have lo : ∀ {h : C(S4, ℝ)}, (∀ p, 0 ≤ h p) → (∃ p, h p ≠ 0) → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ)) := fun {h} h0 hp => by
    obtain ⟨c, c0, a₀, a00, k⟩ := low_phi_all hK hM T h h0 hp
    exact ⟨c, c0, (s.lim.eventually_le_const a00).mono fun n hn => k _ _ _ _ _ _ _ (s.quartic n) (s.crit n) (s.pos n) hn (s.mass n) (hT n) (s.flat n) (s.heavy n)⟩
  refine ⟨fun h h0 hp u => ?_, fun k h ν lim c c0 cn => ?_⟩
  · obtain ⟨c, c0, lw⟩ := lo h0 hp
    exact normal_all hK G c0 lw u
  · obtain ⟨v, e, hv⟩ := gauss_s hK G lim c
    obtain ⟨d, d0, hd⟩ := lo (h := comb c h) c0 cn
    exact ⟨v, by exact_mod_cast d0.trans_le (hv d hd), e⟩

/-- **`φ⁴` models that change with the spacing, the mass in a site term.** -/
theorem heavy_seq_site : HeavySeq siteK := heavy_seq le_site mass_site

/-- **`φ⁴` models that change with the spacing, the mass in the couplings.** -/
theorem heavy_seq_bond : HeavySeq bondK := heavy_seq le_bond mass_bond

/-- **One lower bound for all critical `φ⁴` models, the mass in a site term.** -/
theorem heavy_low_site : HeavyLowAll siteK := low_phi_all le_site mass_site

/-- **One lower bound for all critical `φ⁴` models, the mass in the couplings.** -/
theorem heavy_low_bond : HeavyLowAll bondK := low_phi_all le_bond mass_bond

end FlatTriviality
