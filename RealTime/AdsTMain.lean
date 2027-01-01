import RealTime.AdsTConf

/-!
# Real time in anti-de Sitter space: the theorems

The statements are in `AdsTStatement.lean`, the definitions in `AdsTDefs.lean`.
-/

open FlatTriviality

namespace RealTime.AdsT

/-- **`φ⁴` in anti-de Sitter space in real time**, `M²_n ≥ -2` in the site term, all couplings at most critical. -/
theorem time_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsTime (phiSpin l b) phiK := ads_time (goodK_phi) (good_phi hl b) (good2_phi hl b) mass_phi

/-- The same with the mass in the couplings. -/
theorem time_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsTime (phiSpin l b) isingK := ads_time goodK_ising (good_phi hl b) (good2_phi hl b) mass_ising

/-- **Ising spins.** -/
theorem time_ising : AdsTime isingSpin isingK := ads_time goodK_ising good_ising good2_ising mass_ising

/-- **`φ⁴` models with parameters that change with the scale.** -/
theorem time_seq : AdsTimeSeq phiK := ads_time_seq goodK_phi mass_phi

theorem time_seq_bond : AdsTimeSeq isingK := ads_time_seq goodK_ising mass_ising

/-- **Particles at the critical coupling.** -/
theorem particle_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsParticle (phiSpin l b) phiK := ads_particle (good_phi hl b) (good2_phi hl b) goodK_phi mass_phi (conf_phi hl b).1 (cov_phi hl b)

theorem particle_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsParticle (phiSpin l b) isingK := ads_particle (good_phi hl b) (good2_phi hl b) goodK_ising mass_ising (conf_phi hl b).1 (cov_phi hl b)

theorem particle_ising : AdsParticle isingSpin isingK := ads_particle good_ising good2_ising goodK_ising mass_ising conf_ising.1 cov_ising

/-- **`M² = -2`: between two free fields.** -/
theorem conf_time_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsConfTime (phiSpin l b) phiK := ads_conf_time (time_phi hl b) (conf_phi hl b)

theorem conf_time_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsConfTime (phiSpin l b) isingK := ads_conf_time (time_phi_bond hl b) (conf_phi_bond hl b)

theorem conf_time_ising : AdsConfTime isingSpin isingK := ads_conf_time time_ising conf_ising

/-- **The free fields of mass `M² = Δ(Δ - 3)`, `Δ > 1/2`, in real time, with dilatations.** -/
theorem free_time : AdsFreeTime := ads_free_time

/-- **Limits at weak coupling in real time, for all `Δ > 1/2`.** -/
theorem weak_time : AdsWeakTime := ads_weak_time

/-- **Limits at vanishing coupling with `M²` near `-2`, in real time.** -/
theorem small_time : AdsSmallTime := ads_small_time

end RealTime.AdsT
