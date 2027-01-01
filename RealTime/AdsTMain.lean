import RealTime.AdsTConf
import RealTime.AdsTOne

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

/-- **Below the critical coupling there is no dynamics.** -/
theorem below_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsBelow (phiSpin l b) phiK := ads_below goodK_phi mass_phi (pk_phi hl b)

theorem below_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsBelow (phiSpin l b) isingK := ads_below goodK_ising mass_ising (pk_phi hl b)

theorem below_ising : AdsBelow isingSpin isingK := ads_below goodK_ising mass_ising pk_ising

/-- **Below the critical coupling, for bounded bare masses, the limit is exactly the white noise `(1/16) ∫ z⁻⁶ f h d⁴y`**, without a subsequence. -/
theorem noise_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsNoise (phiSpin l b) phiK := ads_noise goodK_phi mass_phi (pk_phi hl b)

theorem noise_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsNoise (phiSpin l b) isingK := ads_noise goodK_ising mass_ising (pk_phi hl b)

theorem noise_ising : AdsNoise isingSpin isingK := ads_noise goodK_ising mass_ising pk_ising

/-- **The white noise is a fixed point of the renormalisation group.** -/
theorem noise_rg : NoiseFixed := noise_fixed

/-- **The covariance determines the theory in real time**, up to unitary equivalence. -/
theorem theory_unique (C : HTest → HTest → ℝ) : OneTheory C := one_theory C

/-- **Particles at the critical coupling and in a window below it, for every positive test function.** -/
theorem particle_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsParticle (phiSpin l b) phiK := ads_particle goodK_phi mass_phi (pk_phi hl b)

theorem particle_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsParticle (phiSpin l b) isingK := ads_particle goodK_ising mass_ising (pk_phi hl b)

theorem particle_ising : AdsParticle isingSpin isingK := ads_particle goodK_ising mass_ising pk_ising

/-- **Particles under the condition `Spread`.** -/
theorem spread_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsSpread (phiSpin l b) phiK := ads_spread goodK_phi mass_phi (pk_phi hl b)

theorem spread_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsSpread (phiSpin l b) isingK := ads_spread goodK_ising mass_ising (pk_phi hl b)

theorem spread_ising : AdsSpread isingSpin isingK := ads_spread goodK_ising mass_ising pk_ising

/-- **Particles under the condition `Spread`, for `φ⁴` models with parameters that change with the scale.** -/
theorem spread_seq : AdsSpreadSeq phiK := ads_spread_seq goodK_phi mass_phi

theorem spread_seq_bond : AdsSpreadSeq isingK := ads_spread_seq goodK_ising mass_ising

/-- **The renormalisation group acts on the theories in real time: `H ↦ m H`.** -/
theorem rg_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsRg (phiSpin l b) phiK := ads_rg goodK_phi mass_phi (pk_phi hl b)

theorem rg_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsRg (phiSpin l b) isingK := ads_rg goodK_ising mass_ising (pk_phi hl b)

theorem rg_ising : AdsRg isingSpin isingK := ads_rg goodK_ising mass_ising pk_ising

/-- **The same for `φ⁴` models with parameters that change with the scale.** -/
theorem rg_seq : AdsRgSeq phiK := ads_rg_seq goodK_phi mass_phi

theorem rg_seq_bond : AdsRgSeq isingK := ads_rg_seq goodK_ising mass_ising

/-- **No anomalous dimension at the critical coupling.** -/
theorem rg_crit_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsRgCrit (phiSpin l b) phiK := ads_rg_crit goodK_phi mass_phi (pk_phi hl b)

theorem rg_crit_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsRgCrit (phiSpin l b) isingK := ads_rg_crit goodK_ising mass_ising (pk_phi hl b)

theorem rg_crit_ising : AdsRgCrit isingSpin isingK := ads_rg_crit goodK_ising mass_ising pk_ising

/-- **`M² = -2`: at least the free field with `Δ = 2`, at most the mean of the covariances for `Δ = 1` and `Δ = 2`.** -/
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
