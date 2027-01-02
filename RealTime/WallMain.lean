import RealTime.WallSoft

/-!
# The half-space at the critical coupling and `M² = -2`: what is proved

See `WallStatement.lean` for the statements.  Unconditional: `wall_below_*` (the limits are not zero, decay no faster at the boundary than the field with `Δ = 2`, and no gap in the real-time theory), `wall_criterion_*`, `wall_slow_*` (the limit
is the free field with `Δ = 2` exactly if the upper bound holds), `two_theory`.  **Conditional** on the upper bound `UpperSmall` (or `Soft.HalfUpper`), which is not proved in the `Wall` files but in `RealTime/SoftUpper.lean` (there `Soft.wall_free` is the theorem without hypotheses): `wall_free_of_upper`, `wall_free_of_soft`.
-/

open FlatTriviality RealTime.AdsT DSTriviality DSTriviality.Flat RealTime.Gap

namespace RealTime.Wall

theorem wall_below_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : WallBelow (phiSpin l b) phiK := wall_below (conf_phi hl b)
theorem wall_below_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : WallBelow (phiSpin l b) isingK := wall_below (conf_phi_bond hl b)
theorem wall_below_ising : WallBelow isingSpin isingK := wall_below conf_ising
theorem wall_below_small : WallBelowSmall phiK := below_small fun A => A.ads.1
theorem wall_below_small_bond : WallBelowSmall isingK := below_small fun A => A.ads.2

theorem wall_criterion_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : WallCriterion (phiSpin l b) phiK := wall_criterion goodK_phi mass_phi (pk_phi hl b) (conf_phi hl b)
theorem wall_criterion_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : WallCriterion (phiSpin l b) isingK := wall_criterion goodK_ising mass_ising (pk_phi hl b) (conf_phi_bond hl b)
theorem wall_criterion_ising : WallCriterion isingSpin isingK := wall_criterion goodK_ising mass_ising pk_ising conf_ising
theorem wall_criterion_small : WallCriterionSmall phiK := criterion_small goodK_phi mass_phi fun A => A.ads.1
theorem wall_criterion_small_bond : WallCriterionSmall isingK := criterion_small goodK_ising mass_ising fun A => A.ads.2

theorem wall_slow_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : WallSlow (phiSpin l b) phiK := wall_slow (mod_phi hl b) (good_phi hl b) (good2_phi hl b) le_phi flat_phiK
theorem wall_slow_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : WallSlow (phiSpin l b) isingK := wall_slow (mod_phi hl b) (good_phi hl b) (good2_phi hl b) le_ising flat_isingK
theorem wall_slow_ising : WallSlow isingSpin isingK := wall_slow mod_ising good_ising good2_ising le_ising flat_isingK

end RealTime.Wall
