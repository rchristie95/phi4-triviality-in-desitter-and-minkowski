module

public import DSTriviality.Exist

/-!
# The theorems of `Challenge.lean`

The definitions are in `DSTriviality/Statement.lean`, word for word as in `Challenge.lean`.  The proofs are in `DSTriviality/Bridge.lean` and `DSTriviality/Exist.lean`,
which derive the statements from the theorems of `DSTriviality/NearThm.lean` and `DSTriviality/NonZero.lean`.
-/

@[expose] public section

namespace FlatTriviality

theorem ising_gaussian : LimitsGaussian isingSpin := adc_ising

theorem phi_gaussian {l : ℝ} (hl : 0 < l) (b : ℝ) : LimitsGaussian (phiSpin l b) := adc_phi hl b

theorem ising_nonzero : LimitsNonzero isingSpin := adc_ising_nonzero

theorem phi_nonzero {l : ℝ} (hl : 0 < l) (b : ℝ) : LimitsNonzero (phiSpin l b) := adc_phi_nonzero hl b

theorem ising_limits_exist : LimitsExist isingSpin := limits_ising

theorem phi_limits_exist {l : ℝ} (hl : 0 < l) (b : ℝ) : LimitsExist (phiSpin l b) := limits_phi hl b

theorem ising_states_exist : StatesExist isingSpin := states_ising

theorem phi_states_exist {l : ℝ} (hl : 0 < l) (b : ℝ) : StatesExist (phiSpin l b) := states_phi hl b

theorem ising_critical_coupling : HasCriticalCoupling isingSpin := crit_ising

theorem phi_critical_coupling {l : ℝ} (hl : 0 < l) (b : ℝ) : HasCriticalCoupling (phiSpin l b) := crit_phi hl b

end FlatTriviality
