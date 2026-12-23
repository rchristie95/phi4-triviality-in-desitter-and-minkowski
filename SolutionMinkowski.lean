module

public import DSTriviality.Exist
public import DSTriviality.BridgeCrit
public import DSTriviality.BridgeLorentz

/-!
# The theorems of `ChallengeMinkowski.lean`

The definitions are in `DSTriviality/Statement.lean`, `StatementMink.lean`, `StatementCrit.lean` and `StatementLorentz.lean`, word for word as in `ChallengeMinkowski.lean`.
The proofs are in `DSTriviality/BridgeCrit.lean`, `BridgeLorentz.lean` and `Exist.lean`.
-/

@[expose] public section

namespace FlatTriviality

theorem ising_crit_free : CritFree isingSpin := crit_free_ising

theorem phi_crit_free {l : ℝ} (hl : 0 < l) (b : ℝ) : CritFree (phiSpin l b) := crit_free_phi hl b

theorem massless_free_field : MasslessFree := massless_free

theorem minkowski_free_field : MinkowskiFree := minkowski_free

theorem ising_states_exist : StatesExist isingSpin := states_ising

theorem phi_states_exist {l : ℝ} (hl : 0 < l) (b : ℝ) : StatesExist (phiSpin l b) := states_phi hl b

end FlatTriviality
