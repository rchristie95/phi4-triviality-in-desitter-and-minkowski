import RealTime.WickMink
import RealTime.WickCrit

/-!
# The theorems of `WickStatement.lean`
-/

open FlatTriviality

namespace RealTime.Wick

open DSTriviality.Mink

/-- **Field operators on any Fock space**, with Wick's theorem. -/
theorem fock_fields : FockFields := by
  intro K _ _ H _ _ _ e W ip d hW
  have F : Fock e := ⟨ip, d⟩
  have hΦ : ∀ ψ, W (Complex.I • ψ) = Wey e (Complex.I • ψ) := fun ψ => F.ext fun χ => by rw [hW, Wey_e F]
  have cyc : Dense (Submodule.span ℂ (Set.range fun ψ => W (Complex.I • ψ) (e 0)) : Set H) := by
    have s : Dense (Set.range fun ψ : K => Complex.I • ψ) := (show Function.Surjective fun ψ : K => Complex.I • ψ from fun ψ => ⟨-Complex.I • ψ, by simp [smul_smul]⟩).denseRange
    have := Wey_cyclic F s
    rw [← Set.range_comp] at this
    simpa only [hΦ, Function.comp_def] using this
  exact ⟨_, _, _, field_ops F id (fun _ _ => rfl) (fun c ψ => (Complex.coe_smul c ψ).symm) hΦ cyc⟩

/-- **The critical Ising model**: the scaling limit on most scales has as its theory in real time a Wightman field on Minkowski space.  All Wightman functions are given by
Wick's theorem, and all `n`-point functions of the lattice fields converge to those of the Euclidean field. -/
theorem ising_minkowski : CritMinkowski isingSpin := crit_minkowski ok_ising crit_free_ising

/-- **The critical `φ⁴` models**, for any fixed `l > 0` and real `b`. -/
theorem phi_minkowski {l : ℝ} (hl : 0 < l) (b : ℝ) : CritMinkowski (phiSpin l b) := crit_minkowski (ok_phi hl b) (crit_free_phi hl b)

/-- The same for the lattice fields on the sphere and the field on de Sitter space, `M² = 2H²`. -/
theorem ising_de_sitter : CritDeSitter isingSpin := crit_de_sitter ok_ising sphere_free_ising
theorem phi_de_sitter {l : ℝ} (hl : 0 < l) (b : ℝ) : CritDeSitter (phiSpin l b) := crit_de_sitter (ok_phi hl b) (sphere_free_phi hl b)

/-- The same for the critical lattice fields on `ℤ⁴`, observed at `x₃ > 0`, and for their even and odd parts under `x₃ ↦ -x₃`, and the fields on anti-de Sitter space, `M² = -2`. -/
theorem ising_anti_de_sitter : CritAntiDeSitter isingSpin := crit_anti_de_sitter ok_ising conf_ising
theorem phi_anti_de_sitter {l : ℝ} (hl : 0 < l) (b : ℝ) : CritAntiDeSitter (phiSpin l b) := crit_anti_de_sitter (ok_phi hl b) (conf_phi hl b)

end RealTime.Wick
