import RealTime.KmsConcM
import DSTriviality.BridgeCurved
import DSTriviality.BridgeSphere

/-!
# The temperature of de Sitter space: the theorems

The statements are in `KmsStatement.lean`.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.Kms

open FlatTriviality

/-- **The observer in de Sitter space.** -/
theorem observer_holds : Observer := observer

/-- **De Sitter space is a thermal bath**, at the temperature `1/(2π)` and at no other. -/
theorem de_sitter_thermal : DeSitterThermal := by
  intro K _ _ _ k w U q P Λ l
  refine ⟨fun f hf g hg => particle_kms P l hf hg, ?_⟩
  intro H _ _ _ e Γ Φ F
  have W := field_weyl P F l
  have T := thermal_of_weyl W (fun f hf g hg => particle_kms P l hf hg) (by positivity)
  refine ⟨T, fun β hβ h => ?_⟩
  obtain ⟨f, hf, ne⟩ := patch_ne P l
  exact W.unique (time_mix P l) ne (Set.subset_centralizer_centralizer (Set.mem_image_of_mem Φ hf)) hβ (by positivity) h T

/-- **Return to equilibrium in de Sitter space.** -/
theorem de_sitter_relax : DeSitterRelax := by
  intro K _ _ _ k w U q P Λ l
  refine ⟨time_mix P l, ?_⟩
  intro H _ _ _ e Γ Φ F B hB x y
  exact ⟨(field_weyl P F l).relax (time_mix P l) F.e_dense hB x y (Or.inl rfl), (field_weyl P F l).relax (time_mix P l) F.e_dense hB x y (Or.inr rfl)⟩

/-- **The observer in de Sitter space has no state of lowest energy.** -/
theorem de_sitter_no_ground : DeSitterNoGround := by
  intro K _ _ _ k w U q P Λ l
  obtain ⟨φ, a, ha, h⟩ := time_sech P l
  refine ⟨no_ground ha h, ?_⟩
  intro H _ _ _ e Γ Φ F
  exact no_ground_exp ha (φ := e φ) fun s => by rw [F.Γ_e _ (time_isom l s), F.e_inner, h]

/-- **Planck's formula** for the observer in de Sitter space. -/
theorem de_sitter_planck_holds : DeSitterPlanck := de_sitter_planck

/-- **The Unruh effect for a detector.** -/
theorem unruh_planck_holds : UnruhPlanck := unruh_planck

/-- **The vacuum of Minkowski space is thermal in every wedge**, at the temperature `1/(2π)` and at no other. -/
theorem minkowski_thermal : MinkowskiThermal := by
  intro k w V E₁ P b Λ l
  refine ⟨fun f hf g hg => wedge_kms P b l hf hg, ?_⟩
  intro H _ _ _ e E Γ Φ F
  have W := wedge_weyl P F b l
  have T := thermal_of_weyl W (fun f hf g hg => wedge_kms P b l hf hg) (by positivity)
  refine ⟨T, fun β hβ h => ?_⟩
  obtain ⟨f, hf, ne⟩ := wedge_ne P b l
  exact W.unique (wedge_mix P b l) ne (Set.subset_centralizer_centralizer (Set.mem_image_of_mem Φ hf)) hβ (by positivity) h T

/-- **Return to equilibrium for the accelerated observer.** -/
theorem minkowski_relax : MinkowskiRelax := by
  intro k w V E₁ P b Λ l
  refine ⟨wedge_mix P b l, ?_⟩
  intro H _ _ _ e E Γ Φ F B hB x y
  exact ⟨(wedge_weyl P F b l).relax (wedge_mix P b l) F.e_dense hB x y (Or.inl rfl), (wedge_weyl P F b l).relax (wedge_mix P b l) F.e_dense hB x y (Or.inr rfl)⟩

/-- **The accelerated observer has no state of lowest energy.** -/
theorem minkowski_no_ground : MinkowskiNoGround := by
  intro k w V E₁ P b Λ l
  obtain ⟨φ, a, ha, h⟩ := wedge_sech P b l
  refine ⟨no_ground ha h, ?_⟩
  intro H _ _ _ e E Γ Φ F
  exact no_ground_exp ha (φ := e φ) fun s => by rw [F.Γ_e _ _ (timeM_lor l s), F.e_inner, h]

/-! ### The lattice model -/

/-- Whenever the lattice model on the sphere has the free field as its limit, this limit is thermal in real time. -/
theorem lattice_thermal {ρ : Measure ℝ} (h : SphereFree ρ) : LatticeThermal ρ := by
  obtain ⟨J, D, dD, lim⟩ := h
  refine ⟨J, ?_⟩
  obtain ⟨-, K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, F⟩ := de_sitter_free
  refine ⟨K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, F, fun Λ l => (de_sitter_thermal K k w U q P Λ l).2 H e Γ Φ F,
    fun f => (Real.exp (-(sphereE.cov f f) / 2) : ℂ) • e (Complex.I • q f), F.rec_dense, D, dD, ?_⟩
  intro J hJ a a0 ha hE μ hμ f g hf hg
  have r := F.rec_inner f g hf hg
  have l := lim J hJ a a0 ha hE μ hμ (g - turn flipS f)
  rw [r]
  exact l

/-- **The critical Ising model** on `ℤ⁴`: its limit on the sphere is thermal in real time. -/
theorem ising_thermal : LatticeThermal isingSpin := lattice_thermal sphere_free_ising

/-- **The critical `φ⁴` model** on `ℤ⁴`, for every coupling `l > 0`. -/
theorem phi_thermal {l : ℝ} (hl : 0 < l) (b : ℝ) : LatticeThermal (phiSpin l b) := lattice_thermal (sphere_free_phi hl b)

end RealTime.Kms
