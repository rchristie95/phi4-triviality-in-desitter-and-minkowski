import RealTime.KmsConcM
import RealTime.KmsTie
import RealTime.KmsDom
import RealTime.KmsOnly
import RealTime.KmsRSD
import RealTime.KmsRSM
import RealTime.KmsRateM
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

/-- **Reeh–Schlieder for the static patch.** -/
theorem de_sitter_reeh : DeSitterReeh := by
  intro K _ _ _ k w U q P Λ l
  refine ⟨DSTriviality.Mink.dense_of_orth fun ψ hψ => patch_rs P l fun f hf => hψ _ ⟨f, hf, rfl⟩, ?_⟩
  intro H _ _ _ e Γ Φ F
  have W := field_weyl P F l
  have cy : ∀ {M}, Isom .dS M → Dense (Submodule.span ℂ ((fun f => Φ f (e 0)) '' patch M) : Set H) := fun {M} m => by
    obtain ⟨R, hR⟩ := patch_space P M
    exact W.cyclic F.e_dense R hR fun ψ h => patch_rs P m h
  have cy' := cy (DSTriviality.Mink.isom_mul l opp_isom)
  rw [← Set.image_image (fun C : H →L[ℂ] H => C (e 0)) Φ] at cy'
  refine ⟨cy l, fun A hA z => separating cy' ?_ z⟩
  rintro _ ⟨g, hg, rfl⟩
  refine (hA (Φ g) ?_).symm
  rintro _ ⟨f, hf, rfl⟩
  exact F.Φ_local f g (patch_apart l hf hg)

/-- **The only equilibrium of the observer in de Sitter space.** -/
theorem de_sitter_only : DeSitterOnly := by
  intro K _ _ _ k w U q P Λ l H _ _ _ e Γ Φ F
  have W := field_weyl P F l
  have mv : ∀ s, ∀ f ∈ patch Λ, ∃ f' ∈ patch Λ, Γ (time Λ s) * Φ f = Φ f' * Γ (time Λ s) := fun s f hf => by
    obtain ⟨f', m, c⟩ := patch_time l s hf
    exact ⟨f', m, F.Φ_cov _ f f' (time_isom l s) c⟩
  have cy := ((de_sitter_reeh K k w U q P _ (DSTriviality.Mink.isom_mul l opp_isom)).2 H e Γ Φ F).1
  have R := fun (B : H →L[ℂ] H) (hB : B ∈ vN (Φ '' patch Λ)) (x y : H) {𝓛 : Filter ℝ} (h : 𝓛 = atTop ∨ 𝓛 = atBot) =>
    W.relax_vN (time_mix P l) F.e_dense F.Φ_cyclic mv (fun f hf g hg => F.Φ_local f g (patch_apart l hf hg)) cy hB x y h
  refine ⟨fun B hB x y => ⟨R B hB x y (Or.inl rfl), R B hB x y (Or.inr rfl)⟩, fun x x0 β hβ T => ?_, fun x h B hB => stationary (R B hB x x (Or.inl rfl)) (h B hB)⟩
  obtain ⟨T', S⟩ := W.only mv (fun B hB x y => R B hB x y (Or.inl rfl)) x0 hβ T
  exact ⟨((de_sitter_thermal K k w U q P Λ l).2 H e Γ Φ F).2 β hβ T', S⟩

/-- **The rate of the return to equilibrium in de Sitter space.** -/
theorem de_sitter_rate : DeSitterRate := by
  intro K _ _ _ k w U q P Λ l
  refine ⟨fun f hf g hg => ds_rate P l hf hg, ?_⟩
  intro H _ _ _ e Γ Φ F f hf g hg h hh
  exact (field_weyl P F l).rate (ds_rate P l hf hg) (ds_rate P l hh hg)

/-- **The observer in de Sitter space has no state of lowest energy.** -/
theorem de_sitter_no_ground : DeSitterNoGround := by
  intro K _ _ _ k w U q P Λ l
  obtain ⟨φ, a, ha, h⟩ := time_sech P l
  refine ⟨no_ground ha h, ?_⟩
  intro H _ _ _ e Γ Φ F
  exact no_ground_exp ha (φ := e φ) fun s => by rw [F.Γ_e _ (time_isom l s), F.e_inner, h]

/-- **The second law for the observer in de Sitter space.** -/
theorem de_sitter_passive : DeSitterPassive := by
  intro K _ _ _ k w U q P Λ l H _ _ _ e Γ Φ F
  have W := field_weyl P F l
  have T := ((de_sitter_thermal K k w U q P Λ l).2 H e Γ Φ F).1
  have A := thermal_passive (by positivity) (vN_star (W.star_range (patch Λ))) W.Γ_grp F.vac_norm W.vac_inv T
  refine ⟨A, fun f hf => ?_⟩
  have m : Φ f ∈ vN (Φ '' patch Λ) := Set.subset_centralizer_centralizer (Set.mem_image_of_mem Φ hf)
  obtain ⟨y, hy⟩ := ds_gen P l hf
  obtain ⟨E, hE⟩ := W.energy hy
  exact ⟨m, W.unitary f, E, A _ m (W.unitary f) E hE, hE⟩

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

/-- **Reeh–Schlieder for the wedge.** -/
theorem minkowski_reeh : MinkowskiReeh := by
  intro k w V E₁ P b Λ l
  have tot : ∀ ψ : OnePart, (∀ h ∈ wedge b Λ, inner ℂ (w h) ψ = 0) → ψ = 0 := fun ψ h => region_rs P b l _ (by norm_num : (0 : ℝ) < 1 / 2) fun g hg => h g (region_sub b Λ hg)
  refine ⟨DSTriviality.Mink.dense_of_orth fun ψ hψ => tot ψ fun f hf => hψ _ ⟨f, hf, rfl⟩, ?_⟩
  intro H _ _ _ e E Γ Φ F
  have W := wedge_weyl P F b l
  obtain ⟨R, hR⟩ := wedge_space P b Λ
  obtain ⟨R', hR'⟩ := region_space P b Λ ![0, -2, 0, 0] (1 / 2)
  have cy' := W.cyclic F.e_dense R' hR' fun ψ h => region_rs P b l _ (by norm_num) h
  rw [← Set.image_image (fun C : H →L[ℂ] H => C (e 0)) Φ] at cy'
  refine ⟨W.cyclic F.e_dense R hR tot, fun A hA z => separating cy' ?_ z⟩
  rintro _ ⟨g, hg, rfl⟩
  refine (hA (Φ g) ?_).symm
  rintro _ ⟨f, hf, rfl⟩
  exact wedge_comm P F l hf hg

/-- **The only equilibrium of the accelerated observer.** -/
theorem minkowski_only : MinkowskiOnly := by
  intro k w V E₁ P b Λ l H _ _ _ e E Γ Φ F
  have W := wedge_weyl P F b l
  have mv : ∀ s, ∀ f ∈ wedge b Λ, ∃ f' ∈ wedge b Λ, Γ (b - timeM Λ s *ᵥ b) (timeM Λ s) * Φ f = Φ f' * Γ (b - timeM Λ s *ᵥ b) (timeM Λ s) := fun s f hf => by
    obtain ⟨f', m, c⟩ := wedge_time b l s hf
    exact ⟨f', m, F.Φ_cov _ _ f f' (timeM_lor l s) c⟩
  obtain ⟨R', hR'⟩ := region_space P b Λ ![0, -2, 0, 0] (1 / 2)
  have cy := W.cyclic F.e_dense R' hR' fun ψ h => region_rs P b l _ (by norm_num) h
  have R := fun (B : H →L[ℂ] H) (hB : B ∈ vN (Φ '' wedge b Λ)) (x y : H) {𝓛 : Filter ℝ} (h : 𝓛 = atTop ∨ 𝓛 = atBot) =>
    W.relax_vN (wedge_mix P b l) F.e_dense F.Φ_cyclic mv (fun f hf g hg => wedge_comm P F l hf hg) cy hB x y h
  refine ⟨fun B hB x y => ⟨R B hB x y (Or.inl rfl), R B hB x y (Or.inr rfl)⟩, fun x x0 β hβ T => ?_, fun x h B hB => stationary (R B hB x x (Or.inl rfl)) (h B hB)⟩
  obtain ⟨T', S⟩ := W.only mv (fun B hB x y => R B hB x y (Or.inl rfl)) x0 hβ T
  exact ⟨((minkowski_thermal k w V E₁ P b Λ l).2 H e E Γ Φ F).2 β hβ T', S⟩

/-- **The rate of the return to equilibrium for the accelerated observer.** -/
theorem minkowski_rate : MinkowskiRate := by
  intro k w V E₁ P b Λ l
  refine ⟨fun f g => mink_rate P b l f g, ?_⟩
  intro H _ _ _ e E Γ Φ F f g h
  exact (wedge_weyl P F b l).rate (mink_rate P b l f g) (mink_rate P b l h g)

/-- **The accelerated observer has no state of lowest energy.** -/
theorem minkowski_no_ground : MinkowskiNoGround := by
  intro k w V E₁ P b Λ l
  obtain ⟨φ, a, ha, h⟩ := wedge_sech P b l
  refine ⟨no_ground ha h, ?_⟩
  intro H _ _ _ e E Γ Φ F
  exact no_ground_exp ha (φ := e φ) fun s => by rw [F.Γ_e _ _ (timeM_lor l s), F.e_inner, h]

/-- **The second law for the accelerated observer.** -/
theorem minkowski_passive : MinkowskiPassive := by
  intro k w V E₁ P b Λ l H _ _ _ e E Γ Φ F
  have W := wedge_weyl P F b l
  have T := ((minkowski_thermal k w V E₁ P b Λ l).2 H e E Γ Φ F).1
  have A := thermal_passive (by positivity) (vN_star (W.star_range (wedge b Λ))) W.Γ_grp F.vac_norm W.vac_inv T
  refine ⟨A, fun f hf => ?_⟩
  have m : Φ f ∈ vN (Φ '' wedge b Λ) := Set.subset_centralizer_centralizer (Set.mem_image_of_mem Φ hf)
  obtain ⟨y, hy⟩ := mink_gen P b l hf
  obtain ⟨E, hE⟩ := W.energy hy
  exact ⟨m, W.unitary f, E, A _ m (W.unitary f) E hE, hE⟩

/-! ### The lattice model -/

/-- Whenever the lattice model on the sphere has the free field as its limit, this limit is thermal in real time. -/
theorem lattice_thermal {ρ : Measure ℝ} (h : SphereFree ρ) : LatticeThermal ρ := by
  obtain ⟨J, D, dD, lim⟩ := h
  refine ⟨J, ?_⟩
  obtain ⟨-, K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, F⟩ := de_sitter_free
  have lat : ∀ f g, PosS f → PosS g → LatticeLimit ρ D (g - turn flipS f) (inner ℂ (expVec q e f) (expVec q e g)) := by
    intro f g hf hg J hJ a a0 ha hE μ hμ
    have r := F.rec_inner f g hf hg
    have l := lim J hJ a a0 ha hE μ hμ (g - turn flipS f)
    unfold expVec
    rw [show inner ℂ ((Real.exp (-(sphCov f f) / 2) : ℂ) • e (Complex.I • q f)) ((Real.exp (-(sphCov g g) / 2) : ℂ) • e (Complex.I • q g)) = _ from r]
    exact l
  refine ⟨K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, F, fun Λ l => (de_sitter_thermal K k w U q P Λ l).2 H e Γ Φ F, expVec_zero P, F.rec_dense, D, dD, lat, ?_⟩
  intro f g hf θ₀ h0 hg
  obtain ⟨𝓕, c, d, b, v⟩ := tie P F f g hg
  have z0 : turn (rotS 0) g = g := by
    ext p
    refine congrArg g (Subtype.ext ?_)
    ext i; fin_cases i <;> simp [rotS]
  refine ⟨𝓕, c, d, b, fun s => ?_, fun θ hθ => ?_⟩
  · have := v 0 ⟨le_rfl, h0⟩ s
    rwa [z0, Complex.ofReal_zero, mul_zero, add_zero] at this
  · have := v θ hθ 0
    have t : time 1 0 = 1 := time_zero DSTriviality.Mink.isom_one
    rw [t, F.Γ_one, Complex.ofReal_zero, zero_add] at this
    rw [this]
    exact lat f _ hf (hg θ hθ)

/-- **The critical Ising model** on `ℤ⁴`: its limit on the sphere is thermal in real time. -/
theorem ising_thermal : LatticeThermal isingSpin := lattice_thermal sphere_free_ising

/-- **The critical `φ⁴` model** on `ℤ⁴`, for every coupling `l > 0`. -/
theorem phi_thermal {l : ℝ} (hl : 0 < l) (b : ℝ) : LatticeThermal (phiSpin l b) := lattice_thermal (sphere_free_phi hl b)

end RealTime.Kms
