import RealTime.SpecTwo5
import RealTime.SpecMink4
import RealTime.SpecAdsE
import RealTime.SpecAdsB
import DSTriviality.BridgeCurved

/-!
# Energy, momentum, the two fields on anti-de Sitter space, and boundary values: the theorems

The statements are in `SpecStatement.lean`.

* `minkowski_spectrum : MinkowskiSpectrum` (proved in `SpecMink4.lean`)
* `ads_energy : AdSEnergy` (proved in `SpecAdsE.lean`)
* `ads_two_fields : AdSTwoFields` (here)
* `boundary_values : BoundaryValues` (proved in `SpecAdsB.lean`)
-/

open Filter Topology MeasureTheory

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

/-- **The fields with `Δ = 1` and `Δ = 2` on one Fock space.** -/
theorem ads_two_fields : AdSTwoFields := by
  intro K₁ _ _ _ K₂ _ _ _ k₁ v₁ U₁ q₁ k₂ v₂ U₂ q₂ P₁ P₂
  obtain ⟨⟨-, K', _, _, _, k', v', U', q', P', H, _, _, _, e', Γ, Φ, T⟩, ⟨-, K₃, _, _, _, k₃, v₃, U₃, q₃, P₃, H₃, _, _, _, e₃, Γ₃, Φ₃, T₃⟩,
    ⟨-, K₄, _, _, _, k₄, v₄, U₄, q₄, P₄, H₄, _, _, _, e₄, Γ₄, Φ₄, T₄⟩⟩ := anti_de_sitter_free
  obtain ⟨J, hJ⟩ := pair_iso P₁ P₂ P'
  obtain ⟨q, hq, jq, P⟩ := part_sum P₁ P₂ P' hJ
  have T' := free_sum P₁ P₂ P' hJ jq T
  obtain ⟨TF, TS⟩ := two_fields P₁ P₂ hq T' (fun f g hf hg => cov_alg P₃ T₃ hf hg) (fun f g hf hg => cov_alg P₄ T₄ hf hg)
  have F : Fock fun x => e' (J x) := ⟨T'.e_inner, T'.e_dense⟩
  refine ⟨H, ‹_›, ‹_›, ‹_›, fun x => e' (J x), Γ, F₁ (fun x => e' (J x)) v₁, F₂ (fun x => e' (J x)) v₂, ?_⟩
  refine ⟨TF, pair_limit conf_ising TF, fun l b hl => pair_limit (conf_phi hl b) TF, ?_, fun f f' h => F_split P₁ P₂ F h⟩
  exact ⟨fun Z => s2 • WithLp.toLp 2 (k₁ Z, k₂ Z), fun f => s2 • WithLp.toLp 2 (v₁ f, v₂ f), fun Λ => dsum (U₁ Λ) (U₂ Λ), q, fun _ _ => rfl, fun _ => rfl, hq, P, TS⟩

end RealTime.Spec
