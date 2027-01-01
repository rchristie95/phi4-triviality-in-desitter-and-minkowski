import RealTime.SpecTwo4
import DSTriviality.BridgeAdS3

/-! # The inner products as limits of the lattice models: `PairLimit` -/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

lemma refl_cont : Continuous fun x : Fin 4 → ℝ => Function.update x 0 (-x 0) := continuous_id.update 0 (continuous_apply 0).neg

lemma refl_refl (x : Fin 4 → ℝ) : Function.update (Function.update x 0 (-x 0)) 0 (-(Function.update x 0 (-x 0)) 0) = x := by
  ext i; by_cases h : i = 0
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma refl_inside {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : Inside fun x => f (Function.update x 0 (-x 0)) := by
  set h : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) := ⟨⟨fun x => Function.update x 0 (-x 0), fun x => Function.update x 0 (-x 0), refl_refl, refl_refl⟩, refl_cont, refl_cont⟩ with hh
  refine ⟨hf.1.comp refl_cont, hf.2.1.comp_homeomorph h, fun x hx => ?_⟩
  have : Function.update x 0 (-x 0) ∈ tsupport f := tsupport_comp_subset_preimage f (f := h) h.continuous hx
  have := hf.2.2 this
  simpa [Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide)] using this

lemma sub_inside {f g : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hg : Inside g) : Inside (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, (tsupport_sub f g).trans (Set.union_subset hf.2.2 hg.2.2)⟩

/-- **The inner products are limits of the lattice models.** -/
theorem pair_limit {ρ : Measure ℝ} {K : ℝ → ℝ → Site → Site → ℝ} (A : AdsConf ρ K) {K₁ : Type} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] {K₂ : Type} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v₁ : TestFn → K₁} {U₁ : Matrix (Fin 5) (Fin 5) ℝ → K₁ →L[ℂ] K₁} {q₁ : (halfE green1).T → K₁} {v₂ : TestFn → K₂} {U₂ : Matrix (Fin 5) (Fin 5) ℝ → K₂ →L[ℂ] K₂}
    {q₂ : (halfE green2).T → K₂} {e : WithLp 2 (K₁ × K₂) → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H} {Φ₁ Φ₂ : TestFn → H →L[ℂ] H} (T : TwoFields v₁ U₁ q₁ v₂ U₂ q₂ e Γ Φ₁ Φ₂) : PairLimit ρ q₁ q₂ e := by
  obtain ⟨ex, E, dE, h⟩ := A
  refine ⟨ex, E, dE, fun J hJ L hL hE μ hμ f h1 f' h1' pf ph pf' ph' => ?_⟩
  have := (h J hJ L hL hE μ hμ).2.1 (f' - (halfE green1).refl f) (h1' - (halfE green2).refl h1) (sub_inside pf'.1 (refl_inside pf.1)) (sub_inside ph'.1 (refl_inside ph.1))
  rw [T.rec_inner f h1 f' h1' pf ph pf' ph']
  exact this

end RealTime.Spec
