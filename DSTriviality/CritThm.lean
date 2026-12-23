import DSTriviality.CritFin

/-!
# Gaussian scaling limits at the critical coupling, without hypotheses

The theorem of Aizenman and Duminil-Copin (arXiv:1912.07973) at the critical coupling on `ℤ⁴`, for the nearest-neighbour Ising model and for the `φ⁴`
models with single-spin weight `exp(-l s⁴ - ½ mu s²)` (`GS.nphi`).  The facts (C1) to (C6) are proved in `facts_ising` and `facts_phi`,
so nothing about the models is assumed.  States are infinite-volume limits with free boundary conditions; they exist (`Current.exists_state`,
`Phi4.exists_state`).
-/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (ising)
open GS (nphi)

variable {L : ℕ → ℕ} {k : ℕ}

/-- **Every scaling limit of the critical Ising model on `ℤ⁴` is Gaussian.** -/
theorem ising_crit_gaussian (hL : Tendsto L atTop atTop) {μ : ℕ → ProbabilityMeasure Conf} (hμ : ∀ n, IsState (Jc (ising 1)) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => isT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Conf)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_ising
  exact ising_gaussian h1 h2 h4 h6 hL (fun _ => F) hμ hc hs hn lim c

/-- **Scaling limits of the critical Ising model exist** along subsequences. -/
theorem ising_crit_limits (hL : Tendsto L atTop atTop) {μ : ℕ → ProbabilityMeasure Conf} (hμ : ∀ n, IsState (Jc (ising 1)) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ProbabilityMeasure (Fin k → ℝ),
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (fun i => isT (μ (ns (φ m))) (L (ns (φ m))) (f i) σ) ∂(μ (ns (φ m)) : Measure Conf)) atTop
        (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_ising
  exact ising_limits h1 h2 h4 h6 hL (fun _ => F) hμ hc hs hn

/-- **Every scaling limit of a critical `φ⁴` model on `ℤ⁴` is Gaussian**, at every strength `l > 0` of the interaction. -/
theorem phi_crit_gaussian {l : ℝ} (hl : 0 < l) (mu : ℝ) (hL : Tendsto L atTop atTop) {μ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState l mu (Jc (nphi l mu)) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Phi4.Cfg)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi hl mu
  exact phi_gaussian (l := fun _ => l) (mu := fun _ => mu) h1 h2 h4 h6 hL (fun _ => hl) (fun _ => F) hμ hc hs hn lim c

/-- **Scaling limits of a critical `φ⁴` model exist** along subsequences. -/
theorem phi_crit_limits {l : ℝ} (hl : 0 < l) (mu : ℝ) (hL : Tendsto L atTop atTop) {μ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState l mu (Jc (nphi l mu)) 0 1 (μ n))
    {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ProbabilityMeasure (Fin k → ℝ),
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns (φ m))) (L (ns (φ m))) (f i) σ) ∂(μ (ns (φ m)) : Measure Phi4.Cfg)) atTop
        (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi hl mu
  exact phi_limits (l := fun _ => l) (mu := fun _ => mu) h1 h2 h4 h6 hL (fun _ => hl) (fun _ => F) hμ hc hs hn

end DSTriviality.Flat
