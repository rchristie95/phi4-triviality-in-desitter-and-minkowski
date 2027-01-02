import RealTime.LatAds
import RealTime.LatMain

/-!
# Lattice dynamics in anti-de Sitter space: theorems

The statement is `AdsLatticeTime` in `LatStatement.lean`: the real-time evolution of the lattice models on the half-space converges to the evolution in Poincaré time of each limit of `AdsTime`.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Flat
open RealTime.AdsT

theorem ads_lattice {ρ ρ' : Measure ℝ} (G : Good ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) : AdsLatticeTime ρ K := fun _ _ _ _ _ s => ads_of hK (seq_fixH G s)

/-- **The `φ⁴` model on the half-space**: lattice evolution in Poincaré time, and its convergence.  Mass in the site term. -/
theorem phi_ads_time {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsLatticeTime (phiSpin l b) phiK := ads_lattice (good_phi hl b) goodK_phi
/-- The same with the mass in the couplings. -/
theorem phi_ads_time_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsLatticeTime (phiSpin l b) isingK := ads_lattice (good_phi hl b) goodK_ising
/-- **Ising spins on the half-space.** -/
theorem ising_ads_time : AdsLatticeTime isingSpin isingK := ads_lattice good_ising goodK_ising
/-- **`φ⁴` models on the half-space with parameters that change with the scale.** -/
theorem seq_ads_time : AdsLatticeTimeSeq phiK := fun _ _ _ _ _ _ _ s => ads_of goodK_phi (seq_allH s)
theorem seq_ads_time_bond : AdsLatticeTimeSeq isingK := fun _ _ _ _ _ _ _ s => ads_of goodK_ising (seq_allH s)

/-! ### The statements are not empty -/

/-- Sequences as in `AdsLatticeTime` exist, for every coupling at most critical and every `M² ≥ -2`. -/
theorem ads_seq {ρ : Measure ℝ} {K : ℝ → ℝ → Site → Site → ℝ} (A : AdsExist ρ K) {J M2 : ℝ} (hJ : AtMostCritical ρ J) (hM : -2 ≤ M2) : ∃ μ σ, Seq ρ K (fun _ => J) (fun _ => M2) (fun n => n) (fun _ => μ) fun _ => σ := by
  obtain ⟨⟨μ, hμ⟩, σ, hσ⟩ := A.1 J M2 hJ hM
  exact ⟨μ, σ, fun _ => hJ, fun _ => hM, tendsto_id, fun _ => hμ, fun _ => hσ⟩

/-- **Everything at once**: along a subsequence the lattice theories on the half-space converge in real time to a theory of a Gaussian field on anti-de Sitter space, and all the objects exist. -/
theorem ads_whole {ρ : Measure ℝ} {K : ℝ → ℝ → Site → Site → ℝ} (A : AdsTime ρ K) (B : AdsLatticeTime ρ K) {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : Seq ρ K J M2 L μ σ) :
    ∃ (H : ℕ → Type) (_ : ∀ n, NormedAddCommGroup (H n)) (_ : ∀ n, InnerProductSpace ℂ (H n)) (_ : ∀ n, CompleteSpace (H n)) (v : ∀ n, Fut → H n) (T : ∀ n, H n →L[ℂ] H n) (W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n)
      (E : ∀ n, ℂ → H n →L[ℂ] H n) (ns : ℕ → ℕ) (C : HTest → HTest → ℝ)
      (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G) (Q : Type) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℂ Q) (_ : CompleteSpace Q)
      (w : HTest → G) (EE : ℂ → G →L[ℂ] G) (P : (Fin 3 → ℝ) → G →L[ℂ] G) (k : HTest → Q) (E₁ : ℂ → Q →L[ℂ] Q) (P₁ : (Fin 3 → ℝ) → Q →L[ℂ] Q) (F : HTest → ℕ → Fut),
      (∀ n, Theory (σ n) (v n) (T n) (W n) (E n)) ∧ StrictMono ns ∧ AdsT.Theory C w EE P k E₁ P₁ ∧ (∀ f, PosT f → ∀ n φ, pr (F f n).1 φ = TA (Sig (μ n) (L n)) (L n) f.1 φ) ∧
      ∀ f g, PosT f → PosT g → ∀ t : ℝ, Tendsto (fun i => inner ℂ (v (ns i) (F f (ns i))) (E (ns i) (L (ns i) * (Complex.I * t)) (v (ns i) (F g (ns i))))) atTop (𝓝 (inner ℂ (w f) (EE (Complex.I * t) (w g)))) := by
  classical
  obtain ⟨h1, h2, h3⟩ := B J M2 L μ σ s
  obtain ⟨⟨ns, C, mono, FL⟩, h4⟩ := A J M2 L μ σ s
  obtain ⟨G, i1, i2, i3, Q, j1, j2, j3, w, EE, P, k, E₁, P₁, X⟩ := (h4 ns C mono FL).1.2.1
  choose H a b c v T W E Y using h1
  choose F hF using h2
  refine ⟨H, a, b, c, v, T, W, E, ns, C, G, i1, i2, i3, Q, j1, j2, j3, w, EE, P, k, E₁, P₁, fun f n => if h : PosT f then F f h n else nul, Y, mono, X, fun f h n φ => by simp only [h, dite_true]; exact hF f h n φ, fun f g hf hg t => ?_⟩
  simp only [hf, hg, dite_true]
  exact h3 H v T W E Y ns C mono FL G Q w EE P k E₁ P₁ X f g hf hg _ _ (hF f hf) (hF g hg) _ (by simp)

end RealTime.Lat
