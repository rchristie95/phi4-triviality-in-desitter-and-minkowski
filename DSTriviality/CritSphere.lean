import DSTriviality.CritThm

/-!
# The theorems on the sphere at the critical coupling

The facts (C1) to (C6) of `facts_ising` and `facts_phi` inserted into the theorems on the sphere, at `J = J_c` and fixed parameters.  What is still assumed: (R)
(`IsingR`, `PhiR`), that `t a² → 0`, and that the two-point function of the flat model is continuous from the right in the coupling (bond models) or from the left in the mass
parameter (site model) at the critical point.  From `Triv` the theorems `ising_vec`, `ising_tight`, `phi_vec`, `phi_tight` give the Gaussian limits.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (ising Om)
open GS (nphi)

variable {Sig : ℝ≥0} {a : ℕ → ℝ}

/-- (R) for the Ising bond model at the critical coupling, with the set-up `a > 0`, `t ≥ 0`. -/
def IsingR (Sig : ℝ≥0) (a t : ℝ) : Prop := 0 < a ∧ 0 ≤ t ∧
  ∀ x, ENNReal.ofReal (a ^ 2 * Jc (ising 1)) * HI (isG (Jc (ising 1)) t a) a x ≤ Sig * SP (Jc (ising 1)) (isG (Jc (ising 1)) 0 1) a * ENNReal.ofReal (Om a x)

/-- (R) for the `φ⁴` models at the critical coupling: `t = (t, 0)` is the bond model and `t = (0, t)` the site model. -/
def PhiR (Sig : ℝ≥0) (l mu a : ℝ) (t : ℝ × ℝ) : Prop := 0 < a ∧ 0 ≤ t ∧
  ∀ x, ENNReal.ofReal (a ^ 2 * Jc (nphi l mu)) * HI (Phi4.phG l mu (Jc (nphi l mu)) t a) a x
    ≤ Sig * SP (Jc (nphi l mu)) (Phi4.phG l mu (Jc (nphi l mu)) 0 1) a * ENNReal.ofReal (Om a x)

lemma ising_inp : ∃ C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < c₄ ∧ 0 ≤ c₆ ∧
    ∀ {Sig : ℝ≥0} {a t : ℝ}, IsingR Sig a t → t * a ^ 2 ≤ 2 → IsingInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig a (Jc (ising 1)) t := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_ising
  exact ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, fun h h2 => ⟨h.1, h.2.1, h2, F.C1, F.C1', F.C2, F.C3, F.C4, F.crit, h.2.2⟩⟩

lemma phi_inp {l : ℝ} (hl : 0 < l) (mu : ℝ) : ∃ C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < c₄ ∧ 0 ≤ c₆ ∧
    ∀ {Sig : ℝ≥0} {a : ℝ} {t : ℝ × ℝ}, PhiR Sig l mu a t → Phi4.PhiInp0 C₁ c₂ c₄ P c₀ c₅ c₆ Sig l mu a (Jc (nphi l mu)) t := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi hl mu
  exact ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, fun h => ⟨hl, h.1, h.2.1, F.C1, F.C1', F.C2, F.C3, F.C4, F.crit, h.2.2⟩⟩

lemma small_t {a t : ℕ → ℝ} (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0)) : ∀ᶠ n in atTop, t n * a n ^ 2 ≤ 2 :=
  ta.eventually_le_const (by norm_num)

/-! ### The Ising bond model -/

section ising
variable {t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, IsingR Sig (a n) (t n)) (rc : RightCont (Jc (ising 1)))
  (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0))
include ha hR rc ta

/-- **`W/S² → 0` for the critical Ising bond model on the sphere.** -/
theorem ising_sphere_triv : Triv a t fun _ => Jc (ising 1) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := ising_inp
  exact ising_triv' h1 h2 h4 h6 ha ((hR.and (small_t ta)).mono fun n h => F h.1 h.2) rc ta

/-- **Consequence (b)**: for `h ≥ 0`, bounded, and at least `δ` on a ball, the field against `h` divided by its standard deviation converges in law to a standard Gaussian. -/
theorem ising_sphere_b {μ : ℕ → ProbabilityMeasure Conf} (hμ : ∀ᶠ n in atTop, IsState (Jc (ising 1)) (t n) (a n) (μ n))
    {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ} (h0 : ∀ n x, 0 ≤ h n x) (hh : ∀ n x, h n x ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (low : ∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, F (Current.Phi (Jc (ising 1)) (a n) (h n) σ / √(∫ τ, Current.Phi (Jc (ising 1)) (a n) (h n) τ ^ 2 ∂(μ n : Measure Conf))) ∂(μ n : Measure Conf)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := by
  have T := ising_sphere_triv ha hR rc ta
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, G⟩ := ising_inp
  exact ising_b (J := fun _ => Jc (ising 1)) h2 h4 ha T ((hR.and (small_t ta)).mono fun n h => G h.1 h.2) hμ h0 hh hδ hρ low F

end ising

/-! ### The `φ⁴` models -/

section phi
variable {l mu : ℝ} (hl : 0 < l) (ha : Tendsto a atTop (𝓝 0))
include hl ha

/-- **`W/S² → 0` for the critical `φ⁴` bond model on the sphere**, at fixed `l` and `mu`. -/
theorem bond_sphere_triv {t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n, 0)) (rc : Phi4.RightCont l mu (Jc (nphi l mu)))
    (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0)) : Phi4.Triv (fun _ => l) (fun _ => mu) a (fun n => (t n, 0)) fun _ => Jc (nphi l mu) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := phi_inp hl mu
  exact Phi4.phi_triv' h1 h2 h4 h6 ha ((hR.and (small_t ta)).mono fun n h => ⟨F h.1, h.2⟩) rc ta

/-- **`W/S² → 0` for the critical `φ⁴` site model on the sphere**, at fixed `l` and `mu`. -/
theorem site_sphere_triv {t : ℕ → ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (0, t n)) (mc : Phi4.MassCont l mu (Jc (nphi l mu)))
    (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0)) : Phi4.Triv (fun _ => l) (fun _ => mu) a (fun n => (0, t n)) fun _ => Jc (nphi l mu) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := phi_inp hl mu
  exact Phi4.site_triv' h1 h2 h4 h6 ha (hR.mono fun n h => ⟨F h, by simp⟩) mc ta

/-- **Consequence (b) for the critical `φ⁴` models**, bond or site, from `W/S² → 0`. -/
theorem phi_sphere_b {t : ℕ → ℝ × ℝ} (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n)) (T : Phi4.Triv (fun _ => l) (fun _ => mu) a t fun _ => Jc (nphi l mu))
    {μ : ℕ → ProbabilityMeasure Phi4.Cfg} (hμ : ∀ᶠ n in atTop, Phi4.IsState l mu (Jc (nphi l mu)) (t n) (a n) (μ n))
    {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ} (h0 : ∀ n x, 0 ≤ h n x) (hh : ∀ n x, h n x ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (low : ∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, F (Phi4.Phi (Jc (nphi l mu)) (a n) (h n) σ / √(∫ τ, Phi4.Phi (Jc (nphi l mu)) (a n) (h n) τ ^ 2 ∂(μ n : Measure Phi4.Cfg))) ∂(μ n : Measure Phi4.Cfg)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, G⟩ := phi_inp hl mu
  exact Phi4.phi_b (l := fun _ => l) (mu := fun _ => mu) (J := fun _ => Jc (nphi l mu)) h2 h4 ha T (hR.mono fun n h => G h) hμ h0 hh hδ hρ low F

end phi

end DSTriviality.Flat
