import RealTime.GapSite
import RealTime.GapWell
import DSTriviality.WallLim

/-!
# The reflection inequality for systems with `φ⁴` spins at some sites and Ising spins at others

The Ising spins are limits of `φ⁴` spins (`site_lim`), for which the inequality is `refl_phi_all`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality FlatTriviality DSTriviality.Spin
open DSTriviality.PhiFour (nsq pair)

section smul
variable {V : Type} [Fintype V]

/-- Constants in the single-spin measures cancel. -/
lemma finAv_smul {c : V → ℝ≥0∞} (c0 : ∀ x, c x ≠ 0) (c1 : ∀ x, c x ≠ ∞) (μ : V → ProbabilityMeasure ℝ) (K : V → V → ℝ) (F : (V → ℝ) → ℝ) :
    finAv (fun x => c x • (μ x : Measure ℝ)) K F = finAv (fun x => (μ x : Measure ℝ)) K F := by
  have sf : ∀ x, SigmaFinite (c x • (μ x : Measure ℝ)) := fun x => by
    have : IsFiniteMeasure (c x • (μ x : Measure ℝ)) := Measure.smul_finite _ (c1 x)
    infer_instance
  have e : Measure.pi (fun x => c x • (μ x : Measure ℝ)) = (∏ x, c x) • Measure.pi fun x => (μ x : Measure ℝ) := by
    refine Measure.pi_eq fun s _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]
  unfold finAv
  rw [e, integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, mul_div_mul_left]
  exact (ENNReal.toReal_pos (Finset.prod_ne_zero_iff.2 fun x _ => c0 x) (ENNReal.prod_ne_top fun x _ => c1 x)).ne'

/-- Averages converge if the single-spin laws converge. -/
lemma finAv_lim {ν : ℕ → V → ProbabilityMeasure ℝ} {ν0 : V → ProbabilityMeasure ℝ} (h : ∀ x, Tendsto (fun n => ν n x) atTop (𝓝 (ν0 x)))
    (g : ∀ n x (c : ℝ), Integrable (fun s => Real.exp (c * s ^ 2)) (ν n x : Measure ℝ)) (b : ∀ x (c : ℝ), 0 ≤ c → ∃ A, ∀ᶠ n in atTop, ∫ s, Real.exp (c * s ^ 2) ∂(ν n x : Measure ℝ) ≤ A)
    (K : V → V → ℝ) (x y : V) :
    Tendsto (fun n => finAv (fun x => (ν n x : Measure ℝ)) K fun φ => φ x * φ y) atTop (𝓝 (finAv (fun x => (ν0 x : Measure ℝ)) K fun φ => φ x * φ y)) := by
  classical
  have pc : Continuous fun φ : V → ℝ => Real.exp ((1 / 2) * ∑ x, ∑ y, K x y * φ x * φ y) := by fun_prop
  have pt : Tm nsq fun φ : V → ℝ => Real.exp ((1 / 2) * ∑ x, ∑ y, K x y * φ x * φ y) := Spin.tm_exp (ι := V) K
  have ne : (∫ φ : V → ℝ, Real.exp ((1 / 2) * ∑ x, ∑ y, K x y * φ x * φ y) ∂Measure.pi fun x => (ν0 x : Measure ℝ)) ≠ 0 :=
    (integral_exp_pos (site_lim0 h g b pc (fun _ => (Real.exp_pos _).le) pt).1).ne'
  exact (site_lim h g b (by fun_prop) (((Spin.tm_coord x).mul (Spin.tm_coord y)).mul pt)).div (site_lim h g b pc pt) ne

end smul

/-- `φ⁴` spins, normalised. -/
noncomputable def pp {l : ℝ} (hl : 0 < l) (b : ℝ) : ProbabilityMeasure ℝ :=
  have := (law_phi_spin hl b).fin
  have : NeZero (phiSpin l b) := ⟨(law_phi_spin hl b).ne⟩
  ⟨(phiSpin l b Set.univ)⁻¹ • phiSpin l b, inferInstance⟩

/-- A finite measure that is not zero is a multiple of its normalisation. -/
lemma unnorm {m : Measure ℝ} (h : Spin.Law m) : m = m Set.univ • ((m Set.univ)⁻¹ • m) := by
  have := h.fin
  rw [smul_smul, ENNReal.mul_inv_cancel (fun k => h.ne (Measure.measure_univ_eq_zero.1 k)) (measure_ne_top _ _), one_smul]

lemma univ_ne {m : Measure ℝ} (h : Spin.Law m) : m Set.univ ≠ 0 ∧ m Set.univ ≠ ∞ := by
  have := h.fin
  exact ⟨fun k => h.ne (Measure.measure_univ_eq_zero.1 k), measure_ne_top _ _⟩

lemma well_phi (B : ℝ) : phiSpin B (-(2 * B)) = ENNReal.ofReal (Real.exp B) • Spin.well B := by
  unfold phiSpin Spin.well
  rw [← withDensity_smul _ (by fun_prop)]
  congr 1
  ext s
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

/-- The approximating laws at one site. -/
lemma site_seq {m : Measure ℝ} (h : m = isingSpin ∨ ∃ l b : ℝ, 0 < l ∧ m = phiSpin l b) : ∃ (ν : ℕ → ProbabilityMeasure ℝ) (ν0 : ProbabilityMeasure ℝ) (c : ℕ → ℝ≥0∞) (c0 : ℝ≥0∞) (l b : ℕ → ℝ),
    Tendsto ν atTop (𝓝 ν0) ∧ (∀ n (c : ℝ), Integrable (fun s => Real.exp (c * s ^ 2)) (ν n : Measure ℝ)) ∧ (∀ c : ℝ, 0 ≤ c → ∃ A, ∀ᶠ n in atTop, ∫ s, Real.exp (c * s ^ 2) ∂(ν n : Measure ℝ) ≤ A) ∧
    (c0 ≠ 0 ∧ c0 ≠ ∞ ∧ m = c0 • (ν0 : Measure ℝ)) ∧ ∀ n, 0 < l n ∧ c n ≠ 0 ∧ c n ≠ ∞ ∧ phiSpin (l n) (b n) = c n • (ν n : Measure ℝ) := by
  rcases h with rfl | ⟨l, b, hl, rfl⟩
  · have e1 := univ_ne (Spin.ising_law 1)
    refine ⟨wp, ip, fun n => ENNReal.ofReal (Real.exp (n + 1 : ℕ)) * Spin.well (n + 1 : ℕ) Set.univ, Spin.ising 1 Set.univ, fun n => (n + 1 : ℕ), fun n => -(2 * (n + 1 : ℕ)), wp_lim, wp_gauss,
      fun c hc => ⟨_, wp_sq hc⟩, ⟨e1.1, e1.2, unnorm (Spin.ising_law 1)⟩, fun n => ?_⟩
    have w := Spin.well_law (B := (n + 1 : ℕ)) (by positivity)
    have e2 := univ_ne w
    refine ⟨by positivity, mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' e2.1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top e2.2, ?_⟩
    rw [well_phi, mul_smul]
    exact congrArg _ (unnorm w)
  · have L := law_phi_spin hl b
    have e := univ_ne L
    exact ⟨fun _ => pp hl b, pp hl b, fun _ => phiSpin l b Set.univ, phiSpin l b Set.univ, fun _ => l, fun _ => b, tendsto_const_nhds,
      fun n c => (L.gauss c).smul_measure (ENNReal.inv_ne_top.2 e.1), fun c _ => ⟨_, Eventually.of_forall fun _ => le_rfl⟩, ⟨e.1, e.2, unnorm L⟩, fun n => ⟨hl, e.1, e.2, unnorm L⟩⟩

theorem refl_mix : ReflMix := fun V _ _ θ U P K M ρ hρ ρθ x y => by
  classical
  -- the approximation depends on the measure only, so it is invariant under `θ`
  have S : ∀ m : Measure ℝ, ∃ (ν : ℕ → ProbabilityMeasure ℝ) (ν0 : ProbabilityMeasure ℝ) (c : ℕ → ℝ≥0∞) (c0 : ℝ≥0∞) (l b : ℕ → ℝ), (m = isingSpin ∨ ∃ l b : ℝ, 0 < l ∧ m = phiSpin l b) →
      Tendsto ν atTop (𝓝 ν0) ∧ (∀ n (c : ℝ), Integrable (fun s => Real.exp (c * s ^ 2)) (ν n : Measure ℝ)) ∧ (∀ c : ℝ, 0 ≤ c → ∃ A, ∀ᶠ n in atTop, ∫ s, Real.exp (c * s ^ 2) ∂(ν n : Measure ℝ) ≤ A) ∧
      (c0 ≠ 0 ∧ c0 ≠ ∞ ∧ m = c0 • (ν0 : Measure ℝ)) ∧ ∀ n, 0 < l n ∧ c n ≠ 0 ∧ c n ≠ ∞ ∧ phiSpin (l n) (b n) = c n • (ν n : Measure ℝ) := fun m => by
    by_cases h : m = isingSpin ∨ ∃ l b : ℝ, 0 < l ∧ m = phiSpin l b
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := site_seq h
      exact ⟨a1, a2, a3, a4, a5, a6, fun _ => a7⟩
    · exact ⟨fun _ => ip, ip, 0, 0, 0, 0, fun k => absurd k h⟩
  choose ν ν0 c c0 l b H using S
  have H' := fun x => H (ρ x) (hρ x)
  -- convergence, on `V` and on `U`
  have T : ∀ {W : Type} [Fintype W] (i : W → V) (K : W → W → ℝ) (x y : W),
      Tendsto (fun n => finAv (fun w => phiSpin (l (ρ (i w)) n) (b (ρ (i w)) n)) K fun φ => φ x * φ y) atTop (𝓝 (finAv (fun w => ρ (i w)) K fun φ => φ x * φ y)) := fun {W} _ i K x y => by
    have t := finAv_lim (ν := fun n w => ν (ρ (i w)) n) (ν0 := fun w => ν0 (ρ (i w))) (fun w => (H' (i w)).1) (fun n w c => (H' (i w)).2.1 n c) (fun w c hc => (H' (i w)).2.2.1 c hc) K x y
    have e0 : finAv (fun w => ρ (i w)) K (fun φ => φ x * φ y) = finAv (fun w => (ν0 (ρ (i w)) : Measure ℝ)) K fun φ => φ x * φ y := by
      rw [show (fun w => ρ (i w)) = fun w => c0 (ρ (i w)) • (ν0 (ρ (i w)) : Measure ℝ) from funext fun w => (H' (i w)).2.2.2.1.2.2]
      exact finAv_smul (fun w => (H' (i w)).2.2.2.1.1) (fun w => (H' (i w)).2.2.2.1.2.1) _ _ _
    rw [e0]
    refine t.congr fun n => ?_
    rw [show (fun w => phiSpin (l (ρ (i w)) n) (b (ρ (i w)) n)) = fun w => c (ρ (i w)) n • (ν (ρ (i w)) n : Measure ℝ) from funext fun w => ((H' (i w)).2.2.2.2 n).2.2.2]
    exact (finAv_smul (fun w => ((H' (i w)).2.2.2.2 n).2.1) (fun w => ((H' (i w)).2.2.2.2 n).2.2.1) _ _ _).symm
  refine le_of_tendsto_of_tendsto' (T id K x y) ((T (fun u : U => (u : V)) (fun u v : U => K u v) x y).add (T id K x (θ y))) fun n => ?_
  exact refl_phi_all V θ U P K M (fun x => l (ρ x) n) (fun x => b (ρ x) n) (fun x => ((H' x).2.2.2.2 n).1) (fun x => by rw [ρθ]) (fun x => by rw [ρθ]) x y

end RealTime.Gap
