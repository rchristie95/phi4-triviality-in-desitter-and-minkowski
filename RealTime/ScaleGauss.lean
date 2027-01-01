import RealTime.ScaleId
import DSTriviality.SmallLim

/-!
# Gaussian limits with the constant `Z`, along every sequence of spacings

The coupling is `J_c = 1`.  `gauss_all`: averages of the critical `φ⁴` field against bounded lattice functions.
`flat_Z`: `a³ ∑ f(ax) φ_x` converges in law to the Gaussian field with covariance `Z ∬ f f/(4π²|x - y|²)`, without any normalisation by a variance.
`sphere_Z`: the same on the sphere.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RealTime.Scale

open DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm)
open DSTriviality.GS (nphi nphi_law lieb_phi)
open FlatTriviality (sq2 greenCov masslessCov Test Site State phiSpin sphField state_phi test_quot)

variable {l b Z : ℝ} (hl : 0 < l) (hJ : Jc (nphi l (2 * b)) = 1) (P : Prof (GJ (nphi l (2 * b)) 1) Z)
include hl hJ P

lemma gc_pos : 0 < Z * greenCov 1 1 := by
  refine mul_pos P.pos ?_
  have := S4.green_pos
  unfold greenCov
  simpa using this

/-- **Gaussian limits** against bounded lattice functions. -/
theorem gauss_all {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State (phiSpin l b) 1 (μ n))
    {h : ℕ → Z4 → ℝ} {M : ℝ} (hh : ∀ n x, |h n x| ≤ M) {v : ℝ} (hv : Tendsto (fun n => a n ^ 6 * S4.qa (GJ (nphi l (2 * b)) 1) (a n) (h n)) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (Phi4.Phi 1 (a n) (h n) φ : ℂ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-v / 2))) := by
  have s1 : ∀ n, Phi4.IsState l (2 * b) 1 0 1 (μ n) := fun n => by simpa using state_phi hl b one_pos (hμ n)
  have st : ∀ n, Phi4.IsState l (2 * b) 1 0 (a n) (μ n) := fun n => Flat.ph_state (a n) (s1 n)
  have a1 := ha.eventually_le_const one_pos
  have V : ∀ {h : ℕ → Z4 → ℝ} {M v : ℝ}, (∀ n x, |h n x| ≤ M) → Tendsto (fun n => a n ^ 6 * S4.qa (GJ (nphi l (2 * b)) 1) (a n) (h n)) atTop (𝓝 v) →
      Tendsto (fun n => ∫ φ, Phi4.Phi 1 (a n) (h n) φ ^ 2 ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 v) := fun hh hv => by
    refine hv.congr' ?_
    filter_upwards [a1] with n h1
    rw [S4.phi_var hl (2 * b) P.mono (a0 n) h1 (s1 n) (hh n), NNReal.coe_one, mul_one]
  set A := Z * greenCov 1 1 with hA
  have A0 : 0 < A := gc_pos hl hJ P
  have q1 := S4.qa_Z (S := fun _ => GJ (nphi l (2 * b)) 1) (fun _ => P.two) (fun _ => P.mono) P.pos ha a0 (fun m hm k => P.blk _ (S4.fl_top ha a0) m hm k) 1
  have S := V (h := fun _ => 1) (M := 1) (fun n x => by simp) q1
  have Se : ∀ᶠ n in atTop, ∫ φ, Phi4.Phi 1 (a n) 1 φ ^ 2 ∂(μ n : Measure (Site → ℝ)) = Phi4.Sr l (2 * b) 1 0 (a n) := a1.mono fun n h1 => Phi4.S_eq (a0 n) h1 le_rfl (st n)
  have S := S.congr' Se
  obtain ⟨t₀, p, Sig, Tr⟩ := phi_small hl (2 * b)
  have Tr : Phi4.Triv (fun _ => l) (fun _ => 2 * b) a (fun _ => 0) fun _ => Jc (nphi l (2 * b)) := (Tr ha (Eventually.of_forall fun n => ⟨a0 n, le_rfl, by simpa using p.le⟩)).2
  rw [hJ] at Tr
  have G := Phi4.phi_gauss Tr (Eventually.of_forall st) hh √A
  have Sp := S.eventually_const_lt A0
  have q : ∀ᶠ n in atTop, ∫ φ, (Phi4.Phi 1 (a n) (h n) φ / √(Phi4.Sr l (2 * b) 1 0 (a n))) ^ 2 ∂(μ n : Measure (Site → ℝ)) = (∫ φ, Phi4.Phi 1 (a n) (h n) φ ^ 2 ∂(μ n : Measure (Site → ℝ))) / Phi4.Sr l (2 * b) 1 0 (a n) := by
    filter_upwards [Sp] with n p
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun φ => by dsimp only; rw [div_pow, Real.sq_sqrt p.le])
  have C := Small.chf_lim (ν := μ) (X := fun n φ => Phi4.Phi 1 (a n) (h n) φ / √(Phi4.Sr l (2 * b) 1 0 (a n))) (s := fun n => √(Phi4.Sr l (2 * b) 1 0 (a n))) (r := √A) (v := v)
    (Eventually.of_forall fun n => ((Phi4.Phi_meas (a0 n) (hh n)).div_const _).aestronglyMeasurable)
    (by
      filter_upwards [a1] with n h1
      have := (Phi4.tm_int (a0 n) h1 le_rfl (st n) ((Phi4.tm_Phi (J := 1) (a0 n) (hh n)).pow 2)).div_const (√(Phi4.Sr l (2 * b) 1 0 (a n)) ^ 2)
      simpa only [div_pow] using this)
    ((Real.continuous_sqrt.tendsto _).comp S) (Real.sqrt_pos.2 A0)
    (by
      refine (V hh hv).congr' ?_
      filter_upwards [q, Sp] with n h1 h2
      rw [h1, Real.sq_sqrt h2.le, mul_div_cancel₀ _ h2.ne'])
    (by
      refine G.congr' ?_
      filter_upwards [q] with n h1
      rw [h1])
  refine C.congr' ?_
  filter_upwards [Sp] with n p
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 p).ne']

/-- **Flat space.** -/
theorem flat_Z {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State (phiSpin l b) 1 (μ n)) (f : Test) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * ∑' x : Site, f (fun i => a n * x i) * φ x : ℝ) : ℂ)) ∂(μ n : Measure (Site → ℝ))) atTop
      (𝓝 (Real.exp (-(Z * masslessCov f f) / 2))) := by
  obtain ⟨M, hM⟩ := test_quot f
  have st : ∀ n, Phi4.IsState l (2 * b) 1 0 (a n) (μ n) := fun n => Flat.ph_state (a n) (by simpa using state_phi hl b one_pos (hμ n))
  have q := S4.cov_Z (S := fun _ => GJ (nphi l (2 * b)) 1) (fun _ => P.two) P.pos ha a0 (fun m hm k => P.blk _ (S4.fl_top ha a0) m hm k) f
  refine (gauss_all hl hJ P ha a0 hμ (h := fun n x => f (S4.pa (a n) x) * (S4.W (S4.pa (a n) x) ^ 3)⁻¹) (fun n x => hM _) (v := Z * masslessCov f f) ?_).congr' ?_
  · refine q.congr fun n => ?_
    unfold S4.na S4.qa S4.ph
    congr 1
    refine tsum_congr fun q => ?_
    rw [S4.Om_W, S4.Om_W]
    have := (S4.W_pos (S4.pa (a n) q.1)).ne'; have := (S4.W_pos (S4.pa (a n) q.2)).ne'
    field_simp
  · filter_upwards [ha.eventually_le_const one_pos] with n a1
    refine integral_congr_ae ((Phi4.Phi_ae (a0 n) a1 le_rfl (st n) (fun x => f (S4.pa (a n) x) * (S4.W (S4.pa (a n) x) ^ 3)⁻¹)).mono fun φ k => ?_)
    dsimp only
    rw [k, ← tsum_mul_left]
    congr 3
    refine tsum_congr fun x => ?_
    unfold Current.ww
    rw [S4.Om_W, NNReal.coe_one, Real.sqrt_one, mul_one]
    have := (S4.W_pos (S4.pa (a n) x)).ne'
    have e : S4.pa (a n) x = fun i => a n * (x i : ℝ) := rfl
    rw [← e]
    field_simp

/-- **The sphere.** -/
theorem sphere_Z {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State (phiSpin l b) 1 (μ n)) (h : C(_root_.FlatTriviality.S4, ℝ)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(μ n : Measure (Site → ℝ))) atTop
      (𝓝 (Real.exp (-(Z * greenCov h h) / 2))) := by
  obtain ⟨M, hM⟩ := S4.lat_bd h
  have s1 : ∀ n, Phi4.IsState l (2 * b) 1 0 1 (μ n) := fun n => by simpa using state_phi hl b one_pos (hμ n)
  have q := S4.qa_Z (S := fun _ => GJ (nphi l (2 * b)) 1) (fun _ => P.two) (fun _ => P.mono) P.pos ha a0 (fun m hm k => P.blk _ (S4.fl_top ha a0) m hm k) h
  refine (gauss_all hl hJ P ha a0 hμ (h := fun n => S4.lat (a n) h) (fun n => hM (a n)) q).congr' ?_
  filter_upwards [ha.eventually_le_const one_pos] with n a1
  refine integral_congr_ae ((S4.phi_field (2 * b) (a0 n) a1 (s1 n) h).mono fun φ k => ?_)
  dsimp only
  rw [k, NNReal.coe_one, Real.sqrt_one, mul_one]

/-- The variance of the average over the sphere. -/
theorem unit_Z {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State (phiSpin l b) 1 (μ n)) :
    Tendsto (fun n => FlatTriviality.unitS 1 (a n) (μ n)) atTop (𝓝 (Z * greenCov 1 1)) := by
  have s1 : ∀ n, Phi4.IsState l (2 * b) 1 0 1 (μ n) := fun n => by simpa using state_phi hl b one_pos (hμ n)
  have q := S4.qa_Z (S := fun _ => GJ (nphi l (2 * b)) 1) (fun _ => P.two) (fun _ => P.mono) P.pos ha a0 (fun m hm k => P.blk _ (S4.fl_top ha a0) m hm k) 1
  refine q.congr' ?_
  filter_upwards [ha.eventually_le_const one_pos] with n a1
  have k := S4.phi_var hl (2 * b) P.mono (a0 n) a1 (s1 n) (h := 1) (M := 1) fun x => by simp
  have k2 := S4.phi_S hl (2 * b) (a0 n) a1 le_rfl (Flat.ph_state (a n) (s1 n))
  rw [← Phi4.S_eq (a0 n) a1 le_rfl (Flat.ph_state (a n) (s1 n)), k, S4.sq_unit, NNReal.coe_one, mul_one, one_mul] at k2
  unfold FlatTriviality.unitS
  rw [one_mul, ← k2]; rfl

end RealTime.Scale
