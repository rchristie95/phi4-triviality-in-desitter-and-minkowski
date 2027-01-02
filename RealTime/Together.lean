import RealTime.MassMain
import RealTime.DsMFree
import RealTime.DsMGreenLim
/-!
# From the lattice to the free field of mass `M` on de Sitter space in real time, for `0 < M² < 5`

This file joins two results: `Mass.full_mass_law`, which says which bare mass gives which physical mass on the sphere at a small fixed bare coupling, and `DsM.all_masses`, which continues the free field of every mass
`M² > 0` on the sphere to real time.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime

/-- **Mass renormalisation and real time on de Sitter space, at a small fixed bare coupling `g`.**  `b` is the critical value of the flat model.  There are a field strength `r = 1 + O(g)` and a scale
`Zs(a) ≍ log(1/a)^{1/3}` such that for every `M² ∈ (0, 5)` and every sequence of spacings `a_n → 0` the bare masses `2 - t_n` with `t_n = (1 - M²/2) Zs(a_n)` for large `n` have the following properties:

* the lattice model has states with these bare masses;
* in all these states the average of the field against every smooth function `h` on the sphere converges in law to a centred Gaussian variable, and its variance is the covariance of `DsM.sphereM M2 r`, the field with the kernel
  `r (-∇² + M²)⁻¹` on the sphere;
* this field continues to the free field of mass `M` (times `√r`) on de Sitter space in real time (`DsM.ContinuesM`).  This last clause is a statement about the field on the sphere alone.

*What is not said*: nothing for `M² ≥ 5` from the lattice; nothing about Ising spins or about the mass in the couplings; the convergence is in law for smooth `h`, not of moments.  That lattice expectations converge to inner products
and to continued correlation functions of the theory in real time is stated in `DsMStatement.lean` for `0 < M² ≤ 2` (`DsM.LatticeInner`, `DsM.LatticeDynamics`); `HeavyStatement.lean` has this and the present theorem for all `M² > 0`.  There is no explicit `g₀` and no rates; `Zs(a)/log(1/a)^{1/3}` is bounded from above and below, but not shown here to converge (see `Soft.MassConst`).  The lattice itself has no real-time dynamics: the limit is
taken first, on the sphere, and then continued. -/
def LatticeMassToRealTime : Prop := ∃ g₀ C : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → (∃! b, Critical (phiSpin (g / 4) b) 1) ∧ ∀ b, Critical (phiSpin (g / 4) b) 1 →
  ∃ (r : ℝ) (Zs : ℝ → ℝ), 0 < r ∧ |r - 1| ≤ C * g ∧ Mass.OneThird Zs ∧ ∀ M2 : ℝ, 0 < M2 → M2 < 5 →
    (∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∃ t : ℕ → ℝ, (∀ᶠ n in atTop, t n = (1 - M2 / 2) * Zs (a n)) ∧
      (∃ σ : ℕ → ProbabilityMeasure (Site → ℝ), ∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) ∧
      ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) → ∀ (H : R5 → ℝ) (h : C(S4, ℝ)), ContDiff ℝ (⊤ : ℕ∞) H → (∀ p : S4, h p = H p) →
        Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-((DsM.sphereM M2 r).cov h h) / 2)))) ∧
    DsM.ContinuesM M2 (DsM.dSW M2 r) (DsM.sphereM M2 r)

lemma scale_pos {Zs : ℝ → ℝ} (T : Mass.OneThird Zs) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) : ∀ᶠ n in atTop, 0 < Zs (a n) := by
  obtain ⟨c, C, c0, h⟩ := T
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  filter_upwards [ha'.eventually h, ha.eventually (gt_mem_nhds one_pos)] with n k k1
  exact lt_of_lt_of_le (mul_pos c0 (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div (a0 n)).2 k1)) _)) k.1

lemma free_cov {r M2 : ℝ} (h0 : 0 < M2) {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (L : Mass.FreeLimit r M2 a σ) {H : R5 → ℝ} {h : C(S4, ℝ)} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (e : ∀ p : S4, h p = H p) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-((DsM.sphereM M2 r).cov h h) / 2))) := by
  obtain ⟨F, hF, k⟩ := Mass.solvable M2 h0 H hH
  have F2 : ContDiff ℝ 2 F := contDiff_infty.1 hF 2
  have k' : ∀ p : S4, h p = -sphLap F p + M2 * F p := fun p => (e p).trans (k p)
  have c : (DsM.sphereM M2 r).cov h h = r * ∫ p : S4, F p * h p ∂area := by
    rw [DsM.cov_eq, DsM.cvM_solve (DsM.kap_lt h0) F2 k']; simp only [k']
  rw [c]; exact L F H h hF hH e k

theorem lattice_mass_to_real_time : LatticeMassToRealTime := by
  obtain ⟨g₀, C, p0, R⟩ := Mass.full_mass_law
  obtain ⟨g₁, p1, R1⟩ := Mass.bounded_mass_small
  refine ⟨min g₀ g₁, C, lt_min p0 p1, fun g g0 hg => ⟨(R1 g g0 (hg.trans_le (min_le_right _ _))).1, fun b hb => ?_⟩⟩
  obtain ⟨r, Zs, r0, r1, A, B, -⟩ := R g g0 (hg.trans_le (min_le_left _ _)) b hb
  refine ⟨r, Zs, r0, r1, A.third, fun M2 h0 h5 => ⟨fun a a0 ha => ?_, DsM.all_masses M2 r h0 r0⟩⟩
  have e : 2 * (1 - (1 - M2 / 2)) = M2 := by ring
  have lim : ∀ t : ℕ → ℝ, (∀ᶠ n in atTop, t n = (1 - M2 / 2) * Zs (a n)) → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 (1 - M2 / 2)) := fun t ht => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht, scale_pos A.third a0 ha] with n h1 h2
    rw [h1, mul_div_cancel_right₀ _ h2.ne']
  rcases le_total M2 2 with h2 | h2
  · obtain ⟨t, σ, t0, ht, hσ, -⟩ := A.reach M2 h0 h2 a a0 ha
    refine ⟨t, ht, ⟨σ, hσ⟩, fun σ' hσ' H h hH k => free_cov h0 ?_ hH k⟩
    have := A.law a t σ' _ a0 ha t0 hσ' (by linarith) (lim t ht)
    rwa [e] at this
  · obtain ⟨t, σ, t0, ht, hσ, -⟩ := B.reach M2 h2 h5 a a0 ha
    refine ⟨t, ht, ⟨σ, hσ⟩, fun σ' hσ' H h hH k => free_cov h0 ?_ hH k⟩
    have := (B.law a t σ' _ a0 ha t0 hσ' (by linarith) (lim t ht)).1
    rwa [e] at this

end RealTime
