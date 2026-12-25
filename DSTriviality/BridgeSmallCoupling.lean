module

public import DSTriviality.SmallLim
public import DSTriviality.StatementSmallCoupling

/-!
# Bounded bare masses at a small fixed coupling, from the published renormalisation group theorems

The proofs of `SmallCoupling` and `SmallCoupling'` of `StatementSmallCoupling.lean`.  Both are conditional on `RGInput`, which is not proved in Lean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Small

namespace FlatTriviality

variable {l b Z : ℝ}

/-- Averages over the sphere for `0 ≤ t ≤ T`. -/
lemma sphere_pos (R : RGFlat l (2 * b) Z) {T : ℝ} {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) (t0 : ∀ n, 0 ≤ t n) (tT : ∀ n, t n ≤ T)
    {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, StateK (phiSpin l b) (siteK 1 (a n) (2 - t n)) (σ n)) (h : C(S4, ℝ)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(Z * greenCov h h) / 2))) := by
  obtain ⟨M, hM⟩ := S4.lat_bd h
  refine (gauss_pos R ha a0 t0 tT hσ (h := fun n => S4.lat (a n) h) (fun n => hM (a n)) (S4.qa_crit R ha a0 h)).congr' ?_
  filter_upwards [ha.eventually_le_const one_pos] with n a1
  have st : Phi4.IsState l (2 * b) 1 (0, t n) (a n) (σ n) := (phi_stateK R.l_pos fun x y => by simpa using siteK_cp 1 (t n) (a n) x y).1 (hσ n)
  have d0 : (0 : ℝ × ℝ) ≤ (0, t n) := ⟨le_rfl, t0 n⟩
  refine integral_congr_ae ((S4.phi_field' (a0 n) a1 d0 st h).mono fun φ k => ?_)
  dsimp only
  rw [k, NNReal.coe_one, Real.sqrt_one, mul_one]

/-- A test function divided by `Ω³`. -/
lemma test_quot (f : Test) : ∃ M : ℝ, ∀ y, |f y * (S4.W y ^ 3)⁻¹| ≤ M := by
  have c : Continuous fun y => f y * (S4.W y ^ 3)⁻¹ := f.continuous.mul ((S4.W_cont.pow 3).inv₀ fun y => (pow_pos (S4.W_pos y) 3).ne')
  obtain ⟨M, hM⟩ := (f.hasCompactSupport.mul_right (f' := fun y => (S4.W y ^ 3)⁻¹)).exists_bound_of_continuous c
  exact ⟨M, hM⟩

/-- One test function at the critical point, along every sequence of spacings. -/
lemma flat_all (R : RGFlat l (2 * b) Z) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State (phiSpin l b) 1 (μ n)) (f : Test) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * ∑' x : Site, f (fun i => a n * x i) * φ x : ℝ) : ℂ)) ∂(μ n : Measure (Site → ℝ))) atTop
      (𝓝 (Real.exp (-(Z * masslessCov f f) / 2))) := by
  have hl := R.l_pos
  obtain ⟨M, hM⟩ := test_quot f
  have st : ∀ n, Phi4.IsState l (2 * b) 1 (0, (0 : ℝ)) (a n) (μ n) := fun n => Flat.ph_state (a n) (by simpa using state_phi hl b one_pos (hμ n))
  have sK : ∀ n, StateK (phiSpin l b) (siteK 1 (a n) (2 - 0)) (μ n) := fun n => (phi_stateK hl fun x y => by simpa using siteK_cp 1 0 (a n) x y).2 (st n)
  refine (gauss_pos R (T := 0) ha a0 (t := fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) sK (h := fun n x => f (S4.pa (a n) x) * (S4.W (S4.pa (a n) x) ^ 3)⁻¹) (fun n x => hM _) (v := Z * masslessCov f f) ?_).congr' ?_
  · refine (S4.na_crit R ha a0 f).congr fun n => ?_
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

/-- **All statements for one coupling**, from the theorems on the infinite lattice. -/
theorem bounded_mass_at {g : ℝ} (R : RGFlat (g / 4) (2 * b) Z) : BoundedMassAt g b Z where
  Z_pos := R.Z_pos
  exist := by
    have hl := R.l_pos
    have cr : Critical (phiSpin (g / 4) b) 1 := (crit_nphi hl b 1).2 (by rw [R.crit]; simp)
    have E := (heavy_phi_site hl b).1.2.2.1
    refine ⟨(E 1 1 2 cr le_rfl).1, fun a t => ?_⟩
    rcases le_total 0 t with t0 | t0
    · obtain ⟨σ, hσ⟩ := Phi4.exists_state (l := g / 4) (mu := 2 * b) (J := 1) (t := (0, t)) (a := a) hl ⟨le_rfl, t0⟩
      exact ⟨σ, (phi_stateK hl fun x y => by simpa using siteK_cp 1 t a x y).2 hσ⟩
    · exact (E 1 a (2 - t) cr (by linarith)).2
  flat a a0 ha μ hμ f := flat_all R ha a0 hμ f
  resp T := by
    obtain ⟨Sig, S0, H⟩ := two_main R (le_max_right T 0)
    obtain ⟨a₁, p, q, k⟩ := H 1 one_pos
    exact ⟨Sig, a₁, p, fun a t a0 h1 ht σ hσ x => resp_le S0 a0 (h1.trans q) (k a t a0 h1 (ht.trans (le_max_left _ _)) σ hσ) x⟩
  sphere a t a0 ha := fun ⟨T, hT⟩ σ hσ h => by
    refine tendsto_of_subseq_tendsto fun ns hn => ?_
    by_cases c : ∃ᶠ k in atTop, 0 ≤ t (ns k)
    · obtain ⟨ms, m1, m2⟩ := extraction_of_frequently_atTop c
      have hm := hn.comp m1.tendsto_atTop
      exact ⟨ms, sphere_pos R (T := T) (ha.comp hm) (fun n => a0 _) (t := fun n => t (ns (ms n))) m2 (fun n => (le_abs_self _).trans (hT _)) (fun n => hσ _) h⟩
    · rw [not_frequently] at c
      obtain ⟨ms, m1, m2⟩ := extraction_of_eventually_atTop c
      have hm := hn.comp m1.tendsto_atTop
      exact ⟨ms, gauss_neg R (T := T) (ha.comp hm) (fun n => a0 _) (t := fun n => t (ns (ms n))) (fun n => (not_le.1 (m2 n)).le) (fun n => by have := neg_abs_le (t (ns (ms n))); linarith [hT (ns (ms n))]) (fun n => hσ _) h⟩

/-- **Bounded bare masses at a small fixed coupling**, conditional on `RGInput L g`. -/
theorem small_coupling : SmallCoupling := fun L g hL g0 H => by
  obtain ⟨mc, Z, R⟩ := rg_flat hL g0 H
  have hl := R.l_pos
  have e : 2 * (mc / 2) = mc := by ring
  have cr : Critical (phiSpin (g / 4) (mc / 2)) 1 := (crit_nphi hl _ 1).2 (by rw [e, R.crit]; simp)
  have un : ∀ b, Critical (phiSpin (g / 4) b) 1 → b = mc / 2 := fun b hb => by
    have h1 := (crit_nphi hl b 1).1 hb
    have h2 := (crit_nphi hl _ 1).1 cr
    have := (mass_ex hl one_pos).unique h1.symm h2.symm
    linarith
  exact ⟨⟨mc / 2, cr, un⟩, Z, fun b hb => bounded_mass_at (by rw [un b hb, e]; exact R)⟩

/-- **The form with `g₀`**, conditional on `PublishedRG`. -/
theorem small_coupling' : SmallCoupling' := fun ⟨L₀, h⟩ => by
  obtain ⟨g₀, g0, k⟩ := h (max 2 L₀) (le_max_right _ _)
  exact ⟨g₀, g0, fun g p q => small_coupling _ g (le_max_left _ _) p (k g p q)⟩

end FlatTriviality
