import RealTime.HeavyJoint
import RealTime.HeavyStatement
/-!
# The mass law on the sphere for every `M² > 0`: the proofs

`all_mass_law : AllMassLaw`, `lattice_inner_all : LatticeInnerAll`, `lattice_dynamics_all : LatticeDynamicsAll`, `lattice_all_mass_to_real_time : LatticeAllMassToRealTime`, the statements of `RealTime/HeavyStatement.lean`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Heavy
open Rg RealTime.Mass

/-- Every sequence has a subsequence on which `t` has a sign. -/
lemma ex_sign (t : ℕ → ℝ) : ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ((∀ n, 0 ≤ t (u n)) ∨ ∀ n, t (u n) ≤ 0) := by
  by_cases h : ∃ᶠ n in atTop, 0 ≤ t n
  · obtain ⟨φ, h1, h2⟩ := extraction_of_frequently_atTop h
    exact ⟨φ, h1.tendsto_atTop, Or.inl h2⟩
  · obtain ⟨φ, h1, h2⟩ := extraction_of_eventually_atTop (not_frequently.1 h)
    exact ⟨φ, h1.tendsto_atTop, Or.inr fun n => (not_le.1 (h2 n)).le⟩

/-- A law on `ℝᵏ` is determined by the laws of the linear combinations. -/
lemma law_unique {k : ℕ} {ν ν' : ProbabilityMeasure (Fin k → ℝ)} {G : (Fin k → ℝ) → Measure ℝ} (h : ∀ e : Fin k → ℝ, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, e i * x i) = G e)
    (h' : ∀ e : Fin k → ℝ, (ν' : Measure (Fin k → ℝ)).map (fun x => ∑ i, e i * x i) = G e) : ν = ν' := by
  have i1 : IsProbabilityMeasure (ν : Measure (Fin k → ℝ)) := inferInstance
  have i2 : IsProbabilityMeasure (ν' : Measure (Fin k → ℝ)) := inferInstance
  apply Subtype.ext
  change (ν : Measure (Fin k → ℝ)) = (ν' : Measure (Fin k → ℝ))
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have e : ∀ x : Fin k → ℝ, L x = ∑ i, L (Pi.single i 1) * x i := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : Fin k → ℝ) = x i • Pi.single i 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have c : ∀ μ : ProbabilityMeasure (Fin k → ℝ), charFunDual (μ : Measure (Fin k → ℝ)) L = ∫ y : ℝ, Complex.exp (y * Complex.I) ∂((μ : Measure (Fin k → ℝ)).map fun x => ∑ i, L (Pi.single i 1) * x i) := fun μ => by
    have m : Measurable fun x : Fin k → ℝ => ∑ i, L (Pi.single i 1) * x i := Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
    rw [charFunDual_apply, integral_map m.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [e x])
  exact (c ν).trans ((congrArg (fun m : Measure ℝ => ∫ y : ℝ, Complex.exp (y * Complex.I) ∂m) ((h _).trans (h' _).symm)).trans (c ν').symm)

/-- `DsM.ToSphere` may be proved on the subsequences on which `t` has a sign. -/
lemma sphere_of_sign {M2 r : ℝ} {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)}
    (H : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ((∀ n, 0 ≤ t (u n)) ∨ ∀ n, t (u n) ≤ 0) → DsM.ToSphere M2 r (fun n => a (u n)) fun n => σ (u n)) : DsM.ToSphere M2 r a σ := by
  intro k h hh
  obtain ⟨u, hu, s⟩ := ex_sign t
  obtain ⟨ν, g, -⟩ := H u hu s k h hh
  have K : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ((∀ n, 0 ≤ t (u n)) ∨ ∀ n, t (u n) ≤ 0) → ∀ F : (Fin k → ℝ) → ℝ, Continuous F → (∃ (A : ℝ) (m : ℕ), ∀ x, |F x| ≤ A * (1 + ‖x‖) ^ m) →
      (∀ᶠ n in atTop, Integrable (fun φ => F fun i => a (u n) ^ 3 * sphField (a (u n)) (h i) φ) (σ (u n) : Measure (Site → ℝ))) ∧
      Tendsto (fun n => ∫ φ, F (fun i => a (u n) ^ 3 * sphField (a (u n)) (h i) φ) ∂(σ (u n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ)))) := fun u hu s => by
    obtain ⟨ν', g', l⟩ := H u hu s k h hh
    rw [law_unique g g']; exact l
  refine ⟨ν, g, fun F cF B => ⟨?_, of_sign (t := t) fun u hu s => (K u hu s F cF B).2⟩⟩
  have := of_sign (t := t) (f := fun n => Integrable (fun φ => F fun i => a n ^ 3 * sphField (a n) (h i) φ) (σ n : Measure (Site → ℝ))) (l := 𝓟 {p | p}) fun u hu s => tendsto_principal.2 (K u hu s F cF B).1
  exact tendsto_principal.1 this

/-- **The mass law for every `M² > 0`**, unconditionally. -/
theorem all_mass_law : AllMassLaw := by
  obtain ⟨ls, Cr, l0, H⟩ := all_inputsH
  refine ⟨min ls 4, Cr, by positivity, fun g p hg => ⟨sh_crit_unique p, fun b hb => ?_⟩⟩
  have h1 := hg.le.trans (min_le_left _ _)
  have h4 := hg.le.trans (min_le_right _ _)
  obtain ⟨r, r0, r1, I, ⟨T, G, hu, hT⟩, TT⟩ := H g p h1 b hb
  have g0 := sm_cg_pos r0
  obtain ⟨Zs, hZ, h⟩ := law_at' p h4 hb r0 g0 I
  obtain ⟨A, -⟩ := all_law p h4 hb r0 TT hZ.third h
  have TT' : ∀ q₀ : ℕ, ∃ (q : ℕ) (T : bx_Fam), q₀ ≤ q ∧ 12 ≤ q ∧ sh_Geo T q ∧ TorLim T g b r := fun q₀ => by
    obtain ⟨q, T, h1, h2, h3, h4⟩ := TT q₀
    exact ⟨q, T, h1, h2, h3, h4.base⟩
  have sph : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, bx_IsSt g b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) →
      DsM.ToSphere (2 * (1 - τ)) r a σ := fun a t σ τ a0 ha hσ τ1 hτ => sphere_of_sign (t := t) fun u hu s => by
    have a0' : ∀ n, 0 < a (u n) := fun _ => a0 _
    have ha' : Tendsto (fun n => a (u n)) atTop (𝓝 0) := ha.comp hu
    have hσ' : ∀ n, bx_IsSt g b (a (u n)) (t (u n)) (σ (u n)) := fun _ => hσ _
    have hτ' : Tendsto (fun n => t (u n) / Zs (a (u n))) atTop (𝓝 τ) := hτ.comp hu
    rcases s with s | s
    · have z : 0 ≤ τ := by
        refine ge_of_tendsto hτ' ?_
        filter_upwards [scale_pos hZ.third a0' ha'] with n hn using div_nonneg (s n) hn.le
      exact DsM.toSphere (by linarith) (by linarith) (h _ _ _ τ a0' ha' s hσ' τ1 hτ')
    · obtain ⟨L, Z⟩ := A.law _ _ _ τ a0' ha' hσ' τ1 hτ'
      exact to_sphere p hb (by linarith) r0 a0' ha' s hσ' L Z.2
  have law : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, bx_IsSt g b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) →
      FreeLimit r (2 * (1 - τ)) a σ ∧ ZeroModeLimit r (2 * (1 - τ)) a σ ∧ DsM.ToSphere (2 * (1 - τ)) r a σ := fun a t σ τ a0 ha hσ τ1 hτ =>
    ⟨(A.law a t σ τ a0 ha hσ τ1 hτ).1, (A.law a t σ τ a0 ha hσ τ1 hτ).2, sph a t σ τ a0 ha hσ τ1 hτ⟩
  refine ⟨r, Zs, r0, r1, ⟨law, A.conv, fun M2 h0 a a0 ha => ?_, A.off, A.off_conv⟩, hZ, large_at p h4 hb r0 TT' hZ.third h, bma p h4 hb r0 (at_inputs p h4 hb r0 g0 I hT) G hu le_rfl⟩
  choose σ hσ using fun n => ex_st p hb (a n) ((1 - M2 / 2) * Zs (a n))
  refine ⟨_, σ, Eventually.of_forall fun n => rfl, hσ, ?_⟩
  have := law a _ σ (1 - M2 / 2) a0 ha hσ (by linarith) (tendsto_const_nhds.congr' (by
    filter_upwards [scale_pos hZ.third a0 ha] with n h2
    rw [mul_div_cancel_right₀ _ h2.ne']))
  rwa [show 2 * (1 - (1 - M2 / 2)) = M2 by ring] at this

/-- The case `off` of `AllMassAt` is not empty: along every `a_n → 0` there are states with `t_n / Zs(a_n) → -∞`. -/
theorem off_exists {g b r : ℝ} {Zs : ℝ → ℝ} (T : OneThird Zs) (B : BoundedMassAt g b r) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) :
    ∃ (t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) ∧ Tendsto (fun n => t n / Zs (a n)) atTop atBot := by
  choose σ hσ using fun n : ℕ => B.exist.2 (a n) (-(n : ℝ) * Zs (a n))
  refine ⟨_, σ, hσ, (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).congr' ?_⟩
  filter_upwards [scale_pos T a0 ha] with n h
  exact (mul_div_cancel_right₀ _ h.ne').symm

/-- The characteristic function of one average. -/
lemma lat_cos {M2 r : ℝ} (h0 : 0 < M2) (r0 : 0 < r) {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (T : DsM.ToSphere M2 r a σ) {h : C(S4, ℝ)} (hh : bx_Smooth h) :
    Tendsto (fun n => ∫ φ, Real.cos (a n ^ 3 * sphField (a n) h φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-((DsM.sphereM M2 r).cov h h) / 2))) := by
  obtain ⟨ν, g, l⟩ := T 1 (fun _ => h) fun _ => hh
  have t := (l (fun x => Real.cos (x 0)) (by fun_prop) ⟨1, 0, fun x => by simpa using Real.abs_cos_le_one _⟩).2
  have g1 := g fun _ => 1
  have s : (∑ _i : Fin 1, (1 : ℝ) • h : C(S4, ℝ)) = h := by simp
  rw [s] at g1
  have v : ∫ x, Real.cos (x 0) ∂(ν : Measure (Fin 1 → ℝ)) = Real.exp (-((DsM.sphereM M2 r).cov h h) / 2) := by
    have mm : Measurable fun x : Fin 1 → ℝ => ∑ i, (1 : ℝ) * x i := by fun_prop
    rw [← DsM.gauss_cos (cov_nonneg h0 r0 hh), ← g1, integral_map mm.aemeasurable (by fun_prop)]
    simp
  rw [v] at t; exact t

theorem lattice_inner_all : LatticeInnerAll := fun M2 r a σ h0 r0 T => by
  obtain ⟨-, K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, X⟩ := DsM.all_masses M2 r h0 r0
  refine ⟨K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, fun f => (Real.exp (-((DsM.sphereM M2 r).cov f f) / 2) : ℂ) • e (Complex.I • q f), X, fun f => rfl, fun f g hf hg pf pg => ?_⟩
  have c := (Complex.continuous_ofReal.tendsto _).comp (lat_cos h0 r0 T (DsM.smooth_sub hg (DsM.smooth_turn hf)))
  have x := X.rec_inner f g pf pg
  exact x ▸ c

theorem lattice_dynamics_all : LatticeDynamicsAll := by
  intro M2 r a σ h0 r0 T K _ _ _ k w U q P H _ _ _ e Γ Φ v F hv
  have km := DsM.kap_lt h0
  have v' : v = DsM.Th.ev M2 r q e := funext hv
  refine ⟨by rw [v']; exact DsM.Th.ev_zero P, by rw [v']; exact F.rec_dense, fun f g hf hg pf θ₀ t0 pg => ?_⟩
  obtain ⟨𝓕, c, d, b, x⟩ := DsM.Th.tie km r0 P F f g pg
  have z0 : turn (DsM.Th.rotS 0) g = g := by
    ext p
    refine congrArg g (Subtype.ext ?_)
    ext i; fin_cases i <;> simp [DsM.Th.rotS]
  refine ⟨𝓕, c, d, b, fun s => ?_, fun θ hθ => ?_⟩
  · have := x 0 ⟨le_rfl, t0⟩ s
    rw [z0, Complex.ofReal_zero, mul_zero, add_zero] at this
    rw [v']; exact this
  · have y := x θ hθ 0
    have t : DsM.Th.time 1 0 = 1 := DsM.Th.time_zero DSTriviality.Mink.isom_one
    rw [t, F.Γ_one, Complex.ofReal_zero, zero_add] at y
    have l := (Complex.continuous_ofReal.tendsto _).comp (lat_cos h0 r0 T (DsM.smooth_sub (DsM.smooth_turn' (DsM.Th.rotS θ) hg) (DsM.smooth_turn hf)))
    have z : 𝓕 (Complex.I * θ) = ((Real.exp (-((DsM.sphereM M2 r).cov (turn (DsM.Th.rotS θ) g - turn flipS f) (turn (DsM.Th.rotS θ) g - turn flipS f)) / 2) : ℝ) : ℂ) := y.trans (F.rec_inner f (turn (DsM.Th.rotS θ) g) pf (pg θ hθ))
    rw [z]; exact l

/-- **Mass renormalisation and real time on de Sitter space for every `M² > 0`**, unconditionally. -/
theorem lattice_all_mass_to_real_time : LatticeAllMassToRealTime := by
  obtain ⟨g₀, C, p0, R⟩ := all_mass_law
  refine ⟨g₀, C, p0, fun g g0 hg => ⟨(R g g0 hg).1, fun b hb => ?_⟩⟩
  obtain ⟨r, Zs, r0, r1, A, B, -, -⟩ := (R g g0 hg).2 b hb
  refine ⟨r, Zs, r0, r1, B.third, fun M2 h0 => ⟨fun a a0 ha => ⟨?_, fun t σ ht hσ => ?_⟩, DsM.all_masses M2 r h0 r0⟩⟩
  · obtain ⟨t, σ, ht, hσ, -⟩ := A.reach M2 h0 a a0 ha
    refine ⟨t, σ, ht, tendsto_const_nhds.congr' ?_, hσ⟩
    filter_upwards [ht, scale_pos B.third a0 ha] with n h1 h2
    rw [h1, mul_div_cancel_right₀ _ h2.ne']
  · have L := A.law a t σ _ a0 ha hσ (by linarith) ht
    rw [show 2 * (1 - (1 - M2 / 2)) = M2 by ring] at L
    exact ⟨fun H h hH e => free_cov h0 L.1 hH e, L.2.2⟩
end RealTime.Heavy
