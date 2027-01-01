import RealTime.DsMFree
import RealTime.DsMGreenLim
import RealTime.DsMThRate
import RealTime.DsMThTie
import RealTime.DsMThPass
import RealTime.DsMThTail3
import RealTime.DsMThHv5
import RealTime.DsMStatement
import RealTime.DsMLate
import RealTime.DsMLight
import FixedCoupling.RgVal1
import FixedCoupling.RgSmcC39

/-!
# Light scalar fields on de Sitter space in real time: the proofs of the statements

`deSitter_all_masses`, `green_massive`, `two_pt_two`, `lattice_to_real_time`, `lattice_inner`; and for the dynamics seen by an observer `observer_geometry`, `short_distance`, `thermal_all_masses`,
`relax_all_masses`, `late_times`, `relax_rate`, `late_tail`, `late_commutator`, `heavy_rate`, `heavy_tail`, `second_law`, `no_lowest_energy`, `detector_all_masses`, `detector_formula`, `lattice_dynamics`.
`critical_tail`, `field_tail` are in `DsMLate.lean`, `light_field`, `massless_walk`, `slow_relaxation` in `DsMLight.lean`, and `light_field_sphere` is here.
-/

open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality

namespace RealTime.DsM

theorem deSitter_all_masses : DeSitterAllMasses := all_masses

theorem green_massive : GreenM := fun M2 h F hF q => by
  have g := green_mass (kap_lt h) hF q
  have e : ∀ p : S4, (dSW M2 1 (inner ℝ (p : R5) (q : R5) : ℝ)).re * (-sphLap F p + M2 * F p) = gM M2 p q * LL M2 F p := fun p => by rw [dSW_re, one_mul]; rfl
  simp only [e]; exact g

lemma Cut_conn : IsPreconnected Cut := by
  have e : Cut = (fun z : ℂ => 1 - z) '' Complex.slitPlane := by
    ext z; constructor
    · intro h; exact ⟨1 - z, h, by ring⟩
    · rintro ⟨w, hw, rfl⟩; change 1 - (1 - w) ∈ Complex.slitPlane; rwa [sub_sub_cancel]
  rw [e]
  exact (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected.image _ (by fun_prop : Continuous fun z : ℂ => 1 - z).continuousOn

/-- Two holomorphic functions on the domain that agree at small real points agree. -/
lemma Cut_unique {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Cut) (hg : DifferentiableOn ℂ g Cut) (e : ∀ x : ℝ, x < 1 → f x = g x) {b : ℂ} (hb : b ∈ Cut) : f b = g b := by
  have z0 : (0 : ℂ) ∈ Cut := by have := real_Cut (b := 0) one_pos; simpa using this
  have fr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    have t : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx : x ≠ 0 := hx
        exact Complex.ofReal_ne_zero.2 hx
    refine t.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))] with x hx using e x hx
  exact (hf.analyticOnNhd Cut_open).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd Cut_open) Cut_conn z0 fr hb

lemma two_holo : DifferentiableOn ℂ (fun z : ℂ => 1 / (8 * (Real.pi : ℂ) ^ 2 * (1 - z))) Cut := by
  have p : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have n8 : (8 : ℂ) ≠ 0 := by norm_num
  intro z hz
  have h : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (show 1 - z ∈ Complex.slitPlane from hz)
  have k : (8 * (Real.pi : ℂ) ^ 2 * (1 - z)) ≠ 0 := mul_ne_zero (mul_ne_zero n8 (pow_ne_zero 2 p)) h
  have d : DifferentiableAt ℂ (fun z : ℂ => 8 * (Real.pi : ℂ) ^ 2 * (1 - z)) z := by fun_prop
  exact ((differentiableAt_const (1 : ℂ)).fun_div d k).differentiableWithinAt

lemma FM_two_real (x : ℝ) (hx : x < 1) : FM 2 (x : ℂ) = (fun z : ℂ => 1 / (8 * (Real.pi : ℂ) ^ 2 * (1 - z))) x := by
  have := congrArg Complex.ofReal (FM_two hx)
  rw [FM_real 2 hx] at this
  rw [this]; push_cast; ring

/-- The two-point function at `M² = 2` in the whole domain. -/
lemma FM_two_cut {b : ℂ} (hb : b ∈ Cut) : FM 2 b = 1 / (8 * (Real.pi : ℂ) ^ 2 * (1 - b)) := Cut_unique (FM_holo kap_two) two_holo FM_two_real hb

theorem two_pt_two : TwoPtTwo := fun r b hb => by
  have a : dSW 2 r b = r / (8 * Real.pi ^ 2 * (1 - b)) := by rw [dSW_eq, FM_two_cut (Cut_iff.2 hb), mul_one_div]
  refine ⟨a, ?_⟩
  have N : ((∫ z : S4 × S4, green z.1 z.2 ∂area.prod area : ℝ) : ℂ) ≠ 0 := by exact_mod_cast DSTriviality.S4.green_pos.ne'
  rw [a, wDS]; field_simp

/-- **The Sobolev form is the form of the kernel.** -/
theorem sobo_cov {M2 : ℝ} (h0 : 0 < M2) (h2 : M2 ≤ 2) (r : ℝ) {h : C(S4, ℝ)} (hh : Rg.bx_Smooth h) : (sphereM M2 r).cov h h = r * Rg.bx_sobo M2 fun p => h p := by
  obtain ⟨H, hH, e⟩ := hh
  obtain ⟨G, hG, e'⟩ := Rg.smc_reso h0 h2 hH
  have G2 : ContDiff ℝ 2 G := contDiff_infty.1 hG 2
  have k : ∀ p : S4, h p = -sphLap G p + M2 * G p := fun p => (e p).trans (e' p)
  rw [cov_eq, cvM_solve (kap_lt h0) G2 k]
  have f : (fun p : S4 => h p) = fun p => -sphLap G p + M2 * G p := funext k
  rw [f, Rg.bx_sobo_eq h0.le G2]

lemma smooth_sum {k : ℕ} {h : Fin k → C(S4, ℝ)} (hh : ∀ i, Rg.bx_Smooth (h i)) (e : Fin k → ℝ) : Rg.bx_Smooth (∑ i, e i • h i) := by
  choose H hH v using hh
  refine ⟨fun x => ∑ i, e i * H i x, ContDiff.sum fun i _ => contDiff_const.mul (hH i), fun p => ?_⟩
  simp [v]

lemma toSphere {M2 r : ℝ} (h0 : 0 < M2) (h2 : M2 ≤ 2) {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (c : Rg.bx_Case1 r M2 fun n => Rg.bx_latSys (a n) (σ n)) : ToSphere M2 r a σ := fun k h hh => by
  obtain ⟨ν, g, l⟩ := c.2 k h hh
  refine ⟨ν, fun e => ?_, fun F cF ⟨A, m, b⟩ => ?_⟩
  · have v := sobo_cov h0 h2 r (smooth_sum hh e)
    have f : (fun p : S4 => (∑ i, e i • h i : C(S4, ℝ)) p) = fun p => ∑ i, e i * h i p := by funext p; simp
    rw [f] at v
    exact (g e).trans (congrArg (fun x : ℝ => gaussianReal 0 x.toNNReal) v.symm)
  · obtain ⟨i, t⟩ := l (fun x => F x.2) (cF.comp continuous_snd) ⟨|A|, m, fun x => (b x.2).trans (by
      have : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
      exact mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) (by linarith) m) (by positivity) (abs_nonneg A))⟩
    refine ⟨i, ?_⟩
    have e : ∫ x : ℝ × (Fin k → ℝ), F x.2 ∂(Measure.dirac 0).prod (ν : Measure (Fin k → ℝ)) = ∫ x, F x ∂(ν : Measure (Fin k → ℝ)) := by rw [integral_fun_snd (fun x => F x)]; simp
    rw [e] at t
    exact t

theorem lattice_to_real_time : LatticeToRealTime := by
  obtain ⟨ls, l0, Cr, H⟩ := Rg.main_claimV
  refine ⟨ls, l0, Cr, fun l hl hls => ⟨(H l hl hls).1, fun b hb => ?_⟩⟩
  obtain ⟨r, r0, r1, M, -⟩ := (H l hl hls).2 b hb
  refine ⟨r, r0, r1, fun M2 h0 h2 => ⟨fun a a0 a1 ha => ?_, fun h hh => sobo_cov h0 h2 r hh, continuesM h0 r0⟩⟩
  obtain ⟨t, t0, T⟩ := M.mass M2 h0 h2 a a0 ha
  choose σ hσ using fun n => (M.exist (a n) (t n) (a0 n) (a1 n) (t0 n)).1
  exact ⟨t, t0, ⟨σ, hσ⟩, fun σ hσ => toSphere h0 h2 (T σ hσ)⟩

/-! ### Reflected expectations -/

lemma gauss_cos {v : ℝ} (h : 0 ≤ v) : ∫ y, Real.cos y ∂gaussianReal 0 v.toNNReal = Real.exp (-v / 2) := by
  have c := charFun_gaussianReal (μ := 0) (v := v.toNNReal) 1
  rw [charFun_apply_real] at c
  have i : Integrable (fun y : ℝ => Complex.exp (((1 : ℝ) : ℂ) * y * Complex.I)) (gaussianReal 0 v.toNNReal) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have a := congrArg Complex.re c
  rw [← RCLike.re_eq_complex_re, ← integral_re i] at a
  have e : ∀ y : ℝ, RCLike.re (Complex.exp (((1 : ℝ) : ℂ) * y * Complex.I)) = Real.cos y := fun y => by
    rw [RCLike.re_eq_complex_re, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, one_mul]
  simp only [e] at a
  rw [a, RCLike.re_eq_complex_re]
  have : ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((v.toNNReal : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2 = ((-v / 2 : ℝ) : ℂ) := by
    rw [Real.coe_toNNReal v h]; push_cast; ring
  rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]

lemma smooth_turn' (R : R5 ≃ₗᵢ[ℝ] R5) {f : C(S4, ℝ)} (h : Rg.bx_Smooth f) : Rg.bx_Smooth (turn R f) := by
  obtain ⟨H, hH, e⟩ := h
  exact ⟨fun x => H (R x), hH.comp R.contDiff, fun p => e _⟩

lemma smooth_turn {f : C(S4, ℝ)} (h : Rg.bx_Smooth f) : Rg.bx_Smooth (turn flipS f) := smooth_turn' flipS h

lemma smooth_sub {f g : C(S4, ℝ)} (h : Rg.bx_Smooth f) (h' : Rg.bx_Smooth g) : Rg.bx_Smooth (f - g) := by
  obtain ⟨H, hH, e⟩ := h
  obtain ⟨H', hH', e'⟩ := h'
  exact ⟨fun x => H x - H' x, hH.sub hH', fun p => by simp [e, e']⟩

lemma cov_nonneg {M2 r : ℝ} (h0 : 0 < M2) (h2 : M2 ≤ 2) (r0 : 0 < r) {h : C(S4, ℝ)} (hh : Rg.bx_Smooth h) : 0 ≤ (sphereM M2 r).cov h h := by
  obtain ⟨H, hH, e⟩ := hh
  obtain ⟨G, hG, e'⟩ := Rg.smc_reso h0 h2 hH
  have G2 : ContDiff ℝ 2 G := contDiff_infty.1 hG 2
  rw [cov_eq, cvM_solve (kap_lt h0) G2 fun p => (e p).trans (e' p)]
  refine mul_nonneg r0.le ?_
  have cG := c_sph G2
  have lG : Continuous fun p : S4 => sphLap G p := DSTriviality.S4.lap_cont G2
  have i1 : Integrable (fun p : S4 => G p * -sphLap G p) area := c_intg (cG.mul lG.neg)
  have i2 : Integrable (fun p : S4 => M2 * G p ^ 2) area := c_intg (continuous_const.mul (cG.pow 2))
  have s : ∀ p : S4, G p * (-sphLap G p + M2 * G p) = G p * -sphLap G p + M2 * G p ^ 2 := fun p => by ring
  simp only [s]
  rw [integral_add i1 i2]
  exact add_nonneg (lap_pos G2) (integral_nonneg fun p => mul_nonneg h0.le (sq_nonneg _))

/-- **The covariance of a light field on the sphere.** -/
theorem light_field_sphere : LightFieldSphere := by
  refine ⟨fun r f g => ⟨(cvM_zero f g).1, light_cov r f g⟩, fun r f r0 h => light_div r0 f h, area_val, fun F hF q => ?_, fun f hf z => ?_⟩
  · have g := W0_green hF q
    exact ⟨g.1, g.2.2⟩
  · have t := light_cov 1 f f
    simp only [z, mul_zero, sub_zero, one_mul] at t
    refine ge_of_tendsto t ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with m hm using cov_nonneg hm.1 hm.2.le one_pos hf

lemma lat_cos {M2 r : ℝ} (h0 : 0 < M2) (h2 : M2 ≤ 2) (r0 : 0 < r) {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (T : ToSphere M2 r a σ) {h : C(S4, ℝ)} (hh : Rg.bx_Smooth h) :
    Tendsto (fun n => ∫ φ, Real.cos (a n ^ 3 * sphField (a n) h φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-((sphereM M2 r).cov h h) / 2))) := by
  obtain ⟨ν, g, l⟩ := T 1 (fun _ => h) fun _ => hh
  have t := (l (fun x => Real.cos (x 0)) (by fun_prop) ⟨1, 0, fun x => by simpa using Real.abs_cos_le_one _⟩).2
  have g1 := g fun _ => 1
  have s : (∑ _i : Fin 1, (1 : ℝ) • h : C(S4, ℝ)) = h := by simp
  rw [s] at g1
  have v : ∫ x, Real.cos (x 0) ∂(ν : Measure (Fin 1 → ℝ)) = Real.exp (-((sphereM M2 r).cov h h) / 2) := by
    have mm : Measurable fun x : Fin 1 → ℝ => ∑ i, (1 : ℝ) * x i := by fun_prop
    rw [← gauss_cos (cov_nonneg h0 h2 r0 hh), ← g1, integral_map mm.aemeasurable (by fun_prop)]
    simp
  rw [v] at t; exact t

theorem lattice_inner : LatticeInner := fun M2 r a σ h0 h2 r0 T => by
  obtain ⟨-, K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, X⟩ := continuesM h0 r0
  refine ⟨K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, fun f => (Real.exp (-((sphereM M2 r).cov f f) / 2) : ℂ) • e (Complex.I • q f), X, fun f => rfl, fun f g hf hg pf pg => ?_⟩
  have c := (Complex.continuous_ofReal.tendsto _).comp (lat_cos h0 h2 r0 T (smooth_sub hg (smooth_turn hf)))
  have x := X.rec_inner f g pf pg
  exact x ▸ c

/-! ### The dynamics seen by an observer -/

/-- **The geometry of the observer.** -/
theorem observer_geometry : Th.Observer := Th.observer

theorem short_distance : ShortDistance := fun M2 r h0 _ => by
  have t := (FM_near (kap_lt h0)).const_mul r
  rw [mul_one_div] at t
  refine t.congr fun b => ?_
  rw [dSW_eq, Complex.re_ofReal_mul]; ring

theorem thermal_all_masses : ThermalAllMasses := fun _ _ h0 r0 _ _ _ _ _ _ _ _ P _ l =>
  ⟨fun _ hf _ hg => Th.particle_kms (kap_lt h0) r0 P l hf hg, fun _ _ _ _ _ _ _ F => Th.field_thermal (kap_lt h0) r0 P F l⟩

theorem relax_all_masses : RelaxAllMasses := by
  intro M2 r h0 r0 K _ _ _ k w U q P Λ l
  have m := Th.time_mix (kap_lt h0) r0 P l
  refine ⟨m, ?_⟩
  intro H _ _ _ e Γ Φ F B hB x y
  exact ⟨(Th.field_weyl P F l).relax m F.e_dense hB x y (Or.inl rfl), (Th.field_weyl P F l).relax m F.e_dense hB x y (Or.inr rfl)⟩

theorem late_times : LateTimes := fun _ _ h0 r0 _ _ _ _ _ _ _ _ P _ l _ _ hV hZ =>
  ⟨fun h1 => Th.late_point h0 h1 r0 P l hV hZ, fun _ d0 hd => Th.late_bound d0 hd r0 P l hV hZ⟩

theorem no_lowest_energy : NoLowestEnergy := fun _ _ h0 r0 _ _ _ _ _ _ _ _ P _ l =>
  ⟨(Th.time_no_ground (kap_lt h0) r0 P l).1, fun H _ _ _ e Γ Φ F => (Th.time_no_ground (kap_lt h0) r0 P l).2 H e Γ Φ F⟩

theorem detector_all_masses : DetectorAllMasses := by
  intro M2 r h0 r0
  have km := kap_lt h0
  choose x x0 hx using Th.JE_nonneg km
  have ev : ∀ E, x (-E) = x E := fun E => by exact_mod_cast (hx (-E)).symm.trans ((Th.JE_even M2 E).trans (hx E))
  have four : ∀ ε, 0 < ε → ε < 2 * Real.pi → ∀ E : ℝ, Integrable (fun s : ℝ => Complex.exp (-(Complex.I * E * s)) * dSW M2 r (Complex.cosh (s - Complex.I * ε))) ∧
      ∫ s : ℝ, Complex.exp (-(Complex.I * E * s)) * dSW M2 r (Complex.cosh (s - Complex.I * ε)) = ((Real.exp (ε * E) * (r * (Real.exp (-(Real.pi * E)) * x E)) : ℝ) : ℂ) := fun ε e0 e1 E => by
    obtain ⟨i, v⟩ := Th.rate_eq km E e0 e1
    have e : ∀ s : ℝ, Complex.exp (-(Complex.I * E * s)) * dSW M2 r (Complex.cosh (s - Complex.I * ε)) = r * (Complex.exp (-(Complex.I * E * s)) * FM M2 (Complex.cosh (s - Complex.I * ε))) := fun s => by
      rw [dSW_eq]; ring
    simp only [e]
    refine ⟨i.const_mul _, ?_⟩
    rw [integral_const_mul, v, hx]; push_cast; ring
  refine ⟨fun E => r * (Real.exp (-(Real.pi * E)) * x E), fun E => ⟨by have := x0 E; positivity, ?_⟩, ?_, four, fun E => ?_, ?_⟩
  · simp only
    have : Real.exp (-(Real.pi * -E)) = Real.exp (2 * Real.pi * E) * Real.exp (-(Real.pi * E)) := by rw [← Real.exp_add]; congr 1; ring
    rw [ev, this]; ring
  · obtain ⟨E, hE⟩ := Th.JE_ne km
    refine ⟨E, mul_ne_zero r0.ne' (mul_ne_zero (Real.exp_pos _).ne' fun z => hE ?_)⟩
    rw [hx, z, Complex.ofReal_zero]
  · have c : Continuous fun ε : ℝ => ((Real.exp (ε * E) * (r * (Real.exp (-(Real.pi * E)) * x E)) : ℝ) : ℂ) := by fun_prop
    have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [zero_mul, Real.exp_zero, one_mul] at t
    refine t.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by have := Real.pi_pos; positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε using (four ε hε.1 hε.2 E).2.symm
  · intro K _ _ _ k w U q P Λ l ε e0 e1 s
    have t := fun s : ℝ => Th.path_tube l s (half_pos e0) (by linarith : ε / 2 < Real.pi)
    have t0 := t 0
    rw [Complex.ofReal_zero, zero_add] at t0
    refine ⟨t s, ?_⟩
    rw [P.k_inner _ _ (t s) t0, Th.path_bar, Th.path_form l, ← Complex.cosh_neg]
    congr 2
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- **The detector in closed form.** -/
theorem detector_formula : DetectorFormula := by
  intro M2 r h0 r0
  have km := kap_lt h0
  choose x x0 hx using Th.JE_pos km
  refine ⟨fun E => r * (Real.exp (-(Real.pi * E)) * x E), fun E => by have := x0 E; positivity, fun ν hν E => ?_, fun ε e0 e1 E => ?_⟩
  · have j := (hx E).symm.trans (Th.JE_eq km hν E)
    push_cast at j ⊢
    rw [j]; ring
  · obtain ⟨i, v⟩ := Th.rate_eq km E e0 e1
    have e : ∀ s : ℝ, Complex.exp (-(Complex.I * E * s)) * dSW M2 r (Complex.cosh (s - Complex.I * ε)) = r * (Complex.exp (-(Complex.I * E * s)) * FM M2 (Complex.cosh (s - Complex.I * ε))) := fun s => by
      rw [dSW_eq]; ring
    simp only [e]
    refine ⟨i.const_mul _, ?_⟩
    rw [integral_const_mul, v, hx]; push_cast; ring

/-- **The rate of the return to equilibrium.** -/
theorem relax_rate : RelaxRate := by
  intro M2 r h0 r0 K _ _ _ k w U q P Λ l δ d0 d1 d2
  have hk : kap M2 ≤ 3 / 2 - δ := by unfold kap; linarith
  have R : ∀ f ∈ Th.patch Λ, ∀ g ∈ Th.patch Λ, ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (U (Th.time Λ s) (w g)) : ℂ)‖ ≤ C * Real.exp (-(δ * |s|)) := fun f hf g hg => by
    have := Th.particle_rate (kap_lt h0) r0 P l hf hg hk (by linarith) (by linarith)
    rwa [sub_sub_cancel] at this
  refine ⟨R, ?_⟩
  intro H _ _ _ e Γ Φ F f hf g hg h hh
  exact (Th.field_weyl P F l).rate d0.le (R f hf g hg) (R h hh g hg)

/-- **The leading term at late times.** -/
theorem late_tail : LateTail := by
  intro M2 r h0 h1 r0 K _ _ _ k w U q P Λ l Δ hΔ
  have hΔ : Δ = 3 / 2 - kap M2 := hΔ
  have k0 : 0 < kap M2 := Real.sqrt_pos.2 (by linarith)
  have k1 := kap_lt h0
  subst hΔ
  refine ⟨fun f hf g hg => ?_, ?_, fun f hf f0 ne => Th.ov_pos l _ hf f0 ne⟩
  · have t := Th.particle_tail h0 h1 r0 P l hf hg
    rw [tailC_eq h0 h1, mul_comm (3 / 2 - kap M2) Real.pi] at t
    exact t
  · have a := Real.Gamma_pos_of_pos (show 0 < 3 / 2 - (3 / 2 - kap M2) by linarith)
    have b := Real.Gamma_pos_of_pos (show 0 < 3 / 2 - kap M2 by linarith)
    have := Real.pi_pos
    unfold tailC; positivity

/-- **The rate for heavy fields.** -/
theorem heavy_rate : HeavyRate := by
  intro M2 r hm r0 K _ _ _ k w U q P Λ l
  have R : ∀ f ∈ Th.patch Λ, ∀ g ∈ Th.patch Λ, ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (U (Th.time Λ s) (w g)) : ℂ)‖ ≤ C * Real.exp (-(3 / 2 * |s|)) :=
    fun f hf g hg => Th.particle_rate_hv hm r0 P l hf hg
  refine ⟨R, ?_⟩
  intro H _ _ _ e Γ Φ F f hf g hg h hh
  exact (Th.field_weyl P F l).rate (by norm_num) (R f hf g hg) (R h hh g hg)

/-- **The ringing of a heavy field.** -/
theorem heavy_tail : HeavyTail := by
  intro M2 r hm r0 K _ _ _ k w U q P Λ l μ hμ A hA
  have m0 : 0 < μ := by rw [hμ]; exact Real.sqrt_pos.2 (by linarith)
  have mc : Complex.I * (μ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 m0.ne')
  have T := fun (f : TestFn) (hf : f ∈ Th.patch Λ) (g : TestFn) (hg : g ∈ Th.patch Λ) => Th.particle_ring hm r0 P l hf hg hμ (R := A f g) fun ν => hA f g ν
  refine ⟨fun f hf g hg => ⟨T f hf g hg, fun ne z => ?_⟩, ?_⟩
  · have d := z.sub (T f hf g hg)
    rw [sub_zero] at d
    obtain ⟨a, b⟩ := Th.osc_zero m0 (d.congr fun s => sub_sub_cancel _ _)
    exact ne.elim (fun h => h a) fun h => h b
  · obtain ⟨f, hf, H⟩ := Th.ovC_ex l μ
    have c : ∀ ν : ℂ, ν.re = 0 → ν ≠ 0 → |ν.im| ≤ μ → A f f ν ≠ 0 := fun ν h1 h2 h3 => by
      rw [hA]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 r0.ne') (Th.CH_ne h1 h2)) (Complex.exp_ne_zero _)) (mul_ne_zero (H ν h3).2 (H ν h3).1)
    exact ⟨f, hf, f, hf, c _ (by simp) mc (by simp [abs_of_pos m0]), c _ (by simp) (neg_ne_zero.2 mc) (by simp [abs_of_pos m0])⟩

/-- **The commutator at late times.** -/
theorem late_commutator : LateCommutator := by
  intro M2 r h0 h1 r0 K _ _ _ k w U q P Λ l Δ hΔ f hf g hg
  obtain ⟨T, c0, ov⟩ := late_tail M2 r h0 h1 r0 K k w U q P Λ l Δ hΔ
  have k0 : 0 < √(9 / 4 - M2) := Real.sqrt_pos.2 (by linarith)
  have k1 : √(9 / 4 - M2) < 3 / 2 := kap_lt h0
  have t := (Complex.continuous_im.tendsto _).comp (T f hf g hg)
  have t' : Tendsto (fun s : ℝ => Real.exp (Δ * s) * (inner ℂ (w f) (U (Th.time Λ s) (w g)) : ℂ).im) atTop (𝓝 (tailC r Δ * Real.sin (Real.pi * Δ) * (Th.overlap Λ Δ (-1) f * Th.overlap Λ Δ 1 g))) := by
    refine (t.congr fun s => ?_).trans_eq ?_
    · simp only [Function.comp]; rw [Complex.im_ofReal_mul]
    · rw [Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]; congr 1; ring
  refine ⟨t', fun e => ?_, fun ne f0 fn g0 gn => ?_, ?_⟩
  · have : Δ = 1 := by
      rw [hΔ, e, show (9 / 4 - 2 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [this, mul_one, Real.sin_pi]
  · have sn : Real.sin (Real.pi * Δ) ≠ 0 := fun z => by
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 z
      have hn : (n : ℝ) = Δ := by
        rw [mul_comm] at hn; exact mul_left_cancel₀ Real.pi_pos.ne' hn
      have a : (0 : ℝ) < n := by rw [hn, hΔ]; linarith
      have b : (n : ℝ) < 2 := by rw [hn, hΔ]; linarith
      have a' : 0 < n := by exact_mod_cast a
      have b' : n < 2 := by exact_mod_cast b
      have n1 : n = 1 := by omega
      rw [n1, Int.cast_one] at hn
      have s2 : √(9 / 4 - M2) = 1 / 2 := by linarith
      have := Real.sq_sqrt (show 0 ≤ 9 / 4 - M2 by linarith)
      rw [s2] at this
      exact ne (by linarith)
    have p1 := (ov f hf f0 fn).2
    have p2 := (ov g hg g0 gn).1
    have nz : tailC r Δ * Real.sin (Real.pi * Δ) * (Th.overlap Λ Δ (-1) f * Th.overlap Λ Δ 1 g) ≠ 0 := mul_ne_zero (mul_ne_zero c0.ne' sn) (mul_pos p1 p2).ne'
    exact (t'.eventually_ne nz).mono fun s hs z => hs (by rw [z, mul_zero])
  · intro H _ _ _ e Γ Φ F s x
    have W := Th.field_weyl P F l
    obtain ⟨g', hg', c⟩ := Th.patch_move l s hg
    have cw := P.cov (Th.time Λ s) g g' (Th.time_isom l s) c
    have cΦ : ∀ y, Γ (Th.time Λ s) (Φ g (Γ (Th.time Λ (-s)) y)) = Φ g' y := fun y => by
      have := F.Φ_cov (Th.time Λ s) g g' (Th.time_isom l s) c
      have a : Γ (Th.time Λ s) (Φ g (Γ (Th.time Λ (-s)) y)) = Φ g' (Γ (Th.time Λ s) (Γ (Th.time Λ (-s)) y)) := congrArg (fun A : H →L[ℂ] H => A (Γ (Th.time Λ (-s)) y)) this
      rw [a, W.Γ_grp.cancel]
    rw [cΦ, cΦ, cw]
    have h1 : Φ f (Φ g' x) = Complex.exp (-Complex.I * ((inner ℂ (w f) (w g')).im : ℂ)) • Φ (f + g') x := congrArg (fun A : H →L[ℂ] H => A x) (F.Φ_mul f g')
    have h2 : Φ g' (Φ f x) = Complex.exp (-Complex.I * ((inner ℂ (w g') (w f)).im : ℂ)) • Φ (g' + f) x := congrArg (fun A : H →L[ℂ] H => A x) (F.Φ_mul g' f)
    rw [h1, h2, add_comm g' f, smul_smul, ← Complex.exp_add]
    congr 2
    have : (inner ℂ (w g') (w f) : ℂ).im = -(inner ℂ (w f) (w g') : ℂ).im := by rw [← inner_conj_symm, Complex.conj_im]
    rw [this]; push_cast; ring

/-- **The second law for an observer.** -/
theorem second_law : SecondLaw := by
  intro M2 r h0 r0 K _ _ _ k w U q P Λ l H _ _ _ e Γ Φ F
  have W := Th.field_weyl P F l
  have T := (Th.field_thermal (kap_lt h0) r0 P F l).1
  have A := Th.thermal_passive (by have := Real.pi_pos; positivity) (Th.vN_star (W.star_range (Th.patch Λ))) W.Γ_grp F.vac_norm W.vac_inv T
  refine ⟨A, fun f hf => ?_⟩
  have m : Φ f ∈ Th.vN (Φ '' Th.patch Λ) := Set.subset_centralizer_centralizer (Set.mem_image_of_mem Φ hf)
  obtain ⟨y, hy⟩ := Th.particle_gen (kap_lt h0) r0 P l hf
  obtain ⟨E, hE⟩ := W.energy hy
  exact ⟨m, W.unitary f, E, A _ m (W.unitary f) E hE, hE⟩

theorem lattice_dynamics : LatticeDynamics := by
  intro M2 r a σ h0 h2 r0 T K _ _ _ k w U q P H _ _ _ e Γ Φ v F hv
  have km := kap_lt h0
  have v' : v = Th.ev M2 r q e := funext hv
  refine ⟨by rw [v']; exact Th.ev_zero P, by rw [v']; exact F.rec_dense, fun f g hf hg pf θ₀ t0 pg => ?_⟩
  obtain ⟨𝓕, c, d, b, x⟩ := Th.tie km r0 P F f g pg
  have z0 : turn (Th.rotS 0) g = g := by
    ext p
    refine congrArg g (Subtype.ext ?_)
    ext i; fin_cases i <;> simp [Th.rotS]
  refine ⟨𝓕, c, d, b, fun s => ?_, fun θ hθ => ?_⟩
  · have := x 0 ⟨le_rfl, t0⟩ s
    rw [z0, Complex.ofReal_zero, mul_zero, add_zero] at this
    rw [v']; exact this
  · have y := x θ hθ 0
    have t : Th.time 1 0 = 1 := Th.time_zero DSTriviality.Mink.isom_one
    rw [t, F.Γ_one, Complex.ofReal_zero, zero_add] at y
    have l := (Complex.continuous_ofReal.tendsto _).comp (lat_cos h0 h2 r0 T (smooth_sub (smooth_turn' (Th.rotS θ) hg) (smooth_turn hf)))
    have z : 𝓕 (Complex.I * θ) = ((Real.exp (-((sphereM M2 r).cov (turn (Th.rotS θ) g - turn flipS f) (turn (Th.rotS θ) g - turn flipS f)) / 2) : ℝ) : ℂ) := y.trans (F.rec_inner f (turn (Th.rotS θ) g) pf (pg θ hθ))
    rw [z]; exact l


end RealTime.DsM
