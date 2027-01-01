import RealTime.DsMFree
import RealTime.DsMGreenLim
import RealTime.DsMStatement
import FixedCoupling.RgVal1
import FixedCoupling.RgSmcC39

/-!
# Light scalar fields on de Sitter space in real time: the proofs of the statements

`deSitter_all_masses`, `green_massive`, `two_pt_two`, `lattice_to_real_time`, `lattice_inner`.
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

lemma smooth_turn {f : C(S4, ℝ)} (h : Rg.bx_Smooth f) : Rg.bx_Smooth (turn flipS f) := by
  obtain ⟨H, hH, e⟩ := h
  exact ⟨fun x => H (flipS x), hH.comp flipS.contDiff, fun p => e _⟩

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

end RealTime.DsM
