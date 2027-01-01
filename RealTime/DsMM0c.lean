import RealTime.DsMM0b
import RealTime.DsMM0Defs

/-!
# The limit `M² → 0`: the expansion of the two-point function

`FM_zero`: **the two-point function of a light field**, `FM m b = 3/(8π² m) + W0 b + o(1)` as `m → 0` from above, for all `b` outside of the cut, with
`W0 b = (8π²)⁻¹ (1/(1 - b) - log((1 - b)/2) - 7/3)`.
-/

open MeasureTheory Filter Topology Set

namespace RealTime.DsM

variable {m : ℝ}

lemma Cut_conn' : IsPreconnected Cut := by
  have e : Cut = (fun z : ℂ => 1 - z) '' Complex.slitPlane := by
    ext z; constructor
    · intro h; exact ⟨1 - z, h, by ring⟩
    · rintro ⟨w, hw, rfl⟩; change 1 - (1 - w) ∈ Complex.slitPlane; rwa [sub_sub_cancel]
  rw [e]
  exact (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected.image _ (by fun_prop : Continuous fun z : ℂ => 1 - z).continuousOn

/-- Two holomorphic functions on the domain that agree at real points agree. -/
lemma Cut_unique' {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Cut) (hg : DifferentiableOn ℂ g Cut) (e : ∀ x : ℝ, x < 1 → f x = g x) {b : ℂ} (hb : b ∈ Cut) : f b = g b := by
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
  exact (hf.analyticOnNhd Cut_open).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd Cut_open) Cut_conn' z0 fr hb

lemma half_slit {b : ℂ} (hb : b ∈ Cut) : (1 - b) / 2 ∈ Complex.slitPlane := by
  have h : 1 - b ∈ Complex.slitPlane := hb
  rw [Complex.mem_slitPlane_iff] at h ⊢
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.div_ofReal_im]
  exact h.imp (fun q => by linarith) fun q => div_ne_zero q two_ne_zero

lemma Cut_sub_ne {b : ℂ} (hb : b ∈ Cut) : 1 - b ≠ 0 := Complex.slitPlane_ne_zero (show 1 - b ∈ Complex.slitPlane from hb)

/-- The first derivative. -/
lemma W0_der {b : ℂ} (hb : b ∈ Cut) : HasDerivAt W0 ((1 / (1 - b) ^ 2 + 1 / (1 - b)) / (8 * Real.pi ^ 2)) b := by
  have n := Cut_sub_ne hb
  have a : HasDerivAt (fun b : ℂ => 1 - b) (-1) b := (hasDerivAt_id b).const_sub 1
  have d := ((((hasDerivAt_const b (1 : ℂ)).div a n).sub ((a.div_const 2).clog (half_slit hb))).sub_const (7 / 3)).div_const (8 * (Real.pi : ℂ) ^ 2)
  refine d.congr_deriv ?_
  congr 1; field_simp; ring

/-- The second derivative. -/
lemma W0_der2 {b : ℂ} (hb : b ∈ Cut) : HasDerivAt (fun b : ℂ => (1 / (1 - b) ^ 2 + 1 / (1 - b)) / (8 * (Real.pi : ℂ) ^ 2)) ((2 / (1 - b) ^ 3 + 1 / (1 - b) ^ 2) / (8 * Real.pi ^ 2)) b := by
  have n := Cut_sub_ne hb
  have a : HasDerivAt (fun b : ℂ => 1 - b) (-1) b := (hasDerivAt_id b).const_sub 1
  have d := (((hasDerivAt_const b (1 : ℂ)).div (a.pow 2) (pow_ne_zero 2 n)).add ((hasDerivAt_const b (1 : ℂ)).div a n)).div_const (8 * (Real.pi : ℂ) ^ 2)
  refine d.congr_deriv ?_
  simp only [Pi.pow_apply]
  congr 1; field_simp; push_cast; ring

/-- **The equation of the massless field with a constant source.** -/
lemma W0_ode {b : ℂ} (hb : b ∈ Cut) : (1 - b ^ 2) * ((2 / (1 - b) ^ 3 + 1 / (1 - b) ^ 2) / (8 * Real.pi ^ 2)) - 4 * b * ((1 / (1 - b) ^ 2 + 1 / (1 - b)) / (8 * Real.pi ^ 2)) = 3 / (8 * (Real.pi : ℂ) ^ 2) := by
  have n := Cut_sub_ne hb
  have p : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  field_simp; ring

/-- **The difference in closed form.** -/
theorem J0_eq {b : ℂ} (hb : b ∈ Cut) : C3 * J0 b = W0 b - W0 (-1) := by
  have pi0 := Real.pi_pos
  refine Cut_unique' (f := fun b => C3 * J0 b) (g := fun b => W0 b - W0 (-1)) (J0_holo.const_mul _) (fun z hz => ((W0_der hz).differentiableAt.sub_const _).differentiableWithinAt) (fun x hx => ?_) hb
  have x0 : 0 < 1 - x := by linarith
  rw [J0_real hx]
  have l1 : Complex.log ((1 - (x : ℂ)) / 2) = ((Real.log ((1 - x) / 2) : ℝ) : ℂ) := by rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  have l2 : Complex.log ((1 - (-1 : ℂ)) / 2) = 0 := by rw [show (1 - (-1 : ℂ)) / 2 = 1 by norm_num, Complex.log_one]
  have l3 : Real.log (2 / (1 - x)) = -Real.log ((1 - x) / 2) := by rw [← Real.log_inv, inv_div]
  have cc : C3 * (2 * √2) = 1 / (8 * Real.pi ^ 2) := by unfold C3; field_simp; norm_num
  rw [l3, ← Complex.ofReal_mul, ← mul_assoc, cc]
  unfold W0
  rw [l1, l2]
  have n : (1 : ℂ) - x ≠ 0 := by exact_mod_cast x0.ne'
  push_cast
  have p : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi0.ne'
  field_simp; ring

/-! ### The value at `-1` -/

/-- The value at the antipodal point. -/
theorem FM_m1 (h0 : 0 < m) (h1 : m ≤ 9 / 4) : FM m (-1) = ((Real.Gamma (3 / 2 - kap m) * Real.Gamma (3 / 2 + kap m) / (16 * Real.pi ^ 2) : ℝ) : ℂ) := by
  have k1 := kap_lt h0
  have k0 := kap_nonneg m
  set k := kap m with hk
  have pi0 := Real.pi_pos
  have re1 : ((3 / 2 - k : ℝ) : ℂ).re = 3 / 2 - k := Complex.ofReal_re _
  have re2 : ((3 / 2 + k : ℝ) : ℂ).re = 3 / 2 + k := Complex.ofReal_re _
  obtain ⟨i1, v1⟩ := Th.beta_line (p := ((3 / 2 + k : ℝ) : ℂ)) (q := ((3 / 2 - k : ℝ) : ℂ)) (by rw [re2]; linarith) (by rw [re1]; linarith)
  obtain ⟨i2, v2⟩ := Th.beta_line (p := ((3 / 2 - k : ℝ) : ℂ)) (q := ((3 / 2 + k : ℝ) : ℂ)) (by rw [re1]; linarith) (by rw [re2]; linarith)
  have s1 : ((3 / 2 + k : ℝ) : ℂ) + ((3 / 2 - k : ℝ) : ℂ) = 3 := by push_cast; ring
  have s2 : ((3 / 2 - k : ℝ) : ℂ) + ((3 / 2 + k : ℝ) : ℂ) = 3 := by push_cast; ring
  rw [s1] at i1 v1; rw [s2] at i2 v2
  have g3 : Complex.Gamma 3 = 2 := by
    rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have e : ∀ t : ℝ, (cM m t : ℂ) * ((Real.cosh t : ℂ) - (-1)) ^ ((-(3 / 2) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) * (Complex.exp (((3 / 2 + k : ℝ) : ℂ) * t) * ((1 + Real.exp t : ℝ) : ℂ) ^ (-3 : ℂ) + Complex.exp (((3 / 2 - k : ℝ) : ℂ) * t) * ((1 + Real.exp t : ℝ) : ℂ) ^ (-3 : ℂ)) := fun t => by
    have c : cM m t = (Real.exp (k * t) + Real.exp (-(k * t))) / 2 := by unfold cM; rw [ite_eq_left h1, ← Real.cosh_eq]; rfl
    have E0 := Real.exp_pos t
    have b : Real.cosh t + 1 = (1 + Real.exp t) ^ 2 * (2 * Real.exp t)⁻¹ := by rw [Real.cosh_eq, Real.exp_neg]; field_simp; ring
    have p1 : (Real.cosh t + 1) ^ (-(3 / 2) : ℝ) = 2 * √2 * Real.exp (3 / 2 * t) * ((1 + Real.exp t) ^ 3)⁻¹ := by
      rw [b, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow (by positivity), Real.rpow_neg (x := 2 * Real.exp t) (by positivity), inv_inv, Real.mul_rpow two_pos.le E0.le, ← Real.exp_mul,
        show ((2 : ℕ) : ℝ) * -(3 / 2) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm t]; ring
    have p2 : ((1 + Real.exp t : ℝ) : ℂ) ^ (-3 : ℂ) = ((((1 + Real.exp t) ^ 3)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
    have p3 : ((Real.cosh t : ℂ) - (-1)) ^ ((-(3 / 2) : ℝ) : ℂ) = (((Real.cosh t + 1) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by have := Real.cosh_pos t; positivity)]; push_cast; rw [sub_neg_eq_add]
    have q1 : Complex.exp (((3 / 2 + k : ℝ) : ℂ) * t) = ((Real.exp (3 / 2 * t) * Real.exp (k * t) : ℝ) : ℂ) := by rw [← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
    have q2 : Complex.exp (((3 / 2 - k : ℝ) : ℂ) * t) = ((Real.exp (3 / 2 * t) * Real.exp (-(k * t)) : ℝ) : ℂ) := by rw [← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [p3, p2, q1, q2, p1, c]; push_cast; ring
  unfold FM Ia
  simp only [e]
  rw [integral_const_mul, integral_add i1 i2, v1, v2, g3, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  have cc : C3 * √2 = 1 / (16 * Real.pi ^ 2) := by unfold C3; field_simp
  rw [← mul_assoc, ← Complex.ofReal_mul, cc]
  push_cast; ring

/-- The expansion of the product of the two Gamma functions. -/
lemma gam_lim : Tendsto (fun D : ℝ => (Real.Gamma D * Real.Gamma (3 - D) - 6 / (D * (3 - D)))) (𝓝[>] 0) (𝓝 (-(11 / 3))) := by
  have h1 : HasDerivAt (fun D : ℝ => Real.Gamma (D + 1)) (-Real.eulerMascheroniConstant) 0 :=
    HasDerivAt.comp_add_const (0 : ℝ) 1 (by rw [zero_add]; exact Real.hasDerivAt_Gamma_one)
  have h3 : HasDerivAt (fun D : ℝ => Real.Gamma (3 - D)) (-(2 * (-Real.eulerMascheroniConstant + 3 / 2))) 0 := by
    have g := Real.hasDerivAt_Gamma_nat 2
    have v : ((Nat.factorial 2 : ℕ) : ℝ) * (-Real.eulerMascheroniConstant + (harmonic 2 : ℚ)) = 2 * (-Real.eulerMascheroniConstant + 3 / 2) := by
      have : harmonic 2 = 3 / 2 := by rw [harmonic, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
      rw [this]; norm_num [Nat.factorial]
    rw [v, show ((2 : ℕ) : ℝ) + 1 = 3 - 0 by norm_num] at g
    exact HasDerivAt.comp_const_sub 3 0 g
  have g1 : Real.Gamma (0 + 1) = 1 := by rw [zero_add, Real.Gamma_one]
  have g3 : Real.Gamma (3 - 0) = 2 := by
    rw [show (3 : ℝ) - 0 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have hq : HasDerivAt (fun D : ℝ => 6 / (3 - D)) (2 / 3) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (6 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_sub 3) (by norm_num)).congr_deriv (by norm_num)
  have H := (h1.mul h3).sub hq
  have T := (hasDerivAt_iff_tendsto_slope.1 H).mono_left (nhdsWithin_mono 0 (s := Ioi 0) (fun x hx => ne_of_gt (mem_Ioi.1 hx)))
  have v : -Real.eulerMascheroniConstant * Real.Gamma (3 - 0) + Real.Gamma (0 + 1) * -(2 * (-Real.eulerMascheroniConstant + 3 / 2)) - 2 / 3 = -(11 / 3) := by rw [g1, g3]; ring
  rw [v] at T
  refine T.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with D hD
  have d0 := hD.1.ne'
  have d3 : (3 - D) ≠ 0 := by have := hD.2; linarith
  simp only [slope, vsub_eq_sub, smul_eq_mul, Pi.sub_apply, Pi.mul_apply]
  rw [g1, g3, Real.Gamma_add_one d0]
  field_simp; ring

/-- **The expansion at `b = -1`.** -/
lemma FM_m1_lim : Tendsto (fun m : ℝ => FM m (-1) - 3 / (8 * Real.pi ^ 2 * m)) (𝓝[>] 0) (𝓝 (W0 (-1))) := by
  have pi0 := Real.pi_pos
  have p : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi0.ne'
  have Dt : Tendsto (fun m : ℝ => 3 / 2 - kap m) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have c : Continuous fun m : ℝ => 3 / 2 - √(9 / 4 - m) := by fun_prop
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [sub_zero, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), sub_self] at this
      norm_num at this; exact this
    · filter_upwards [self_mem_nhdsWithin] with m hm
      have := kap_lt (show 0 < m from hm)
      exact mem_Ioi.2 (by linarith)
  have T := (Complex.continuous_ofReal.tendsto _).comp ((gam_lim.comp Dt).const_mul (1 / (16 * Real.pi ^ 2)))
  have v : ((1 / (16 * Real.pi ^ 2) * -(11 / 3) : ℝ) : ℂ) = W0 (-1) := by
    have l2 : Complex.log ((1 - (-1 : ℂ)) / 2) = 0 := by rw [show (1 - (-1 : ℂ)) / 2 = 1 by norm_num, Complex.log_one]
    unfold W0; rw [l2]; push_cast; field_simp; norm_num
  rw [v] at T
  refine T.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 9 / 4 by norm_num)] with m hm
  have k := Real.sq_sqrt (show 0 ≤ 9 / 4 - m by linarith [hm.2])
  have mm : (3 / 2 - kap m) * (3 - (3 / 2 - kap m)) = m := by change (3 / 2 - √(9 / 4 - m)) * (3 - (3 / 2 - √(9 / 4 - m))) = m; linear_combination -k
  have mc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.1.ne'
  simp only [Function.comp]
  rw [mm, FM_m1 hm.1 hm.2.le, show 3 - (3 / 2 - kap m) = 3 / 2 + kap m by ring]
  push_cast; field_simp; ring

/-- **The two-point function of a light field.** -/
theorem FM_zero {b : ℂ} (hb : b ∈ Cut) : Tendsto (fun m : ℝ => FM m b - 3 / (8 * Real.pi ^ 2 * m)) (𝓝[>] 0) (𝓝 (W0 b)) := by
  have T := (J0_lim hb).add FM_m1_lim
  rw [J0_eq hb, sub_add_cancel] at T
  exact T.congr fun m => by ring

end RealTime.DsM
