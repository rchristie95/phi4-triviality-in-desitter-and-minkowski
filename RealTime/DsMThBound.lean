import RealTime.DsMThFam

/-!
# The functions of the momentum at late times

`Fz_pw`: for `Re ν ≤ k`, `0 < k < 4` and all `z` in the closed strip `0 ≤ Im z ≤ π`: `|Fz m g z p| ≤ C e^{-(3/2-k) Re z} |p|^{1/2-k}`, with `C` independent of `z` and `p`.
`pair_late`: so `∫ |Fz m f z' p| |Fz m g z p| d³p/2|p| ≤ C e^{-(3/2-k) Re z}` for `Re z' = 0` and `k < 3/2`, **uniformly up to the boundary of the strip**.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap

namespace RealTime.DsM.Th

open DSTriviality.Mink

variable {m : ℝ} {g : (Fin 4 → ℝ) → ℝ}

/-- The constant of `lap_le4`. -/
noncomputable def lapC4 (u : 𝓢(Fin 4 → ℝ, ℝ)) : ℝ := lapC u + ∑ i, lapC (dd i (dd i u))

/-- Decay of the fourth order, uniformly in the complex momentum. -/
theorem lap_le4 (u : 𝓢(Fin 4 → ℝ, ℝ)) {q : Fin 4 → ℂ} (h : Good u q) : (1 + ∑ i, ‖q i‖ ^ 2) ^ 2 * ‖lap u q‖ ≤ lapC4 u := by
  have a : ∀ i, ‖q i‖ ^ 2 * ‖lap u q‖ = ‖lap (dd i (dd i u)) q‖ := fun i => by
    have e : q i ^ 2 * lap u q = -lap (dd i (dd i u)) q := by
      rw [pow_two, mul_assoc, lap_ibp u h i subset_rfl, mul_left_comm, lap_ibp u h i (dd_supp i u), ← mul_assoc, I_mul_I]; ring
    rw [← norm_pow, ← norm_mul, e, norm_neg]
  have b : ∀ i, (1 + ∑ i, ‖q i‖ ^ 2) * (‖q i‖ ^ 2 * ‖lap u q‖) ≤ lapC (dd i (dd i u)) := fun i => by
    rw [a]; exact lap_le _ fun x hx => h x ((dd_supp i _).trans (dd_supp i u) hx)
  calc _ = (1 + ∑ i, ‖q i‖ ^ 2) * ‖lap u q‖ + ∑ i, (1 + ∑ i, ‖q i‖ ^ 2) * (‖q i‖ ^ 2 * ‖lap u q‖) := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ _ := add_le_add (lap_le u h) (Finset.sum_le_sum fun i _ => b i)

lemma lapC4_nonneg (u : 𝓢(Fin 4 → ℝ, ℝ)) : 0 ≤ lapC4 u := add_nonneg (lapC_nonneg _) (Finset.sum_nonneg fun _ _ => lapC_nonneg _)

/-- The integrand of the constant. -/
noncomputable def jk (k u : ℝ) : ℝ := Real.exp (k * u) * ((1 + Real.exp u ^ 2) ^ 2)⁻¹

lemma jk_nonneg (k u : ℝ) : 0 ≤ jk k u := by unfold jk; positivity

lemma jk_int {k : ℝ} (k0 : 0 < k) (k4 : k < 4) : Integrable (jk k) := by
  have c0 : 0 < min k (4 - k) := lt_min k0 (by linarith)
  have cc : Continuous (jk k) := by
    unfold jk
    exact (by fun_prop : Continuous fun u : ℝ => Real.exp (k * u)).mul ((by fun_prop : Continuous fun u : ℝ => (1 + Real.exp u ^ 2) ^ 2).inv₀ fun u => by positivity)
  refine (exp_abs_int c0).mono' cc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (jk_nonneg k u)]
  unfold jk
  have e0 := Real.exp_pos u
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h]
    calc _ ≤ Real.exp (k * u) * 1 := by gcongr; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
      _ ≤ _ := by rw [mul_one]; exact Real.exp_le_exp.2 (by nlinarith [min_le_left k (4 - k)])
  · rw [abs_of_nonneg h]
    have a : ((1 + Real.exp u ^ 2) ^ 2)⁻¹ ≤ Real.exp (-4 * u) := by
      rw [show -4 * u = -(4 * u) by ring, Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ?_
      rw [show (4 : ℝ) * u = ((4 : ℕ) : ℝ) * u by norm_num, Real.exp_natCast_mul]
      nlinarith [sq_nonneg (Real.exp u)]
    calc _ ≤ Real.exp (k * u) * Real.exp (-4 * u) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [min_le_right k (4 - k)])

/-- The integral over the rapidity. -/
lemma rap_late {κ k a : ℝ} (κ0 : 0 ≤ κ) (hk : κ ≤ k) (k0 : 0 < k) (k4 : k < 4) (ha : 0 < a) {F : ℝ → ℂ} {A : ℝ} (A0 : 0 ≤ A) (hF : ∀ t, ‖F t‖ ≤ A * (Real.cosh (κ * t) * ((1 + (a * Real.cosh t) ^ 2) ^ 2)⁻¹)) :
    ‖∫ t, F t‖ ≤ A * (2 ^ k * ∫ u, jk k u) * a ^ (-k) := by
  set l := Real.log (a / 2) with hl
  have el : Real.exp l = a / 2 := Real.exp_log (by positivity)
  have i1 : Integrable fun t : ℝ => A * (a / 2) ^ (-k) * jk k (t + l) := ((jk_int k0 k4).comp_add_right l).const_mul _
  have i2 : Integrable fun t : ℝ => A * (a / 2) ^ (-k) * jk k (-t + l) := by have := i1.comp_neg; exact this
  have b : ∀ t, ‖F t‖ ≤ (A * (a / 2) ^ (-k) * jk k (t + l) + A * (a / 2) ^ (-k) * jk k (-t + l)) / 2 := fun t => by
    have one : ∀ t : ℝ, Real.exp (k * t) * ((1 + (a * Real.cosh t) ^ 2) ^ 2)⁻¹ ≤ (a / 2) ^ (-k) * jk k (t + l) := fun t => by
      have e1 : Real.exp (t + l) ≤ a * Real.cosh t := by
        rw [Real.exp_add, el, Real.cosh_eq]; nlinarith [Real.exp_pos (-t), Real.exp_pos t]
      have e2 : Real.exp (k * t) = (a / 2) ^ (-k) * Real.exp (k * (t + l)) := by
        rw [mul_add, Real.exp_add, Real.rpow_neg (by positivity), Real.rpow_def_of_pos (by positivity), ← hl, mul_comm k l]
        field_simp
      unfold jk
      rw [e2, mul_assoc]
      gcongr
    have c : Real.cosh (κ * t) ≤ Real.cosh (k * t) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg κ0, abs_of_pos k0]; exact mul_le_mul_of_nonneg_right hk (abs_nonneg t)
    have o1 := one t
    have o2 := one (-t)
    rw [Real.cosh_neg, mul_neg] at o2
    have q : 0 ≤ ((1 + (a * Real.cosh t) ^ 2) ^ 2)⁻¹ := by positivity
    have c' := mul_le_mul_of_nonneg_right c q
    rw [Real.cosh_eq (k * t)] at c'
    refine (hF t).trans ?_
    have : Real.cosh (κ * t) * ((1 + (a * Real.cosh t) ^ 2) ^ 2)⁻¹ ≤ ((a / 2) ^ (-k) * jk k (t + l) + (a / 2) ^ (-k) * jk k (-t + l)) / 2 := by linarith
    calc _ ≤ A * (((a / 2) ^ (-k) * jk k (t + l) + (a / 2) ^ (-k) * jk k (-t + l)) / 2) := mul_le_mul_of_nonneg_left this A0
      _ = _ := by ring
  have n := norm_integral_le_of_norm_le ((i1.add i2).div_const 2) (ae_of_all _ b)
  rw [integral_div] at n
  simp only [Pi.add_apply] at n
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_add_right_eq_self (jk k) l,
    show ∫ t : ℝ, jk k (-t + l) = ∫ u, jk k u by rw [← integral_add_right_eq_self (jk k) l, ← integral_neg_eq_self (fun t => jk k (t + l))]] at n
  refine n.trans (le_of_eq ?_)
  rw [Real.div_rpow ha.le two_pos.le, Real.rpow_neg two_pos.le]; field_simp; ring

/-- The constant of `Fz_pw`. -/
noncomputable def CF (h : Tf g) (c : InC g) (k : ℝ) : ℝ := (4 * Real.pi ^ 2)⁻¹ * lapC4 (hS h c) * (2 ^ k * ∫ u, jk k u)

lemma CF_nonneg (h : Tf g) (c : InC g) (k : ℝ) : 0 ≤ CF h c k := by
  have := lapC4_nonneg (hS h c); have := Real.pi_pos
  have : 0 ≤ ∫ u, jk k u := integral_nonneg fun u => jk_nonneg k u
  unfold CF; positivity

lemma Gz_bd4 (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip Real.pi) (p : P) (t : ℝ) :
    ‖Gz m g z p t‖ ≤ (4 * Real.pi ^ 2)⁻¹ * lapC4 (hS h c) * Real.exp (-(3 / 2 * z.re)) * √‖p‖ * (Real.cosh (kap m * t) * ((1 + (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2) ^ 2)⁻¹) := by
  have pi0 := Real.pi_pos
  have L := lap_le4 (hS h c) (qz_good c hz p t)
  rw [hS_coe] at L
  have n := norm_nonneg (lap (hh g) (qz z p t))
  have q0 : 0 < (1 + (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2) ^ 2 := by positivity
  have e1 : (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2 ≤ ∑ i, ‖qz z p t i‖ ^ 2 := by
    have e0 : ‖qz z p t 0‖ ^ 2 = (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2 := by
      change ‖cexp (-z) * (‖p‖ * Real.cosh t : ℝ)‖ ^ 2 = _
      rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (by have := Real.cosh_pos t; positivity), neg_re, mul_assoc]
    rw [← e0]; exact Finset.single_le_sum (f := fun i => ‖qz z p t i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
  have b : ‖lap (hh g) (qz z p t)‖ ≤ lapC4 (hS h c) * ((1 + (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ q0, mul_comm]
    refine (mul_le_mul_of_nonneg_right ?_ n).trans L
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [Gz_eq c hz, norm_mul, norm_mul, norm_mul, norm_mul, norm_real, norm_real, norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, cz_norm]
  have cc := cM_le m t
  calc _ ≤ (4 * Real.pi ^ 2)⁻¹ * Real.exp (-(3 / 2 * z.re)) * (√‖p‖ * Real.cosh (kap m * t)) * (lapC4 (hS h c) * ((1 + (Real.exp (-z.re) * ‖p‖ * Real.cosh t) ^ 2) ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

/-- **The bound**, uniform in the closed strip. -/
theorem Fz_pw (h : Tf g) (c : InC g) {k : ℝ} (hk : kap m ≤ k) (k0 : 0 < k) (k4 : k < 4) {z : ℂ} (hz : z ∈ strip Real.pi) {p : P} (hp : p ≠ 0) :
    ‖Fz m g z p‖ ≤ CF h c k * Real.exp (-((3 / 2 - k) * z.re)) * ‖p‖ ^ (1 / 2 - k) := by
  have n := norm_pos_iff.2 hp
  have pi0 := Real.pi_pos
  have L := lapC4_nonneg (hS h c)
  refine (rap_late (kap_nonneg m) hk k0 k4 (a := Real.exp (-z.re) * ‖p‖) (by positivity) (by positivity) (Gz_bd4 h c hz p)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.exp_pos _).le n.le, ← Real.exp_mul, Real.sqrt_eq_rpow, sub_eq_add_neg (1 / 2 : ℝ), Real.rpow_add n,
    show -((3 / 2 - k) * z.re) = -(3 / 2 * z.re) + -z.re * -k by ring, Real.exp_add]
  unfold CF; ring

/-! ### The pairing -/

/-- The weight. -/
noncomputable def wt (k : ℝ) (p : P) : ℝ := if ‖p‖ ≤ 1 then ‖p‖ ^ (1 - 2 * k) else ‖p‖ ^ (-2 - k)

lemma wt_nonneg (k : ℝ) (p : P) : 0 ≤ wt k p := by unfold wt; split_ifs <;> positivity

lemma ae_ne_cone : ∀ᵐ p ∂cone, p ≠ 0 := (withDensity_absolutelyContinuous _ _).ae_le ae_ne0

lemma wt_int {k : ℝ} (k0 : 0 < k) (k1 : k < 3 / 2) : Integrable (wt k) cone := by
  have ms : Measurable (wt k) := Measurable.ite (measurableSet_le measurable_norm measurable_const) (measurable_norm.pow_const _) (measurable_norm.pow_const _)
  refine (integrable_withDensity_iff_integrable_smul₀' cone_dens.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 ?_
  have rad : Integrable fun p : P => if ‖p‖ ≤ 1 then ‖p‖ ^ (-(2 * k)) else ‖p‖ ^ (-3 - k) := by
    have d : Module.finrank ℝ P - 1 = 2 := by simp
    refine (integrable_fun_norm_addHaar (volume : Measure P) (f := fun r : ℝ => if r ≤ 1 then r ^ (-(2 * k)) else r ^ (-3 - k))).2 ?_
    rw [d, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have : IntegrableOn (fun r : ℝ => r ^ (2 - 2 * k)) (Set.Ioc 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      refine this.congr_fun (fun r hr => ?_) measurableSet_Ioc
      simp only [smul_eq_mul]; rw [ite_eq_left hr.2, ← Real.rpow_natCast, ← Real.rpow_add hr.1]; congr 1
    · refine (integrableOn_Ioi_rpow_of_lt (by linarith : (-1 - k : ℝ) < -1) one_pos).congr_fun (fun r hr => ?_) measurableSet_Ioi
      have r0 : 0 < r := one_pos.trans hr
      simp only [smul_eq_mul]; rw [ite_eq_right (not_le.2 hr), ← Real.rpow_natCast, ← Real.rpow_add r0]; congr 1; push_cast; ring
  refine rad.mono' ((cone_dens.ennreal_toReal.aestronglyMeasurable).smul ms.aestronglyMeasurable) ?_
  filter_upwards [ae_ne0] with p hp
  have n := norm_pos_iff.2 hp
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) (wt_nonneg k p))]
  have e : ∀ a : ℝ, 1 / (2 * ‖p‖) * ‖p‖ ^ a ≤ ‖p‖ ^ (a - 1) := fun a => by
    rw [Real.rpow_sub_one n.ne', div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left (by positivity) n (by linarith)
  unfold wt
  split_ifs
  · refine (e _).trans (le_of_eq ?_); congr 1; ring
  · refine (e _).trans (le_of_eq ?_); congr 1; ring

/-- **The product of two of the functions**, one at a fixed time and the other at a late time. -/
theorem pair_pw {f : (Fin 4 → ℝ) → ℝ} (hf : Tf f) (cf : InC f) (h : Tf g) (c : InC g) {k : ℝ} (hk : kap m ≤ k) (k0 : 0 < k) (k1 : k < 3 / 2) {z' z : ℂ} (hz' : z' ∈ strip Real.pi) (r' : z'.re = 0)
    (hz : z ∈ strip Real.pi) {p : P} (hp : p ≠ 0) :
    ‖Fz m g z p * conj (Fz m f z' p)‖ ≤ (CF hf cf k + CF hf cf 3) * CF h c k * Real.exp (-((3 / 2 - k) * z.re)) * wt k p := by
  have n := norm_pos_iff.2 hp
  have a := Fz_pw h c hk k0 (by linarith) hz hp
  have b1 := Fz_pw hf cf hk k0 (by linarith) hz' hp
  have b2 := Fz_pw hf cf (k := 3) (by linarith) (by norm_num) (by norm_num) hz' hp
  rw [r', mul_zero, neg_zero, Real.exp_zero, mul_one] at b1 b2
  have c1 := CF_nonneg hf cf k
  have c2 := CF_nonneg hf cf 3
  have c3 := CF_nonneg h c k
  rw [norm_mul, RCLike.norm_conj]
  unfold wt
  split_ifs
  · calc _ ≤ CF h c k * Real.exp (-((3 / 2 - k) * z.re)) * ‖p‖ ^ (1 / 2 - k) * (CF hf cf k * ‖p‖ ^ (1 / 2 - k)) := by gcongr
      _ = CF hf cf k * CF h c k * Real.exp (-((3 / 2 - k) * z.re)) * ‖p‖ ^ (1 - 2 * k) := by
        rw [show 1 - 2 * k = (1 / 2 - k) + (1 / 2 - k) by ring, Real.rpow_add n]; ring
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ CF h c k * Real.exp (-((3 / 2 - k) * z.re)) * ‖p‖ ^ (1 / 2 - k) * (CF hf cf 3 * ‖p‖ ^ (1 / 2 - 3 : ℝ)) := by gcongr
      _ = CF hf cf 3 * CF h c k * Real.exp (-((3 / 2 - k) * z.re)) * ‖p‖ ^ (-2 - k) := by
        rw [show -2 - k = (1 / 2 - k) + (1 / 2 - 3) by ring, Real.rpow_add n]; ring
      _ ≤ _ := by gcongr; linarith

/-- **Decay at late times**, uniformly in the closed strip. -/
theorem pair_late {f : (Fin 4 → ℝ) → ℝ} (hf : Tf f) (cf : InC f) (h : Tf g) (c : InC g) {k : ℝ} (hk : kap m ≤ k) (k0 : 0 < k) (k1 : k < 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z' ∈ strip Real.pi, z'.re = 0 → ∀ z ∈ strip Real.pi, ‖∫ p, Fz m g z p * conj (Fz m f z' p) ∂cone‖ ≤ C * Real.exp (-((3 / 2 - k) * z.re)) := by
  have c1 := CF_nonneg hf cf k
  have c2 := CF_nonneg hf cf 3
  have c3 := CF_nonneg h c k
  refine ⟨(CF hf cf k + CF hf cf 3) * CF h c k * ∫ p, wt k p ∂cone, mul_nonneg (by positivity) (integral_nonneg fun p => wt_nonneg k p), fun z' hz' r' z hz => ?_⟩
  refine (norm_integral_le_of_norm_le ((wt_int k0 k1).const_mul _) ?_).trans (le_of_eq (integral_const_mul _ _ |>.trans (mul_right_comm _ _ _)))
  filter_upwards [ae_ne_cone] with p hp using pair_pw hf cf h c hk k0 k1 hz' r' hz hp

end RealTime.DsM.Th
