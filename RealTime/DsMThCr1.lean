import RealTime.DsMThHv4

/-!
# The critical mass `M² = 9/4`: bounds

At `M² = 9/4` the two exponents `3/2 ± √(9/4 - M²)` coincide, and a factor `s` appears.  `Wz_late_cr`: `|⟨Wz f 0, Wz g z⟩| ≤ C (1 + |Re z|) e^{-3/2 Re z}` in the closed strip, from the bounds `Fz_pw` with an
exponent `k` of the order `1/|Re z|`.  `FM_cr`: `e^{3s/2} FM (9/4) b = s C3 KC s b`, with an integral `KC` that is bounded and converges to `2 (-A)^{-3/2}` if `e^{-s} b → A` (`KC_lim`).
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m : ℝ} {f g : (Fin 4 → ℝ) → ℝ}

/-! ### The bound in the strip -/

lemma jk_small {k : ℝ} (k0 : 0 < k) (k1 : k ≤ 1 / 2) : ∫ u, jk k u ≤ 1 / k + ∫ u, jk (1 / 2) u := by
  have i := jk_int k0 (by linarith : k < 4)
  have i' := jk_int (k := 1 / 2) (by norm_num) (by norm_num)
  have a : ∫ u in Iic 0, jk k u ≤ 1 / k := by
    have e := integral_exp_mul_Iic k0 0
    rw [mul_zero, Real.exp_zero] at e
    rw [← e]
    refine setIntegral_mono_on i.integrableOn (integrableOn_exp_mul_Iic k0 0) measurableSet_Iic fun u _ => ?_
    unfold jk
    exact mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg (Real.exp u)])))
  have b : ∫ u in Ioi 0, jk k u ≤ ∫ u, jk (1 / 2) u := by
    refine (setIntegral_mono_on i.integrableOn i'.integrableOn measurableSet_Ioi fun u hu => ?_).trans (setIntegral_le_integral i' (ae_of_all _ fun u => jk_nonneg _ u))
    have hu : 0 < u := hu
    unfold jk; gcongr
  rw [← intervalIntegral.integral_Iic_add_Ioi i.integrableOn i.integrableOn]
  exact add_le_add a b

lemma CF_small (h : Tf g) (c : InC g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 < k → k ≤ 1 / 2 → CF h c k ≤ C * (1 / k) := by
  have L := lapC4_nonneg (hS h c)
  have pi0 := Real.pi_pos
  have J : 0 ≤ ∫ u, jk (1 / 2) u := integral_nonneg fun u => jk_nonneg _ u
  refine ⟨(4 * Real.pi ^ 2)⁻¹ * lapC4 (hS h c) * (2 * (1 + ∫ u, jk (1 / 2) u)), by positivity, fun k k0 k1 => ?_⟩
  have a : (2 : ℝ) ^ k ≤ 2 := by
    calc (2 : ℝ) ^ k ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have one : 1 ≤ 1 / k := by rw [le_div_iff₀ k0]; linarith
  have b : ∫ u, jk k u ≤ (1 + ∫ u, jk (1 / 2) u) * (1 / k) := by
    have := jk_small k0 k1
    nlinarith [mul_le_mul_of_nonneg_left one J]
  have b0 : 0 ≤ ∫ u, jk k u := integral_nonneg fun u => jk_nonneg _ u
  unfold CF
  calc _ ≤ (4 * Real.pi ^ 2)⁻¹ * lapC4 (hS h c) * (2 * ((1 + ∫ u, jk (1 / 2) u) * (1 / k))) := by gcongr
    _ = _ := by ring

/-- **The bound with a factor `1 + |Re z|`**, uniform in the closed strip. -/
theorem Wz_late_cr (k0 : kap m = 0) (hf : Tf f) (cf : InC f) (h : Tf g) (c : InC g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip Real.pi, ‖inner ℂ (Wz m f 0) (Wz m g z)‖ ≤ C * (1 + |z.re|) * Real.exp (-(3 / 2 * z.re)) := by
  have km : kap m < 3 / 2 := by rw [k0]; norm_num
  obtain ⟨C, C0, hC⟩ := CF_small h c
  have i0 : (0 : ℂ) ∈ strip Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have c1 := CF_nonneg hf cf 1
  have c2 := CF_nonneg hf cf (19 / 5)
  have I0 : 0 ≤ ∫ p, wt (3 / 4) p ∂cone := integral_nonneg fun p => wt_nonneg _ p
  refine ⟨(CF hf cf 1 + CF hf cf (19 / 5)) * (2 * C * Real.exp 1) * ∫ p, wt (3 / 4) p ∂cone, by positivity, fun z hz => ?_⟩
  set a := 1 + |z.re| with ha
  have a1 : 1 ≤ a := by rw [ha]; linarith [abs_nonneg z.re]
  have a0 : 0 < a := by linarith
  set k := 1 / (2 * a) with hk
  have k1 : 0 < k := by positivity
  have k2 : k ≤ 1 / 2 := by rw [hk]; exact one_div_le_one_div_of_le two_pos (by linarith)
  have ek : Real.exp (-((3 / 2 - k) * z.re)) ≤ Real.exp 1 * Real.exp (-(3 / 2 * z.re)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : k * z.re ≤ 1 := by
      calc k * z.re ≤ k * a := mul_le_mul_of_nonneg_left (by rw [ha]; linarith [le_abs_self z.re]) k1.le
        _ = 1 / 2 := by rw [hk]; field_simp
        _ ≤ 1 := by norm_num
    linarith
  have Ck : CF h c k ≤ 2 * C * a := (hC k k1 k2).trans (le_of_eq (by rw [hk]; field_simp))
  have Ck0 := CF_nonneg h c k
  rw [Submodule.coe_inner, Wz_val km hf cf i0, Wz_val km h c hz, vec_ip3 ((fam_sc km hf cf).mem i0) ((fam_sc km h c).mem hz)]
  refine (norm_integral_le_of_norm_le ((wt_int (k := 3 / 4) (by norm_num) (by norm_num)).const_mul ((CF hf cf 1 + CF hf cf (19 / 5)) * (2 * C * Real.exp 1) * a * Real.exp (-(3 / 2 * z.re)))) ?_).trans
    (le_of_eq ((integral_const_mul _ _).trans (by ring)))
  filter_upwards [ae_ne_cone] with p hp
  have n := norm_pos_iff.2 hp
  have A : ‖Fz m g z p‖ ≤ 2 * C * a * (Real.exp 1 * Real.exp (-(3 / 2 * z.re))) * ‖p‖ ^ (1 / 2 - k) :=
    (Fz_pw h c (m := m) (k := k) (by rw [k0]; exact k1.le) k1 (by linarith) hz hp).trans (by gcongr)
  have b1 := Fz_pw hf cf (m := m) (k := 1) (by rw [k0]; norm_num) one_pos (by norm_num) i0 hp
  have b2 := Fz_pw hf cf (m := m) (k := 19 / 5) (by rw [k0]; norm_num) (by norm_num) (by norm_num) i0 hp
  rw [Complex.zero_re, mul_zero, neg_zero, Real.exp_zero, mul_one] at b1 b2
  set E := 2 * C * a * (Real.exp 1 * Real.exp (-(3 / 2 * z.re))) with hE
  have E0 : 0 ≤ E := by positivity
  rw [norm_mul, RCLike.norm_conj, show (CF hf cf 1 + CF hf cf (19 / 5)) * (2 * C * Real.exp 1) * a * Real.exp (-(3 / 2 * z.re)) = (CF hf cf 1 + CF hf cf (19 / 5)) * E by rw [hE]; ring]
  unfold wt
  split_ifs with q
  · have pw : ‖p‖ ^ (1 / 2 - k) * ‖p‖ ^ (1 / 2 - 1 : ℝ) ≤ ‖p‖ ^ (1 - 2 * (3 / 4) : ℝ) := by
      rw [← Real.rpow_add n]; exact Real.rpow_le_rpow_of_exponent_ge n q (by linarith)
    calc _ ≤ E * ‖p‖ ^ (1 / 2 - k) * (CF hf cf 1 * ‖p‖ ^ (1 / 2 - 1 : ℝ)) := by gcongr
      _ = CF hf cf 1 * E * (‖p‖ ^ (1 / 2 - k) * ‖p‖ ^ (1 / 2 - 1 : ℝ)) := by ring
      _ ≤ CF hf cf 1 * E * ‖p‖ ^ (1 - 2 * (3 / 4) : ℝ) := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have pw : ‖p‖ ^ (1 / 2 - k) * ‖p‖ ^ (1 / 2 - 19 / 5 : ℝ) ≤ ‖p‖ ^ (-2 - 3 / 4 : ℝ) := by
      rw [← Real.rpow_add n]; exact Real.rpow_le_rpow_of_exponent_le (not_le.1 q).le (by linarith)
    calc _ ≤ E * ‖p‖ ^ (1 / 2 - k) * (CF hf cf (19 / 5) * ‖p‖ ^ (1 / 2 - 19 / 5 : ℝ)) := by gcongr
      _ = CF hf cf (19 / 5) * E * (‖p‖ ^ (1 / 2 - k) * ‖p‖ ^ (1 / 2 - 19 / 5 : ℝ)) := by ring
      _ ≤ CF hf cf (19 / 5) * E * ‖p‖ ^ (-2 - 3 / 4 : ℝ) := by gcongr
      _ ≤ _ := by gcongr; linarith

/-! ### The kernel -/

/-- The integral in the rapidity in units of `s`. -/
noncomputable def KC (s : ℝ) (b : ℂ) : ℂ := ∫ v : ℝ, (((Real.exp (-s) * Real.cosh (s * v) : ℝ) : ℂ) - (Real.exp (-s) : ℂ) * b) ^ ((-(3 / 2) : ℝ) : ℂ)

lemma cM_cr (t : ℝ) : cM (9 / 4) t = 1 := by rw [cM, ite_eq_left le_rfl]; simp

lemma kap_cr : kap (9 / 4) = 0 := by simp [kap]

variable {δ s : ℝ} {b : ℂ}

/-- **The factor `s`.** -/
theorem FM_cr (s0 : 0 < s) (d : 0 < δ) (h : Low δ ((Real.exp (-s) : ℂ) * b)) : (Real.exp (3 / 2 * s) : ℂ) * FM (9 / 4) b = s * (C3 * KC s b) := by
  have e : ∀ t : ℝ, ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ) = ((Real.exp (-(3 / 2) * s) : ℝ) : ℂ) * (((Real.exp (-s) * Real.cosh t : ℝ) : ℂ) - (Real.exp (-s) : ℂ) * b) ^ ((-(3 / 2) : ℝ) : ℂ) := fun t => by
    rw [cosh_scale b s, pos_mul_cpow (Real.exp_pos s) (slitPlane_ne_zero (h.slit d (by have := Real.cosh_pos t; positivity))), ← Real.exp_mul, mul_comm s]
  have sub := Measure.integral_comp_mul_left (fun t : ℝ => (((Real.exp (-s) * Real.cosh t : ℝ) : ℂ) - (Real.exp (-s) : ℂ) * b) ^ ((-(3 / 2) : ℝ) : ℂ)) s
  have V : FM (9 / 4) b = C3 * (((Real.exp (-(3 / 2) * s) : ℝ) : ℂ) * (s * KC s b)) := by
    unfold FM Ia
    simp only [cM_cr, ofReal_one, one_mul, e]
    rw [integral_const_mul, KC, sub, abs_of_pos (inv_pos.2 s0), real_smul, ← mul_assoc (s : ℂ), ← ofReal_mul, mul_inv_cancel₀ s0.ne', ofReal_one, one_mul]
  have x : (Real.exp (3 / 2 * s) : ℂ) * ((Real.exp (-(3 / 2) * s) : ℝ) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
  rw [V]; linear_combination (C3 * (s * KC s b)) * x

lemma KC_low (s1 : 1 ≤ s) (v : ℝ) : Real.exp (|v| - 1) / 2 ≤ 1 + Real.exp (-s) * Real.cosh (s * v) := by
  have c0 := Real.cosh_pos (s * v)
  rcases le_total |v| 1 with q | q
  · have : Real.exp (|v| - 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have : 0 ≤ Real.exp (-s) * Real.cosh (s * v) := by positivity
    linarith
  · have c1 : Real.exp (s * |v|) / 2 ≤ Real.cosh (s * v) := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos (by linarith : 0 < s), Real.cosh_eq]; linarith [Real.exp_pos (-(s * |v|))]
    have a : Real.exp (|v| - 1) ≤ Real.exp (-s) * Real.exp (s * |v|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have b := mul_le_mul_of_nonneg_left c1 (Real.exp_pos (-s)).le
    linarith

/-- The dominating function. -/
noncomputable def gC (v : ℝ) : ℝ := (Real.exp (-1) / 2) ^ (-(3 / 2) : ℝ) * Real.exp (-(3 / 2 * |v|))

lemma gC_int : Integrable gC := (exp_dec (c := 3 / 2) (by norm_num)).const_mul _

lemma KC_bd (s1 : 1 ≤ s) (d : 0 < δ) {β : ℂ} (h : Low δ β) (v : ℝ) : ‖(((Real.exp (-s) * Real.cosh (s * v) : ℝ) : ℂ) - β) ^ ((-(3 / 2) : ℝ) : ℂ)‖ ≤ δ ^ (-(3 / 2) : ℝ) * gC v := by
  have l := KC_low s1 v
  have x0 : 0 ≤ Real.exp (-s) * Real.cosh (s * v) := by have := Real.cosh_pos (s * v); positivity
  rw [norm_cpow_real]
  have a : ‖((Real.exp (-s) * Real.cosh (s * v) : ℝ) : ℂ) - β‖ ^ (-(3 / 2) : ℝ) ≤ (δ * (Real.exp (-1) / 2 * Real.exp |v|)) ^ (-(3 / 2) : ℝ) := by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ((mul_le_mul_of_nonneg_left ?_ d.le).trans (h _ x0)) (by norm_num)
    rw [div_mul_eq_mul_div, ← Real.exp_add, neg_add_eq_sub]; exact l
  refine a.trans (le_of_eq ?_)
  rw [Real.mul_rpow d.le (by positivity), Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, gC]; congr 4; ring

lemma KC_le (s1 : 1 ≤ s) (d : 0 < δ) (h : Low δ ((Real.exp (-s) : ℂ) * b)) : ‖KC s b‖ ≤ δ ^ (-(3 / 2) : ℝ) * ∫ v, gC v := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (gC_int.const_mul _) (ae_of_all _ fun v => KC_bd s1 d h v)

/-- **The limit of the kernel.** -/
theorem KC_lim (d : 0 < δ) {b : ℝ → ℂ} {A : ℂ} (hA : -A ∈ slitPlane) (hl : ∀ᶠ s in atTop, Low δ ((Real.exp (-s) : ℂ) * b s)) (hb : Tendsto (fun s => (Real.exp (-s) : ℂ) * b s) atTop (𝓝 A)) :
    Tendsto (fun s => KC s (b s)) atTop (𝓝 (2 * (-A) ^ ((-(3 / 2) : ℝ) : ℂ))) := by
  have V : ∫ v : ℝ, (Ioo (-1 : ℝ) 1).indicator (fun _ => (-A) ^ ((-(3 / 2) : ℝ) : ℂ)) v = 2 * (-A) ^ ((-(3 / 2) : ℝ) : ℂ) := by
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), real_smul]; norm_num
  rw [← V]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => δ ^ (-(3 / 2) : ℝ) * gC v) ?_ ?_ (gC_int.const_mul _) ?_
  · filter_upwards [hl] with s hs
    exact (cpc (by fun_prop : Continuous fun v : ℝ => ((Real.exp (-s) * Real.cosh (s * v) : ℝ) : ℂ) - (Real.exp (-s) : ℂ) * b s) _ fun v => hs.slit d (by have := Real.cosh_pos (s * v); positivity)).aestronglyMeasurable
  · filter_upwards [hl, eventually_ge_atTop 1] with s hs s1 using ae_of_all _ fun v => KC_bd s1 d hs v
  · have n1 : ∀ᵐ v : ℝ, v ≠ 1 := Measure.ae_ne _ _
    have n2 : ∀ᵐ v : ℝ, v ≠ -1 := Measure.ae_ne _ _
    filter_upwards [n1, n2] with v h1 h2
    by_cases q : v ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem q]
      have t : Tendsto (fun s : ℝ => Real.exp (-s) * Real.cosh (s * v)) atTop (𝓝 0) := by
        have q' : |v| < 1 := abs_lt.2 q
        have u : Tendsto (fun s : ℝ => Real.exp (-((1 - |v|) * s))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 1 - |v|))
        refine squeeze_zero' (Eventually.of_forall fun s => by have := Real.cosh_pos (s * v); positivity) ?_ u
        filter_upwards [eventually_ge_atTop 0] with s s0
        have c : Real.cosh (s * v) ≤ Real.exp (s * |v|) := by
          rw [← Real.cosh_abs, abs_mul, abs_of_nonneg s0, Real.cosh_eq]
          linarith [Real.exp_le_exp.2 (by nlinarith [abs_nonneg v] : -(s * |v|) ≤ s * |v|)]
        calc _ ≤ Real.exp (-s) * Real.exp (s * |v|) := by gcongr
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      have t2 := ((continuous_ofReal.tendsto _).comp t).sub hb
      rw [ofReal_zero, zero_sub] at t2
      exact (continuousAt_cpow_const hA).tendsto.comp t2
    · rw [indicator_of_notMem q]
      have q' : 1 < |v| := by
        rcases lt_or_ge 1 |v| with k | k
        · exact k
        · exact (q ⟨lt_of_le_of_ne (abs_le.1 k).1 (Ne.symm h2), lt_of_le_of_ne (abs_le.1 k).2 h1⟩).elim
      have u : Tendsto (fun s : ℝ => Real.exp ((|v| - 1) * s) / 2) atTop atTop := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith : 0 < |v| - 1))).atTop_div_const two_pos
      have t : Tendsto (fun s : ℝ => (δ * (Real.exp ((|v| - 1) * s) / 2)) ^ (-(3 / 2) : ℝ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp (u.const_mul_atTop d)
      refine squeeze_zero_norm' ?_ t
      filter_upwards [hl, eventually_ge_atTop 0] with s hs s0
      rw [norm_cpow_real]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ((mul_le_mul_of_nonneg_left ?_ d.le).trans (hs (Real.exp (-s) * Real.cosh (s * v)) (by have := Real.cosh_pos (s * v); positivity))) (by norm_num)
      have c1 : Real.exp (s * |v|) / 2 ≤ Real.cosh (s * v) := by
        rw [← Real.cosh_abs, abs_mul, abs_of_nonneg s0, Real.cosh_eq]; linarith [Real.exp_pos (-(s * |v|))]
      have b := mul_le_mul_of_nonneg_left c1 (Real.exp_pos (-s)).le
      have a : Real.exp ((|v| - 1) * s) = Real.exp (-s) * Real.exp (s * |v|) := by rw [← Real.exp_add]; congr 1; ring
      linarith

end RealTime.DsM.Th
