import FixedCoupling.RgCov11

/-!
notes/small_coupling_revised.tex, Section sec:split and notes/t3_covariance.md, Section 2.
* `cov_CZ_dec`, `cov_CZ_sum`: on `ℤ⁴`, for `0 ≤ a ≤ 1` (mass zero included), `C` is the convergent integral over `t`
  and the sum of its pieces. Here `C` is defined by its Fourier integral, whose integrability is proved. That it
  inverts `(1+a_Δ)(-Δ)+a` is `cov_CZ_inv` in `RgCov13`.
* `cov_lemma1b_torus`: Lemma 1 (b) on the torus with the constant of `ℤ⁴`, if `2(k+T) < n`. For `n = L^M` and
  `T ≤ L^{M-1}/2` this is `2k < L^M - L^{M-1}`, a condition that the text does not mention (it holds for `L` large).
-/

open MeasureTheory Filter Topology Polynomial
open scoped Real

namespace Rg

variable {N : ℕ} {h f : ℝ → ℝ}

/-! ### The covariance on `ℤ⁴`, also for mass zero -/

/-- `C(x) = (2π)⁻⁴ ∫ cos(p·x) / ((1+a_Δ) ∑ᵢ (2 - 2cos pᵢ) + a) dp`. -/
noncomputable def cov_CZ (aD a : ℝ) (x : Fin 4 → ℤ) : ℝ :=
  ((2 * π) ^ 4)⁻¹ * ∫ p in cov_box4, Real.cos (cov_dot p x) /
    ((1 + aD) * ∑ i, (2 - 2 * Real.cos (p i)) + a)

/-- `(t,p) ↦ t P_t(λ(p))`, zero for `t ≤ 0`. -/
noncomputable def cov_F (h : ℝ → ℝ) (k m2 : ℝ) (q : ℝ × (Fin 4 → ℝ)) : ℝ :=
  if 0 < q.1 then q.1 * (cov_P h q.1).eval (cov_sym k m2 q.2) else 0

lemma cov_F_meas (H : cov_Cut N h f) (k m2 : ℝ) : Measurable (cov_F h k m2) := by
  have hs : MeasurableSet {q : ℝ × (Fin 4 → ℝ) | 0 < q.1} := measurableSet_lt measurable_const measurable_fst
  have hG : ∀ n : ℕ, Measurable fun q : ℝ × (Fin 4 → ℝ) =>
      if 0 < q.1 then ∑ i ∈ cov_S n, cov_conv h h (i / q.1) * (cov_T i).eval (cov_sym k m2 q.2) else 0 := by
    intro n
    refine Measurable.ite hs ?_ measurable_const
    refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ ?_
    · exact H.conv_cont.measurable.comp (measurable_const.div measurable_fst)
    · exact ((cov_T i).continuous.comp ((cov_sym_cont k m2).comp continuous_snd)).measurable
  refine measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.2 fun q => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈q.1⌉₊] with n hn
  simp only [cov_F]
  split_ifs with hq
  · have hsub : cov_S q.1 ⊆ cov_S n := fun i hi => by
      rw [cov_mem_S] at hi ⊢
      refine hi.trans (Nat.sub_le_sub_right ?_ 1)
      rw [Nat.ceil_natCast]; exact hn
    rw [cov_P, eval_finsetSum, Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_mul, eval_C]; field_simp
    · intro i _ hi
      rw [H.conv_supp, zero_mul]
      rw [abs_div, abs_of_pos hq, le_div_iff₀ hq, one_mul]
      exact cov_notMem_S hq hi
  · rfl

lemma cov_box_cont_int {g : (Fin 4 → ℝ) → ℝ} (hg : Continuous g) : IntegrableOn g cov_box4 :=
  (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := -π) (b := π))).mono_set
    (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)

/-- Real form of the Fourier integral of a kernel. -/
lemma cov_ker_cos (k m2 : ℝ) (q : ℝ[X]) (x : Fin 4 → ℤ) :
    cov_ker cov_unitZ k m2 q x = ((2 * π) ^ 4)⁻¹ *
      ∫ p in cov_box4, q.eval (cov_sym k m2 p) * Real.cos (cov_dot p x) := by
  have h1 := congrArg Complex.re (cov_ker_fourier k m2 q x)
  rw [Complex.ofReal_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at h1
  rw [h1]; congr 1
  have hc : Continuous fun p => ((q.eval (cov_sym k m2 p) : ℝ) : ℂ) *
      Complex.exp (-(cov_dot p x : ℂ) * Complex.I) := by
    have h2 : Continuous fun p => q.eval (cov_sym k m2 p) := q.continuous.comp (cov_sym_cont k m2)
    have h3 : Continuous fun p : Fin 4 → ℝ => Complex.exp (-(cov_dot p x : ℂ) * Complex.I) := by
      unfold cov_dot; fun_prop
    fun_prop
  rw [← RCLike.re_eq_complex_re, ← integral_re (cov_box_int hc)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [RCLike.re_eq_complex_re]
  rw [Complex.re_ofReal_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma cov_F_int (H : cov_Cut N h f) (hN : 4 ≤ N) {aD a : ℝ} (hD : |aD| ≤ 1/2) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) : Integrable (cov_F h (1/7) (a / (1 + aD)))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict cov_box4)) := by
  obtain ⟨g, hg, _, hgb⟩ := cov_dominate H (k := 0) (by omega)
  have hpi := Real.pi_pos
  rw [integrable_prod_iff (cov_F_meas H _ _).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 < t := ht
    simp only [cov_F, ht, ite_true]
    exact cov_box_cont_int (continuous_const.mul ((cov_P h t).continuous.comp (cov_sym_cont _ _)))
  · refine (hg.const_mul ((2 * π) ^ 4)).mono' ?_ ?_
    · exact ((cov_F_meas H _ _).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht : 0 < t := ht
      have h1 := hgb aD a t hD ha ha1 ht [] (by simp) rfl 0
      have h2 : ∫ p in cov_box4, ‖cov_F h (1/7) (a / (1 + aD)) (t, p)‖ =
          (2 * π) ^ 4 * (t * cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t) 0) := by
        rw [cov_ker_cos]
        have h3 : ∀ p, ‖cov_F h (1/7) (a / (1 + aD)) (t, p)‖ =
            t * ((cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) p) * Real.cos (cov_dot p 0)) := by
          intro p
          obtain ⟨h4, h5⟩ := cov_sym_mem hD ha ha1 p
          have h6 := cov_P_nonneg H (by omega) ht h4 h5
          simp only [cov_F, ht, ite_true]
          rw [Real.norm_of_nonneg (mul_nonneg ht.le h6)]
          simp [cov_dot]
        simp only [h3]
        rw [integral_const_mul]; field_simp
      rw [h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma cov_sym_pos {aD a : ℝ} (hD : |aD| ≤ 1/2) (ha : 0 ≤ a) :
    ∀ᵐ p ∂(volume.restrict cov_box4), 0 < cov_sym (1/7) (a / (1 + aD)) p := by
  have h1 : ∀ᵐ p ∂(volume.restrict cov_box4 : Measure (Fin 4 → ℝ)), p ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
  filter_upwards [h1, ae_restrict_mem cov_box4_meas] with p hp hpb
  have h2 := (cov_sym_ge hD ha hpb).1
  have h3 : 0 < ‖p‖ := norm_pos_iff.2 hp
  exact Real.sqrt_pos.1 (by linarith)

/-- **The decomposition on `ℤ⁴`**, also for mass zero: the symbol of `C` is integrable and
`C = (7c(1+a_Δ))⁻¹ ∫₀^∞ t φ*_t dt`, with a convergent integral at every point. -/
theorem cov_CZ_dec (H : cov_Cut N h f) (hN : 4 ≤ N) (h0 : f 0 ≠ 0) {aD a : ℝ} (hD : |aD| ≤ 1/2)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    IntegrableOn (fun p : Fin 4 → ℝ => 1 / ((1 + aD) * ∑ i, (2 - 2 * Real.cos (p i)) + a)) cov_box4 ∧
    ∀ x, IntegrableOn (fun t => t * cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t) x) (Set.Ioi 0) ∧
      cov_CZ aD a x = (7 * cov_c f * (1 + aD))⁻¹ *
        ∫ t in Set.Ioi (0:ℝ), t * cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t) x := by
  have hF := cov_F_int H hN hD ha ha1
  have hc := H.c_pos (by omega) h0
  have hD' := abs_le.1 hD
  have hD1 : 0 < 1 + aD := by linarith
  have hpi := Real.pi_pos
  have hsym : ∀ p, (1 + aD) * ∑ i, (2 - 2 * Real.cos (p i)) + a =
      7 * (1 + aD) * cov_sym (1/7) (a / (1 + aD)) p := fun p => by
    rw [cov_sym]; field_simp
  -- the `t`-integral at fixed `p`
  have hin : ∀ᵐ p ∂(volume.restrict cov_box4), ∫ t in Set.Ioi (0:ℝ),
      cov_F h (1/7) (a / (1 + aD)) (t, p) = cov_c f / cov_sym (1/7) (a / (1 + aD)) p := by
    filter_upwards [cov_sym_pos hD ha] with p hp
    rw [← (cov_int_P H (by omega) h0 hp (cov_sym_mem hD ha ha1 p).2).2]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      simp only [cov_F, Set.mem_Ioi.1 ht, ite_true]
  constructor
  · have h1 := hF.integral_prod_right
    have h2 := (h1.congr hin).const_mul ((7 * (1 + aD))⁻¹ * (cov_c f)⁻¹)
    refine h2.congr (ae_of_all _ fun p => ?_)
    simp only
    rw [hsym]
    by_cases hz : cov_sym (1/7) (a / (1 + aD)) p = 0
    · rw [hz]; simp
    · field_simp
  · intro x
    have hcosm : Continuous fun q : ℝ × (Fin 4 → ℝ) => Real.cos (cov_dot q.2 x) := by
      unfold cov_dot; fun_prop
    have hFc : Integrable (fun q : ℝ × (Fin 4 → ℝ) => cov_F h (1/7) (a / (1 + aD)) q *
        Real.cos (cov_dot q.2 x)) ((volume.restrict (Set.Ioi 0)).prod (volume.restrict cov_box4)) := by
      refine hF.norm.mono' (hF.aestronglyMeasurable.mul hcosm.aestronglyMeasurable)
        (ae_of_all _ fun q => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    have hker : ∀ t ∈ Set.Ioi (0:ℝ), ∫ p in cov_box4, cov_F h (1/7) (a / (1 + aD)) (t, p) *
        Real.cos (cov_dot p x) =
        (2 * π) ^ 4 * (t * cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t) x) := fun t ht => by
      have ht : 0 < t := ht
      simp only [cov_F, ht, ite_true, mul_assoc]
      rw [integral_const_mul, cov_ker_cos]; field_simp
    have h1 : IntegrableOn (fun t => t * cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t) x)
        (Set.Ioi 0) := by
      have h2 : IntegrableOn _ (Set.Ioi (0:ℝ)) := hFc.integral_prod_left
      have h3 := (h2.congr_fun hker measurableSet_Ioi).const_mul (((2 * π) ^ 4)⁻¹)
      refine h3.congr (ae_of_all _ fun t => ?_)
      simp only; field_simp
    refine ⟨h1, ?_⟩
    have hsw := integral_integral_swap (f := fun t p => cov_F h (1/7) (a / (1 + aD)) (t, p) *
      Real.cos (cov_dot p x)) hFc
    rw [setIntegral_congr_fun measurableSet_Ioi hker, integral_const_mul] at hsw
    have hrhs : ∫ p in cov_box4, ∫ t in Set.Ioi (0:ℝ), cov_F h (1/7) (a / (1 + aD)) (t, p) *
        Real.cos (cov_dot p x) = 7 * cov_c f * (1 + aD) * ∫ p in cov_box4, Real.cos (cov_dot p x) /
        ((1 + aD) * ∑ i, (2 - 2 * Real.cos (p i)) + a) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hin] with p hp
      rw [integral_mul_const, hp, hsym]
      by_cases hz : cov_sym (1/7) (a / (1 + aD)) p = 0
      · rw [hz]; simp
      · field_simp
    rw [hrhs] at hsw
    have h4 : ∫ t in Set.Ioi (0:ℝ), t * cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t) x =
        ((2 * π) ^ 4)⁻¹ * (7 * cov_c f * (1 + aD) * ∫ p in cov_box4, Real.cos (cov_dot p x) /
        ((1 + aD) * ∑ i, (2 - 2 * Real.cos (p i)) + a)) := by
      rw [← hsw]; field_simp
    rw [h4, cov_CZ]; field_simp

/-- Finitely many pieces and the rest: the pieces `Γ_{T_j,T_{j+1}}` sum to `C`. -/
theorem cov_CZ_sum (H : cov_Cut N h f) (hN : 4 ≤ N) (h0 : f 0 ≠ 0) {aD a : ℝ} (hD : |aD| ≤ 1/2)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (T : ℕ → ℝ) (hT0 : T 0 = 0) (hTm : Monotone T)
    (hT : Tendsto T atTop atTop) (x : Fin 4 → ℤ) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, cov_Gam h f cov_unitZ aD a (T j) (T (j + 1)) x) atTop
      (𝓝 (cov_CZ aD a x)) := by
  obtain ⟨hi, he⟩ := (cov_CZ_dec H hN h0 hD ha ha1).2 x
  have hTn : ∀ j, 0 ≤ T j := fun j => hT0 ▸ hTm (Nat.zero_le j)
  have h1 : ∀ n, ∑ j ∈ Finset.range n, cov_Gam h f cov_unitZ aD a (T j) (T (j + 1)) x =
      (7 * cov_c f * (1 + aD))⁻¹ * ∫ t in (0:ℝ)..T n,
        t * cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t) x := by
    intro n
    have hii : ∀ j < n, IntervalIntegrable
        (fun t => t * cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t) x) volume (T j) (T (j + 1)) :=
      fun j _ => (intervalIntegrable_iff_integrableOn_Ioc_of_le (hTm (Nat.le_succ j))).2
        (hi.mono_set fun t ht => lt_of_le_of_lt (hTn j) ht.1)
    have := intervalIntegral.sum_integral_adjacent_intervals hii
    rw [← hT0, ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cov_Gam, intervalIntegral.integral_of_le (hTm (Nat.le_succ j))]
  simp only [h1, he]
  exact (intervalIntegral_tendsto_integral_Ioi 0 hi hT).const_mul _

/-! ### Lemma 1 (b) on the torus -/

/-- On the torus the piece agrees with that on `ℤ⁴` at every representative with
`|xᵢ| + T₂ < n`, also beyond half the period. -/
theorem cov_Gam_torus' (n : ℕ) (aD a : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1) (x : Fin 4 → ℤ)
    (hx : ∀ i, ((x i).natAbs : ℝ) + T2 < n) :
    cov_Gam h f (cov_unit n) aD a T1 T2 (cov_pr n x) = cov_Gam h f cov_unitZ aD a T1 T2 x := by
  classical
  have he : cov_unit n = fun i => cov_pr n (cov_unitZ i) := by
    ext i j
    by_cases h : j = i
    · subst h; simp [cov_unit, cov_pr, cov_unitZ]
    · simp [cov_unit, cov_pr, cov_unitZ, h]
  rw [cov_Gam, cov_Gam]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  congr 1
  have hdeg := cov_P_degree h (lt_of_le_of_lt hT ht.1)
  rw [he, cov_ker, ← cov_al_map, Polynomial.aeval_algHom_apply, cov_ker]
  set F := aeval (cov_al cov_unitZ (1/7) (a / (1 + aD))) (cov_P h t) with hF
  change Finsupp.mapDomain (cov_pr n) F.coeff (cov_pr n x) = F.coeff x
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  have key : ∀ y ∈ F.coeff.support, y ≠ x → cov_pr n y ≠ cov_pr n x := by
    intro y hy hne hxy
    have hy1 : cov_lenZ y ≤ (cov_P h t).natDegree := by
      by_contra hc
      exact (Finsupp.mem_support_iff.1 hy) (cov_ker_rng cov_lenZ_ok _ _ _ y (not_le.1 hc))
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    have h2 : (y i).natAbs ≤ cov_lenZ y :=
      Finset.single_le_sum (f := fun i => (y i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h1 : ((y i : ℤ) : ZMod n) = (x i : ZMod n) := congrFun hxy i
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    obtain ⟨c, hc⟩ := h1
    have hc0 : c ≠ 0 := by rintro rfl; omega
    have h3 : n ≤ (x i - y i).natAbs := by
      rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hc0)
    have h4 : n ≤ (x i).natAbs + (cov_P h t).natDegree := by omega
    have h5 : (n:ℝ) ≤ (x i).natAbs + (cov_P h t).natDegree := by exact_mod_cast h4
    linarith [hx i, ht.2]
  by_cases hxs : x ∈ F.coeff.support
  · rw [Finset.sum_eq_single_of_mem x hxs]
    · simp
    · intro y hy hne
      rw [Finsupp.single_apply, ite_eq_right (key y hy hne).symm]
  · rw [Finsupp.notMem_support_iff.1 hxs]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finsupp.single_apply, ite_eq_right (key y hy fun h => hxs (h ▸ hy)).symm]

/-- Differences on the torus are those on `ℤ⁴`, at the representatives with `|xᵢ| ≤ n/2`, if
`2(k + T₂) < n`, `k` the number of differences. So `cov_Gam_bound`, `cov_Gam_bound0` and
`cov_lemma1b` hold on the torus with the same constants. -/
theorem cov_diffs_torus (n : ℕ) (aD a : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1)
    (as : List (Fin 4 → ℤ)) (has : ∀ b ∈ as, cov_IsStep b) (x : Fin 4 → ℤ)
    (hx : ∀ i, ((x i).natAbs : ℝ) + as.length + T2 < n) :
    cov_diffs (as.map (cov_pr n)) (cov_Gam h f (cov_unit n) aD a T1 T2) (cov_pr n x) =
      cov_diffs as (cov_Gam h f cov_unitZ aD a T1 T2) x := by
  induction as generalizing x with
  | nil => exact cov_Gam_torus' n aD a hT x (by simpa using hx)
  | cons b as ih =>
    have hb : ∀ i, (b i).natAbs ≤ 1 := by
      obtain ⟨j, hj⟩ := has b List.mem_cons_self
      intro i
      have : (cov_unitZ j i).natAbs ≤ 1 := by
        by_cases hij : i = j
        · subst hij; simp [cov_unitZ]
        · simp [cov_unitZ, hij]
      rcases hj with rfl | rfl
      · exact this
      · simpa using this
    have ih' := ih fun b hb => has b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, cov_diffs, cov_diff, ← map_add, ih' (x + b), ih' x]
    · rfl
    · intro i
      have := hx i; rw [List.length_cons] at this; push_cast at this; linarith
    · intro i
      have h1 := hx i; rw [List.length_cons] at h1; push_cast at h1
      have h2 : ((x + b) i).natAbs ≤ (x i).natAbs + 1 :=
        (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left (hb i) _)
      have h3 : (((x + b) i).natAbs : ℝ) ≤ (x i).natAbs + 1 := by exact_mod_cast h2
      linarith

/-- Every point of the torus has a representative with `|xᵢ| ≤ n/2`. -/
lemma cov_pr_surj (n : ℕ) [NeZero n] (y : Fin 4 → ZMod n) :
    ∃ x : Fin 4 → ℤ, cov_pr n x = y ∧ ∀ i, 2 * (x i).natAbs ≤ n := by
  refine ⟨fun i => (y i).valMinAbs, funext fun i => ZMod.coe_valMinAbs _, fun i => ?_⟩
  have := ZMod.natAbs_valMinAbs_le (y i)
  simp only; omega

/-- **Lemma 1 (b) on the torus `(ℤ/n)⁴`**, `2(k + T) < n`, with the constant of `ℤ⁴`. For
`n = L^M`, `j + 1 < M`, `T ≤ L^{j+1}/2` the condition holds as soon as `2k < L^M - L^{M-1}`. -/
theorem cov_lemma1b_torus (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {K : ℕ} (hK : K + 7 ≤ 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (L σ aD a T : ℝ) (j jm : ℕ), 2 ≤ L → L⁻¹ < σ → σ ≤ 1 →
      |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → (jm < j → 1/2 * L ^ (2 * (j - jm)) ≤ L ^ (2 * j) * a) →
      ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ K →
      2 * (as.length + T) < n → ∀ y : Fin 4 → ZMod n,
      |cov_diffs (as.map (cov_pr n)) (cov_Gam h f (cov_unit n) aD a (cov_Tj L σ j) T) y| ≤
        C * (σ ^ (2 + as.length))⁻¹ * (2 ^ (j - jm))⁻¹ * (L ^ ((2 + as.length) * j))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := cov_lemma1b H h0 hK
  refine ⟨C, hC0, fun n _ L σ aD a T j jm hL hσ hσ1 hD ha ha1 hj as has hlen hn y => ?_⟩
  obtain ⟨x, rfl, hx⟩ := cov_pr_surj n y
  have hσ0 : 0 < σ := (inv_pos.2 (by linarith)).trans hσ
  have hT : 0 ≤ cov_Tj L σ j := by
    unfold cov_Tj; split_ifs
    · exact le_rfl
    · positivity
  rw [cov_diffs_torus n aD a hT as has x fun i => ?_]
  · exact hC L σ aD a T j jm hL hσ hσ1 hD ha ha1 hj as has hlen x
  · have h2 : (2 * (x i).natAbs : ℝ) ≤ n := by exact_mod_cast hx i
    linarith

end Rg
