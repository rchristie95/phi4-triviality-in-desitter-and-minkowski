import DSTriviality.BoxLim

/-!
# Uniqueness of Fourier series on the torus

`uniq`: an integrable even function on `(-π, π)⁴` whose cosine coefficients vanish is zero at every point of continuity.
`subseq`: a pointwise bounded, pointwise equicontinuous sequence has a subsequence that converges pointwise.
-/

open Finset Filter Topology MeasureTheory

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel

/-- Multiplication by polynomials in the cosines. -/
lemma ann_mul {g t : (Fin 4 → ℝ) → ℝ} (gi : Integrable g tor4) (tc : Continuous t) {B : ℝ} (tb : ∀ p, |t p| ≤ B) (h : ∀ x : Z4, ∫ p, g p * t p * Real.cos (dt p x) ∂tor4 = 0) (i : Fin 4) :
    ∀ x : Z4, ∫ p, g p * (t p * Real.cos (p i)) * Real.cos (dt p x) ∂tor4 = 0 := fun x => by
  have I : ∀ x : Z4, Integrable (fun p => g p * t p * Real.cos (dt p x)) tor4 := fun x =>
    (gi.mul_bdd (c := B) tc.aestronglyMeasurable (ae_of_all _ tb)).mul_bdd (c := 1) (by unfold dt; exact (by fun_prop : Continuous _).aestronglyMeasurable) (ae_of_all _ fun p => Real.abs_cos_le_one _)
  have e : ∀ p : Fin 4 → ℝ, g p * (t p * Real.cos (p i)) * Real.cos (dt p x) = 1 / 2 * (g p * t p * Real.cos (dt p (x + Pi.single i 1))) + 1 / 2 * (g p * t p * Real.cos (dt p (x - Pi.single i 1))) := fun p => by
    have d : dt p (Pi.single i 1) = p i := by
      unfold dt
      rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (fun h => absurd (mem_univ _) h)]; simp
    have d1 : dt p (x + Pi.single i 1) = dt p x + p i := by
      rw [← sub_neg_eq_add, dt_sub]
      have : dt p (-Pi.single i 1) = -p i := by rw [← d]; unfold dt; rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by simp
      rw [this]; ring
    rw [d1, dt_sub, d, Real.cos_add, Real.cos_sub]; ring
  simp only [e]
  rw [integral_add ((I _).const_mul _) ((I _).const_mul _), integral_const_mul, integral_const_mul, h, h]; simp

/-- The factor that is largest where `cos p_i = c_i`. -/
noncomputable def pk (c : Fin 4 → ℝ) (i : Fin 4) (p : Fin 4 → ℝ) : ℝ := 1 - (Real.cos (p i) - c i) ^ 2 / 4

lemma pk_cont (c : Fin 4 → ℝ) (i : Fin 4) : Continuous (pk c i) := by unfold pk; fun_prop

lemma ann_pk {g t : (Fin 4 → ℝ) → ℝ} (gi : Integrable g tor4) (tc : Continuous t) {B : ℝ} (tb : ∀ p, |t p| ≤ B) (h : ∀ x : Z4, ∫ p, g p * t p * Real.cos (dt p x) ∂tor4 = 0) (c : Fin 4 → ℝ) (i : Fin 4) :
    ∀ x : Z4, ∫ p, g p * (t p * pk c i p) * Real.cos (dt p x) ∂tor4 = 0 := fun x => by
  have tc1 : Continuous fun p => t p * Real.cos (p i) := tc.mul (by fun_prop)
  have tb1 : ∀ p, |t p * Real.cos (p i)| ≤ B := fun p => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (tb p)
  have h1 := ann_mul gi tc tb h i
  have h2 := ann_mul gi tc1 tb1 h1 i
  have I : ∀ t : (Fin 4 → ℝ) → ℝ, Continuous t → (∀ p, |t p| ≤ B) → Integrable (fun p => g p * t p * Real.cos (dt p x)) tor4 := fun t tc tb =>
    (gi.mul_bdd (c := B) tc.aestronglyMeasurable (ae_of_all _ tb)).mul_bdd (c := 1) (by unfold dt; exact (by fun_prop : Continuous _).aestronglyMeasurable) (ae_of_all _ fun p => Real.abs_cos_le_one _)
  have i2 := I (fun p => t p * Real.cos (p i) * Real.cos (p i)) (tc1.mul (by fun_prop)) fun p => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (tb1 p)
  have e : ∀ p : Fin 4 → ℝ, g p * (t p * pk c i p) * Real.cos (dt p x) = (1 - c i ^ 2 / 4) * (g p * t p * Real.cos (dt p x)) + (c i / 2 * (g p * (t p * Real.cos (p i)) * Real.cos (dt p x))
      + -1 / 4 * (g p * (t p * Real.cos (p i) * Real.cos (p i)) * Real.cos (dt p x))) := fun p => by unfold pk; ring
  simp only [e]
  have i3 : Integrable (fun p => c i / 2 * (g p * (t p * Real.cos (p i)) * Real.cos (dt p x)) + -1 / 4 * (g p * (t p * Real.cos (p i) * Real.cos (p i)) * Real.cos (dt p x))) tor4 := ((I _ tc1 tb1).const_mul _).add (i2.const_mul _)
  rw [integral_add ((I t tc tb).const_mul _) i3, integral_add ((I _ tc1 tb1).const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, h, h1, h2]
  simp

lemma pk_bd {c : Fin 4 → ℝ} (hc : ∀ i, |c i| ≤ 1) (i : Fin 4) (p : Fin 4 → ℝ) : 0 ≤ pk c i p ∧ pk c i p ≤ 1 := by
  have a := abs_le.1 (hc i)
  have b := abs_le.1 (Real.abs_cos_le_one (p i))
  unfold pk
  constructor <;> nlinarith [sq_nonneg (Real.cos (p i) - c i)]

lemma ann_all {g : (Fin 4 → ℝ) → ℝ} (gi : Integrable g tor4) (h : ∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = 0) {c : Fin 4 → ℝ} (hc : ∀ i, |c i| ≤ 1) (N : ℕ) :
    ∫ p, g p * (∏ i, pk c i p) ^ N ∂tor4 = 0 := by
  have step : ∀ l : List (Fin 4), ∀ x : Z4, ∫ p, g p * (l.map fun i => pk c i p).prod * Real.cos (dt p x) ∂tor4 = 0 := fun l => by
    have bd : ∀ l : List (Fin 4), ∀ p, |(l.map fun i => pk c i p).prod| ≤ 1 := fun l p => by
      induction l with
      | nil => simp
      | cons i l ih => rw [List.map_cons, List.prod_cons, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [(pk_bd hc i p).1], (pk_bd hc i p).2⟩)).trans ih
    have ct : ∀ l : List (Fin 4), Continuous fun p => (l.map fun i => pk c i p).prod := fun l => by
      induction l with
      | nil => simpa using continuous_const
      | cons i l ih => simp only [List.map_cons, List.prod_cons]; exact (pk_cont c i).mul ih
    induction l with
    | nil => simpa using h
    | cons i l ih =>
      have := ann_pk gi (ct l) (bd l) ih c i
      simpa only [List.map_cons, List.prod_cons, mul_comm (pk c i _)] using this
  have := step ((List.replicate N [0, 1, 2, 3]).flatten) 0
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) this
  have e : ((List.replicate N [0, 1, 2, 3]).flatten.map fun i => pk c i p).prod = (∏ i, pk c i p) ^ N := by
    clear this
    induction N with
    | zero => simp
    | succ N ih => rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, ih, pow_succ', Fin.prod_univ_four]; simp [mul_assoc]
  beta_reduce
  rw [e]; simp [dt]

/-- **Uniqueness.** -/
theorem uniq {g : (Fin 4 → ℝ) → ℝ} (gi : Integrable g tor4) (h : ∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = 0) (ev : ∀ p : Fin 4 → ℝ, g (fun i => |p i|) = g p)
    {q : Fin 4 → ℝ} (q0 : ∀ i, 0 ≤ q i) (hq : ∀ i, q i < Real.pi) (ct : ContinuousAt g q) : g q ≤ 0 := by
  by_contra k
  push Not at k
  have pi0 := Real.pi_pos
  set c : Fin 4 → ℝ := fun i => Real.cos (q i) with hc
  have c1 : ∀ i, |c i| ≤ 1 := fun i => Real.abs_cos_le_one _
  have inT : ∀ᵐ p ∂tor4, ∀ i, |p i| ≤ Real.pi := by
    refine ae_all_iff.2 fun i => ?_
    have := (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 4 => (volume.restrict (Set.Ioc (-Real.pi) Real.pi) : Measure ℝ)) i).ae (ae_restrict_mem measurableSet_Ioc)
    exact this.mono fun p hp => abs_le.2 ⟨hp.1.le, hp.2⟩
  -- near the peak the function is at least `g q / 2`
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, ∀ p : Fin 4 → ℝ, (∀ i, |p i| ≤ Real.pi) → (∀ i, |Real.cos (p i) - c i| < δ) → g q / 2 ≤ g p := by
    have ac : ContinuousAt (fun u : Fin 4 → ℝ => g fun i => Real.arccos (u i)) c := by
      have e : (fun i => Real.arccos (c i)) = q := funext fun i => Real.arccos_cos (q0 i) (hq i).le
      refine ContinuousAt.comp (g := g) (f := fun u : Fin 4 → ℝ => fun i => Real.arccos (u i)) (by rw [e]; exact ct) ?_
      exact (continuous_pi fun i => Real.continuous_arccos.comp (continuous_apply i)).continuousAt
    have lt := ac.eventually_const_lt (show g q / 2 < g fun i => Real.arccos (c i) by
      rw [show (fun i => Real.arccos (c i)) = q from funext fun i => Real.arccos_cos (q0 i) (hq i).le]; linarith)
    obtain ⟨δ, δ0, H⟩ := Metric.eventually_nhds_iff.1 lt
    refine ⟨δ, δ0, fun p hp hd => ?_⟩
    have := H (y := fun i => Real.cos (p i)) ((dist_pi_lt_iff δ0).2 fun i => by rw [Real.dist_eq]; exact hd i)
    have e : (fun i => Real.arccos (Real.cos (p i))) = fun i => |p i| := funext fun i => by rw [← Real.cos_abs]; exact Real.arccos_cos (abs_nonneg _) (hp i)
    rw [e, ev] at this
    exact this.le
  set d := min δ 1 with hd
  have d0 : 0 < d := lt_min δ0 one_pos
  have d1 : d ≤ 1 := min_le_right _ _
  set T : (Fin 4 → ℝ) → ℝ := fun p => ∏ i, pk c i p with hT
  have T0 : ∀ p, 0 ≤ T p := fun p => prod_nonneg fun i _ => (pk_bd c1 i p).1
  have Tc : Continuous T := continuous_finsetProd _ fun i _ => pk_cont c i
  have T1 : ∀ p, T p ≤ 1 := fun p => prod_le_one₀ (fun i _ => (pk_bd c1 i p).1) fun i _ => (pk_bd c1 i p).2
  set η := 1 - d ^ 2 / 4 with hη
  set β := 1 - d ^ 2 / 16 with hβ
  have η0 : 0 ≤ η := by simp only [hη]; nlinarith
  have ηβ : η < β := by simp only [hη, hβ]; nlinarith [pow_pos d0 2]
  have β0 : 0 < β := η0.trans_lt ηβ
  have out : ∀ p, (∃ i, d ≤ |Real.cos (p i) - c i|) → T p ≤ η := fun p ⟨i, hi⟩ => by
    have a : T p ≤ pk c i p := by
      simp only [hT]
      rw [← mul_prod_erase _ _ (mem_univ i)]
      exact mul_le_of_le_one_right (pk_bd c1 i p).1 (prod_le_one₀ (fun i _ => (pk_bd c1 i p).1) fun i _ => (pk_bd c1 i p).2)
    refine a.trans ?_
    unfold pk
    have := pow_le_pow_left₀ d0.le hi 2
    rw [sq_abs] at this; simp only [hη]; linarith
  have inn : ∀ p, (∀ i, |Real.cos (p i) - c i| < d / 4) → β ≤ T p := fun p hp => by
    set ξ := 1 - d ^ 2 / 64 with hξ
    have ξ0 : 0 ≤ ξ := by simp only [hξ]; nlinarith
    have a : ∀ i, ξ ≤ pk c i p := fun i => by
      unfold pk
      have := pow_le_pow_left₀ (abs_nonneg _) (hp i).le 2
      rw [sq_abs] at this; simp only [hξ]; linarith
    have b : ξ ^ 4 ≤ T p := by
      have := prod_le_prod₀ (s := (univ : Finset (Fin 4))) (f := fun _ => ξ) (g := fun i => pk c i p) (fun _ _ => ξ0) fun i _ => a i
      simpa using this
    have e : β = 1 + (4 : ℕ) * (ξ - 1) := by simp only [hβ, hξ]; push_cast; ring
    rw [e]
    exact (one_add_mul_sub_le_pow (by linarith) 4).trans b
  set V : Set (Fin 4 → ℝ) := {p | ∀ i, |Real.cos (p i) - c i| < d / 4} with hV
  have Vo : IsOpen V := by
    have : V = ⋂ i, {p : Fin 4 → ℝ | |Real.cos (p i) - c i| < d / 4} := by ext p; simp [hV]
    rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have Vp : 0 < tor4.real V := by
    have pm : IsFiniteMeasure tor4 := by unfold tor4; infer_instance
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    have e : (tor4 : Measure (Fin 4 → ℝ)) = volume.restrict (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) := by rw [volume_pi, Measure.restrict_pi_pi]
    have W : IsOpen ((Set.univ.pi fun _ : Fin 4 => Set.Ioo (-Real.pi) Real.pi) ∩ V) := (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).inter Vo
    have q1 : q ∈ (Set.univ.pi fun _ : Fin 4 => Set.Ioo (-Real.pi) Real.pi) ∩ V := ⟨fun i _ => ⟨by linarith [q0 i], hq i⟩, fun i => by simp only [hc, sub_self, abs_zero]; positivity⟩
    have p := W.measure_pos (volume : Measure (Fin 4 → ℝ)) ⟨q, q1⟩
    rw [e, Measure.restrict_apply Vo.measurableSet]
    have sb : (Set.univ.pi fun _ : Fin 4 => Set.Ioo (-Real.pi) Real.pi) ∩ V ⊆ V ∩ Set.univ.pi fun _ : Fin 4 => Set.Ioc (-Real.pi) Real.pi := fun x hx => ⟨hx.2, fun i _ => ⟨(hx.1 i trivial).1, (hx.1 i trivial).2.le⟩⟩
    exact (p.trans_le (measure_mono sb)).ne'
  have pm : IsFiniteMeasure tor4 := by unfold tor4; infer_instance
  -- the integral is positive for large `N`
  have low : ∀ N : ℕ, g q / 2 * β ^ N * tor4.real V - η ^ N * ∫ p, |g p| ∂tor4 ≤ 0 := fun N => by
    have z := ann_all gi h c1 N
    have i1 : Integrable (fun p => V.indicator (fun _ => g q / 2 * β ^ N) p) tor4 := (integrable_const _).indicator Vo.measurableSet
    have i2 : Integrable (fun p => η ^ N * |g p|) tor4 := gi.abs.const_mul _
    have i3 : Integrable (fun p => g p * T p ^ N) tor4 := gi.mul_bdd (c := 1) (Tc.pow N).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (T0 p) N)]; exact pow_le_one₀ (T0 p) (T1 p))
    have := integral_mono_ae (i1.sub i2) i3 (inT.mono fun p hp => ?_)
    · simp only [Pi.sub_apply] at this
      rw [integral_sub i1 i2, integral_const_mul, integral_indicator Vo.measurableSet, setIntegral_const, smul_eq_mul, z] at this
      linarith
    · simp only [Pi.sub_apply]
      have tn := pow_nonneg (T0 p) N
      have gn := mul_nonneg (pow_nonneg η0 N) (abs_nonneg (g p))
      by_cases hin : ∀ i, |Real.cos (p i) - c i| < d
      · have gp := hδ p hp fun i => (hin i).trans_le (min_le_left _ _)
        by_cases hv : p ∈ V
        · rw [Set.indicator_of_mem hv]
          have := mul_le_mul gp (pow_le_pow_left₀ β0.le (inn p hv) N) (pow_nonneg β0.le N) (by linarith)
          linarith
        · rw [Set.indicator_of_notMem hv]
          have := mul_nonneg (show 0 ≤ g p by linarith) tn
          linarith
      · push Not at hin
        have hv : p ∉ V := fun hv => by
          obtain ⟨i, hi⟩ := hin
          have := hv i; linarith
        rw [Set.indicator_of_notMem hv, zero_sub]
        have a := pow_le_pow_left₀ (T0 p) (out p hin) N
        have b := mul_le_mul_of_nonneg_right a (abs_nonneg (g p))
        have e := neg_abs_le (g p * T p ^ N)
        rw [abs_mul, abs_of_nonneg tn] at e
        linarith
  have lim : Tendsto (fun N : ℕ => (η / β) ^ N * ∫ p, |g p| ∂tor4) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg η0 β0.le) ((div_lt_one β0).2 ηβ)).mul_const (∫ p, |g p| ∂tor4)
  obtain ⟨N, hN⟩ := (lim.eventually_lt_const (show 0 < g q / 2 * tor4.real V by positivity)).exists
  have b := low N
  have bN := pow_pos β0 N
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ bN] at hN
  linarith

end RealTime.Gap
