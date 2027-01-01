import RealTime.DsMGr

/-!
# The two-point function at short distance

`FM_near`: `(1 - b) FM m b → 1/(8π²)` as `b = X·Y → 1`, that is `W ≈ 1/(4π²(X - Y)²)`, for every mass.  The singularity at short distance is the one of the massless field on Minkowski space.
-/

open MeasureTheory Filter Topology

namespace RealTime.DsM

variable {m : ℝ}

/-- The difference of the two integrands. -/
noncomputable def df (m t : ℝ) : ℝ := cM m t - cM 2 t

lemma cM_lip (m : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |t| ≤ 1 → |cM m t - 1| ≤ K * |t| := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1) (sM_cont m).continuousOn
  refine ⟨K, (norm_nonneg _).trans (hK 0 ⟨by norm_num, by norm_num⟩), fun t ht => ?_⟩
  have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := cM m) (f' := sM m) (x := 0) (y := t) (fun x _ => (cM_der m x).hasDerivWithinAt) hK ⟨by norm_num, by norm_num⟩ (abs_le.1 ht)
  rwa [cM_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this

lemma half_le (t : ℝ) : t ^ 2 / 2 ≤ Real.cosh t - 1 := by
  have h := cosh_half t
  have a : (t / 2) ^ 2 ≤ Real.sinh (t / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (Real.sinh _), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.2 (abs_nonneg _)) 2
  nlinarith

/-- The rest vanishes. -/
lemma near_rest (km : kap m < 3 / 2) : Tendsto (fun b : ℝ => ∫ t, (1 - b) * (df m t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ))) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨K1, h1, l1⟩ := cM_lip m
  obtain ⟨K2, h2, l2⟩ := cM_lip 2
  set δ : ℝ := 1 - (Real.cosh 1)⁻¹ with hδ
  have c1 : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
  have δ0 : 0 < δ := sub_pos.2 (inv_lt_one_of_one_lt₀ c1)
  have I1 := (rap_int (kap_nonneg m) km).add (rap_int (kap_nonneg 2) kap_two)
  have ev : ∀ᶠ b : ℝ in 𝓝[<] 1, 0 < b ∧ b < 1 := Ioo_mem_nhdsLT one_pos
  have z : (0 : ℝ) = ∫ _t : ℝ, (0 : ℝ) := by simp
  rw [z]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => (K1 + K2) * 2 * Real.exp 1 * Real.exp (-1 * |t|) +
    δ ^ (-(3 / 2) : ℝ) * (Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2) : ℝ) + Real.cosh (kap 2 * t) * Real.cosh t ^ (-(3 / 2) : ℝ))) ?_ ?_
    (((exp_abs_int one_pos).const_mul _).add (I1.const_mul _)) ?_
  · filter_upwards [ev] with b hb
    have : Continuous fun t : ℝ => (1 - b) * (df m t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)) := by
      have a := kR_cont m hb.2
      have c := kR_cont 2 hb.2
      refine continuous_const.mul ((a.sub c).congr fun t => ?_)
      exact (sub_mul (cM m t) (cM 2 t) _).symm
    exact this.aestronglyMeasurable
  · filter_upwards [ev] with b hb
    refine ae_of_all _ fun t => ?_
    have a0 : 0 < 1 - b := by linarith [hb.2]
    have u := cosh_sub_pos hb.2 t
    have un : 0 ≤ (Real.cosh t - b) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg u.le _
    have r1 : 0 ≤ (K1 + K2) * 2 * Real.exp 1 * Real.exp (-1 * |t|) := by positivity
    have q0 : ∀ k : ℝ, 0 ≤ Real.cosh (k * t) * Real.cosh t ^ (-(3 / 2) : ℝ) := fun k => mul_nonneg (Real.cosh_pos _).le (Real.rpow_nonneg (Real.cosh_pos _).le _)
    have r2 : 0 ≤ δ ^ (-(3 / 2) : ℝ) * (Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2) : ℝ) + Real.cosh (kap 2 * t) * Real.cosh t ^ (-(3 / 2) : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg δ0.le _) (add_nonneg (q0 _) (q0 _))
    rw [norm_mul, norm_mul, Real.norm_of_nonneg a0.le, Real.norm_of_nonneg un, Real.norm_eq_abs]
    rcases le_total |t| 1 with k | k
    · have d1 : |df m t| ≤ (K1 + K2) * |t| := by
        have e : df m t = (cM m t - 1) - (cM 2 t - 1) := by unfold df; ring
        rw [e]; exact (abs_sub _ _).trans (by linarith [l1 t k, l2 t k])
      have w : (1 - b) * (|t| * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)) ≤ 2 := by
        have h := half_le t
        rw [show (-(3 / 2) : ℝ) = -1 + -(1 / 2) by norm_num, Real.rpow_add u, Real.rpow_neg_one, Real.rpow_neg u.le, ← Real.sqrt_eq_rpow]
        have s : |t| / 2 ≤ √(Real.cosh t - b) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [div_pow, sq_abs]; nlinarith [sq_nonneg t]
        have s0 : 0 < √(Real.cosh t - b) := Real.sqrt_pos.2 u
        rw [← mul_inv, mul_left_comm, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have v : 1 - b ≤ Real.cosh t - b := by linarith [Real.one_le_cosh t]
        nlinarith [mul_le_mul v s (by positivity) u.le, abs_nonneg t]
      have e1 : 1 ≤ Real.exp 1 * Real.exp (-1 * |t|) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have K0 : 0 ≤ K1 + K2 := by positivity
      calc (1 - b) * (|df m t| * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)) ≤ (1 - b) * ((K1 + K2) * |t| * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)) := by gcongr
        _ = (K1 + K2) * ((1 - b) * (|t| * (Real.cosh t - b) ^ (-(3 / 2) : ℝ))) := by ring
        _ ≤ (K1 + K2) * 2 := by gcongr
        _ ≤ (K1 + K2) * 2 * (Real.exp 1 * Real.exp (-1 * |t|)) := le_mul_of_one_le_right (by positivity) e1
        _ ≤ _ := by rw [← mul_assoc]; linarith
    · have a : δ * Real.cosh t ≤ Real.cosh t - b := by
        have h1 : Real.cosh 1 ≤ Real.cosh t := by rw [Real.cosh_le_cosh]; simpa using k
        have h2 : 1 ≤ (Real.cosh 1)⁻¹ * Real.cosh t := by rw [inv_mul_eq_div, le_div_iff₀ (by linarith), one_mul]; exact h1
        rw [hδ, sub_mul, one_mul]; linarith [hb.2]
      have q : (Real.cosh t - b) ^ (-(3 / 2) : ℝ) ≤ δ ^ (-(3 / 2) : ℝ) * Real.cosh t ^ (-(3 / 2) : ℝ) := by
        rw [← Real.mul_rpow δ0.le (Real.cosh_pos t).le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos δ0 (Real.cosh_pos t)) a (by norm_num)
      have d1 : |df m t| ≤ Real.cosh (kap m * t) + Real.cosh (kap 2 * t) := (abs_sub _ _).trans (add_le_add (cM_le m t) (cM_le 2 t))
      have := mul_le_mul d1 q un (add_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)
      have e : (1 - b) * (|df m t| * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)) ≤ 1 * (|df m t| * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [hb.1]) (mul_nonneg (abs_nonneg _) un)
      refine (e.trans ((one_mul _).le.trans this)).trans ?_
      rw [show (Real.cosh (kap m * t) + Real.cosh (kap 2 * t)) * (δ ^ (-(3 / 2) : ℝ) * Real.cosh t ^ (-(3 / 2) : ℝ)) =
        δ ^ (-(3 / 2) : ℝ) * (Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2) : ℝ) + Real.cosh (kap 2 * t) * Real.cosh t ^ (-(3 / 2) : ℝ)) by ring]
      linarith
  · have : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [this] with t ht
    have u : 0 < Real.cosh t - 1 := by linarith [Real.one_lt_cosh.2 ht]
    have c : ContinuousAt (fun b : ℝ => (1 - b) * (df m t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ))) 1 :=
      (by fun_prop : ContinuousAt (fun b : ℝ => 1 - b) 1).mul (continuousAt_const.mul ((by fun_prop : ContinuousAt (fun b : ℝ => Real.cosh t - b) 1).rpow_const (Or.inl u.ne')))
    have := c.tendsto
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds

/-- **Short distance.** -/
theorem FM_near (km : kap m < 3 / 2) : Tendsto (fun b : ℝ => (1 - b) * (FM m b).re) (𝓝[<] 1) (𝓝 (1 / (8 * Real.pi ^ 2))) := by
  have t := ((near_rest km).const_mul C3).const_add (1 / (8 * Real.pi ^ 2))
  rw [mul_zero, add_zero] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb : b < 1 := hb
  have a0 : 1 - b ≠ 0 := by linarith
  have i1 := kR_int km hb
  have i2 := kR_int kap_two hb
  have e : ∫ t, (1 - b) * (df m t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)) = (1 - b) * (kR m b - kR 2 b) := by
    rw [integral_const_mul]; congr 1
    unfold kR
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun t => sub_mul (cM m t) (cM 2 t) _)
  have f := FM_two hb
  rw [FM_re 2 hb] at f
  rw [e, FM_re m hb]
  have : (1 - b) * (C3 * kR 2 b) = 1 / (8 * Real.pi ^ 2) := by rw [f]; field_simp
  rw [← this]; ring

/-- The two-point function is unbounded at short distance. -/
lemma FM_top (km : kap m < 3 / 2) : Tendsto (fun b : ℝ => (FM m b).re) (𝓝[<] 1) atTop := by
  have i : Tendsto (fun b : ℝ => (1 - b)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (by fun_prop : Continuous fun b : ℝ => 1 - b).tendsto 1
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have hb : b < 1 := hb
      exact sub_pos.2 hb
  have pi0 := Real.pi_pos
  refine ((FM_near km).pos_mul_atTop (by positivity) i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb : b < 1 := hb
  have a0 : 1 - b ≠ 0 := by linarith
  field_simp

end RealTime.DsM
