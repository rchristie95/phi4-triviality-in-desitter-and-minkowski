import RealTime.DsMSphOrth

/-!
# The two-point function at mass `M² = 2` and a bound for all masses

`FM_two`: `FM 2 b = 1/(8π²(1 - b))`.  `gM_le`: on the sphere the function of mass `√m` is at most a constant times `1 +` the function of mass `√2`.
-/

open MeasureTheory Filter Topology DSTriviality.Mink FlatTriviality
open scoped RealInnerProductSpace ComplexConjugate ContDiff Matrix

namespace RealTime.DsM

variable {m : ℝ}

/-- The two-point function at real points that are not timelike. -/
noncomputable def kR (m b : ℝ) : ℝ := ∫ t : ℝ, cM m t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)

lemma FM_kR (m : ℝ) {b : ℝ} (h : b < 1) : FM m b = ((C3 * kR m b : ℝ) : ℂ) := by
  unfold FM kR; rw [Ia_real m _ h]; push_cast; rfl

lemma FM_re (m : ℝ) {b : ℝ} (h : b < 1) : (FM m b).re = C3 * kR m b := by rw [FM_kR m h, Complex.ofReal_re]

lemma cosh_sub_pos {b : ℝ} (h : b < 1) (t : ℝ) : 0 < Real.cosh t - b := by linarith [Real.one_le_cosh t]

lemma kR_cont (m : ℝ) {b : ℝ} (h : b < 1) : Continuous fun t : ℝ => cM m t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ) :=
  (cM_cont m).mul ((Real.continuous_cosh.sub continuous_const).rpow_const fun t => Or.inl (cosh_sub_pos h t).ne')

lemma kR_int (km : kap m < 3 / 2) {b : ℝ} (h : b < 1) : Integrable fun t : ℝ => cM m t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ) := by
  have := (Ia_int km (real_Cut h)).re
  refine this.congr (ae_of_all _ fun t => ?_)
  have e : ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ) = (((Real.cosh t - b) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (cosh_sub_pos h t).le]; push_cast; rfl
  simp only [e, ← Complex.ofReal_mul]; simp

lemma cM_two (t : ℝ) : cM 2 t = Real.cosh (t / 2) := by
  have : √(9 / 4 - 2 : ℝ) = 1 / 2 := by rw [show (9 / 4 - 2 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  unfold cM; rw [ite_eq_left (by norm_num : (2 : ℝ) ≤ 9 / 4), this]; congr 1; ring

lemma kap_two : kap 2 < 3 / 2 := kap_lt (by norm_num)

lemma cosh_half (t : ℝ) : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
  have := Real.cosh_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at this
  rw [this, Real.cosh_sq]; ring

lemma pw32 {X : ℝ} (p : 0 < X) : X ^ (-(3 / 2) : ℝ) = (√X ^ 3)⁻¹ := by
  rw [Real.rpow_neg p.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast (X ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul p.le]; norm_num

lemma sinh_top : Tendsto Real.sinh atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 0] with x hx using Real.self_le_sinh_iff.2 hx

/-- The integral at `M² = 2`. -/
lemma kR_two {b : ℝ} (h : b < 1) : kR 2 b = 2 * √2 / (1 - b) := by
  set s := 1 - b with hs
  have s0 : 0 < s := by linarith
  have pos : ∀ x : ℝ, 0 < s + 2 * x ^ 2 := fun x => by positivity
  -- the primitive in `x = sinh (t/2)`
  set g : ℝ → ℝ := fun x => 2 * x / (s * √(s + 2 * x ^ 2)) with hg
  have dg : ∀ x, HasDerivAt g (2 * (s + 2 * x ^ 2) ^ (-(3 / 2) : ℝ)) x := fun x => by
    have p := pos x
    have q := Real.sqrt_pos.2 p
    have d1 : HasDerivAt (fun x : ℝ => s + 2 * x ^ 2) (4 * x) x := (((hasDerivAt_pow 2 x).const_mul 2).const_add s).congr_deriv (by push_cast; ring)
    have d2 := ((hasDerivAt_id x).const_mul 2).div ((d1.sqrt p.ne').const_mul s) (mul_pos s0 q).ne'
    refine d2.congr_deriv ?_
    rw [pw32 p]
    have sq : √(s + 2 * x ^ 2) ^ 2 = s + 2 * x ^ 2 := Real.sq_sqrt p.le
    set r := √(s + 2 * x ^ 2) with hr
    simp only [id]
    field_simp
    linear_combination (2 * r) * sq - (2 * r) * sq + 2 * sq
  have lim : Tendsto g atTop (𝓝 (√2 / s)) := by
    have a : Tendsto (fun x : ℝ => 2 / (s * √(s / x ^ 2 + 2))) atTop (𝓝 (2 / (s * √(0 + 2)))) := by
      have : Tendsto (fun x : ℝ => s / x ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      refine tendsto_const_nhds.div (tendsto_const_nhds.mul ((this.add_const 2).sqrt)) (by positivity)
    have v : 2 / (s * √(0 + 2)) = √2 / s := by
      rw [zero_add]; have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); field_simp; linarith
    rw [v] at a
    refine a.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have : √(s + 2 * x ^ 2) = x * √(s / x ^ 2 + 2) := by
      rw [show s + 2 * x ^ 2 = x ^ 2 * (s / x ^ 2 + 2) by field_simp, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    simp only [hg, this]; field_simp
  have odd : ∀ x, g (-x) = -g x := fun x => by simp only [hg]; rw [_root_.neg_sq]; ring
  have lim' : Tendsto g atBot (𝓝 (-(√2 / s))) := by
    have := (lim.comp tendsto_neg_atBot_atTop).neg
    exact this.congr fun x => by simp only [Function.comp, odd, neg_neg]
  have sh : Tendsto (fun t : ℝ => Real.sinh (t / 2)) atTop atTop := sinh_top.comp (tendsto_id.atTop_div_const (by norm_num))
  have sh' : Tendsto (fun t : ℝ => Real.sinh (t / 2)) atBot atBot := by
    have := tendsto_neg_atTop_atBot.comp (sh.comp tendsto_neg_atBot_atTop)
    refine this.congr fun t => ?_
    simp only [Function.comp]; rw [neg_div, Real.sinh_neg, neg_neg]
  have d : ∀ t : ℝ, HasDerivAt (fun t => g (Real.sinh (t / 2))) (cM 2 t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)) t := fun t => by
    have i : HasDerivAt (fun t : ℝ => Real.sinh (t / 2)) (Real.cosh (t / 2) * (1 / 2)) t := (Real.hasDerivAt_sinh _).comp t ((hasDerivAt_id t).div_const 2)
    refine ((dg _).comp t i).congr_deriv ?_
    rw [cM_two, cosh_half t, show 1 + 2 * Real.sinh (t / 2) ^ 2 - b = s + 2 * Real.sinh (t / 2) ^ 2 by rw [hs]; ring]; ring
  unfold kR
  rw [integral_of_hasDerivAt_of_tendsto d (kR_int kap_two h) (lim'.comp sh') (lim.comp sh)]
  ring

/-- **At `M² = 2`** the two-point function is the known one. -/
theorem FM_two {b : ℝ} (h : b < 1) : (FM 2 b).re = 1 / (8 * Real.pi ^ 2 * (1 - b)) := by
  have s0 : 0 < 1 - b := by linarith
  have p := Real.pi_pos
  rw [FM_re 2 h, kR_two h, C3]; field_simp; norm_num

/-- The bound. -/
lemma kR_le' (km : kap m < 3 / 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, b < 1 → ∫ t : ℝ, |cM m t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)| ≤ C * (1 + 1 / (1 - b)) := by
  set δ : ℝ := 1 - (Real.cosh 1)⁻¹ with hδ
  have c1 : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
  have δ0 : 0 < δ := sub_pos.2 (inv_lt_one_of_one_lt₀ c1)
  set A : ℝ := Real.cosh (kap m) with hA
  have A0 : 0 < A := Real.cosh_pos _
  have I1 := rap_int (kap_nonneg m) km
  set J : ℝ := ∫ t : ℝ, Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2) : ℝ) with hJ
  have J0 : 0 ≤ J := integral_nonneg fun t => mul_nonneg (Real.cosh_pos _).le (Real.rpow_nonneg (Real.cosh_pos _).le _)
  refine ⟨A * (2 * √2) + δ ^ (-(3 / 2) : ℝ) * J, by positivity, fun b hb => ?_⟩
  have s0 : 0 < 1 - b := by linarith
  have pw : ∀ t : ℝ, ‖cM m t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)‖ ≤ A * (cM 2 t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)) + δ ^ (-(3 / 2) : ℝ) * (Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2) : ℝ)) := fun t => by
    have u := cosh_sub_pos hb t
    have un : 0 ≤ (Real.cosh t - b) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg u.le _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg un, cM_two]
    have c0 := cM_le m t
    have r1 : 0 ≤ A * (Real.cosh (t / 2) * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)) := mul_nonneg A0.le (mul_nonneg (Real.cosh_pos _).le un)
    have r2 : 0 ≤ δ ^ (-(3 / 2) : ℝ) * (Real.cosh (kap m * t) * Real.cosh t ^ (-(3 / 2) : ℝ)) := mul_nonneg (Real.rpow_nonneg δ0.le _) (mul_nonneg (Real.cosh_pos _).le (Real.rpow_nonneg (Real.cosh_pos _).le _))
    rcases le_total |t| 1 with k | k
    · have a : Real.cosh (kap m * t) ≤ A := by
        rw [hA, Real.cosh_le_cosh, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) k
      have b' : |cM m t| ≤ A * Real.cosh (t / 2) := (c0.trans a).trans (le_mul_of_one_le_right A0.le (Real.one_le_cosh _))
      have := mul_le_mul_of_nonneg_right b' un
      rw [mul_assoc] at this; linarith
    · have a : δ * Real.cosh t ≤ Real.cosh t - b := by
        have h1 : Real.cosh 1 ≤ Real.cosh t := by rw [Real.cosh_le_cosh]; simpa using k
        have h2 : 1 ≤ (Real.cosh 1)⁻¹ * Real.cosh t := by rw [inv_mul_eq_div, le_div_iff₀ (by linarith), one_mul]; exact h1
        rw [hδ, sub_mul, one_mul]; linarith
      have q : (Real.cosh t - b) ^ (-(3 / 2) : ℝ) ≤ δ ^ (-(3 / 2) : ℝ) * Real.cosh t ^ (-(3 / 2) : ℝ) := by
        rw [← Real.mul_rpow δ0.le (Real.cosh_pos t).le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos δ0 (Real.cosh_pos t)) a (by norm_num)
      have := mul_le_mul c0 q un (Real.cosh_pos _).le
      linarith [mul_left_comm (Real.cosh (kap m * t)) (δ ^ (-(3 / 2) : ℝ)) (Real.cosh t ^ (-(3 / 2) : ℝ))]
  have n := integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) (((kR_int kap_two hb).const_mul A).add (I1.const_mul (δ ^ (-(3 / 2) : ℝ)))) (ae_of_all _ pw)
  simp only [Pi.add_apply] at n
  rw [integral_add ((kR_int kap_two hb).const_mul A) (I1.const_mul _), integral_const_mul, integral_const_mul] at n
  change ∫ t : ℝ, |cM m t * (Real.cosh t - b) ^ (-(3 / 2) : ℝ)| ≤ A * kR 2 b + δ ^ (-(3 / 2) : ℝ) * J at n
  rw [kR_two hb] at n
  refine n.trans ?_
  have q0 : 0 ≤ δ ^ (-(3 / 2) : ℝ) * J := mul_nonneg (Real.rpow_nonneg δ0.le _) J0
  have q1 : 0 ≤ 1 / (1 - b) := by positivity
  have q2 : 0 ≤ A * (2 * √2) := by positivity
  rw [show A * (2 * √2 / (1 - b)) = A * (2 * √2) * (1 / (1 - b)) by ring]
  nlinarith [mul_nonneg q0 q1]

lemma kR_le (km : kap m < 3 / 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, b < 1 → |kR m b| ≤ C * (1 + 1 / (1 - b)) := by
  obtain ⟨C, h0, h⟩ := kR_le' km
  exact ⟨C, h0, fun b hb => (abs_integral_le_integral_abs).trans (h b hb)⟩

end RealTime.DsM
