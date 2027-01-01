import RealTime.WallStatement
import RealTime.AdsTScale
import RealTime.AdsTTest
import RealTime.AdsTClu
import RealTime.AdsTLim

/-!
# Consequences of the bound from below: decay and no gap
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open FlatTriviality RealTime.AdsT DSTriviality DSTriviality.Flat

namespace RealTime.Wall

lemma inside (f : HTest) : Inside f.1 := ⟨f.1.continuous, f.1.hasCompactSupport, f.2⟩

/-- `f` with the weight of the volume of anti-de Sitter space. -/
noncomputable def wt (f : HTest) (y : Fin 4 → ℝ) : ℝ := f.1 y * (y 3 ^ 4)⁻¹

lemma wt_ts (f : HTest) : tsupport (wt f) ⊆ tsupport f.1 := closure_mono fun y hy h => hy (by simp [wt, h])

lemma wt_cont (f : HTest) : Continuous (wt f) := by
  refine continuous_of_tsupport fun y hy => ?_
  have p : 0 < y 3 := f.2 (wt_ts f hy)
  exact f.1.continuous.continuousAt.mul ((((continuous_apply 3).pow 4).continuousAt).inv₀ (pow_pos p 4).ne')

lemma wt_supp (f : HTest) : HasCompactSupport (wt f) := f.1.hasCompactSupport.mono' ((subset_tsupport _).trans (wt_ts f))

lemma wt_int (f : HTest) : Integrable (wt f) := (wt_cont f).integrable_of_hasCompactSupport (wt_supp f)

lemma wt_nonneg {f : HTest} (f0 : ∀ y, 0 ≤ f.1 y) (y : Fin 4 → ℝ) : 0 ≤ wt f y := mul_nonneg (f0 y) (by positivity)

lemma wt_pos {f : HTest} (f0 : ∀ y, 0 ≤ f.1 y) (ne : ∃ y, f.1 y ≠ 0) : 0 < ∫ y, wt f y := by
  obtain ⟨y, hy⟩ := ne
  have p : 0 < y 3 := f.2 (subset_tsupport _ hy)
  exact (wt_cont f).integral_pos_of_hasCompactSupport_nonneg_ne_zero (wt_supp f) (wt_nonneg f0) (x := y) (mul_ne_zero hy (by positivity))

lemma unit_pos : 0 < unit := by unfold unit; have := box_int_pos; positivity

/-- **The bound**: if `cosh d ≤ B` on the supports, the covariance for `Δ = 2` is at least `1/(4π² B²)` times the product of the integrals. -/
lemma two_ge {f h : HTest} (f0 : ∀ y, 0 ≤ f.1 y) (h0 : ∀ y, 0 ≤ h.1 y) {B : ℝ} (hB : ∀ x y, f.1 x ≠ 0 → h.1 y ≠ 0 → coshD x y ≤ B) :
    1 / (4 * Real.pi ^ 2 * B ^ 2 * unit) * ((∫ y, wt f y) * ∫ y, wt h y) ≤ two f h := by
  have u := unit_pos
  have pi0 := Real.pi_pos
  have i := (greens.2.2.2 f.1 h.1 (inside f) (inside h)).2
  have key : ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), 1 / (4 * Real.pi ^ 2 * B ^ 2) * (wt f z.1 * wt h z.2) ≤ ∫ z, dens green2 f.1 h.1 z := by
    refine integral_mono_ae (((wt_int f).mul_prod (wt_int h)).const_mul _) i ?_
    filter_upwards [diag_null] with z ne
    have w0 : 0 ≤ wt f z.1 * wt h z.2 := mul_nonneg (wt_nonneg f0 _) (wt_nonneg h0 _)
    have e : dens green2 f.1 h.1 z = green2 (coshD z.1 z.2) * (wt f z.1 * wt h z.2) := by unfold dens wt; ring
    rw [e]
    by_cases k : f.1 z.1 = 0 ∨ h.1 z.2 = 0
    · have : wt f z.1 * wt h z.2 = 0 := by rcases k with k | k <;> simp [wt, k]
      rw [this]; simp
    · obtain ⟨k1, k2⟩ := not_or.1 k
      refine mul_le_mul_of_nonneg_right ?_ w0
      have x0 : 0 < z.1 3 := f.2 (subset_tsupport _ k1)
      have y0 : 0 < z.2 3 := h.2 (subset_tsupport _ k2)
      have s0 : 0 < ∑ i, (z.1 i - z.2 i) ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have := sub_ne_zero.2 hi; positivity⟩
      have c1 : 1 < coshD z.1 z.2 := by unfold coshD; have : 0 < (∑ i, (z.1 i - z.2 i) ^ 2) / (2 * z.1 3 * z.2 3) := by positivity
                                        linarith
      have c2 := hB _ _ k1 k2
      unfold green2
      have : 0 < coshD z.1 z.2 ^ 2 - 1 := by nlinarith
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : coshD z.1 z.2 ^ 2 - 1 ≤ B ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
  rw [integral_const_mul] at key
  have e := integral_prod_mul (μ := (volume : Measure (Fin 4 → ℝ))) (ν := (volume : Measure (Fin 4 → ℝ))) (wt f) (wt h)
  rw [← Measure.volume_eq_prod] at e
  rw [e] at key
  unfold two covH
  rw [le_div_iff₀ u]
  refine le_trans (le_of_eq ?_) key
  by_cases b0 : B = 0
  · simp [b0]
  · field_simp

/-- `cosh d` for points in two compact sets, when one is moved in time. -/
lemma cosh_le {r : ℝ} (r0 : 0 < r) {x y : Fin 4 → ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (x3 : 1 / r ≤ x 3) (y3 : 1 / r ≤ y 3) (t : ℝ) :
    coshD x (y + hvec (tvec t)) ≤ (1 + 10 * r ^ 4 + r ^ 2) * (1 + t ^ 2) := by
  have n : ∀ {u : Fin 4 → ℝ}, ‖u‖ ≤ r → ∀ i, |u i| ≤ r := fun h i => (norm_le_pi_norm _ i).trans h
  have sq : ∀ i, (x i - y i) ^ 2 ≤ 4 * r ^ 2 := fun i => by
    have a := abs_le.1 (n hx i); have b := abs_le.1 (n hy i)
    nlinarith [sq_nonneg (x i - y i)]
  have r1 : 0 < 1 / r := by positivity
  have x0 : 0 < x 3 := r1.trans_le x3
  have y0 : 0 < y 3 := r1.trans_le y3
  have e : ∑ i, (x i - (y + hvec (tvec t)) i) ^ 2 = (x 0 - y 0 - t) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
    rw [Fin.sum_univ_four]; simp [hvec, tvec]; ring
  have S : ∑ i, (x i - (y + hvec (tvec t)) i) ^ 2 ≤ 20 * r ^ 2 + 2 * t ^ 2 := by
    rw [e]; have := sq 0; have := sq 1; have := sq 2; have := sq 3
    nlinarith [sq_nonneg (x 0 - y 0 + t)]
  have p : 2 * (1 / r) * (1 / r) ≤ 2 * x 3 * y 3 := by
    have := mul_le_mul x3 y3 r1.le x0.le
    linarith
  unfold coshD
  have h3 : (y + hvec (tvec t)) 3 = y 3 := by simp [hvec]
  rw [h3]
  have q : (∑ i, (x i - (y + hvec (tvec t)) i) ^ 2) / (2 * x 3 * y 3) ≤ (20 * r ^ 2 + 2 * t ^ 2) / (2 * (1 / r) * (1 / r)) := div_le_div₀ (by positivity) S (by positivity) p
  have q' : (20 * r ^ 2 + 2 * t ^ 2) / (2 * (1 / r) * (1 / r)) = 10 * r ^ 4 + r ^ 2 * t ^ 2 := by field_simp; ring
  have : 0 ≤ r ^ 4 * t ^ 2 := by positivity
  nlinarith [sq_nonneg t]

/-- `cosh d` when one point is moved to the boundary. -/
lemma cosh_dil {r : ℝ} (r0 : 0 < r) {x y : Fin 4 → ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (x3 : 1 / r ≤ x 3) (y3 : 1 / r ≤ y 3) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) :
    coshD (δ • x) y ≤ (1 + 10 * r ^ 4) / δ := by
  have n : ∀ {u : Fin 4 → ℝ}, ‖u‖ ≤ r → ∀ i, |u i| ≤ r := fun h i => (norm_le_pi_norm _ i).trans h
  have sq : ∀ i, ((δ • x) i - y i) ^ 2 ≤ 4 * r ^ 2 := fun i => by
    have a := abs_le.1 (n hx i); have b := abs_le.1 (n hy i)
    have c : |δ * x i| ≤ r := by rw [abs_mul, abs_of_pos d0]; nlinarith [n hx i, abs_nonneg (x i)]
    have c := abs_le.1 c
    rw [Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (δ * x i - y i)]
  have r1 : 0 < 1 / r := by positivity
  have x0 : 0 < x 3 := r1.trans_le x3
  have y0 : 0 < y 3 := r1.trans_le y3
  have S : ∑ i, ((δ • x) i - y i) ^ 2 ≤ 20 * r ^ 2 := by
    rw [Fin.sum_univ_four]; have := sq 0; have := sq 1; have := sq 2; have := sq 3
    nlinarith [sq_nonneg r]
  have p : 2 * (1 / r) * (1 / r) * δ ≤ 2 * (δ • x) 3 * y 3 := by
    have := mul_le_mul x3 y3 r1.le x0.le
    rw [Pi.smul_apply, smul_eq_mul]
    nlinarith
  unfold coshD
  have q : (∑ i, ((δ • x) i - y i) ^ 2) / (2 * (δ • x) 3 * y 3) ≤ (20 * r ^ 2) / (2 * (1 / r) * (1 / r) * δ) := div_le_div₀ (by positivity) S (by positivity) p
  have q' : (20 * r ^ 2) / (2 * (1 / r) * (1 / r) * δ) = 10 * r ^ 4 / δ := by field_simp; ring
  have : 1 ≤ 1 / δ := (one_le_div d0).2 d1
  rw [add_div]; linarith

lemma wt_slide (t : ℝ) (h : HTest) : ∫ y, wt (slide (tvec t) h) y = ∫ y, wt h y := by
  rw [← integral_sub_right_eq_self (μ := (volume : Measure (Fin 4 → ℝ))) (wt h) (hvec (tvec t))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [wt]

lemma wt_dil {δ : ℝ} (d0 : 0 < δ) (f : HTest) : ∫ y, wt (dil 0 (Real.log δ) f) y = ∫ y, wt f y := by
  have e : ∀ y, wt (dil 0 (Real.log δ) f) y = δ⁻¹ ^ 4 * wt f (δ⁻¹ • y) := fun y => by
    unfold wt
    rw [dil_val, Real.exp_neg (Real.log δ), Real.exp_log d0, Pi.smul_apply, smul_eq_mul]
    simp only [CharP.cast_eq_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
    have := d0.ne'
    rw [mul_pow, mul_inv]; field_simp
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin 4 → ℝ)) (wt f) δ⁻¹ (hR := by positivity)]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  have := d0.ne'
  field_simp

theorem lower_of {C : HTest → HTest → ℝ} (le : ∀ f h : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ h.1 y) → two f h ≤ C f h) : LowerDecay C := by
  intro f h f0 h0 fn hn
  obtain ⟨r1, p1, s1⟩ := exists_sup f
  obtain ⟨r2, p2, s2⟩ := exists_sup h
  set r := max r1 r2
  have r0 : 0 < r := p1.trans_le (le_max_left _ _)
  have sf := s1.mono p1 (le_max_left r1 r2)
  have sh := s2.mono p2 (le_max_right r1 r2)
  have u := unit_pos
  have pi0 := Real.pi_pos
  set I := (∫ y, wt f y) * ∫ y, wt h y
  have I0 : 0 < I := mul_pos (wt_pos f0 fn) (wt_pos h0 hn)
  set A := 1 + 10 * r ^ 4 + r ^ 2
  have A0 : 0 < A := by positivity
  refine ⟨1 / (4 * Real.pi ^ 2 * A ^ 2 * unit) * I, by positivity, fun t => ?_, fun δ d0 d1 => ?_⟩
  · refine le_trans (le_of_eq ?_) ((two_ge (f := f) (h := slide (tvec t) h) f0 (fun y => by rw [slide_val]; exact h0 _) (B := A * (1 + t ^ 2)) fun x y hx hy => ?_).trans (le _ _ f0 fun y => by rw [slide_val]; exact h0 _))
    · rw [wt_slide]; have : 0 < 1 + t ^ 2 := by positivity
      simp only [I]; field_simp
    · rw [slide_val] at hy
      obtain ⟨a, b⟩ := sf _ hx
      obtain ⟨c, d⟩ := sh _ hy
      have := cosh_le r0 a c b d t
      rwa [sub_add_cancel] at this
  · have f0' : ∀ y, 0 ≤ (dil 0 (Real.log δ) f).1 y := fun y => by rw [dil_val]; exact mul_nonneg (Real.exp_pos _).le (f0 _)
    refine le_trans ?_ ((two_ge (f := dil 0 (Real.log δ) f) (h := h) f0' h0 (B := A / δ) fun x y hx hy => ?_).trans (le _ _ f0' h0))
    · rw [wt_dil d0]; refine le_of_eq ?_; simp only [I]; field_simp
    · rw [dil_val] at hx
      obtain ⟨a, b⟩ := sf _ (right_ne_zero_of_mul hx)
      obtain ⟨c, d⟩ := sh _ hy
      have := cosh_dil r0 a c b d d0 d1
      rw [Real.exp_neg, Real.exp_log d0, smul_smul, mul_inv_cancel₀ d0.ne', one_smul] at this
      refine this.trans (div_le_div_of_nonneg_right ?_ d0.le)
      simp only [A]; nlinarith [sq_nonneg r]

/-! ### No gap -/

/-- A nonnegative test function at positive times. -/
lemma exists_pos : ∃ f : HTest, (∀ y, 0 ≤ f.1 y) ∧ PosT f ∧ ∃ y, f.1 y ≠ 0 := by
  obtain ⟨χ, c0, c1⟩ := exists_chi (r := 1) one_pos
  obtain ⟨r, -, s⟩ := exists_sup χ
  refine ⟨slide (tvec (r + 1)) χ, fun y => by rw [slide_val]; exact (c0 _).1, fun y hy => ?_, fun i => 1 + hvec (tvec (r + 1)) i, ?_⟩
  · have hy' : χ.1 (y - hvec (tvec (r + 1))) ≠ 0 := hy
    have a := (norm_le_pi_norm _ 0).trans (s _ hy').1
    have a := abs_le.1 a
    simp only [Pi.sub_apply, hvec_time, tvec_self] at a
    linarith
  · rw [slide_val]
    have e : (fun i => 1 + hvec (tvec (r + 1)) i) - hvec (tvec (r + 1)) = fun _ => (1 : ℝ) := by ext i; simp
    rw [e, c1 _ (by simp) (by norm_num)]; exact one_ne_zero

theorem gapless_of {C : HTest → HTest → ℝ} (low : LowerDecay C) : Gapless C := by
  intro H K _ _ _ _ v E W k E₁ W₁ T t t0
  have D := T.dyn_one
  obtain ⟨f, f0, fp, fn⟩ := exists_pos
  have rn : ∃ y, (trefl f).1 y ≠ 0 := by
    obtain ⟨y, hy⟩ := fn
    exact ⟨Function.update y 0 (-y 0), by rw [trefl_val]; simpa using hy⟩
  obtain ⟨c, c0, hc, -⟩ := low (trefl f) f (fun y => by rw [trefl_val]; exact f0 _) f0 rn fn
  have val : ∀ s : ℝ, 0 ≤ s → c / (1 + s ^ 2) ^ 2 ≤ ‖E₁ s‖ * ‖k f‖ ^ 2 := fun s s0 => by
    have e : inner ℂ (k f) (E₁ s (k f)) = (C (trefl f) (slide (tvec s) f) : ℂ) := by
      rw [D.euclid s s0 f fp]; exact T.inner_one f _ fp (pos_slide (by simpa using s0) fp)
    have h1 : C (trefl f) (slide (tvec s) f) ≤ ‖inner ℂ (k f) (E₁ s (k f))‖ := by rw [e, Complex.norm_real]; exact le_abs_self _
    refine (hc s).trans (h1.trans ((norm_inner_le_norm _ _).trans ?_))
    have := (E₁ s).le_opNorm (k f)
    nlinarith [norm_nonneg (k f)]
  have le1 : ‖E₁ t‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact D.contr _ (by simpa using t0) x
  refine le_antisymm le1 (le_of_not_gt fun q1 => ?_)
  set q := ‖E₁ t‖
  have pw : ∀ n : ℕ, E₁ ((n * t : ℝ) : ℂ) = E₁ t ^ n := fun n => by
    induction n with
    | zero => simp [D.zero]
    | succ n ih =>
      rw [pow_succ, ← ih, ← D.add _ _ (by rw [Complex.ofReal_re]; positivity) (by simpa using t0)]
      congr 1; push_cast; ring
  have bd : ∀ n : ℕ, c ≤ ‖k f‖ ^ 2 * ((1 + t ^ 2) ^ 2 * (((n : ℝ) + 1) ^ 4 * q ^ n)) := fun n => by
    have h := val (n * t) (by positivity)
    rw [pw] at h
    have h2 : ‖E₁ t ^ n‖ ≤ q ^ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
      · exact norm_pow_le' _ h
    have p : 0 < (1 + ((n : ℝ) * t) ^ 2) ^ 2 := by positivity
    rw [div_le_iff₀ p] at h
    have p2 : (1 + ((n : ℝ) * t) ^ 2) ^ 2 ≤ (1 + t ^ 2) ^ 2 * ((n : ℝ) + 1) ^ 4 := by
      have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
      have : 1 + ((n : ℝ) * t) ^ 2 ≤ (1 + t ^ 2) * ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg t, mul_nonneg n0 (sq_nonneg t)]
      calc _ ≤ ((1 + t ^ 2) * ((n : ℝ) + 1) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = _ := by ring
    have q0 : 0 ≤ q := norm_nonneg _
    calc c ≤ ‖E₁ t ^ n‖ * ‖k f‖ ^ 2 * (1 + ((n : ℝ) * t) ^ 2) ^ 2 := h
      _ ≤ q ^ n * ‖k f‖ ^ 2 * ((1 + t ^ 2) ^ 2 * ((n : ℝ) + 1) ^ 4) := by gcongr
      _ = _ := by ring
  have q0 : 0 ≤ q := norm_nonneg _
  have lim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 4 * q ^ n) atTop (𝓝 0) := by
    have a := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := q) (by rwa [abs_of_nonneg q0])
    have a := a.mul_const 16
    rw [zero_mul] at a
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ a
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : ((n : ℝ) + 1) ^ 4 ≤ (2 * n) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have := mul_le_mul_of_nonneg_right this (pow_nonneg q0 n)
    nlinarith
  have := ge_of_tendsto' ((lim.const_mul ((1 + t ^ 2) ^ 2)).const_mul (‖k f‖ ^ 2)) bd
  rw [mul_zero, mul_zero] at this
  linarith

end RealTime.Wall
