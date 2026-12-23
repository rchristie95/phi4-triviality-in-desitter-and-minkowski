module

public import DSTriviality.ProfLim
public import DSTriviality.Kern
public import DSTriviality.SlideBound

/-!
# Block covariances at scales where `θ` varies slowly

`BB S M k = ∑ S(y - y' + M k)` over pairs of points of the cube `[0, M)⁴`.  Divided by `θ(1/M) M⁶` it converges to the free kernel averaged over unit
cubes (`box_lim`), when `θ(κ/M)/θ(1/M) → 1` for every `κ > 0`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal

namespace DSTriviality.Flat

open Current Hankel

/-- Sums over pairs of points of two blocks of side `M`. -/
noncomputable def BB (S : Z4 → ℝ) (M : ℕ) (k : Z4) : ℝ := ∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, S (y - z + (M : ℤ) • k)

lemma cos_shift (M : ℕ) (p : Fin 4 → ℝ) (c : ℝ) :
    ∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, Real.cos (dt p (y - z) + c) = (∏ j, ‖Eg M (p j)‖ ^ 2) * Real.cos c := by
  rw [Eg_prod, sum_mul]
  have z : ∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, Real.sin (dt p (y - z)) = 0 := by
    have : ∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, Real.sin (dt p (y - z)) = -∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, Real.sin (dt p (y - z)) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [dt_sub, dt_sub, ← Real.sin_neg]; congr 1; ring
    linarith
  simp only [Real.cos_add, sum_sub_distrib, sum_mul]
  simp only [← sum_mul]
  rw [z, zero_mul, sub_zero]

lemma dt_add_smul (p : Fin 4 → ℝ) (y k : Z4) (M : ℕ) : dt p (y + (M : ℤ) • k) = dt p y + M * ∑ j, p j * k j := by
  unfold dt
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

section one
variable {S : Z4 → ℝ} (h : Fld S)
include h

lemma FhC_int (g : (Fin 4 → ℝ) → ℝ) (hg : Continuous g) (C : ℝ) (b : ∀ p, |g p| ≤ C) : Integrable (fun p => Fh S p * g p) tor4 := by
  have bdF : ∀ p, |Fh S p| ≤ ∑' x, S x := fun p => by
    refine (norm_tsum_le_tsum_norm (h.bd fun x => Real.abs_cos_le_one _).norm).trans (Summable.tsum_le_tsum (fun x => ?_) (h.bd fun x => Real.abs_cos_le_one _).norm h.sum)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.nonneg x)]
    exact mul_le_of_le_one_right (h.nonneg x) (Real.abs_cos_le_one _)
  refine Integrable.of_bound ((Fh_cont h).mul hg).aestronglyMeasurable ((∑' x, S x) * C) (ae_of_all _ fun p => ?_)
  rw [norm_mul]; exact mul_le_mul (bdF p) (b p) (norm_nonneg _) (tsum_nonneg h.nonneg)

/-- The block covariance in momentum space. -/
lemma BB_four (M : ℕ) (k : Z4) : (2 * Real.pi) ^ 4 * BB S M k = ∫ p, Fh S p * ((∏ j, ‖Eg M (p j)‖ ^ 2) * Real.cos (M * ∑ j, p j * k j)) ∂tor4 := by
  have I : ∀ u : Z4, Integrable (fun p : Fin 4 → ℝ => Fh S p * Real.cos (dt p u)) tor4 := fun u => FhC_int h _ (by unfold dt; fun_prop) 1 fun p => Real.abs_cos_le_one _
  have e : ∀ p : Fin 4 → ℝ, Fh S p * ((∏ j, ‖Eg M (p j)‖ ^ 2) * Real.cos (M * ∑ j, p j * k j)) = ∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, Fh S p * Real.cos (dt p (y - z + (M : ℤ) • k)) := fun p => by
    rw [← cos_shift, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by rw [dt_add_smul]
  simp only [e]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => I _]
  unfold BB
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun z _ => I _, mul_sum]
  exact sum_congr rfl fun z _ => (inversion h _).symm

/-- The integrand after the change of variables. -/
noncomputable def JJ (S : Z4 → ℝ) (M : ℕ) (k : Z4) (q : Fin 4 → ℝ) : ℝ :=
  (Set.univ.pi fun _ => Set.Ioc (-(Real.pi * M)) (Real.pi * M)).indicator
    (fun q => ((M : ℝ)⁻¹ ^ 2 / Th S (M : ℝ)⁻¹ * Fh S fun i => (M : ℝ)⁻¹ * q i) * (∏ j, (‖Eg M ((M : ℝ)⁻¹ * q j)‖ / M) ^ 2) * Real.cos (∑ j, q j * k j)) q

lemma BB_scale {M : ℕ} (hM : 1 ≤ M) (t0 : 0 < Th S (M : ℝ)⁻¹) (k : Z4) :
    BB S M k / (Th S (M : ℝ)⁻¹ * M ^ 6) = ((2 * Real.pi) ^ 4)⁻¹ * ∫ q, JJ S M k q := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have pi0 := Real.pi_pos
  set G : (Fin 4 → ℝ) → ℝ := fun p => Fh S p * ((∏ j, ‖Eg M (p j)‖ ^ 2) * Real.cos (M * ∑ j, p j * k j)) with hG
  set B : Set (Fin 4 → ℝ) := Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi with hB
  have mB : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have e : (tor4 : Measure (Fin 4 → ℝ)) = volume.restrict B := by rw [volume_pi, Measure.restrict_pi_pi]
  have a := BB_four h M k
  rw [e, ← integral_indicator mB] at a
  have b := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Fin 4 → ℝ)) (B.indicator G) M0.le
  rw [Module.finrank_fin_fun, smul_eq_mul, ← a] at b
  have c : ∀ q, B.indicator G ((M : ℝ)⁻¹ • q) = (Th S (M : ℝ)⁻¹ * M ^ 10) * JJ S M k q := fun q => by
    have mem : (M : ℝ)⁻¹ • q ∈ B ↔ q ∈ (Set.univ.pi fun _ => Set.Ioc (-(Real.pi * M)) (Real.pi * M) : Set (Fin 4 → ℝ)) := by
      simp only [hB, Set.mem_univ_pi, Set.mem_Ioc, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
      refine forall_congr' fun j => ?_
      rw [lt_div_iff₀ M0, div_le_iff₀ M0, neg_mul]
    unfold JJ
    by_cases hq : (M : ℝ)⁻¹ • q ∈ B
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (mem.1 hq)]
      have e1 : (M : ℝ)⁻¹ • q = fun i => (M : ℝ)⁻¹ * q i := rfl
      have e2 : (M : ℝ) * ∑ j, (M : ℝ)⁻¹ * q j * k j = ∑ j, q j * k j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by field_simp
      simp only [hG]
      rw [e1, e2, prod_congr rfl fun j _ => div_pow ‖Eg M ((M : ℝ)⁻¹ * q j)‖ (M : ℝ) 2, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
      generalize (Fh S fun i => (M : ℝ)⁻¹ * q i) = f
      generalize ∏ j, ‖Eg M ((M : ℝ)⁻¹ * q j)‖ ^ 2 = g
      generalize Th S (M : ℝ)⁻¹ = t at t0
      field_simp
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem fun k => hq (mem.2 k), mul_zero]
  simp only [c] at b
  rw [integral_const_mul] at b
  have p4 : (2 * Real.pi) ^ 4 ≠ 0 := by positivity
  rw [div_eq_iff (by positivity)]
  have m4 : (M : ℝ) ^ 4 ≠ 0 := by positivity
  refine mul_left_cancel₀ (mul_ne_zero m4 p4) ?_
  rw [mul_assoc, ← b]
  field_simp

end one

/-- The sum of phases. -/
lemma Eg_geom (M : ℕ) (t : ℝ) : Eg M t * (Complex.exp ((t : ℂ) * Complex.I) - 1) = Complex.exp (((M * t : ℝ) : ℂ) * Complex.I) - 1 := by
  have r : Ico (0 : ℤ) M = (range M).map Nat.castEmbedding := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · intro h; exact ⟨n.toNat, by omega, by simp [h.1]⟩
    · rintro ⟨m, hm, rfl⟩; omega
  have e : Eg M t = ∑ n ∈ range M, Complex.exp ((t : ℂ) * Complex.I) ^ n := by
    unfold Eg
    rw [r, sum_map]
    refine sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_natCast_mul, Nat.castEmbedding_apply]
    congr 1; push_cast; ring
  rw [e, geom_sum_mul, ← Complex.exp_natCast_mul]
  congr 2; push_cast; ring

lemma nexp (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]

lemma Eg_ub {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : |t| ≤ Real.pi * M) : (‖Eg M ((M : ℝ)⁻¹ * t)‖ / M) ^ 2 ≤ ub t := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have pi0 := Real.pi_pos
  set s := (M : ℝ)⁻¹ * t with hs
  have as : |s| = |t| / M := by rw [hs, abs_mul, abs_of_pos (inv_pos.2 M0), inv_mul_eq_div]
  have s1 : |s| ≤ Real.pi := by rw [as, div_le_iff₀ M0]; exact ht
  set a := ‖Eg M s‖ / M with ha
  have a0 : 0 ≤ a := by positivity
  have a1 : a ≤ 1 := div_le_one_of_le₀ (Eg_le M s) M0.le
  have k : a * |t| ≤ Real.pi := by
    have g := congrArg norm (Eg_geom M s)
    rw [norm_mul, nexp, nexp] at g
    have g1 : 2 / Real.pi * |s / 2| ≤ |Real.sin (s / 2)| := Real.mul_abs_le_abs_sin (by rw [abs_div, abs_two]; linarith)
    have g2 := Real.abs_sin_le_one (M * s / 2)
    have g3 : ‖Eg M s‖ * (2 * (2 / Real.pi * |s / 2|)) ≤ 2 := by
      calc _ ≤ ‖Eg M s‖ * (2 * |Real.sin (s / 2)|) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ ≤ 2 := by rw [g]; linarith
    rw [abs_div, abs_two, as] at g3
    have : a * |t| = Real.pi / 2 * (‖Eg M s‖ * (2 * (2 / Real.pi * (|t| / M / 2)))) := by rw [ha]; field_simp
    rw [this]; nlinarith
  unfold ub
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have k2 : (a * |t|) ^ 2 ≤ 10 := (pow_le_pow_left₀ (by positivity) k 2).trans (by nlinarith [Real.pi_lt_d2])
  rw [mul_pow, sq_abs] at k2
  nlinarith [pow_le_one₀ (n := 2) a0 a1]

lemma Eg_tend {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n => ‖Eg (M n) ((M n : ℝ)⁻¹ * t)‖ / M n) atTop (𝓝 ‖Fe t‖) := by
  have a : Tendsto (fun n => ((M n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hM)
  have d : Tendsto (fun x : ℝ => x⁻¹ * Real.sin (x * (t / 2))) (𝓝[≠] 0) (𝓝 (t / 2)) := by
    have h1 : HasDerivAt (fun x : ℝ => Real.sin (x * (t / 2))) (t / 2) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (t / 2)).sin
      simpa using this
    have := h1.tendsto_slope_zero
    simpa using this
  have a' : Tendsto (fun n => ((M n : ℝ))⁻¹) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨a, by
    filter_upwards [hM.eventually_ge_atTop 1] with n hn
    exact inv_ne_zero (by exact_mod_cast (by omega : M n ≠ 0))⟩
  have L := (d.comp a').abs.const_mul 2
  have t2 : 2 * |t / 2| = |t| := by rw [abs_div, abs_two]; ring
  rw [t2] at L
  have F := (tendsto_const_nhds (x := ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖)).div L (abs_ne_zero.2 ht)
  rw [Fe_eq ht, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine F.congr' ?_
  filter_upwards [hM.eventually_ge_atTop 1, L.eventually_const_lt (half_lt_self (abs_pos.2 ht))] with n hn hL
  have M0 : (0 : ℝ) < M n := by exact_mod_cast hn
  have g := congrArg norm (Eg_geom (M n) ((M n : ℝ)⁻¹ * t))
  rw [mul_inv_cancel_left₀ M0.ne', norm_mul, nexp ((M n : ℝ)⁻¹ * t)] at g
  simp only [Pi.div_apply, Function.comp_apply, abs_mul, inv_inv, abs_of_pos M0] at hL ⊢
  rw [← g, mul_div_assoc]
  have p := (half_pos (abs_pos.2 ht)).trans hL
  have p2 : 0 < |Real.sin ((M n : ℝ)⁻¹ * (t / 2))| := by
    by_contra k
    have := le_antisymm (not_lt.1 k) (abs_nonneg _)
    rw [this] at p; simp at p
  rw [mul_div_assoc ((M n : ℝ)⁻¹)]
  generalize |Real.sin ((M n : ℝ)⁻¹ * (t / 2))| = s at p2
  generalize ‖Eg (M n) ((M n : ℝ)⁻¹ * t)‖ = e
  field_simp

/-- The uniform bound on the profile. -/
lemma ph_dom {S : Z4 → ℝ} (h : Fld S) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 < Th S a) (q : Fin 4 → ℝ) (hq : q ≠ 0) :
    ∃ b, (∀ j, |q j| ≤ b) ∧ a ^ 2 / Th S a * (Fh S fun i => a * q i) ≤ Real.pi ^ 2 / 4 * (1 + 1 / b ^ 2) ∨ ∃ j, Real.pi < a * |q j| := by
  by_cases big : ∃ j, Real.pi < a * |q j|
  · exact ⟨0, Or.inr big⟩
  have big : ∀ j, a * |q j| ≤ Real.pi := fun j => not_lt.1 (not_exists.1 big j)
  have pi0 := Real.pi_pos
  have pi1 := Real.pi_gt_three
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |q i|) univ_nonempty
  set b := |q i| with hb
  have b0 : 0 < b := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hq
    exact (abs_pos.2 hj).trans_le (hi j (mem_univ _))
  refine ⟨b, Or.inl ⟨fun j => hi j (mem_univ _), ?_⟩⟩
  have w0 : 0 ≤ a ^ 2 / Th S a := by positivity
  have ax : (Fh S fun i => a * q i) ≤ Fh S ![a * b, 0, 0, 0] :=
    (Fh_axis h _ i).trans (Fh_ax h (show Real.cos (a * q i) = Real.cos (a * b) by rw [← Real.cos_abs (a * q i), abs_mul, abs_of_pos a0])).le
  have key : ∀ c : ℝ, 0 < c → c ≤ 1 → a ^ 2 / Th S a * Fh S ![a * c, 0, 0, 0] ≤ Real.pi ^ 2 / 4 * (1 / c ^ 2) := fun c c0 c1 => by
    have ac : a * c ≤ a := mul_le_of_le_one_right a0.le c1
    have m := Th_mono h (mul_pos a0 c0).le ac (by linarith)
    have q := Real.cos_le_one_sub_mul_cos_sq (x := a * c) (by rw [abs_of_pos (by positivity)]; linarith)
    have F0 := Fh_nonneg h ![a * c, 0, 0, 0]
    have l : 2 * (2 / Real.pi ^ 2 * (a * c) ^ 2) * Fh S ![a * c, 0, 0, 0] ≤ Th S a := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ F0) m
      linarith
    generalize Fh S ![a * c, 0, 0, 0] = f at *
    generalize Th S a = t at *
    rw [div_mul_eq_mul_div, div_le_iff₀ t0]
    calc a ^ 2 * f = Real.pi ^ 2 / 4 * (1 / c ^ 2) * (2 * (2 / Real.pi ^ 2 * (a * c) ^ 2) * f) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left l (by positivity)
  refine (mul_le_mul_of_nonneg_left ax w0).trans ?_
  have pp : 0 ≤ Real.pi ^ 2 / 4 := by positivity
  rcases le_total b 1 with h1 | h1
  · exact (key b b0 h1).trans (mul_le_mul_of_nonneg_left (by linarith) pp)
  · have := key 1 one_pos le_rfl
    have an : Fh S ![a * b, 0, 0, 0] ≤ Fh S ![a * 1, 0, 0, 0] := Fh_anti h _ _ fun j => by
      refine Fin.cases ?_ (fun j => le_rfl) j
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by change 0 ≤ a * 1; linarith) (big i) (mul_le_mul_of_nonneg_left h1 a0.le)
    refine (mul_le_mul_of_nonneg_left an w0).trans (this.trans (mul_le_mul_of_nonneg_left ?_ pp))
    have : 0 ≤ 1 / b ^ 2 := by positivity
    linarith

/-- **Block covariances.** -/
theorem box_lim {S : ℕ → Z4 → ℝ} (hS : ∀ n, Fld (S n)) {M : ℕ → ℕ} (M1 : ∀ n, 1 ≤ M n) (hM : Tendsto M atTop atTop) (t0 : ∀ n, 0 < Th (S n) (M n : ℝ)⁻¹)
    (tk : ∀ k : ℝ, 0 < k → Tendsto (fun n => Th (S n) ((M n : ℝ)⁻¹ * k) / Th (S n) (M n : ℝ)⁻¹) atTop (𝓝 1))
    (te : Tendsto (fun n => (M n : ℝ)⁻¹ ^ 2 / Th (S n) (M n : ℝ)⁻¹ * Fh (S n) ![Real.pi / 2, 0, 0, 0]) atTop (𝓝 0)) (k : Z4) :
    Tendsto (fun n => BB (S n) (M n) k / (Th (S n) (M n : ℝ)⁻¹ * M n ^ 6)) atTop (𝓝 (IK fun j => k j)) := by
  have M0 : ∀ n, (0 : ℝ) < M n := fun n => by exact_mod_cast M1 n
  have a : Tendsto (fun n => ((M n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hM)
  have a0 : ∀ n, 0 < (M n : ℝ)⁻¹ := fun n => inv_pos.2 (M0 n)
  have a1 : ∀ n, (M n : ℝ)⁻¹ ≤ 1 := fun n => inv_le_one_of_one_le₀ (by exact_mod_cast M1 n)
  simp only [BB_scale (hS _) (M1 _) (t0 _)]
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun q => Real.pi ^ 2 / 4 * pb q) (fun n => ?_) (pb_int.const_mul _) (fun n => ?_) ?_)
  · have c1 := Fh_cont (hS n)
    have c2 := Eg_cont (M n)
    refine AEStronglyMeasurable.indicator ?_ (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
    have c3 : Continuous fun q : Fin 4 → ℝ => Fh (S n) fun i => (M n : ℝ)⁻¹ * q i := c1.comp (by fun_prop)
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · filter_upwards [ae_ne] with q hq
    unfold JJ
    by_cases hb : q ∈ (Set.univ.pi fun _ => Set.Ioc (-(Real.pi * M n)) (Real.pi * M n) : Set (Fin 4 → ℝ))
    · rw [Set.indicator_of_mem hb]
      have bd : ∀ j, |q j| ≤ Real.pi * M n := fun j => by have := hb j (Set.mem_univ j); exact abs_le.2 ⟨this.1.le, this.2⟩
      obtain ⟨b, h | ⟨j, hj⟩⟩ := ph_dom (hS n) (a0 n) (a1 n) (t0 n) q fun k => hq 0 (congrFun k 0)
      · have P : 0 ≤ ∏ j, (‖Eg (M n) ((M n : ℝ)⁻¹ * q j)‖ / M n) ^ 2 := prod_nonneg fun _ _ => by positivity
        have f0 : 0 ≤ (M n : ℝ)⁻¹ ^ 2 / Th (S n) (M n : ℝ)⁻¹ * Fh (S n) fun i => (M n : ℝ)⁻¹ * q i := mul_nonneg (by have := t0 n; positivity) (Fh_nonneg (hS n) _)
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg P, abs_of_nonneg f0]
        refine (mul_le_of_le_one_right (mul_nonneg f0 P) (Real.abs_cos_le_one _)).trans ((mul_le_mul_of_nonneg_right h.2 P).trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (dom_le hq h.1 (fun j => by positivity) fun j => Eg_ub (M1 n) (bd j)) (by positivity)
      · exfalso
        have := bd j
        rw [inv_mul_eq_div, lt_div_iff₀ (M0 n)] at hj
        linarith
    · rw [Set.indicator_of_notMem hb, norm_zero]; exact mul_nonneg (by positivity) (pb_nonneg q)
  · filter_upwards [ae_ne] with q hq
    have p := prof_lim hS a0 a t0 tk te (p := q) fun k => hq 0 (congrFun k 0)
    have e := tendsto_finsetProd univ fun j _ => (Eg_tend hM (hq j)).pow 2
    refine ((p.mul e).mul_const (Real.cos (∑ j, q j * k j))).congr' ?_
    have ev : ∀ᶠ n in atTop, ∀ j, |q j| < Real.pi * M n := eventually_all.2 fun j =>
      ((tendsto_natCast_atTop_atTop.comp hM).const_mul_atTop Real.pi_pos).eventually_gt_atTop _
    filter_upwards [ev] with n hn
    unfold JJ
    rw [Set.indicator_of_mem fun j _ => ⟨(abs_lt.1 (hn j)).1, (abs_lt.1 (hn j)).2.le⟩]
    rfl

end DSTriviality.Flat
