import RealTime.DsMThHv1
import RealTime.DsMThHv2

/-!
# The late-time asymptotics of a heavy field for test functions

For `M² > 9/4` and `ν = ± iμ`, `μ = √(M² - 9/4)`: `tail_bd_hv`, the two leading terms of `⟨Wz f 0, Wz g s⟩` as `s → ∞`, in the coordinates of Minkowski space.
-/

open Set Filter Topology Complex MeasureTheory

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m : ℝ}

/-- The constant. -/
noncomputable def CH (ν : ℂ) : ℂ := Gamma ν * Gamma (3 / 2 - ν) / ((4 * Real.pi ^ (5 / 2 : ℝ) : ℝ) : ℂ)

lemma JH_one {w : ℂ} (hw : w.re = 1) : JH w 1 = 2 ^ w * (Gamma w * Gamma (5 / 2 - w) / Gamma (5 / 2)) := by
  have r5 : (5 / 2 : ℂ).re = 5 / 2 := by rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  have b := (beta_line (p := w) (q := 5 / 2 - w) (by rw [hw]; exact one_pos) (by rw [sub_re, hw, r5]; norm_num)).2
  rw [show w + (5 / 2 - w) = 5 / 2 by ring] at b
  rw [← b, JH, ← integral_add_right_eq_self _ (Real.log 2), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  have e : ((Real.exp (u + Real.log 2) / 2 : ℝ) : ℂ) + 1 = ((1 + Real.exp u : ℝ) : ℂ) := by
    rw [Real.exp_add, Real.exp_log two_pos]; push_cast; ring
  rw [e, ofReal_add u, mul_add, Complex.exp_add, cpow_def_of_ne_zero two_ne_zero w, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, ofReal_log two_pos.le, mul_comm (Complex.log _) w,
    show ((-(((5 : ℝ) / 2)) : ℝ) : ℂ) = -(5 / ((2 : ℝ) : ℂ)) by push_cast; ring]
  ring

/-- The constant in closed form. -/
lemma CH_eq {ν : ℂ} (hν : ν.re = 0) (n0 : ν ≠ 0) : ((C3 * (3 / 4) : ℝ) : ℂ) / ν * JH (1 + ν) 1 = CH ν * 2 ^ (ν - 3 / 2) := by
  have pi0 := Real.pi_pos
  have q0 := Real.sqrt_pos.2 pi0
  have g5 : Gamma (5 / 2) = 3 / 2 * ((√Real.pi / 2 : ℝ) : ℂ) := by rw [← gam32, show (5 / 2 : ℂ) = 3 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num)]
  have p : Real.pi ^ (5 / 2 : ℝ) = Real.pi ^ 2 * √Real.pi := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add pi0, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have t : (2 : ℂ) ^ (1 + ν) = 2 ^ (ν - 3 / 2) * (4 * ((√2 : ℝ) : ℂ)) := by
    have s : ((√2 : ℝ) : ℂ) = 2 ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow two_pos.le]; push_cast; rfl
    rw [s, show (4 : ℂ) = 2 ^ (2 : ℂ) by rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]; norm_num, ← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]; congr 1; ring
  rw [JH_one (by simp [hν]), add_comm 1 ν, Gamma_add_one _ n0, g5, CH, p, add_comm ν 1, t, show 5 / 2 - (1 + ν) = 3 / 2 - ν by ring, C3]
  have q1 : ((√Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 q0.ne'
  have q2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have q3 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 pi0.ne'
  generalize Gamma ν = G1
  generalize Gamma (3 / 2 - ν) = G2
  generalize (2 : ℂ) ^ (ν - 3 / 2) = G3
  push_cast
  field_simp; ring

/-! ### Powers -/

lemma pos_mul_cpowC {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (c : ℂ) : ((a : ℂ) * z) ^ c = (a : ℂ) ^ c * z ^ c := by
  have a0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero a0 hz), log_ofReal_mul ha hz, add_mul, Complex.exp_add, cpow_def_of_ne_zero a0, cpow_def_of_ne_zero hz, ← ofReal_log ha.le]

lemma inv_pow_neg {a : ℝ} (ha : 0 < a) (Δ : ℂ) : ((a⁻¹ : ℝ) : ℂ) ^ (-Δ) = (a : ℂ) ^ Δ := by
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg ha.le]; exact Real.pi_pos.ne), cpow_neg, inv_inv]

/-- The power of the leading coefficient. -/
lemma al_powC {Δ : ℂ} {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) {x y : Fin 4 → ℝ} (hx : 0 < -x 0) (hy : 0 < -y 0) (hq : 0 < qr y) :
    (-(cexp (θ * I) * al x y)) ^ (-Δ) = 2 ^ Δ * (((-x 0 : ℝ) : ℂ) ^ Δ * ((qr y / -y 0 : ℝ) : ℂ) ^ (-Δ)) * cexp (I * (Δ * (Real.pi - θ))) := by
  have a0 : 0 < al x y := div_pos hq (by nlinarith [mul_pos hx hy])
  have e : -(cexp (θ * I) * al x y) = (al x y : ℂ) * cexp (((θ - Real.pi : ℝ) : ℂ) * I) := by
    rw [ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have l : Complex.log (cexp (((θ - Real.pi : ℝ) : ℂ) * I)) = ((θ - Real.pi : ℝ) : ℂ) * I := Complex.log_exp (by simp; linarith) (by simp; linarith [Real.pi_pos])
  have al' : al x y = (2 : ℝ)⁻¹ * ((-x 0)⁻¹ * (qr y / -y 0)) := by
    have := (neg_pos.1 hx).ne; have := (neg_pos.1 hy).ne
    unfold al; field_simp
  have q0 : 0 < qr y / -y 0 := div_pos hq hy
  have q1 : ((qr y / -y 0 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 q0.ne'
  have x1 : (((-x 0)⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [e, pos_mul_cpowC a0 (Complex.exp_ne_zero _), cpow_def_of_ne_zero (Complex.exp_ne_zero _), l]
  congr 1
  · rw [al', ofReal_mul, ofReal_mul, pos_mul_cpowC (by positivity) (mul_ne_zero x1 q1), pos_mul_cpowC (by positivity) q1, inv_pow_neg two_pos, inv_pow_neg hx]; push_cast; rfl
  · congr 1; push_cast; ring

/-! ### The limit inside the strip -/

section
variable {f g : (Fin 4 → ℝ) → ℝ}

/-- A bounded kernel against two test functions. -/
lemma ker_int (hf : Tf f) (hg : Tf g) {k : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ} (mk : Measurable fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => k p.1 p.2) {B : ℝ}
    (hB : ∀ x ∈ tsupport g, ∀ y ∈ tsupport f, ‖k x y‖ ≤ B) : (∀ x, g x ≠ 0 → Integrable fun y => (f y : ℂ) * k x y) ∧ Integrable fun x => (g x : ℂ) * ∫ y, (f y : ℂ) * k x y := by
  have mf : Measurable fun y => (f y : ℂ) := (continuous_ofReal.comp hf.1.continuous).measurable
  have mg : Measurable fun y => (g y : ℂ) := (continuous_ofReal.comp hg.1.continuous).measurable
  have fi : Integrable fun y => ‖f y‖ * B := hf.int.norm.mul_const B
  have b : ∀ x, g x ≠ 0 → ∀ y, ‖(f y : ℂ) * k x y‖ ≤ ‖f y‖ * B := fun x hx y => by
    rw [norm_mul, norm_real]
    by_cases q : f y = 0
    · simp [q]
    exact mul_le_mul_of_nonneg_left (hB x (subset_tsupport _ hx) y (subset_tsupport _ q)) (norm_nonneg _)
  refine ⟨fun x hx => fi.mono' (mf.mul (mk.comp (measurable_const.prodMk measurable_id : Measurable fun y : Fin 4 → ℝ => (x, y)))).aestronglyMeasurable (ae_of_all _ (b x hx)), ?_⟩
  refine (hg.int.norm.mul_const (∫ y, ‖f y‖ * B)).mono' (mg.aestronglyMeasurable.mul (StronglyMeasurable.integral_prod_right (f := fun x y => (f y : ℂ) * k x y) ((mf.comp measurable_snd).mul mk).stronglyMeasurable).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_real]
  by_cases q : g x = 0
  · simp [q]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le fi (ae_of_all _ (b x q))) (norm_nonneg _)

/-- Limits of bounded kernels. -/
lemma ker_lim (hf : Tf f) (hg : Tf g) {k : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ} {l : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ} (mk : ∀ s, Measurable fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => k s p.1 p.2) {B S : ℝ}
    (hB : ∀ s, S ≤ s → ∀ x ∈ tsupport g, ∀ y ∈ tsupport f, ‖k s x y‖ ≤ B) (hl : ∀ x ∈ tsupport g, ∀ y ∈ tsupport f, Tendsto (fun s => k s x y) atTop (𝓝 (l x y))) :
    Tendsto (fun s => ∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * k s x y) atTop (𝓝 (∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * l x y)) := by
  have mf : Measurable fun y => (f y : ℂ) := (continuous_ofReal.comp hf.1.continuous).measurable
  have mg : Measurable fun y => (g y : ℂ) := (continuous_ofReal.comp hg.1.continuous).measurable
  have fi : Integrable fun y => ‖f y‖ * B := hf.int.norm.mul_const B
  have b : ∀ s, S ≤ s → ∀ x, g x ≠ 0 → ∀ y, ‖(f y : ℂ) * k s x y‖ ≤ ‖f y‖ * B := fun s hs x hx y => by
    rw [norm_mul, norm_real]
    by_cases q : f y = 0
    · simp [q]
    exact mul_le_mul_of_nonneg_left (hB s hs x (subset_tsupport _ hx) y (subset_tsupport _ q)) (norm_nonneg _)
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * ∫ y, ‖f y‖ * B) (Eventually.of_forall fun s => ?_) ?_ (hg.int.norm.mul_const _) (ae_of_all _ fun x => ?_)
  · exact mg.aestronglyMeasurable.mul (StronglyMeasurable.integral_prod_right (f := fun x y => (f y : ℂ) * k s x y) ((mf.comp measurable_snd).mul (mk s)).stronglyMeasurable).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop S] with s hs
    refine ae_of_all _ fun x => ?_
    rw [norm_mul, norm_real]
    by_cases q : g x = 0
    · simp [q]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le fi (ae_of_all _ (b s hs x q))) (norm_nonneg _)
  · by_cases q : g x = 0
    · simp [q]
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖ * B) (Eventually.of_forall fun s => ?_) ?_ fi (ae_of_all _ fun y => ?_))
    · exact (mf.mul ((mk s).comp (measurable_const.prodMk measurable_id : Measurable fun y : Fin 4 → ℝ => (x, y)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop S] with s hs using ae_of_all _ (b s hs x q)
    · by_cases q' : f y = 0
      · simp [q']
      exact (hl x (subset_tsupport _ q) y (subset_tsupport _ q')).const_mul _

lemma KH_meas (w : ℂ) (s : ℝ) (z : ℂ) : Measurable fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => KH w s (bz z p.1 p.2) := by
  have mb := bz_meas z
  have mx := (xs_cont s).measurable
  refine (StronglyMeasurable.integral_prod_right (f := fun (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (u : ℝ) => cexp (w * u) * ((xs s u : ℂ) - (Real.exp (-s) : ℂ) * bz z p.1 p.2) ^ ((-(5 / 2) : ℝ) : ℂ)) (Measurable.stronglyMeasurable ?_)).measurable
  have a : Measurable fun q : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ => (xs s q.2 : ℂ) - (Real.exp (-s) : ℂ) * bz z q.1.1 q.1.2 :=
    (measurable_ofReal.comp (mx.comp measurable_snd)).sub ((mb.comp measurable_fst).const_mul _)
  have c : Measurable fun q : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ => cexp (w * q.2) := by fun_prop
  exact c.mul (a.pow_const _)

/-- The limit of each term. -/
noncomputable def LH (f g : (Fin 4 → ℝ) → ℝ) (ν : ℂ) (θ : ℝ) : ℂ := ∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * (((C3 * (3 / 4) : ℝ) : ℂ) / ν * JH (1 + ν) (-(cexp (θ * I) * al x y)))

/-- **The two terms inside the strip.** -/
theorem tail_in_hv (hm : 9 / 4 < m) (hf : Tf f) (cf : InC f) (hg : Tf g) (cg : InC g) {μ : ℝ} (hμ : μ = √(m - 9 / 4)) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) :
    Tendsto (fun s : ℝ => (Real.exp (3 / 2 * s) : ℂ) * inner ℂ (Wz m f 0) (Wz m g (s + θ * I)) - (cexp (I * μ * s) * LH f g (I * μ) θ + cexp (-(I * μ) * s) * LH f g (-(I * μ)) θ)) atTop (𝓝 0) := by
  have km : kap m < 3 / 2 := by rw [kap_hv hm]; norm_num
  obtain ⟨δ, S, d, H⟩ := bz_low hf cf hg cg t0 t1
  have H' : ∀ s, S ≤ s → ∀ x ∈ tsupport g, ∀ y ∈ tsupport f, Low δ ((Real.exp (-s) : ℂ) * bz (s + θ * I) x y) := H
  set K : ℂ → ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ := fun ν s x y => ((C3 * (3 / 4) : ℝ) : ℂ) / ν * KH (1 + ν) s (bz (s + θ * I) x y) with hK
  have mK : ∀ ν s, Measurable fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => K ν s p.1 p.2 := fun ν s => (KH_meas _ _ _).const_mul _
  have bK : ∀ ν : ℂ, ν.re = 0 → ∀ s, S ≤ s → ∀ x ∈ tsupport g, ∀ y ∈ tsupport f, ‖K ν s x y‖ ≤ ‖((C3 * (3 / 4) : ℝ) : ℂ) / ν‖ * (δ ^ (-(5 / 2) : ℝ) * ∫ u, DsM.gL 1 u) := fun ν hν s hs x hx y hy => by
    simp only [hK]
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (KH_le (by simp [hν]) d (H' s hs x hx y hy)) (norm_nonneg _)
  have L : ∀ ν : ℂ, ν.re = 0 → Tendsto (fun s => ∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * K ν s x y) atTop (𝓝 (LH f g ν θ)) := fun ν hν => by
    refine ker_lim hf hg (mK ν) (bK ν hν) fun x hx y hy => ?_
    have a0 := al_pos cf cg hx hy
    refine Tendsto.const_mul _ (KH_lim (by simp [hν]) d ?_ ((eventually_ge_atTop S).mono fun s hs => H' s hs x hx y hy) ?_)
    · right
      rw [neg_im, im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
      exact neg_ne_zero.2 (mul_pos (Real.sin_pos_of_pos_of_lt_pi t0 t1) a0).ne'
    · have t : Tendsto (fun s : ℝ => ((Real.exp (-s) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
        rw [ofReal_zero] at this; exact this
      have l := ((t.mul_const (bl x y : ℂ)).const_add (cexp (θ * I) * al x y)).add (((t.pow 2).mul_const (cexp (-(θ * I)))).mul_const (al y x : ℂ))
      simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at l
      refine l.congr fun s => ?_
      rw [bz_scale (by have := cg.neg hx; intro h; simp [h] at this) (by have := cf.neg hy; intro h; simp [h] at this)]
  have r1 : (I * (μ : ℂ)).re = 0 := by simp
  have r2 : (-(I * (μ : ℂ))).re = 0 := by simp
  have n1 : ∀ s : ℝ, ‖cexp (I * μ * s)‖ = 1 := fun s => by rw [norm_exp, re_mul_ofReal, r1, zero_mul, Real.exp_zero]
  have n2 : ∀ s : ℝ, ‖cexp (-(I * μ) * s)‖ = 1 := fun s => by rw [norm_exp, re_mul_ofReal, r2, zero_mul, Real.exp_zero]
  have T1 := tendsto_iff_norm_sub_tendsto_zero.1 (L _ r1)
  have T2 := tendsto_iff_norm_sub_tendsto_zero.1 (L _ r2)
  have T := T1.add T2
  rw [add_zero] at T
  refine squeeze_zero_norm' ?_ T
  filter_upwards [eventually_ge_atTop S] with s hs
  have E : (Real.exp (3 / 2 * s) : ℂ) * inner ℂ (Wz m f 0) (Wz m g (s + θ * I)) = cexp (I * μ * s) * (∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * K (I * μ) s x y) + cexp (-(I * μ) * s) * ∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * K (-(I * μ)) s x y := by
    obtain ⟨a1, b1⟩ := ker_int hf hg (mK (I * μ) s) (bK _ r1 s hs)
    obtain ⟨a2, b2⟩ := ker_int hf hg (mK (-(I * μ)) s) (bK _ r2 s hs)
    rw [pair_bz km hf cf hg cg (z := s + θ * I) ⟨by simpa using t0, by simpa using t1⟩, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add (b1.const_mul _) (b2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    by_cases q : g x = 0
    · simp [q]
    have e : ∫ y, (Real.exp (3 / 2 * s) : ℂ) * ((f y : ℂ) * FM m (bz (s + θ * I) x y)) = cexp (I * μ * s) * (∫ y, (f y : ℂ) * K (I * μ) s x y) + cexp (-(I * μ) * s) * ∫ y, (f y : ℂ) * K (-(I * μ)) s x y := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((a1 x q).const_mul _) ((a2 x q).const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      by_cases q' : f y = 0
      · simp [q']
      rw [mul_left_comm, FM_split hm d (H' s hs x (subset_tsupport _ q) y (subset_tsupport _ q')) hμ]; simp only [hK]; ring
    rw [integral_const_mul] at e
    rw [mul_left_comm, e]; ring
  rw [E]
  calc _ = ‖cexp (I * μ * s) * ((∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * K (I * μ) s x y) - LH f g (I * μ) θ) + cexp (-(I * μ) * s) * ((∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * K (-(I * μ)) s x y) - LH f g (-(I * μ)) θ)‖ := by congr 1; ring
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, n1, n2, one_mul, one_mul]
end

end RealTime.DsM.Th
