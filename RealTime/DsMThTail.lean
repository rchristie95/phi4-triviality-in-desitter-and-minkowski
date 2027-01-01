import RealTime.DsMThSpeed
import RealTime.DsMThAsym

/-!
# The late-time asymptotics for test functions, inside the strip

`FM_unif`: the bound of the two-point function at late times with an explicit constant.  `tail_in`: for `0 < M² < 9/4` and `0 < θ < π` the limit of `e^{(3/2-ν)s} ⟨Wz f 0, Wz g (s + iθ)⟩` as `s → ∞`, as an
integral in the coordinates of Minkowski space.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m : ℝ}

/-- **The bound at late times**, with its constant. -/
theorem FM_unif {k : ℝ} (hk : kap m ≤ k) (k0 : 0 < k) (k1 : k < 3 / 2) {δ : ℝ} (d : 0 < δ) {b : ℂ} {s : ℝ} (h : ∀ x : ℝ, 0 ≤ x → δ * (1 + x) ≤ ‖(x : ℂ) - (Real.exp (-s) : ℂ) * b‖) :
    ‖FM m b‖ ≤ C3 * (δ ^ (-(3 / 2) : ℝ) * ∫ u, DsM.gL k u) * Real.exp (-((3 / 2 - k) * s)) := by
  have gi := gL_int k0 k1
  have b1 : ∀ u, Real.exp (k * (u + s)) * ‖((Real.cosh (u + s) : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ)‖ ≤ Real.exp (-((3 / 2 - k) * s)) * (δ ^ (-(3 / 2) : ℝ) * DsM.gL k u) := fun u => by
    rw [late_sub d h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_real]
    calc _ = Real.exp (-((3 / 2 - k) * s)) * (Real.exp (k * u) * ‖(xs s u : ℂ) - (Real.exp (-s) : ℂ) * b‖ ^ (-(3 / 2) : ℝ)) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (xs_bd d h k s u) (Real.exp_pos _).le
  have i1 : Integrable fun t : ℝ => Real.exp (-((3 / 2 - k) * s)) * (δ ^ (-(3 / 2) : ℝ) * DsM.gL k (t - s)) := ((gi.comp_sub_right s).const_mul _).const_mul _
  have i2 : Integrable fun t : ℝ => Real.exp (-((3 / 2 - k) * s)) * (δ ^ (-(3 / 2) : ℝ) * DsM.gL k (-t - s)) := by
    have := i1.comp_neg; exact this
  have b2 : ∀ t : ℝ, ‖(cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ)‖ ≤
      (Real.exp (-((3 / 2 - k) * s)) * (δ ^ (-(3 / 2) : ℝ) * DsM.gL k (t - s)) + Real.exp (-((3 / 2 - k) * s)) * (δ ^ (-(3 / 2) : ℝ) * DsM.gL k (-t - s))) / 2 := fun t => by
    have c1 := b1 (t - s)
    have c2 := b1 (-t - s)
    rw [sub_add_cancel] at c1 c2
    rw [Real.cosh_neg] at c2
    have q := (cM_le m t).trans (show Real.cosh (kap m * t) ≤ Real.cosh (k * t) by
      rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg (kap_nonneg m), abs_of_pos k0]; exact mul_le_mul_of_nonneg_right hk (abs_nonneg t))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have n := norm_nonneg (((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ))
    have q' := mul_le_mul_of_nonneg_right q n
    rw [Real.cosh_eq (k * t)] at q'
    rw [show k * -t = -(k * t) by ring] at c2
    linarith
  have := norm_integral_le_of_norm_le ((i1.add i2).div_const 2) (ae_of_all _ b2)
  rw [integral_div] at this
  simp only [Pi.add_apply] at this
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_sub_right_eq_self (DsM.gL k) s,
    show ∫ t : ℝ, DsM.gL k (-t - s) = ∫ u, DsM.gL k u by rw [← integral_sub_right_eq_self (DsM.gL k) s, ← integral_neg_eq_self (fun t => DsM.gL k (t - s))]] at this
  unfold FM Ia
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg C3_pos.le]
  calc _ ≤ C3 * _ := mul_le_mul_of_nonneg_left this C3_pos.le
    _ = _ := by ring

/-- The distance to the half-line, from the imaginary part. -/
lemma low_im {i M : ℝ} (i0 : 0 < i) (M0 : 0 < M) {β : ℂ} (h1 : i ≤ β.im) (h2 : ‖β‖ ≤ M) (x : ℝ) (hx : 0 ≤ x) : i / (1 + M + i) * (1 + x) ≤ ‖(x : ℂ) - β‖ := by
  have a : i ≤ ‖(x : ℂ) - β‖ := by
    have b := Complex.abs_im_le_norm ((x : ℂ) - β)
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at b
    exact h1.trans ((le_abs_self _).trans b)
  have b : x - M ≤ ‖(x : ℂ) - β‖ := by
    have := norm_sub_norm_le (x : ℂ) β
    rw [Complex.norm_real, Real.norm_of_nonneg hx] at this; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 1 + M), mul_le_mul_of_nonneg_left b i0.le]

/-! ### The products in the coordinates of Minkowski space -/

/-- The Lorentz square. -/
def qr (y : Fin 4 → ℝ) : ℝ := y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2

/-- The product of the point of `y` and the point of `x` moved by the complex time `z`. -/
noncomputable def bz (z : ℂ) (x y : Fin 4 → ℝ) : ℂ := 1 + Qc (fun i => cx y i - sc z x i) / (2 * (y 0 : ℂ) * sc z x 0)

lemma bz_eq (z : ℂ) (x y : Fin 4 → ℝ) : conj (Bb (sc z x) (cx y)) = bz z x y := by
  unfold Bb bz Qc
  simp only [map_add, map_one, map_div₀, map_sub, map_pow, map_mul, map_ofNat, Complex.conj_conj]
  simp [cx]

/-- The leading coefficient. -/
noncomputable def al (x y : Fin 4 → ℝ) : ℝ := qr y / (2 * (x 0 * y 0))

/-- The coefficient of the next order. -/
noncomputable def bl (x y : Fin 4 → ℝ) : ℝ := 1 - (x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3) / (x 0 * y 0)

lemma bz_scale {x y : Fin 4 → ℝ} (hx : x 0 ≠ 0) (hy : y 0 ≠ 0) (s θ : ℝ) :
    (Real.exp (-s) : ℂ) * bz (s + θ * I) x y = cexp (θ * I) * al x y + (Real.exp (-s) : ℝ) * bl x y + (Real.exp (-s) : ℝ) ^ 2 * cexp (-(θ * I)) * al y x := by
  have hx' : (x 0 : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  have hy' : (y 0 : ℂ) ≠ 0 := ofReal_ne_zero.2 hy
  have w0 : cexp (-(s + θ * I)) ≠ 0 := Complex.exp_ne_zero _
  set w := cexp (-(s + θ * I)) with hw
  have e1 : ((Real.exp (-s) : ℝ) : ℂ) * w⁻¹ = cexp (θ * I) := by rw [hw, ← Complex.exp_neg, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : w = ((Real.exp (-s) : ℝ) : ℂ) * cexp (-(θ * I)) := by rw [hw, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have q : bz (s + θ * I) x y = w⁻¹ * al x y + bl x y + w * al y x := by
    unfold bz Qc sc al bl qr cx
    rw [← hw]; push_cast; field_simp; ring
  rw [q]
  linear_combination (al x y : ℂ) * e1 + ((Real.exp (-s) : ℝ) : ℂ) * (al y x : ℂ) * e2

lemma qr_pos {y : Fin 4 → ℝ} (h : ‖sp y‖ < -y 0) : 0 < qr y := by
  have e : ‖sp y‖ ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by rw [sp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [e] at this
  unfold qr; nlinarith

lemma al_pos {f g : (Fin 4 → ℝ) → ℝ} (cf : InC f) (cg : InC g) {x y : Fin 4 → ℝ} (hx : x ∈ tsupport g) (hy : y ∈ tsupport f) : 0 < al x y := by
  have a := cg.neg hx
  have b := cf.neg hy
  exact div_pos (qr_pos (cf y hy)) (by nlinarith [mul_pos a b])

/-- **Uniform bounds on the supports.** -/
lemma al_unif {f g : (Fin 4 → ℝ) → ℝ} (hf : Tf f) (cf : InC f) (hg : Tf g) (cg : InC g) : ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ x ∈ tsupport g, ∀ y ∈ tsupport f, a ≤ al x y ∧ |al x y| ≤ M ∧ |bl x y| ≤ M ∧ |al y x| ≤ M := by
  set S : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := tsupport g ×ˢ tsupport f with hS
  have cS : IsCompact S := hg.2.isCompact.prod hf.2.isCompact
  have n : ∀ z ∈ S, z.1 0 ≠ 0 ∧ z.2 0 ≠ 0 := fun z hz => ⟨by have := cg.neg hz.1; intro h; simp [h] at this, by have := cf.neg hz.2; intro h; simp [h] at this⟩
  have c1 : ContinuousOn (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => al z.1 z.2) S := by
    unfold al qr
    exact (by fun_prop : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => z.2 0 ^ 2 - z.2 1 ^ 2 - z.2 2 ^ 2 - z.2 3 ^ 2).continuousOn.div₀ (by fun_prop : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => 2 * (z.1 0 * z.2 0)).continuousOn
      fun z hz => mul_ne_zero two_ne_zero (mul_ne_zero (n z hz).1 (n z hz).2)
  have c2 : ContinuousOn (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => bl z.1 z.2) S := by
    unfold bl
    exact continuousOn_const.sub ((by fun_prop : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => z.1 0 * z.2 0 - z.1 1 * z.2 1 - z.1 2 * z.2 2 - z.1 3 * z.2 3).continuousOn.div₀ (by fun_prop : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => z.1 0 * z.2 0).continuousOn
      fun z hz => mul_ne_zero (n z hz).1 (n z hz).2)
  have c3 : ContinuousOn (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => al z.2 z.1) S := by
    unfold al qr
    exact (by fun_prop : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => z.1 0 ^ 2 - z.1 1 ^ 2 - z.1 2 ^ 2 - z.1 3 ^ 2).continuousOn.div₀ (by fun_prop : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => 2 * (z.2 0 * z.1 0)).continuousOn
      fun z hz => mul_ne_zero two_ne_zero (mul_ne_zero (n z hz).2 (n z hz).1)
  obtain ⟨M1, h1⟩ := cS.exists_bound_of_continuousOn c1
  obtain ⟨M2, h2⟩ := cS.exists_bound_of_continuousOn c2
  obtain ⟨M3, h3⟩ := cS.exists_bound_of_continuousOn c3
  obtain ⟨a, a0, ha⟩ : ∃ a > 0, ∀ z ∈ S, a ≤ al z.1 z.2 := by
    rcases S.eq_empty_or_nonempty with k | k
    · exact ⟨1, one_pos, fun z hz => by rw [k] at hz; exact hz.elim⟩
    · obtain ⟨z0, hz0, hm⟩ := cS.exists_isMinOn k c1
      exact ⟨_, al_pos cf cg hz0.1 hz0.2, fun z hz => hm hz⟩
  refine ⟨a, |M1| + |M2| + |M3| + 1, a0, by positivity, fun x hx y hy => ?_⟩
  have z : (x, y) ∈ S := ⟨hx, hy⟩
  have k0 : a ≤ al x y := ha (x, y) z
  have k1 : |al x y| ≤ M1 := h1 (x, y) z
  have k2 : |bl x y| ≤ M2 := h2 (x, y) z
  have k3 : |al y x| ≤ M3 := h3 (x, y) z
  clear h1 h2 h3 ha c1 c2 c3 n z
  clear_value S
  have l1 := le_abs_self M1; have l2 := le_abs_self M2; have l3 := le_abs_self M3
  have p1 := abs_nonneg M1; have p2 := abs_nonneg M2; have p3 := abs_nonneg M3
  generalize al x y = A at *
  generalize bl x y = B at *
  generalize al y x = D at *
  exact ⟨k0, by linarith, by linarith, by linarith⟩

/-- **The distance to the cut at late times**, uniformly on the supports. -/
lemma bz_low {f g : (Fin 4 → ℝ) → ℝ} (hf : Tf f) (cf : InC f) (hg : Tf g) (cg : InC g) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) :
    ∃ δ S : ℝ, 0 < δ ∧ ∀ s, S ≤ s → ∀ x ∈ tsupport g, ∀ y ∈ tsupport f, ∀ u : ℝ, 0 ≤ u → δ * (1 + u) ≤ ‖(u : ℂ) - (Real.exp (-s) : ℂ) * bz (s + θ * I) x y‖ := by
  obtain ⟨a, M, a0, M0, H⟩ := al_unif hf cf hg cg
  have sn := Real.sin_pos_of_pos_of_lt_pi t0 t1
  set i := Real.sin θ * (a / 2) with hi
  have i0 : 0 < i := by positivity
  have d : 0 < i / (1 + 3 * M + i) := by positivity
  refine ⟨i / (1 + 3 * M + i), max 0 (-Real.log (a / (2 * M)) / 2), d, fun s hs x hx y hy => ?_⟩
  refine low_im i0 (by positivity) ?_ ?_
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := H x hx y hy
    have s0 : 0 ≤ s := (le_max_left _ _).trans hs
    have e1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e0 := Real.exp_pos (-s)
    rw [bz_scale (by have := cg.neg hx; intro h; simp [h] at this) (by have := cf.neg hy; intro h; simp [h] at this)]
  · have s1 := (le_max_right _ _).trans hs
    have e2 : Real.exp (-s) ^ 2 * M ≤ a / 2 := by
      have : Real.exp (-s) ^ 2 ≤ a / (2 * M) := by
        rw [← Real.exp_log (by positivity : 0 < a / (2 * M)), ← Real.exp_natCast_mul]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
      calc _ ≤ a / (2 * M) * M := mul_le_mul_of_nonneg_right this M0.le
        _ = _ := by field_simp
    have im : (cexp (θ * I) * al x y + (Real.exp (-s) : ℝ) * bl x y + (Real.exp (-s) : ℝ) ^ 2 * cexp (-(θ * I)) * al y x).im = Real.sin θ * (al x y - Real.exp (-s) ^ 2 * al y x) := by
      rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, ← ofReal_pow]
      simp only [add_im, im_mul_ofReal, im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, ofReal_im]; ring
    rw [im, hi]
    refine mul_le_mul_of_nonneg_left ?_ sn.le
    have := (le_abs_self (al y x)).trans h4
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (Real.exp (-s)))]
  · have n1 : ‖cexp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have n2 : ‖cexp (-(θ * I))‖ = 1 := by rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, n1, n2, norm_pow, norm_real, norm_real, norm_real, norm_real, Real.norm_of_nonneg e0.le, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have e2 : Real.exp (-s) ^ 2 ≤ 1 := pow_le_one₀ e0.le e1
    have p1 := abs_nonneg (bl x y); have p2 := abs_nonneg (al y x)
    nlinarith [mul_le_mul e1 h3 p1 zero_le_one, mul_le_mul e2 h4 p2 zero_le_one]

/-- **The uniform bound of the two-point function at late times.** -/
lemma bz_unif {f g : (Fin 4 → ℝ) → ℝ} (hf : Tf f) (cf : InC f) (hg : Tf g) (cg : InC g) {k : ℝ} (hk : kap m ≤ k) (k0 : 0 < k) (k1 : k < 3 / 2) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) :
    ∃ C S : ℝ, 0 ≤ C ∧ ∀ s, S ≤ s → ∀ x ∈ tsupport g, ∀ y ∈ tsupport f, ‖FM m (bz (s + θ * I) x y)‖ ≤ C * Real.exp (-((3 / 2 - k) * s)) := by
  obtain ⟨δ, S, d, H⟩ := bz_low hf cf hg cg t0 t1
  have G0 : 0 ≤ ∫ u, DsM.gL k u := integral_nonneg fun u => by change (0 : ℝ) ≤ DsM.gL k u; unfold DsM.gL; positivity
  exact ⟨C3 * (δ ^ (-(3 / 2) : ℝ) * ∫ u, DsM.gL k u), S, by have := C3_pos; positivity, fun s hs x hx y hy => FM_unif hk k0 k1 d (H s hs x hx y hy)⟩

/-! ### The limit inside the strip -/

lemma vec_zero' (m : ℝ) (g : (Fin 4 → ℝ) → ℝ) : vec cone (Fz m g) 0 = wM m g 0 := vec_zero m g

/-- The inner products inside the strip, in the coordinates of Minkowski space. -/
theorem pair_bz (km : kap m < 3 / 2) {f g : (Fin 4 → ℝ) → ℝ} (hf : Tf f) (cf : InC f) (hg : Tf g) (cg : InC g) {z : ℂ} (hz : z ∈ strip' Real.pi) :
    inner ℂ (Wz m f 0) (Wz m g z) = ∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * FM m (bz z x y) := by
  have nf : ∀ y ∈ tsupport f, y 0 ≠ 0 := fun y hy h => by have := cf.neg hy; simp [h] at this
  have i0 : (0 : ℂ) ∈ strip Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  rw [Submodule.coe_inner, Wz_val km hg cg (strip'_sub _ hz), Wz_val km hf cf i0, vec_eq km hg cg hz, vec_zero]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  by_cases k : g x = 0
  · simp [k]
  have tb := sc_tb hz (cg x (subset_tsupport _ k))
  have e1 : inner ℂ (wM m f 0) (kM m (sc z x)) = ∫ y, conj ((f y : ℂ) * FM m (Bb (sc z x) (cx y))) := by rw [← inner_conj_symm, wM_kM km hf nf tb, ← integral_conj]
  have e2 : ∀ y, conj ((f y : ℂ) * FM m (Bb (sc z x) (cx y))) = (f y : ℂ) * FM m (bz z x y) := fun y => ?_
  · rw [e1]; simp only [e2]
  by_cases k' : f y = 0
  · simp [k']
  rw [map_mul, conj_ofReal, FM_conj m (Bb_cutr tb (nf y (subset_tsupport _ k'))), bz_eq]

lemma bz_meas (z : ℂ) : Measurable fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => bz z p.1 p.2 := by unfold bz Qc sc cx; fun_prop

/-- **The limit inside the strip.** -/
theorem tail_in (h0 : 0 < m) (h1 : m < 9 / 4) {f g : (Fin 4 → ℝ) → ℝ} (hf : Tf f) (cf : InC f) (hg : Tf g) (cg : InC g) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) :
    Tendsto (fun s : ℝ => (Real.exp ((3 / 2 - kap m) * s) : ℂ) * inner ℂ (Wz m f 0) (Wz m g (s + θ * I))) atTop
      (𝓝 (∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * (((C3 * cJ (kap m) : ℝ) : ℂ) * (-(cexp (θ * I) * al x y)) ^ ((-(3 / 2 - kap m) : ℝ) : ℂ)))) := by
  have km := kap_lt h0
  have k0 : 0 < kap m := Real.sqrt_pos.2 (by linarith)
  obtain ⟨C, S, C0, B⟩ := bz_unif (m := m) hf cf hg cg le_rfl k0 km t0 t1
  have B' : ∀ s, S ≤ s → ∀ x, g x ≠ 0 → ∀ y, ‖(f y : ℂ) * ((Real.exp ((3 / 2 - kap m) * s) : ℂ) * FM m (bz (s + θ * I) x y))‖ ≤ ‖f y‖ * C := fun s hs x hx y => by
    rw [norm_mul, norm_real]
    by_cases k : f y = 0
    · simp [k]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp ((3 / 2 - kap m) * s) * (C * Real.exp (-((3 / 2 - kap m) * s))) := mul_le_mul_of_nonneg_left (B s hs x (subset_tsupport _ hx) y (subset_tsupport _ k)) (Real.exp_pos _).le
      _ = C * (Real.exp ((3 / 2 - kap m) * s) * Real.exp (-((3 / 2 - kap m) * s))) := by ring
      _ = C := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have mf : Measurable fun y => (f y : ℂ) := (continuous_ofReal.comp hf.1.continuous).measurable
  have mg : Measurable fun y => (g y : ℂ) := (continuous_ofReal.comp hg.1.continuous).measurable
  have mF : ∀ z, Measurable fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => FM m (bz z p.1 p.2) := fun z => (FM_meas m).comp (bz_meas z)
  have fi : Integrable fun y => ‖f y‖ * C := hf.int.norm.mul_const C
  have e : ∀ s : ℝ, (Real.exp ((3 / 2 - kap m) * s) : ℂ) * inner ℂ (Wz m f 0) (Wz m g (s + θ * I)) = ∫ x, (g x : ℂ) * ∫ y, (f y : ℂ) * ((Real.exp ((3 / 2 - kap m) * s) : ℂ) * FM m (bz (s + θ * I) x y)) := fun s => by
    rw [pair_bz km hf cf hg cg (z := s + θ * I) ⟨by simpa using t0, by simpa using t1⟩, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [mul_left_comm, ← integral_const_mul]; congr 1
    exact integral_congr_ae (ae_of_all _ fun y => mul_left_comm _ _ _)
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * ∫ y, ‖f y‖ * C) (Eventually.of_forall fun s => ?_) ?_ (hg.int.norm.mul_const _) (ae_of_all _ fun x => ?_)
  · refine mg.aestronglyMeasurable.mul (StronglyMeasurable.integral_prod_right (f := fun x y => (f y : ℂ) * ((Real.exp ((3 / 2 - kap m) * s) : ℂ) * FM m (bz (s + θ * I) x y))) ?_).aestronglyMeasurable
    exact ((mf.comp measurable_snd).mul ((mF _).const_mul _)).stronglyMeasurable
  · filter_upwards [eventually_ge_atTop S] with s hs
    refine ae_of_all _ fun x => ?_
    rw [norm_mul, norm_real]
    by_cases k : g x = 0
    · simp [k]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le fi (ae_of_all _ (B' s hs x k))) (norm_nonneg _)
  · by_cases k : g x = 0
    · simp [k]
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖ * C) (Eventually.of_forall fun s => ?_) ?_ fi (ae_of_all _ fun y => ?_))
    · exact (mf.mul (((mF _).comp (measurable_const.prodMk measurable_id : Measurable fun y : Fin 4 → ℝ => (x, y))).const_mul _)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop S] with s hs using ae_of_all _ (B' s hs x k)
    · by_cases k' : f y = 0
      · simp [k']
      have hx := subset_tsupport _ k
      have hy := subset_tsupport _ k'
      have a0 := al_pos cf cg hx hy
      refine Tendsto.const_mul _ (FM_late h0 h1 ?_ ?_)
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

end RealTime.DsM.Th
