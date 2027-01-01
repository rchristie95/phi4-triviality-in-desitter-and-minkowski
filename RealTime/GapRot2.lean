import RealTime.GapRot

/-!
# Two families of mirrors give rotation invariance, the end of the proof
-/

open MeasureTheory Filter Topology Metric

namespace RealTime.Gap

/-- `k` in the frame of the diagonals. -/
noncomputable def dia (k : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := k ((x + y) / √2) ((x - y) / √2)

section
variable {k : ℝ → ℝ → ℝ} {C : ℝ} (h : Fr k C) {b : ℝ} (h' : Fr (fun x y => dia k x y + b) C) (e1 : ∀ x y, k (-x) y = k x y) (e2 : ∀ x y, k y x = k x y)

include e1 e2 in
lemma M_per (l c θ : ℝ) : M k l c (θ + Real.pi / 2) = M k l c θ := by
  unfold M
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  beta_reduce
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg, e1, e2]

omit h h' e1 e2 in
lemma M_dia (l c φ : ℝ) : M (dia k) l c φ = M k l c (Real.pi / 4 - φ) := by
  unfold M dia
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  beta_reduce
  have r2 : √2 ≠ 0 := by positivity
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have a : Real.cos (Real.pi / 4 - φ) = (Real.cos φ + Real.sin φ) / √2 := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, eq_div_iff r2]; linear_combination (Real.cos φ + Real.sin φ) / 2 * s2
  have b : Real.sin (Real.pi / 4 - φ) = (Real.cos φ - Real.sin φ) / √2 := by
    rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, eq_div_iff r2]; linear_combination (Real.cos φ - Real.sin φ) / 2 * s2
  rw [a, b]
  congr 2 <;> ring

include h in
lemma M_cont {l : ℝ} (l0 : 0 < l) (c : ℝ) : Continuous (M k l c) := by
  unfold M
  have gi : Integrable fun s : ℝ => Real.exp (-l * (s - c) ^ 2) := (integrable_exp_neg_mul_sq l0).comp_sub_right c
  refine continuous_of_dominated (bound := fun s => C * Real.exp (-l * (s - c) ^ 2)) (fun θ => ?_) (fun θ => ae_of_all _ fun s => ?_) (gi.const_mul C) (ae_of_all _ fun s => ?_)
  · exact ((h.cont.comp (f := fun s : ℝ => (Real.exp s * Real.cos θ, Real.exp s * Real.sin θ)) (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (h.bd _ _) (Real.exp_pos _).le
  · exact (h.cont.comp (f := fun θ : ℝ => (Real.exp s * Real.cos θ, Real.exp s * Real.sin θ)) (by fun_prop)).mul continuous_const

include h in
/-- A constant may be added in the frame of the diagonals. -/
lemma M_dia' {l : ℝ} (l0 : 0 < l) (c φ : ℝ) : M (fun x y => dia k x y + b) l c φ = M k l c (Real.pi / 4 - φ) + b * ∫ s : ℝ, Real.exp (-l * (s - c) ^ 2) := by
  have gi : Integrable fun s : ℝ => Real.exp (-l * (s - c) ^ 2) := (integrable_exp_neg_mul_sq l0).comp_sub_right c
  have hi : Integrable fun s : ℝ => dia k (Real.exp s * Real.cos φ) (Real.exp s * Real.sin φ) * Real.exp (-l * (s - c) ^ 2) :=
    gi.bdd_mul (c := C) (h.cont.comp (f := fun s : ℝ => ((Real.exp s * Real.cos φ + Real.exp s * Real.sin φ) / √2, (Real.exp s * Real.cos φ - Real.exp s * Real.sin φ) / √2)) (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun s => h.bd _ _)
  rw [← M_dia, ← integral_const_mul]
  unfold M
  rw [← integral_add hi (gi.const_mul b)]
  exact integral_congr_ae (ae_of_all _ fun s => add_mul _ _ _)

include h h' e1 e2 in
/-- The harmonics of the averages vanish. -/
lemma harm0 {l : ℝ} (l0 : 0 < l) (c : ℝ) {n : ℤ} (hn : n ≠ 0) : ∫ x in (Real.pi / 8)..(Real.pi / 8 + Real.pi / 2), (M k l c x : ℂ) * e4 n x = 0 := by
  have pi0 := Real.pi_pos
  obtain ⟨A, Ad, Ar, K, K0, Ab⟩ := strip h l0 c
  obtain ⟨A', Ad', Ar', K', K0', Ab'⟩ := strip h' l0 c
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b * ∫ s : ℝ, Real.exp (-l * (s - c) ^ 2) := ⟨_, rfl⟩
  set B : ℂ → ℂ := fun ζ => A' ((Real.pi / 4 : ℝ) - ζ) - β with hB
  have inB : ∀ ζ : ℂ, |ζ.re| < Real.pi / 4 → ((Real.pi / 4 : ℝ) : ℂ) - ζ ∈ St := fun ζ hζ => by
    have := abs_lt.1 hζ
    refine ⟨?_, ?_⟩ <;> rw [Complex.sub_re, Complex.ofReal_re] <;> linarith [this.1, this.2]
  have Bd0 : DifferentiableOn ℂ (fun ζ => A' ((Real.pi / 4 : ℝ) - ζ)) {ζ | |ζ.re| < Real.pi / 4} := Ad'.comp ((differentiableOn_const _).sub differentiableOn_id) inB
  have Bd : DifferentiableOn ℂ B {ζ | |ζ.re| < Real.pi / 4} := Bd0.sub (differentiableOn_const _)
  have Br : ∀ θ : ℝ, |θ| < Real.pi / 4 → B θ = M k l c θ := fun θ hθ => by
    have a := abs_lt.1 hθ
    have := Ar' (Real.pi / 4 - θ) (by linarith [a.2]) (by linarith [a.1])
    rw [M_dia' h l0, sub_sub_cancel, ← hβ] at this
    have e : B θ = A' ((Real.pi / 4 - θ : ℝ) : ℂ) - β := by simp only [hB]; push_cast; rfl
    rw [e, this]; push_cast; ring
  have cvs : ∀ a b : ℝ, Convex ℝ {ζ : ℂ | a < ζ.re ∧ ζ.re < b} := fun a b =>
    (convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)
  have ops : ∀ a b : ℝ, IsOpen {ζ : ℂ | a < ζ.re ∧ ζ.re < b} := fun a b => (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have i1 := ident (ops 0 (Real.pi / 4)) (cvs 0 (Real.pi / 4)) (f := A) (g := B) (Ad.mono fun ζ hζ => ⟨hζ.1, by linarith [hζ.2]⟩) (Bd.mono fun ζ hζ => abs_lt.2 ⟨by linarith [hζ.1], hζ.2⟩)
    (a := 0) (b := Real.pi / 4) (by positivity) (fun t t0 t1 => ⟨t0, t1⟩) fun t t0 t1 => by rw [Ar t t0 (by linarith), Br t (abs_lt.2 ⟨by linarith, t1⟩)]
  have i2 := ident (ops (Real.pi / 4) (Real.pi / 2)) (cvs (Real.pi / 4) (Real.pi / 2)) (f := A) (g := fun ζ => B (ζ - (Real.pi / 2 : ℝ))) (Ad.mono fun ζ hζ => ⟨by linarith [hζ.1], hζ.2⟩)
    (Bd.comp (differentiableOn_id.sub (differentiableOn_const _)) fun ζ hζ => by
      change |(ζ - ((Real.pi / 2 : ℝ) : ℂ)).re| < Real.pi / 4
      rw [Complex.sub_re, Complex.ofReal_re]; exact abs_lt.2 ⟨by linarith [hζ.1], by linarith [hζ.2]⟩)
    (a := Real.pi / 4) (b := Real.pi / 2) (by linarith) (fun t t0 t1 => ⟨t0, t1⟩) fun t t0 t1 => by
      have := Br (t - Real.pi / 2) (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [← M_per e1 e2 l c, sub_add_cancel] at this
      rw [Ar t (by linarith) t1, ← this]; push_cast; rfl
  have re8 : ∀ a y : ℝ, ((a : ℂ) + y * Complex.I).re = a ∧ ((a : ℂ) + y * Complex.I).im = y := fun a y => by simp
  have s0 : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sl : ∀ x : ℝ, Real.pi / 8 ≤ x → x ≤ 3 * Real.pi / 8 → Real.sin (Real.pi / 4) ≤ Real.sin (2 * x) := fun x h1 h2 => by
    rcases le_total (2 * x) (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
    · rw [← Real.sin_pi_sub (2 * x)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have bb : ∀ (D : ℂ → ℂ) (Q : ℝ), 0 ≤ Q → Q ≤ K + K' → (∀ ζ ∈ St, ‖D ζ‖ ≤ Q * (Real.exp (2 * |ζ.im|) / Real.sin (2 * ζ.re))) → ∀ x y : ℝ, Real.pi / 8 ≤ x → x ≤ 3 * Real.pi / 8 →
      ‖D (x + y * Complex.I)‖ ≤ (K + K') / Real.sin (Real.pi / 4) * Real.exp (2 * |y|) := fun D Q Q0 Q1 hD x y h1 h2 => by
    have := hD (x + y * Complex.I) ⟨by rw [(re8 x y).1]; linarith, by rw [(re8 x y).1]; linarith⟩
    rw [(re8 x y).1, (re8 x y).2] at this
    refine this.trans ?_
    have e := div_le_div_of_nonneg_left (Real.exp_pos (2 * |y|)).le s0 (sl x h1 h2)
    calc _ ≤ (K + K') * (Real.exp (2 * |y|) / Real.sin (Real.pi / 4)) := mul_le_mul Q1 e (div_nonneg (Real.exp_pos _).le (s0.le.trans (sl x h1 h2))) (by linarith)
      _ = _ := by ring
  have E1 : ∀ y : ℝ, 1 ≤ Real.exp (2 * |y|) := fun y => Real.one_le_exp (by positivity)
  have G := glue Ad Bd (fun y => ?_) (fun y => ?_) (K := (K + K') / Real.sin (Real.pi / 4) + |β|) (by positivity)
    (fun x y h1 h2 => (bb A K K0 (by linarith) Ab x y h1 h2).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg β]) (Real.exp_pos _).le)) (fun x y hx => ?_) hn
  · rw [show Real.pi / 8 + Real.pi / 2 = 5 * Real.pi / 8 by ring]
    have f : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => (M k l c x : ℂ) * e4 n x) volume a b := fun a b =>
      ((Complex.continuous_ofReal.comp (M_cont h l0 c)).mul ((e4_diff n).continuous.comp Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (f (Real.pi / 8) (3 * Real.pi / 8)) (f (3 * Real.pi / 8) (5 * Real.pi / 8))]
    rw [← G]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      beta_reduce
      rw [Ar x (by linarith [hx.1]) (by linarith [hx.2])]
    · have sh := intervalIntegral.integral_comp_add_right (fun x : ℝ => (M k l c x : ℂ) * e4 n x) (Real.pi / 2) (a := -Real.pi / 8) (b := Real.pi / 8)
      rw [show -Real.pi / 8 + Real.pi / 2 = 3 * Real.pi / 8 by ring, show Real.pi / 8 + Real.pi / 2 = 5 * Real.pi / 8 by ring] at sh
      rw [← sh]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      beta_reduce
      rw [Br x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩), M_per e1 e2, Complex.ofReal_add, e4_per]
  · have := i1 (x := ((Real.pi / 8 : ℝ) : ℂ) + y * Complex.I) ⟨by rw [(re8 _ y).1]; positivity, by rw [(re8 _ y).1]; linarith⟩
    push_cast at this; exact this
  · have := i2 (x := ((3 * Real.pi / 8 : ℝ) : ℂ) + y * Complex.I) ⟨by rw [(re8 _ y).1]; linarith, by rw [(re8 _ y).1]; linarith⟩
    beta_reduce at this
    rw [show ((3 * Real.pi / 8 : ℝ) : ℂ) + y * Complex.I - ((Real.pi / 2 : ℝ) : ℂ) = -Real.pi / 8 + y * Complex.I by push_cast; ring] at this
    push_cast at this; exact this
  · have a := abs_le.1 hx
    have := bb A' K' K0' (by linarith) Ab' (Real.pi / 4 - x) (-y) (by linarith [a.2]) (by linarith [a.1])
    rw [abs_neg] at this
    simp only [hB]
    rw [show ((Real.pi / 4 : ℝ) : ℂ) - (x + y * Complex.I) = ((Real.pi / 4 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add this ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (E1 y)

include h h' e1 e2 in
/-- The averages do not depend on the angle. -/
lemma M_const {l : ℝ} (l0 : 0 < l) (c θ θ' : ℝ) : M k l c θ = M k l c θ' := by
  have pi0 := Real.pi_pos
  have : Fact (0 < Real.pi / 2) := ⟨by positivity⟩
  have per : Function.Periodic (fun θ : ℝ => (M k l c θ : ℂ)) (Real.pi / 2) := fun θ => by beta_reduce; rw [M_per e1 e2]
  have ct : Continuous (per.lift : AddCircle (Real.pi / 2) → ℂ) :=
    continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp (M_cont h l0 c))
  let f : C(AddCircle (Real.pi / 2), ℂ) := ⟨per.lift, ct⟩
  have fe : ∀ x : ℝ, f (x : AddCircle (Real.pi / 2)) = M k l c x := fun x => per.lift_coe x
  have z : ∀ n : ℤ, n ≠ 0 → AddCircle.fourierCoeff f n = 0 := fun n hn => by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral f n (Real.pi / 8)]
    refine smul_eq_zero_of_right _ ?_
    rw [← harm0 h h' e1 e2 l0 c hn]
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [fe, AddCircle.fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 1
    unfold e4
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast pi0.ne'
    push_cast; field_simp; ring
  have sm : Summable (AddCircle.fourierCoeff f) := summable_of_ne_finset_zero (s := {0}) fun n hn => z n (by simpa using hn)
  have key : ∀ x : ℝ, (M k l c x : ℂ) = AddCircle.fourierCoeff f 0 := fun x => by
    have a := AddCircle.hasSum_fourier_series_apply_of_summable sm (x : AddCircle (Real.pi / 2))
    have b := hasSum_single (f := fun i => AddCircle.fourierCoeff f i • (AddCircle.fourier i (x : AddCircle (Real.pi / 2)) : ℂ)) 0 fun n hn => by rw [z n hn, zero_smul]
    have := a.unique b
    rw [fe, AddCircle.fourier_zero] at this
    rw [this]; simp
  have := (key θ).trans (key θ').symm
  exact_mod_cast this

include h h' e1 e2 in
/-- **Rotation invariance.** -/
theorem rot_core (r θ : ℝ) (r0 : 0 < r) : k (r * Real.cos θ) (r * Real.sin θ) = k r 0 := by
  set g : ℝ → ℝ := fun s => k (Real.exp s * Real.cos θ) (Real.exp s * Real.sin θ) - k (Real.exp s * Real.cos 0) (Real.exp s * Real.sin 0) with hg
  have c1 : ∀ θ, Continuous fun s : ℝ => k (Real.exp s * Real.cos θ) (Real.exp s * Real.sin θ) := fun θ =>
    h.cont.comp (f := fun s : ℝ => (Real.exp s * Real.cos θ, Real.exp s * Real.sin θ)) (by fun_prop)
  have gc : Continuous g := (c1 θ).sub (c1 0)
  have gb : ∀ s, |g s| ≤ 2 * C := fun s => (abs_sub _ _).trans (by linarith [h.bd (Real.exp s * Real.cos θ) (Real.exp s * Real.sin θ), h.bd (Real.exp s * Real.cos 0) (Real.exp s * Real.sin 0)])
  have z : ∀ n : ℕ, ∫ s, g (Real.log r + s / (n + 1)) * Real.exp (-1 * s ^ 2) = 0 := fun n => by
    have n0 : (0 : ℝ) < n + 1 := by positivity
    have l0 : (0 : ℝ) < (n + 1) ^ 2 := by positivity
    have gi : Integrable fun s : ℝ => Real.exp (-((n : ℝ) + 1) ^ 2 * (s - Real.log r) ^ 2) := by
      have := (integrable_exp_neg_mul_sq l0).comp_sub_right (Real.log r); exact this
    have i : ∀ θ, Integrable fun s : ℝ => k (Real.exp s * Real.cos θ) (Real.exp s * Real.sin θ) * Real.exp (-((n : ℝ) + 1) ^ 2 * (s - Real.log r) ^ 2) := fun θ =>
      gi.bdd_mul (c1 θ).aestronglyMeasurable (ae_of_all _ fun s => h.bd _ _)
    have a : ∫ s, g s * Real.exp (-((n : ℝ) + 1) ^ 2 * (s - Real.log r) ^ 2) = 0 := by
      have := M_const h h' e1 e2 l0 (Real.log r) θ 0
      unfold M at this
      simp only [hg, sub_mul]
      rw [integral_sub (i θ) (i 0), this, sub_self]
    have b := integral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun s => g s * Real.exp (-((n : ℝ) + 1) ^ 2 * (s - Real.log r) ^ 2)) (Real.log r)
    rw [a] at b
    have d := Measure.integral_comp_div (fun s => g (Real.log r + s) * Real.exp (-((n : ℝ) + 1) ^ 2 * (Real.log r + s - Real.log r) ^ 2)) ((n : ℝ) + 1)
    rw [b, smul_zero] at d
    rw [← d]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    beta_reduce
    congr 2
    rw [add_sub_cancel_left]; field_simp
  have gi : Integrable fun s : ℝ => Real.exp (-1 * s ^ 2) := integrable_exp_neg_mul_sq one_pos
  have L : Tendsto (fun n : ℕ => ∫ s, g (Real.log r + s / (n + 1)) * Real.exp (-1 * s ^ 2)) atTop (𝓝 (∫ s : ℝ, g (Real.log r) * Real.exp (-1 * s ^ 2))) := by
    refine tendsto_integral_of_dominated_convergence (fun s => 2 * C * Real.exp (-1 * s ^ 2)) (fun n => ?_) (gi.const_mul _) (fun n => ae_of_all _ fun s => ?_) (ae_of_all _ fun s => ?_)
    · exact ((gc.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (gb _) (Real.exp_pos _).le
    · refine Tendsto.mul_const _ ((gc.tendsto _).comp ?_)
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s
      rw [mul_zero] at this
      have := this.const_add (Real.log r)
      rw [add_zero] at this
      exact this.congr fun n => by rw [mul_one_div]
  have e := tendsto_nhds_unique L (tendsto_const_nhds.congr fun n => (z n).symm)
  rw [integral_const_mul, integral_gaussian, div_one] at e
  have := (mul_eq_zero.1 e).resolve_right (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp only [hg] at this
  rw [Real.exp_log r0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at this
  linarith

end
end RealTime.Gap
