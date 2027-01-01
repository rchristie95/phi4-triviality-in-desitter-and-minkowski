import RealTime.WickFlat
import DSTriviality.BridgeLorentz

/-!
# Locality for supports that are not compact

`im_zero`: if `x - y` is spacelike for all points with `h(x) ≠ 0` and `g(y) ≠ 0`, then `⟨φ(h)Ω, φ(g)Ω⟩` is real.  The supports need not be compact, and their closures may touch the light cones of each other, as for two opposite
wedges.  The proof uses only the two-point function: its imaginary part is the integral of a kernel that concentrates at the light cone, where the product `h(x) g(y)` vanishes of second order.
-/

open Filter Topology MeasureTheory FlatTriviality LineDeriv
open scoped SchwartzMap

namespace RealTime.Wick

open DSTriviality.Mink

/-- A Schwartz function that vanishes on a ray that starts at the distance `δ` is small of order `δ²`. -/
lemma ray_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : 𝓢(E, ℝ)) (v : E) (hv : ‖v‖ ≤ 1) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (y : E) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → (∀ s, δ ≤ s → g (y + s • v) = 0) → |g y| ≤ C * ((1 + ‖y‖) ^ N)⁻¹ * δ ^ 2 := by
  set g1 : 𝓢(E, ℝ) := ∂_{v} g with h1
  set g2 : 𝓢(E, ℝ) := ∂_{v} g1 with h2
  set A := 2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g2 with hA
  have A0 : 0 ≤ A := mul_nonneg (by positivity) (apply_nonneg _ _)
  have b : ∀ x, (1 + ‖x‖) ^ N * |g2 x| ≤ A := fun x => by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl g2 x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  refine ⟨2 ^ N * A, by positivity, fun y δ d0 d1 z => ?_⟩
  have y0 : 0 < (1 + ‖y‖) ^ N := by positivity
  set B := 2 ^ N * A * ((1 + ‖y‖) ^ N)⁻¹ with hB
  have B0 : 0 ≤ B := by positivity
  have dg : ∀ (f : 𝓢(E, ℝ)) s, HasDerivAt (fun s : ℝ => f (y + s • v)) ((∂_{v} f : 𝓢(E, ℝ)) (y + s • v)) s := fun f s => by
    have l : HasDerivAt (fun s : ℝ => y + s • v) v s := by simpa using ((hasDerivAt_id s).smul_const v).const_add y
    have := (f.differentiable.differentiableAt (x := y + s • v)).hasFDerivAt.comp_hasDerivAt s l
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; exact this
  have b2 : ∀ s ∈ Set.Icc 0 δ, ‖g2 (y + s • v)‖ ≤ B := fun s hs => by
    have n : ‖s • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]; nlinarith [norm_nonneg v, hs.1, hs.2]
    have e : 1 + ‖y‖ ≤ 2 * (1 + ‖y + s • v‖) := by
      have := norm_sub_le (y + s • v) (s • v)
      rw [add_sub_cancel_right] at this
      linarith [norm_nonneg (y + s • v)]
    rw [Real.norm_eq_abs, hB, ← div_eq_mul_inv, le_div_iff₀ y0]
    calc _ ≤ |g2 (y + s • v)| * (2 * (1 + ‖y + s • v‖)) ^ N := by gcongr
      _ = 2 ^ N * ((1 + ‖y + s • v‖) ^ N * |g2 (y + s • v)|) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact b _
  have zδ : g1 (y + δ • v) = 0 := by
    have := (dg g δ).hasDerivWithinAt (s := Set.Ici δ)
    have c : HasDerivWithinAt (fun s : ℝ => g (y + s • v)) 0 (Set.Ici δ) δ := (hasDerivWithinAt_const δ (Set.Ici δ) (0 : ℝ)).congr (fun s hs => z s hs) (z δ le_rfl)
    exact (uniqueDiffOn_Ici δ δ (by simp)).eq_deriv _ this c
  have s1 : ∀ s ∈ Set.Icc 0 δ, ‖g1 (y + s • v)‖ ≤ B * δ := fun s hs => by
    have := (convex_Icc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => g1 (y + s • v)) (fun s _ => (dg g1 s).hasDerivWithinAt) b2 (Set.right_mem_Icc.2 d0) hs
    rw [zδ, sub_zero, Real.norm_of_nonpos (by linarith [hs.2] : s - δ ≤ 0)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) B0)
  have := (convex_Icc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => g (y + s • v)) (fun s _ => (dg g s).hasDerivWithinAt) s1 (Set.right_mem_Icc.2 d0) (Set.left_mem_Icc.2 d0)
  rw [z δ le_rfl, sub_zero, zero_smul, add_zero, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg d0] at this
  calc _ ≤ B * δ * δ := this
    _ = _ := by ring

/-- The weight `(1 + |y|)⁻⁵`. -/
noncomputable def jw (y : Fin 4 → ℝ) : ℝ := ((1 + ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 4))‖) ^ 5)⁻¹

lemma jw_int : Integrable jw := by
  have a : Integrable (fun x : EuclideanSpace ℝ (Fin 4) => (1 + ‖x‖) ^ (-(5 : ℝ))) := integrable_one_add_norm (by simp; norm_num)
  have b := ((PiLp.volume_preserving_toLp (Fin 4)).integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding).2 a
  refine b.congr (ae_of_all _ fun y => ?_)
  simp only [Function.comp_apply, jw]
  rw [Real.rpow_neg (by positivity)]; norm_cast

lemma at_int (h : Schw) : Integrable (at' h) :=
  ((PiLp.volume_preserving_toLp (Fin 4)).integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding).2 h.integrable

/-- The imaginary part of the kernel. -/
lemma ker_im (ε t r : ℝ) : (1 / (((ε : ℂ) + Complex.I * (t : ℂ)) ^ 2 + (r : ℂ) ^ 2)).im = -(2 * ε * t) / ((r ^ 2 - t ^ 2 + ε ^ 2) ^ 2 + (2 * ε * t) ^ 2) := by
  have e : ((ε : ℂ) + Complex.I * (t : ℂ)) ^ 2 + (r : ℂ) ^ 2 = ((r ^ 2 - t ^ 2 + ε ^ 2 : ℝ) : ℂ) + ((2 * ε * t : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination (t : ℂ) ^ 2 * Complex.I_sq
  rw [e, one_div, Complex.inv_im, Complex.normSq_add_mul_I]
  congr 1
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring

/-- The product `h(x) g(y)` is small near the light cone. -/
lemma cone_small {h g : Schw} (s : Separated h g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Fin 4 → ℝ, ∀ ε : ℝ, 0 < ε →
    |at' h x * at' g y * (1 / (((ε : ℂ) + Complex.I * ((x 0 - y 0 : ℝ) : ℂ)) ^ 2 + (‖spatial x - spatial y‖ : ℂ) ^ 2)).im| ≤ |at' h x| * (C * jw y) := by
  have n1 : ∀ σ : ℝ, |σ| = 1 → ‖(σ • axis 0 : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := fun σ hσ => by rw [norm_smul, Real.norm_eq_abs, hσ, axis]; simp
  obtain ⟨C1, c1, H1⟩ := ray_small g ((1 : ℝ) • axis 0) (n1 1 (by simp)) 5
  obtain ⟨C2, c2, H2⟩ := ray_small g ((-1 : ℝ) • axis 0) (n1 (-1) (by simp)) 5
  obtain ⟨C3, c3, H3⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |at' g y| ≤ C * jw y := by
    refine ⟨2 ^ 5 * (Finset.Iic (5, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g, mul_nonneg (by positivity) (apply_nonneg _ _), fun y => ?_⟩
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0)) (k := 5) (n := 0) le_rfl le_rfl g (WithLp.toLp 2 y)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    rw [jw, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]; exact this
  refine ⟨C1 + C2 + C3, by positivity, fun x y ε ε0 => ?_⟩
  have j0 : 0 < jw y := by unfold jw; positivity
  by_cases hx : at' h x = 0
  · rw [hx]; simp
  by_cases gy : at' g y = 0
  · rw [gy]; simp only [mul_zero, zero_mul, abs_zero]; positivity
  rw [mul_assoc, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [ker_im]
  set t := x 0 - y 0 with ht
  set r := ‖spatial x - spatial y‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  have lq : ∀ y' : Fin 4 → ℝ, (∀ i : Fin 3, y' i.succ = y i.succ) → lorentzSq (x - y') = (x 0 - y' 0) ^ 2 - r ^ 2 := fun y' e => by
    have h1 := e 0; have h2 := e 1; have h3 := e 2
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl] at h1 h2 h3
    rw [hr, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [lorentzSq, spatial, h1, h2, h3]; ring
  have sp : t ^ 2 < r ^ 2 := by
    have := s x y hx gy
    rw [lq y fun _ => rfl] at this; linarith
  have tr : |t| < r := abs_lt_of_sq_lt_sq sp r0
  set δ := r - |t| with hδ
  have δ0 : 0 < δ := sub_pos.2 tr
  have t0 := abs_nonneg t
  have k1 : |-(2 * ε * t) / ((r ^ 2 - t ^ 2 + ε ^ 2) ^ 2 + (2 * ε * t) ^ 2)| ≤ 1 / (2 * δ ^ 2) := by
    have p : 0 < r ^ 2 - t ^ 2 := by linarith
    have q : δ ^ 2 ≤ r ^ 2 - t ^ 2 := by rw [← sq_abs t, hδ]; nlinarith
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < (r ^ 2 - t ^ 2 + ε ^ 2) ^ 2 + (2 * ε * t) ^ 2), div_le_div_iff₀ (by positivity) (by positivity)]
    have w : 2 * ((r ^ 2 - t ^ 2 + ε ^ 2) * |2 * ε * t|) ≤ (r ^ 2 - t ^ 2 + ε ^ 2) ^ 2 + (2 * ε * t) ^ 2 := by
      rw [← sq_abs (2 * ε * t)]; nlinarith [sq_nonneg (r ^ 2 - t ^ 2 + ε ^ 2 - |2 * ε * t|)]
    have w' : δ ^ 2 * |2 * ε * t| ≤ (r ^ 2 - t ^ 2 + ε ^ 2) * |2 * ε * t| := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε]) (abs_nonneg _)
    linarith
  rw [abs_mul]
  have fin : ∀ A : ℝ, |at' g y| ≤ A * δ ^ 2 → A ≤ (C1 + C2 + C3) * jw y → |at' g y| * |-(2 * ε * t) / ((r ^ 2 - t ^ 2 + ε ^ 2) ^ 2 + (2 * ε * t) ^ 2)| ≤ (C1 + C2 + C3) * jw y := fun A hA hA' => by
    have A0 : 0 ≤ A := by
      by_contra k
      push Not at k
      have := (abs_nonneg _).trans hA
      nlinarith [sq_pos_of_pos δ0]
    calc _ ≤ A * δ ^ 2 * (1 / (2 * δ ^ 2)) := mul_le_mul hA k1 (abs_nonneg _) (by positivity)
      _ = A / 2 := by field_simp
      _ ≤ _ := by linarith
  rcases le_or_gt δ 1 with d1 | d1
  · -- move `y` in time until it is lightlike to `x`
    have mv : ∀ σ : ℝ, |σ| = 1 → |t| = -(σ * t) → ∀ u, δ ≤ u → g (WithLp.toLp 2 y + u • σ • axis 0) = 0 := fun σ hσ hσt u hu => by
      by_contra k
      set y' : Fin 4 → ℝ := y + u • σ • Pi.single 0 1 with hy'
      have e : WithLp.toLp 2 y + u • σ • axis 0 = (WithLp.toLp 2 y' : EuclideanSpace ℝ (Fin 4)) := by
        ext i; simp [hy', axis, Pi.single_apply]
      rw [e] at k
      have := s x y' hx k
      rw [lq y' fun i => by simp [hy']] at this
      have a : x 0 - y' 0 = t - u * σ := by simp [hy', ht]; ring
      have σ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
      have b : (t - u * σ) ^ 2 = (|t| + u) ^ 2 := by
        rw [add_sq, sq_abs, hσt]; linear_combination u ^ 2 * σ2
      rw [a, b] at this
      have : r ≤ |t| + u := by linarith
      nlinarith
    rcases le_total 0 t with ht0 | ht0
    · refine fin _ (H2 (WithLp.toLp 2 y) δ δ0.le d1 (mv (-1) (by simp) (by rw [abs_of_nonneg ht0]; ring))) ?_
      exact mul_le_mul_of_nonneg_right (by linarith) j0.le
    · refine fin _ (H1 (WithLp.toLp 2 y) δ δ0.le d1 (mv 1 (by simp) (by rw [abs_of_nonpos ht0]; ring))) ?_
      exact mul_le_mul_of_nonneg_right (by linarith) j0.le
  · refine fin (C3 * jw y) ((H3 y).trans ?_) (mul_le_mul_of_nonneg_right (by linarith) j0.le)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ d1.le)

/-- The integrand of the two-point function. -/
noncomputable def tpf (h g : Schw) (ε : ℝ) (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℂ := ((at' h z.1 * at' g z.2 : ℝ) : ℂ) *
    (1 / (((ε : ℂ) + Complex.I * ((z.1 0 - z.2 0 : ℝ) : ℂ)) ^ 2 + (‖spatial z.1 - spatial z.2‖ : ℂ) ^ 2))

lemma tpf_im (h g : Schw) (ε : ℝ) (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : (tpf h g ε z).im =
    at' h z.1 * at' g z.2 * (1 / (((ε : ℂ) + Complex.I * ((z.1 0 - z.2 0 : ℝ) : ℂ)) ^ 2 + (‖spatial z.1 - spatial z.2‖ : ℂ) ^ 2)).im := by
  rw [tpf, Complex.im_ofReal_mul]

lemma at_cont (h : Schw) : Continuous (at' h) := h.continuous.comp (PiLp.continuous_toLp 2 _)

lemma spatial_cont : Continuous spatial := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact continuous_apply 3

lemma den_cont {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) (ε : ℝ) :
    Continuous fun z => ((ε : ℂ) + Complex.I * (a z : ℂ)) ^ 2 + (b z : ℂ) ^ 2 := by fun_prop

lemma tpf_meas (h g : Schw) (ε : ℝ) : Measurable fun z => (tpf h g ε z).im := by
  have m1 : Measurable fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ((at' h z.1 * at' g z.2 : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp (((at_cont h).comp continuous_fst).mul ((at_cont g).comp continuous_snd))).measurable
  have c1 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ‖spatial z.1 - spatial z.2‖ := ((spatial_cont.comp continuous_fst).sub (spatial_cont.comp continuous_snd)).norm
  have c2 : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => z.1 0 - z.2 0 := ((continuous_apply 0).comp continuous_fst).sub ((continuous_apply 0).comp continuous_snd)
  have m2 : Measurable fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ((ε : ℂ) + Complex.I * ((z.1 0 - z.2 0 : ℝ) : ℂ)) ^ 2 + (‖spatial z.1 - spatial z.2‖ : ℂ) ^ 2 := (den_cont c2 c1 ε).measurable
  have m3 : Measurable fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => 1 / (((ε : ℂ) + Complex.I * ((z.1 0 - z.2 0 : ℝ) : ℂ)) ^ 2 + (‖spatial z.1 - spatial z.2‖ : ℂ) ^ 2) := m2.const_div 1
  have m4 : Measurable fun z => tpf h g ε z := m1.mul m3
  exact Complex.measurable_im.comp m4

lemma ker_lim (c t r : ℝ) (p : 0 < r ^ 2 - t ^ 2) : Tendsto (fun ε : ℝ => c * (-(2 * ε * t) / ((r ^ 2 - t ^ 2 + ε ^ 2) ^ 2 + (2 * ε * t) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
  have c : ContinuousAt (fun ε : ℝ => c * (-(2 * ε * t) / ((r ^ 2 - t ^ 2 + ε ^ 2) ^ 2 + (2 * ε * t) ^ 2))) 0 := by
    have a1 : Continuous fun ε : ℝ => -(2 * ε * t) := by fun_prop
    have a2 : Continuous fun ε : ℝ => (r ^ 2 - t ^ 2 + ε ^ 2) ^ 2 + (2 * ε * t) ^ 2 := by fun_prop
    refine continuousAt_const.mul (a1.continuousAt.div a2.continuousAt ?_)
    have : 0 < (r ^ 2 - t ^ 2 + 0 ^ 2) ^ 2 + (2 * 0 * t) ^ 2 := by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero, zero_mul]; positivity
    exact this.ne'
  have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using this

lemma tpf_lim {h g : Schw} (s : Separated h g) : Tendsto (fun ε => ∫ z, (tpf h g ε z).im) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, C0, hC⟩ := cone_small s
  have J : Tendsto (fun ε => ∫ z, (tpf h g ε z).im) (𝓝[>] 0) (𝓝 (∫ _z : (Fin 4 → ℝ) × (Fin 4 → ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |at' h z.1| * (C * jw z.2)) (Eventually.of_forall fun ε => (tpf_meas h g ε).aestronglyMeasurable) ?_
      ((at_int h).abs.mul_prod (jw_int.const_mul C)) (ae_of_all _ fun z => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε ε0
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, tpf_im]; exact hC z.1 z.2 ε ε0
    · simp only [tpf_im]
      by_cases hx : at' h z.1 = 0
      · simp [hx]
      by_cases gy : at' g z.2 = 0
      · simp [gy]
      have sp := s z.1 z.2 hx gy
      have sp' : 0 < ‖spatial z.1 - spatial z.2‖ ^ 2 - (z.1 0 - z.2 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp only [lorentzSq, Pi.sub_apply] at sp
        simp [spatial]; linarith
      simp only [ker_im]
      exact ker_lim _ _ _ sp'
  rwa [integral_zero] at J

/-- **At spacelike separation the two-point function is real**, without any condition on the supports. -/
theorem im_zero {h g : Schw} (s : Separated h g) : (inner ℂ (wv h) (wv g)).im = 0 := by
  have J' : Tendsto (fun ε => |cubeInt⁻¹| * |∫ z, (tpf h g ε z).im|) (𝓝[>] 0) (𝓝 0) := by simpa using (tpf_lim s).abs.const_mul |cubeInt⁻¹|
  have K : Tendsto (fun ε => ((cubeInt : ℂ)⁻¹ * ∫ z, tpf h g ε z).im) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun ε => ?_) J'
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases i : Integrable (tpf h g ε)
    · have e : ∫ z, (tpf h g ε z).im = (∫ z, tpf h g ε z).im := integral_im (𝕜 := ℂ) i
      rw [e]
    · rw [integral_undef i, Complex.zero_im, abs_zero]; exact abs_nonneg _
  have T : Tendsto (fun ε => (cubeInt : ℂ)⁻¹ * ∫ z, tpf h g ε z) (𝓝[>] 0) (𝓝 (inner ℂ (wv h) (wv g))) := one_particle.two_point h g
  exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp T) K

/-- The relation `Spacelike` of the earlier files is a special case. -/
lemma _root_.FlatTriviality.Spacelike.separated {h g : Schw} (s : Spacelike h g) : Separated h g := fun x y hx gy =>
  s.2.2 x y (subset_tsupport _ hx) (subset_tsupport _ gy)

end RealTime.Wick
