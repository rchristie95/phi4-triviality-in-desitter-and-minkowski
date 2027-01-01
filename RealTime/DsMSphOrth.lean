import RealTime.DsMLocal
import DSTriviality.CurvCont
import DSTriviality.CurvSphere

/-!
# The one-particle space from the half-sphere

`sphere_orthM`: the vectors of the points of the upper half-sphere are total (identity theorem, as in `DSTriviality.CurvEuclid`).  `kdec`: matrix elements of a one-parameter group of isometries
tend to zero, which gives the uniqueness of the vacuum.
-/

open MeasureTheory Filter Topology DSTriviality.Mink FlatTriviality
open scoped RealInnerProductSpace ComplexConjugate ContDiff Matrix

namespace RealTime.DsM

variable {m : ℝ}

/-- The point of the half-sphere with the Minkowski coordinates `e^{ia} y`, for `y₀ > 0` and `y₀² - y₁² - y₂² - y₃² = 1`, is `(sin a, -y₁, -y₂, -y₃, -cos a)/y₀`. -/
theorem sphere_orthM (km : kap m < 3 / 2) {ψ : Ks m} (h : ∀ (a : ℝ) (y : Fin 4 → ℝ), 0 < a → a < Real.pi → 0 < y 0 → y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 = 1 → inner ℂ ψ (kv m fun i => Complex.exp (Complex.I * a) * y i) = 0) :
    ψ = 0 := by
  have pi0 := Real.pi_pos
  -- all points `i r y`
  have A : ∀ y : Fin 4 → ℝ, 0 < y 0 → y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < y 0 ^ 2 → inner ℂ ψ (kv m fun i => Complex.I * y i) = 0 := fun y y0 hy => by
    set r : ℝ := √(y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) with hr
    have r0 : 0 < r := Real.sqrt_pos.2 (by linarith)
    have r2 : r ^ 2 = y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 := Real.sq_sqrt (by linarith)
    set u : Fin 4 → ℝ := fun i => y i / r with hu
    have u0 : 0 < u 0 := div_pos y0 r0
    have u1 : u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 - u 3 ^ 2 = 1 := by
      simp only [hu, div_pow, ← sub_div]; rw [← r2]; exact div_self (by positivity)
    have o : IsOpen {z : ℂ | 0 < z.re ∧ z.re < Real.pi} := (isOpen_lt continuous_const Complex.continuous_re).and (isOpen_lt Complex.continuous_re continuous_const)
    have v : Convex ℝ {z : ℂ | 0 < z.re ∧ z.re < Real.pi} := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)
    have t : ∀ z ∈ {z : ℂ | 0 < z.re ∧ z.re < Real.pi}, Tb fun i => Complex.exp (Complex.I * z) * u i := fun z hz => by
      set c := (Complex.exp (Complex.I * z)).im with hc
      have c0 : 0 < c := by
        rw [hc, Complex.exp_im]
        have : (Complex.I * z).im = z.re := by simp
        rw [this]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
      have e : ∀ i, (Complex.exp (Complex.I * z) * u i).im = c * u i := fun i => by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      unfold Tb spi sp
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val, e, Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_lt' (mul_pos c0 u0)]
      have : 0 < c ^ 2 := by positivity
      nlinarith
    have d := kv_holo km ψ o (w := fun z i => Complex.exp (Complex.I * z) * u i) t fun i => by fun_prop
    have g := ident o v d (z0 := (Real.pi / 2 : ℝ)) (e := 1) ⟨by simp; positivity, by simp; linarith⟩ one_ne_zero (by
      filter_upwards [lt_mem_nhds (show (-(Real.pi / 2) : ℝ) < 0 by linarith), gt_mem_nhds (show (0 : ℝ) < Real.pi / 2 by linarith)] with s h1 h2
      have := h (Real.pi / 2 + s) u (by linarith) (by linarith) u0 u1
      simpa using this) ((Real.pi / 2 : ℝ) - Complex.I * (Real.log r : ℝ)) ⟨by simp; positivity, by simp; linarith⟩
    have ex : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) - Complex.I * (Real.log r : ℝ))) = Complex.I * r := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) - Complex.I * (Real.log r : ℝ)) = (Real.log r : ℝ) + Real.pi / 2 * Complex.I by push_cast; linear_combination (-(Real.log r : ℂ)) * Complex.I_sq,
        Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log r0, Complex.exp_pi_div_two_mul_I, mul_comm]
    rw [ex] at g
    convert g using 4 with i
    have : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    simp only [hu]; push_cast; field_simp
  -- all points `(iα, x)`
  have E : ∀ α : ℝ, 0 < α → ∀ x : P, inner ℂ ψ (kv m ![Complex.I * α, x 0, x 1, x 2]) = 0 := fun α ha x => by
    have n2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
    set B : ℝ := (1 + ‖x‖ ^ 2) / α with hB
    have B0 : 0 < B⁻¹ := by positivity
    have small : ∀ s : ℝ, |s| < B⁻¹ → (s * x 0) ^ 2 + (s * x 1) ^ 2 + (s * x 2) ^ 2 < α ^ 2 := fun s hs => by
      have a : |s| * (1 + ‖x‖ ^ 2) < α := by rwa [hB, inv_div, lt_div_iff₀ (by positivity)] at hs
      have b : (|s| * (1 + ‖x‖ ^ 2)) ^ 2 < α ^ 2 := pow_lt_pow_left₀ a (by positivity) two_ne_zero
      rw [mul_pow, sq_abs] at b
      have c : ‖x‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg (‖x‖ ^ 2)]
      have := mul_le_mul_of_nonneg_left c (sq_nonneg s)
      rw [n2] at this; rw [n2] at b; nlinarith
    have o : IsOpen {z : ℂ | -B⁻¹ < z.im ∧ z.im < B⁻¹} := (isOpen_lt continuous_const Complex.continuous_im).and (isOpen_lt Complex.continuous_im continuous_const)
    have v : Convex ℝ {z : ℂ | -B⁻¹ < z.im ∧ z.im < B⁻¹} := (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
    have t : ∀ z ∈ {z : ℂ | -B⁻¹ < z.im ∧ z.im < B⁻¹}, Tb ![Complex.I * α, z * x 0, z * x 1, z * x 2] := fun z hz => by
      unfold Tb spi sp
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have i0 : (Complex.I * (α : ℂ)).im = α := by simp
      simp only [Matrix.cons_val, i0]
      simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_lt' ha]; exact small _ (abs_lt.2 hz)
    have d := kv_holo km ψ o (w := fun z => ![Complex.I * α, z * x 0, z * x 1, z * x 2]) t fun i => by
      fin_cases i
      · exact differentiableOn_const _
      · exact differentiableOn_id.mul_const _
      · exact differentiableOn_id.mul_const _
      · exact differentiableOn_id.mul_const _
    have g := ident o v d (z0 := 0) (e := Complex.I) (by simpa using B0) Complex.I_ne_zero (by
      filter_upwards [lt_mem_nhds (neg_lt_zero.2 B0), gt_mem_nhds B0] with s h1 h2
      have := A ![α, s * x 0, s * x 1, s * x 2] (by simpa using ha) (by simpa using small s (abs_lt.2 ⟨h1, h2⟩))
      convert this using 4 with i
      fin_cases i <;> simp <;> ring) 1 (by simpa using B0)
    simpa using g
  refine kv_orth fun w hw => ?_
  rw [← inner_conj_symm, map_eq_zero]
  refine tb_unique (G := fun w => inner ℂ ψ (kv m w)) (fun {_} o {_} t d => kv_holo km _ o t d) (fun x z hz => ?_) hw
  have o : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have t : ∀ z ∈ {z : ℂ | 0 < z.im}, Tb ![z, (x 0 : ℂ), x 1, x 2] := fun z hz => by unfold Tb; rw [eu_spi]; simpa using hz
  have g := kv_holo km ψ o t fun i => by fin_cases i <;> simp <;> fun_prop
  refine ident o (convex_halfSpace_im_gt 0) g (z0 := Complex.I) (e := Complex.I) (by simp) Complex.I_ne_zero ?_ z hz
  filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with r hr
  have := E (1 + r) (by have : -1 < r := hr; linarith) x
  rw [show Complex.I * ((1 + r : ℝ) : ℂ) = Complex.I + r * Complex.I by push_cast; ring] at this
  exact this

/-- The half-sphere is total. -/
lemma sph_orthM (km : kap m < 3 / 2) {ψ : Ks m} (h : ∀ p : FlatTriviality.S4, 0 < (p : R5) 0 → inner ℂ ψ (kd m (sphereE.pt p)) = 0) : ψ = 0 := by
  refine sphere_orthM km fun a y a0 a1 y0 hy => ?_
  have y0' : (y 0 : ℂ) ≠ 0 := by exact_mod_cast y0.ne'
  set v : R5 := !₂[Real.sin a / y 0, -y 1 / y 0, -y 2 / y 0, -y 3 / y 0, -Real.cos a / y 0] with hv
  have nv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_five]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [hv, PiLp.toLp_apply, Matrix.cons_val]
    field_simp
    linear_combination Real.sin_sq_add_cos_sq a - hy
  have k := h ⟨v, by simpa using nv⟩ (by simpa [hv] using div_pos (Real.sin_pos_of_pos_of_lt_pi a0 a1) y0)
  set Z := sphereE.pt ⟨v, by simpa using nv⟩ with hZ
  have ex : Complex.exp (Complex.I * a) = Real.cos a + Real.sin a * Complex.I := by rw [mul_comm, Complex.exp_mul_I]; simp
  have cs : (Real.sin a : ℂ) ^ 2 + (Real.cos a : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq a
  have L : lc .dS Z * (Complex.exp (Complex.I * a) * y 0) = -1 := by
    rw [ex]
    simp only [lc, hZ, sphereE, hv, PiLp.toLp_apply, Matrix.cons_val, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp
    linear_combination -cs + (Real.sin a : ℂ) ^ 2 * Complex.I_sq
  have L' : (lc .dS Z)⁻¹ = -(Complex.exp (Complex.I * a) * y 0) := inv_eq_of_mul_eq_one_right (by linear_combination -L)
  have c : ch .dS Z = fun i => Complex.exp (Complex.I * a) * y i := by
    funext i
    fin_cases i <;> simp only [ch, div_eq_mul_inv, L'] <;> simp [hZ, sphereE, hv] <;> field_simp
  rw [kd, c] at k
  exact k

/-- Translations of Minkowski space act on the mode functions by a phase. -/
lemma kM_trans (km : kap m < 3 / 2) {w : Fin 4 → ℂ} (h : Tb w) (a : ℝ) : Tb (fun i => w i + (![0, a, 0, 0] : Fin 4 → ℝ) i) ∧ U ![0, a, 0, 0] 1 (kM m w) = kM m fun i => w i + (![0, a, 0, 0] : Fin 4 → ℝ) i := by
  have t : Tb fun i => w i + (![0, a, 0, 0] : Fin 4 → ℝ) i := by
    unfold Tb spi at *; simpa using h
  refine ⟨t, Lp.ext ?_⟩
  filter_upwards [lor_one' ![0, a, 0, 0] (kM m w), kM_ae km h, kM_ae km t] with p h1 h2 h3
  rw [h1, h2, h3, Ph, Ph, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have e : mo (fun i => w i + (![0, a, 0, 0] : Fin 4 → ℝ) i) p t = ph ![0, a, 0, 0] p * mo w p t := by
    rw [← phc_real, phc, mo, mo, ← Complex.exp_add]; congr 1; simp; ring
  simp only [ig, e]; simp; ring

lemma UM_Tr (km : kap m < 3 / 2) (a : ℝ) (φ : Ks m) : (UM m (Tr .dS a) φ : OneP) = U ![0, a, 0, 0] 1 (φ : OneP) := by
  have e : (Ks m).subtypeL ∘L UM m (Tr .dS a) = (U ![0, a, 0, 0] 1) ∘L (Ks m).subtypeL := by
    refine ContinuousLinearMap.ext_on (kd_total m) ?_
    rintro _ ⟨Z, hZ, rfl⟩
    change ((UM m (Tr .dS a) (kd m Z) : Ks m) : OneP) = U _ 1 ((kd m Z : Ks m) : OneP)
    obtain ⟨t, k⟩ := kM_trans km (ch_tube hZ) a
    rw [UM_kd km (Tr_isom .dS a) hZ]
    unfold kd
    rw [kv_val (ch_tube hZ), k, Tr_ch .dS a (lc_ne hZ), kv_val t]
  exact congrArg (fun A : Ks m →L[ℂ] OneP => A φ) e

/-- **Decay of matrix elements.** -/
theorem UM_decay (km : kap m < 3 / 2) (χ ψ : Ks m) : Tendsto (fun a : ℝ => inner ℂ χ (UM m (Tr .dS a) ψ)) atTop (𝓝 0) := by
  have t : Tendsto (fun a : ℝ => (WithLp.toLp 2 ![a, 0, 0] : P)) atTop (cocompact P) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    refine tendsto_atTop_mono (fun a => ?_) tendsto_id
    rw [dist_zero_right]
    have := PiLp.norm_apply_le (WithLp.toLp 2 ![a, 0, 0] : P) 0
    exact (le_abs_self a).trans (by simpa using this)
  refine ((decay (χ : OneP) (ψ : OneP)).comp t).congr fun a => ?_
  rw [Submodule.coe_inner, UM_Tr km]
  simp [emb, Function.comp]

end RealTime.DsM
