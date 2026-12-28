import FixedCoupling.RgCov

/-!
notes/small_coupling_revised.tex, Section sec:split, first paragraph.
* `cov_int_phi`: `c/λ = ∫₀^∞ t φ*_t(θ) dt`, `λ = 2 - 2cos θ ≠ 0`, with convergence; `cov_int_P`: the same for `0 < λ ≤ 4`.
* `cov_phi_eq_P`, `cov_P_degree`: `φ*_t` is a polynomial `P_t` in `λ` of degree below `t`. `cov_P_nonneg`: `P_t ≥ 0` on `[0,4]`.
* `cov_symbol_bound`, `cov_symbol_sharp`: the symbol is in `[0, 18/7]`, and `18/7` is attained.
Difference: none, except that `λ ≠ 0` is said explicitly (at `λ = 0` both sides are infinite).
"Non-negative polynomial" means non-negative for `λ ∈ [0,4]`.
-/

open MeasureTheory Filter Topology Complex Polynomial
open scoped Real

namespace Rg

/-! ### The largest wave number -/

/-- The largest natural number below `t`. -/
noncomputable def cov_K (t : ℝ) : ℕ := ⌈t⌉₊ - 1

/-- The wave numbers `|k| < t`. -/
noncomputable def cov_S (t : ℝ) : Finset ℤ := Finset.Icc (-(cov_K t : ℤ)) (cov_K t)

lemma cov_K_lt {t : ℝ} (ht : 0 < t) : (cov_K t : ℝ) < t := by
  have h1 : 0 < ⌈t⌉₊ := Nat.ceil_pos.2 ht
  exact Nat.lt_ceil.1 (by unfold cov_K; omega)

lemma cov_mem_S {t : ℝ} {k : ℤ} : k ∈ cov_S t ↔ k.natAbs ≤ cov_K t := by
  rw [cov_S, Finset.mem_Icc]; omega

lemma cov_notMem_S {t : ℝ} (ht : 0 < t) {k : ℤ} (hk : k ∉ cov_S t) : t ≤ |(k : ℝ)| := by
  rw [cov_mem_S, not_le] at hk
  have h1 : 0 < ⌈t⌉₊ := Nat.ceil_pos.2 ht
  have h2 : ⌈t⌉₊ ≤ k.natAbs := by unfold cov_K at hk; omega
  have h3 : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← h3]; exact (Nat.le_ceil t).trans (by exact_mod_cast h2)

/-! ### The cutoff functions -/

lemma cov_ft_continuous {h : ℝ → ℝ} (hh : Integrable h) : Continuous (cov_ft h) := by
  refine continuous_of_dominated (bound := fun s => |h s|) ?_ ?_ hh.abs ?_
  · intro x
    exact hh.ofReal.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable
  · intro x
    refine ae_of_all _ fun s => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · exact ae_of_all _ fun s => by fun_prop

section cut
variable {N : ℕ} {h f : ℝ → ℝ}

lemma cov_Cut.compact (H : cov_Cut N h f) : HasCompactSupport h := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-(1/2) : ℝ)) (b := 1/2)) fun x hx => ?_
  apply H.supp
  by_contra hc
  exact hx (abs_le.1 (not_le.1 hc).le)

lemma cov_Cut.int (H : cov_Cut N h f) : Integrable h :=
  H.cont.integrable_of_hasCompactSupport H.compact

lemma cov_Cut.f_cont (H : cov_Cut N h f) : Continuous f := by
  have : f = fun x => (cov_ft h x).re := by ext x; rw [H.ft, ofReal_re]
  rw [this]; exact Complex.continuous_re.comp (cov_ft_continuous H.int)

lemma cov_Cut.f_even (H : cov_Cut N h f) (x : ℝ) : f (-x) = f x := by
  have : (f (-x) : ℂ) = f x := by
    rw [← H.ft, ← H.ft, cov_ft, cov_ft, ← integral_neg_eq_self]
    congr 1; ext s
    rw [H.even]; congr 3; push_cast; ring
  exact_mod_cast this

lemma cov_Cut.f_abs (H : cov_Cut N h f) (x : ℝ) : f |x| = f x := by
  rcases abs_choice x with e | e <;> rw [e]
  exact H.f_even x

lemma cov_Cut.conv_cont (H : cov_Cut N h f) : Continuous (cov_conv h h) := by
  rw [cov_conv_eq]; exact H.compact.continuous_convolution_right _ H.int.locallyIntegrable H.cont

lemma cov_Cut.conv_supp (H : cov_Cut N h f) : ∀ s, 1 ≤ |s| → cov_conv h h s = 0 :=
  cov_supp_closed H.conv_cont one_pos fun s hs =>
    cov_conv_supp (a := 1/2) (b := 1/2) (fun s hs => H.supp s hs.le) (fun s hs => H.supp s hs.le) s
      (by norm_num; exact hs)

lemma cov_Cut.conv_even (H : cov_Cut N h f) (s : ℝ) : cov_conv h h (-s) = cov_conv h h s :=
  cov_conv_neg H.even H.even s

lemma cov_Cut.conv_ft (H : cov_Cut N h f) (x : ℝ) : cov_ft (cov_conv h h) x = ((f x ^ 2 : ℝ) : ℂ) := by
  rw [cov_ft_conv H.int H.int, H.ft]; push_cast; ring

/-- `φ₀ = f₀²` decays with the power `2N`. -/
lemma cov_Cut.sq_decay (H : cov_Cut N h f) : ∃ C, 0 ≤ C ∧ ∀ x, f x ^ 2 * (1 + |x|) ^ (2 * N) ≤ C := by
  obtain ⟨C, hC⟩ := H.decay
  refine ⟨C ^ 2, by positivity, fun x => ?_⟩
  rw [mul_comm 2 N, pow_mul, ← mul_pow, ← sq_abs, abs_mul, abs_of_pos (a := (1 + |x|) ^ N) (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (hC x) 2

/-- `φ*_t(θ) = ∑ₙ φ₀(t(θ + 2πn))`, `φ₀ = f₀²`. -/
noncomputable def cov_phi (f : ℝ → ℝ) (t θ : ℝ) : ℝ := ∑' n : ℤ, f (t * (θ + 2 * π * n)) ^ 2

/-- `φ*_t` is not negative. -/
lemma cov_phi_nonneg (f : ℝ → ℝ) (t θ : ℝ) : 0 ≤ cov_phi f t θ := tsum_nonneg fun _ => sq_nonneg _

/-- `c = ∫₀^∞ x φ₀(x) dx`. -/
noncomputable def cov_c (f : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0:ℝ), x * f x ^ 2

lemma cov_Cut.c_int (H : cov_Cut N h f) (hN : 2 ≤ N) :
    IntegrableOn (fun x => x * f x ^ 2) (Set.Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := H.sq_decay
  have h1 : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(3:ℝ))) :=
    integrable_one_add_norm (by simp)
  have hc := H.f_cont
  refine ((h1.const_mul C).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)).integrableOn
  have hp : 0 < 1 + |x| := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg hp.le, ← div_eq_mul_inv,
    show ((3:ℝ)) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, le_div_iff₀ (by positivity), abs_mul,
    abs_of_nonneg (sq_nonneg (f x))]
  calc |x| * f x ^ 2 * (1 + |x|) ^ 3 ≤ (1 + |x|) * f x ^ 2 * (1 + |x|) ^ 3 := by gcongr; linarith
    _ = f x ^ 2 * (1 + |x|) ^ 4 := by ring
    _ ≤ f x ^ 2 * (1 + |x|) ^ (2 * N) := by
      gcongr
      · linarith [abs_nonneg x]
      · omega
    _ ≤ C := hC x

lemma cov_Cut.c_pos (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) : 0 < cov_c f := by
  have hc := H.f_cont
  rw [cov_c, setIntegral_pos_iff_support_of_nonneg_ae _ (H.c_int hN)]
  · have hU : IsOpen (Set.Ioi (0:ℝ) ∩ {x | f x ≠ 0}) := isOpen_Ioi.inter (isOpen_ne_fun hc continuous_const)
    have hne : (Set.Ioi (0:ℝ) ∩ {x | f x ≠ 0}).Nonempty := by
      have : ∀ᶠ x in 𝓝[>] (0:ℝ), f x ≠ 0 :=
        (hc.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
      obtain ⟨x, hx⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨x, hx.2, hx.1⟩
    refine lt_of_lt_of_le (hU.measure_pos volume hne) (measure_mono ?_)
    rintro x ⟨hx, hfx⟩
    have hx : 0 < x := hx
    exact ⟨mul_ne_zero hx.ne' (pow_ne_zero 2 hfx), hx⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (le_of_lt hx) (sq_nonneg _)

/-- `c/λ = ∫₀^∞ t φ*_t(θ) dt` for `λ = 2 - 2 cos θ ≠ 0`, with convergence. -/
theorem cov_int_phi (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) {θ : ℝ}
    (hθ : 2 - 2 * Real.cos θ ≠ 0) :
    IntegrableOn (fun t => t * cov_phi f t θ) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0:ℝ), t * cov_phi f t θ = cov_c f / (2 - 2 * Real.cos θ) := by
  have hcos : 2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_sq (θ / 2)
    rw [Real.sin_sq, this]; ring_nf
  have hsin : Real.sin (θ / 2) ≠ 0 := by
    intro h; rw [hcos, h] at hθ; norm_num at hθ
  have hsum := cov_sum_inv_sq hsin
  have hne : ∀ n : ℤ, θ + 2 * π * n ≠ 0 := by
    intro n h
    apply hsin
    rw [show θ / 2 = ((-n : ℤ) : ℝ) * π by push_cast; linarith]
    exact Real.sin_int_mul_pi _
  have hF : ∀ n : ℤ, (fun t : ℝ => t * f (t * (θ + 2 * π * n)) ^ 2) =
      fun t => |θ + 2 * π * n|⁻¹ * (fun x => x * f x ^ 2) (|θ + 2 * π * n| * t) := by
    intro n; ext t
    have h1 : f (t * (θ + 2 * π * n)) = f (|θ + 2 * π * n| * t) := by
      rw [← H.f_abs, ← H.f_abs (|_| * t)]; congr 1; rw [abs_mul, abs_mul, abs_abs, mul_comm]
    simp only [h1]
    have := abs_pos.2 (hne n)
    field_simp
  have hint : ∀ n : ℤ, IntegrableOn (fun t : ℝ => t * f (t * (θ + 2 * π * n)) ^ 2) (Set.Ioi 0) := by
    intro n
    rw [hF]
    refine Integrable.const_mul ?_ _
    have := (integrableOn_Ioi_comp_mul_left_iff (fun x => x * f x ^ 2) 0 (abs_pos.2 (hne n))).2
      (by simpa using H.c_int hN)
    exact this
  have hval : ∀ n : ℤ, ∫ t in Set.Ioi (0:ℝ), t * f (t * (θ + 2 * π * n)) ^ 2 =
      cov_c f * (1 / (θ + 2 * π * n) ^ 2) := by
    intro n
    rw [hF, integral_const_mul, integral_comp_mul_left_Ioi (fun x => x * f x ^ 2) 0 (abs_pos.2 (hne n)),
      mul_zero, smul_eq_mul, ← sq_abs (θ + 2 * π * n), cov_c]
    have := abs_pos.2 (hne n)
    field_simp
  have key := hasSum_integral_of_summable_integral_norm hint (by
    refine (hsum.summable.mul_left (cov_c f)).congr fun n => ?_
    rw [← hval]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    exact (Real.norm_of_nonneg (by positivity)).symm)
  simp only [hval, tsum_mul_left] at key
  have e := key.unique (hsum.mul_left (cov_c f))
  have e2 : ∫ t in Set.Ioi (0:ℝ), t * cov_phi f t θ = cov_c f / (2 - 2 * Real.cos θ) := by
    rw [hcos, div_eq_mul_one_div]; exact e
  refine ⟨?_, e2⟩
  by_contra hn
  rw [integral_undef hn] at e2
  exact (div_ne_zero (H.c_pos hN h0).ne' hθ) e2.symm

/-! ### `φ*_t` as a polynomial in `λ` -/

/-- `cos(kθ)` as a polynomial in `λ = 2 - 2 cos θ`. -/
noncomputable def cov_T (k : ℤ) : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp (1 - C (1/2) * X)

/-- `sin(kθ)/sin θ` as a polynomial in `λ`. -/
noncomputable def cov_U (k : ℤ) : ℝ[X] := (Polynomial.Chebyshev.U ℝ (k - 1)).comp (1 - C (1/2) * X)

lemma cov_T_eval (k : ℤ) (θ : ℝ) : (cov_T k).eval (2 - 2 * Real.cos θ) = Real.cos (k * θ) := by
  rw [cov_T, eval_comp]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [show 1 - 1 / 2 * (2 - 2 * Real.cos θ) = Real.cos θ by ring, Chebyshev.T_real_cos]

lemma cov_U_eval (k : ℤ) (θ : ℝ) :
    (cov_U k).eval (2 - 2 * Real.cos θ) * Real.sin θ = Real.sin (k * θ) := by
  rw [cov_U, eval_comp]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [show 1 - 1 / 2 * (2 - 2 * Real.cos θ) = Real.cos θ by ring, Chebyshev.U_real_cos]
  push_cast; ring_nf

lemma cov_lin_deg : (1 - C (1/2) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree

lemma cov_T_deg (k : ℤ) : (cov_T k).natDegree ≤ k.natAbs := by
  refine natDegree_comp_le.trans ?_
  rw [Chebyshev.natDegree_T]
  exact (Nat.mul_le_mul_left _ cov_lin_deg).trans (by simp)

lemma cov_U_deg (k : ℤ) : (cov_U k).natDegree ≤ k.natAbs - 1 := by
  refine natDegree_comp_le.trans ?_
  refine (Nat.mul_le_mul_left _ cov_lin_deg).trans ?_
  rw [mul_one, Chebyshev.natDegree_U]
  omega

/-- The polynomial `P_t` with `φ*_t(θ) = P_t(2 - 2 cos θ)`. -/
noncomputable def cov_P (h : ℝ → ℝ) (t : ℝ) : ℝ[X] :=
  ∑ k ∈ cov_S t, C (t⁻¹ * cov_conv h h (k / t)) * cov_T k

lemma cov_P_natDegree_le (h : ℝ → ℝ) (t : ℝ) : (cov_P h t).natDegree ≤ cov_K t := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  exact (natDegree_C_mul_le _ _).trans ((cov_T_deg k).trans (cov_mem_S.1 hk))

/-- The degree is below `t`. For `t ≤ 1` the polynomial is a constant. -/
theorem cov_P_degree (h : ℝ → ℝ) {t : ℝ} (ht : 0 < t) : ((cov_P h t).natDegree : ℝ) < t :=
  lt_of_le_of_lt (by exact_mod_cast cov_P_natDegree_le h t) (cov_K_lt ht)

lemma cov_phi_sum (H : cov_Cut N h f) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    (cov_phi f t θ : ℂ) =
      ∑ k ∈ cov_S t, ((t⁻¹ * cov_conv h h (k / t) : ℝ) : ℂ) * cexp (((k * θ : ℝ) : ℂ) * I) := by
  obtain ⟨C, _, hC⟩ := H.sq_decay
  have hP := cov_poisson (C := C) H.conv_cont H.conv_supp H.conv_ft (fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    refine le_trans ?_ (hC x)
    gcongr
    · linarith [abs_nonneg x]
    · omega) ht θ
  rw [cov_phi, hP, tsum_eq_sum (s := cov_S t), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  · intro k hk
    rw [H.conv_supp, ofReal_zero, zero_mul]
    rw [abs_div, abs_of_pos ht, le_div_iff₀ ht, one_mul]
    exact cov_notMem_S ht hk

/-- `φ*_t` is the polynomial `P_t` in `λ = 2 - 2 cos θ`. -/
theorem cov_phi_eq_P (H : cov_Cut N h f) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    cov_phi f t θ = (cov_P h t).eval (2 - 2 * Real.cos θ) := by
  have e := congrArg Complex.re (cov_phi_sum H hN ht θ)
  rw [ofReal_re, Complex.re_sum] at e
  rw [e, cov_P, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, cov_T_eval, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Every `x ∈ [0,4]` is `2 - 2 cos θ`. -/
lemma cov_exists_angle {x : ℝ} (h0 : 0 ≤ x) (h4 : x ≤ 4) : ∃ θ, x = 2 - 2 * Real.cos θ :=
  ⟨Real.arccos (1 - x / 2), by rw [Real.cos_arccos] <;> linarith⟩

/-- `P_t ≥ 0` on `[0,4]`. -/
theorem cov_P_nonneg (H : cov_Cut N h f) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) {x : ℝ}
    (h0 : 0 ≤ x) (h4 : x ≤ 4) : 0 ≤ (cov_P h t).eval x := by
  obtain ⟨θ, rfl⟩ := cov_exists_angle h0 h4
  rw [← cov_phi_eq_P H hN ht]; exact cov_phi_nonneg _ _ _

/-- `c/x = ∫₀^∞ t P_t(x) dt` for `0 < x ≤ 4`. -/
theorem cov_int_P (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) {x : ℝ} (hx : 0 < x) (h4 : x ≤ 4) :
    IntegrableOn (fun t => t * (cov_P h t).eval x) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0:ℝ), t * (cov_P h t).eval x = cov_c f / x := by
  obtain ⟨θ, rfl⟩ := cov_exists_angle hx.le h4
  obtain ⟨h1, h2⟩ := cov_int_phi H hN h0 hx.ne'
  have e : ∀ t ∈ Set.Ioi (0:ℝ), t * cov_phi f t θ = t * (cov_P h t).eval (2 - 2 * Real.cos θ) :=
    fun t ht => by rw [cov_phi_eq_P H (by omega) ht]
  exact ⟨h1.congr_fun e measurableSet_Ioi, by rw [← h2]; exact (setIntegral_congr_fun measurableSet_Ioi e).symm⟩

end cut

/-- The symbol of `λ = (1/7)(-Δ + m²)`, `m² = a/(1 + a_Δ)`, is in `[0, 18/7]`, for `|a_Δ| ≤ 1/2`,
`0 ≤ a ≤ 1`, in dimension four. -/
theorem cov_symbol_bound (p : Fin 4 → ℝ) {aD a : ℝ} (hD : |aD| ≤ 1/2) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ (1/7) * (∑ i, (2 - 2 * Real.cos (p i)) + a / (1 + aD)) ∧
      (1/7) * (∑ i, (2 - 2 * Real.cos (p i)) + a / (1 + aD)) ≤ 18/7 := by
  have hD' := abs_le.1 hD
  have h2 : a / (1 + aD) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : 0 ≤ a / (1 + aD) := div_nonneg h0 (by linarith)
  have h4 : ∑ i, (2 - 2 * Real.cos (p i)) ≤ ∑ _i : Fin 4, (4:ℝ) :=
    Finset.sum_le_sum fun i _ => by linarith [Real.neg_one_le_cos (p i)]
  have h5 : 0 ≤ ∑ i, (2 - 2 * Real.cos (p i)) :=
    Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (p i)]
  have h6 : ∑ _i : Fin 4, (4:ℝ) = 16 := by simp; norm_num
  constructor <;> linarith

lemma cov_eighteen : (18/7 : ℝ) < 4 := by norm_num

/-- With equality for `p = (π,π,π,π)`, `a_Δ = -1/2`, `a = 1`: the constant `18/7` is sharp. -/
lemma cov_symbol_sharp :
    (1/7 : ℝ) * (∑ _i : Fin 4, (2 - 2 * Real.cos π) + 1 / (1 + (-1/2))) = 18/7 := by
  simp; norm_num

end Rg
