import RealTime.WickNucA
import RealTime.WickNucB

/-!
# Windows in space and momentum

For a Schwartz function `χ`, `coe χ v k F` is the Fourier coefficient of `F` in the window `χ(x - v)`, and `atm χ v k` is the plane wave `e^{2πi⟨k,x⟩}` in the window `χ(x - v)`.  The coefficients decrease faster than every
power of `v` and `k` (`coe_le`), and the seminorms of the windows increase at most like a power (`atm_le`).
-/

open Filter Topology MeasureTheory FourierTransform
open scoped SchwartzMap Real RealInnerProductSpace

namespace RealTime.Wick

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Translation by `v`. -/
noncomputable abbrev shi (v : V) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) := SchwartzMap.compSubConstCLM ℂ v

/-- Multiplication with the plane wave of momentum `v`. -/
noncomputable def md (v : V) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) := (fourierInvCLM ℂ 𝓢(V, ℂ)).comp ((shi v).comp (fourierCLM ℂ 𝓢(V, ℂ)))

lemma md_app (v : V) (f : 𝓢(V, ℂ)) (x : V) : md v f x = Complex.exp (2 * π * Complex.I * (⟪v, x⟫ : ℝ)) * f x := by
  have e : f x = 𝓕⁻ (𝓕 f) x := by rw [fourierInv_fourier_eq]
  change 𝓕⁻ (shi v (𝓕 f)) x = _
  rw [e, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul,
    ← integral_add_right_eq_self _ v]
  congr 1; funext y
  rw [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, inner_add_left, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Multiplication with a Schwartz function. -/
noncomputable def ml (χ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) := SchwartzMap.smulLeftCLM ℂ χ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma ml_app (χ f : 𝓢(V, ℂ)) (x : V) : ml χ f x = χ x * f x := SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth f x

lemma nn_md (N : ℕ) : ∃ (N' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (v : V) (f : 𝓢(V, ℂ)), nn N (md v f) ≤ C * (1 + ‖v‖) ^ N' * nn N' f := by
  obtain ⟨N1, C1, h1, H1⟩ := nn_clm (fourierInvCLM ℂ 𝓢(V, ℂ)) N
  obtain ⟨N2, C2, h2, H2⟩ := nn_clm (fourierCLM ℂ 𝓢(V, ℂ)) N1
  refine ⟨max N1 N2, C1 * (2 ^ N1 * C2), by positivity, fun v f => ?_⟩
  have p : (1 : ℝ) ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  calc _ ≤ C1 * nn N1 (shi v (fourierCLM ℂ 𝓢(V, ℂ) f)) := H1 _
    _ ≤ C1 * (2 ^ N1 * (1 + ‖v‖) ^ N1 * nn N1 (fourierCLM ℂ 𝓢(V, ℂ) f)) := by gcongr; exact nn_shift _ _ _
    _ ≤ C1 * (2 ^ N1 * (1 + ‖v‖) ^ N1 * (C2 * nn N2 f)) := by gcongr; exact H2 _
    _ ≤ C1 * (2 ^ N1 * (1 + ‖v‖) ^ (max N1 N2) * (C2 * nn (max N1 N2) f)) := by
      have q1 : (1 + ‖v‖) ^ N1 ≤ (1 + ‖v‖) ^ (max N1 N2) := pow_le_pow_right₀ p (le_max_left _ _)
      have q2 : nn N2 f ≤ nn (max N1 N2) f := nn_mono (le_max_right _ _) f
      have q3 := apply_nonneg (nn N2) f
      gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **The part of a function in a window decreases fast** as the window moves away. -/
lemma nn_win (χ : 𝓢(V, ℂ)) (N q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : V) (f : 𝓢(V, ℂ)), (1 + ‖v‖) ^ q * nn N (ml (shi v χ) f) ≤ C * nn (N + q) f := by
  refine ⟨2 ^ N * (2 ^ (N + q) * nn (N + q) χ * 2 ^ (N + q)), by have := apply_nonneg (nn (N + q)) χ; positivity, fun v f => ?_⟩
  have p0 : 0 < (1 + ‖v‖) ^ q := by positivity
  rw [← le_div_iff₀' p0]
  have a1 := apply_nonneg (nn (N + q)) χ
  have a2 := apply_nonneg (nn (N + q)) f
  refine nn_le (by positivity) fun k hk n hn => SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  rw [le_div_iff₀' p0]
  have e : (⇑(ml (shi v χ) f) : V → ℂ) = fun x => shi v χ x * f x := funext fun x => ml_app _ _ x
  rw [e]
  have b := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) ((shi v χ).smooth ⊤) (f.smooth ⊤) x (n := n) (by exact_mod_cast le_top)
  have s : ∀ i ∈ Finset.range (n + 1), (1 + ‖v‖) ^ q * (‖x‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (shi v χ) x‖ * ‖iteratedFDeriv ℝ (n - i) f x‖)) ≤
      (n.choose i : ℝ) * (2 ^ (N + q) * nn (N + q) χ * (2 ^ (N + q) * nn (N + q) f)) := fun i hi => by
    have e : iteratedFDeriv ℝ i (shi v χ) x = iteratedFDeriv ℝ i χ (x - v) := iteratedFDeriv_comp_sub i v x
    have i1 : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have t : 1 + ‖v‖ ≤ (1 + ‖x - v‖) * (1 + ‖x‖) := by
      have := norm_sub_norm_le v x
      rw [norm_sub_rev] at this
      nlinarith [norm_nonneg x, norm_nonneg (x - v)]
    have w1 := nn_weight (N := N + q) (k := q) (n := i) (by omega) (by omega) χ (x - v)
    have w2 := nn_weight (N := N + q) (k := q + k) (n := n - i) (by omega) (by omega) f x
    rw [e]
    calc _ ≤ ((1 + ‖x - v‖) * (1 + ‖x‖)) ^ q * ((1 + ‖x‖) ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ (x - v)‖ * ‖iteratedFDeriv ℝ (n - i) f x‖)) := by
          gcongr; linarith [norm_nonneg x]
      _ = (n.choose i : ℝ) * (((1 + ‖x - v‖) ^ q * ‖iteratedFDeriv ℝ i χ (x - v)‖) * ((1 + ‖x‖) ^ (q + k) * ‖iteratedFDeriv ℝ (n - i) f x‖)) := by rw [mul_pow, pow_add]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ (1 + ‖v‖) ^ q * (‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (shi v χ) x‖ * ‖iteratedFDeriv ℝ (n - i) f x‖) := by gcongr
    _ = ∑ i ∈ Finset.range (n + 1), (1 + ‖v‖) ^ q * (‖x‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (shi v χ) x‖ * ‖iteratedFDeriv ℝ (n - i) f x‖)) := by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 ^ (N + q) * nn (N + q) χ * (2 ^ (N + q) * nn (N + q) f)) := Finset.sum_le_sum s
    _ = (2 : ℝ) ^ n * (2 ^ (N + q) * nn (N + q) χ * (2 ^ (N + q) * nn (N + q) f)) := by
      rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose n
    _ ≤ 2 ^ N * (2 ^ (N + q) * nn (N + q) χ * (2 ^ (N + q) * nn (N + q) f)) := by
      gcongr; norm_num
    _ = _ := by ring

/-- The Fourier coefficient in a window. -/
noncomputable def coe (χ : 𝓢(V, ℂ)) (v k : V) (f : 𝓢(V, ℂ)) : ℂ := 𝓕 (ml (shi v χ) f) k

/-- The plane wave in a window. -/
noncomputable def atm (χ : 𝓢(V, ℂ)) (v k : V) : 𝓢(V, ℂ) := md k (shi v χ)

lemma coe_eq (χ : 𝓢(V, ℂ)) (v k : V) (f : 𝓢(V, ℂ)) : coe χ v k f = ∫ x, Complex.exp (2 * π * Complex.I * (-⟪k, x⟫ : ℝ)) * (χ (x - v) * f x) := by
  rw [coe, SchwartzMap.fourier_coe, Real.fourier_eq']
  congr 1; funext x
  rw [smul_eq_mul, ml_app, SchwartzMap.compSubConstCLM_apply, real_inner_comm]
  congr 2; push_cast; ring

lemma atm_app (χ : 𝓢(V, ℂ)) (v k x : V) : atm χ v k x = Complex.exp (2 * π * Complex.I * (⟪k, x⟫ : ℝ)) * χ (x - v) := by
  rw [atm, md_app, SchwartzMap.compSubConstCLM_apply]

lemma coe_le (χ : 𝓢(V, ℂ)) (p : ℕ) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (v k : V) (f : 𝓢(V, ℂ)), (1 + ‖v‖) ^ p * (1 + ‖k‖) ^ p * ‖coe χ v k f‖ ≤ C * nn N f := by
  obtain ⟨N1, C1, h1, H1⟩ := nn_clm (fourierCLM ℂ 𝓢(V, ℂ)) p
  obtain ⟨C2, h2, H2⟩ := nn_win χ N1 p
  refine ⟨N1 + p, 2 ^ p * (C1 * C2), by positivity, fun v k f => ?_⟩
  have a := nn_weight (N := p) (k := p) (n := 0) le_rfl (Nat.zero_le _) (𝓕 (ml (shi v χ) f)) k
  rw [norm_iteratedFDeriv_zero] at a
  calc _ = (1 + ‖v‖) ^ p * ((1 + ‖k‖) ^ p * ‖𝓕 (ml (shi v χ) f) k‖) := by rw [coe]; ring
    _ ≤ (1 + ‖v‖) ^ p * (2 ^ p * nn p (𝓕 (ml (shi v χ) f))) := by gcongr
    _ ≤ (1 + ‖v‖) ^ p * (2 ^ p * (C1 * nn N1 (ml (shi v χ) f))) := by gcongr; exact H1 _
    _ = 2 ^ p * (C1 * ((1 + ‖v‖) ^ p * nn N1 (ml (shi v χ) f))) := by ring
    _ ≤ 2 ^ p * (C1 * (C2 * nn (N1 + p) f)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H2 v f) h1) (by positivity)
    _ = _ := by ring

lemma atm_le (χ : 𝓢(V, ℂ)) (N : ℕ) : ∃ (a : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ v k : V, nn N (atm χ v k) ≤ C * ((1 + ‖v‖) ^ a * (1 + ‖k‖) ^ a) := by
  obtain ⟨N1, C1, h1, H1⟩ := nn_md (V := V) N
  have := apply_nonneg (nn N1) χ
  refine ⟨N1, C1 * (2 ^ N1 * nn N1 χ), by positivity, fun v k => ?_⟩
  calc _ ≤ C1 * (1 + ‖k‖) ^ N1 * nn N1 (shi v χ) := H1 _ _
    _ ≤ C1 * (1 + ‖k‖) ^ N1 * (2 ^ N1 * (1 + ‖v‖) ^ N1 * nn N1 χ) := by gcongr; exact nn_shift _ _ _
    _ = _ := by ring

end

end RealTime.Wick
