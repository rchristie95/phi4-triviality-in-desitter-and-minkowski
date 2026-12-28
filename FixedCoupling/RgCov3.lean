import FixedCoupling.RgCov2

/-!
notes/small_coupling_revised.tex, Section sec:split, Lemma lem:split, for the symbols.
* `cov_split`: `φ*_t = ∫_{-1/2}^{1/2} |Q_{t,v}|² dv`. `cov_occ`: which `k` occur.
* `cov_Q_parts`, `cov_sin_sq`, `cov_Q_sos`: `|Q|² = A² + λ D² + (4-λ) E²` with polynomials `A, D, E` in `λ`.
* `cov_split_coeff`: the identity holds coefficient by coefficient, so for every operator in the place of `λ`.
Difference: none for these claims.
-/

open MeasureTheory Filter Topology Complex Polynomial
open scoped Real

namespace Rg

variable {N : ℕ} {h f : ℝ → ℝ}

/-- The coefficients of `Q_{t,v}`. -/
noncomputable def cov_a (h : ℝ → ℝ) (t v : ℝ) (k : ℤ) : ℝ := t⁻¹ * h ((k + v) / t)

/-- `Q_{t,v}(θ) = t⁻¹ ∑ₖ h((k+v)/t) e^{ikθ}`, the sum over all integers. -/
noncomputable def cov_Q (h : ℝ → ℝ) (t v θ : ℝ) : ℂ :=
  ∑' k : ℤ, (cov_a h t v k : ℂ) * cexp (((k * θ : ℝ) : ℂ) * I)

/-- Which `k` occur in `Q_{t,v}`, `|v| ≤ 1/2`: only those with `|k + v| < t/2`. Then
`|k| < (t+1)/2`, and a `k ≠ 0` occurs only for `t > 1`, with `|k| < t` and `|k| + 1 ≤ 2t`. -/
theorem cov_occ (H : cov_Cut N h f) {t v : ℝ} (ht : 0 < t) (hv : |v| ≤ 1/2) {k : ℤ}
    (hk : cov_a h t v k ≠ 0) :
    |k + v| < t / 2 ∧ |(k:ℝ)| < (t + 1) / 2 ∧ (k ≠ 0 → 1 < t ∧ |(k:ℝ)| < t ∧ |(k:ℝ)| + 1 ≤ 2 * t) := by
  have h1 : |k + v| < t / 2 := by
    by_contra hc
    apply hk
    rw [cov_a, H.supp, mul_zero]
    rw [abs_div, abs_of_pos ht, le_div_iff₀ ht]; linarith
  have h2 : |(k:ℝ)| < (t + 1) / 2 := by
    have := abs_sub (k + v : ℝ) v
    rw [add_sub_cancel_right] at this; linarith
  refine ⟨h1, h2, fun h0 => ?_⟩
  have h3 : (1:ℝ) ≤ |(k:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  refine ⟨by linarith, by linarith, by linarith⟩

lemma cov_a_zero (H : cov_Cut N h f) {t v : ℝ} (ht : 0 < t) (hv : |v| ≤ 1/2) {k : ℤ}
    (hk : k ∉ cov_S t) : cov_a h t v k = 0 := by
  by_contra hc
  obtain ⟨_, h2, h3⟩ := cov_occ H ht hv hc
  have h4 := cov_notMem_S ht hk
  by_cases h0 : k = 0
  · subst h0; simp at h4; linarith
  · linarith [(h3 h0).2.1]

lemma cov_Q_sum (H : cov_Cut N h f) {t v : ℝ} (ht : 0 < t) (hv : |v| ≤ 1/2) (θ : ℝ) :
    cov_Q h t v θ = ∑ k ∈ cov_S t, (cov_a h t v k : ℂ) * cexp (((k * θ : ℝ) : ℂ) * I) :=
  tsum_eq_sum fun k hk => by rw [cov_a_zero H ht hv hk]; simp

lemma cov_a_cont (H : cov_Cut N h f) (t : ℝ) (k : ℤ) : Continuous fun v => cov_a h t v k := by
  have := H.cont
  unfold cov_a; fun_prop

/-- `∫ aₗ aⱼ dv` over the cell. -/
noncomputable def cov_G (h : ℝ → ℝ) (t : ℝ) (l j : ℤ) : ℝ :=
  ∫ v in (-(1/2):ℝ)..(1/2), cov_a h t v l * cov_a h t v j

lemma cov_abs_half {v : ℝ} (hv : v ∈ Set.uIcc (-(1/2):ℝ) (1/2)) : |v| ≤ 1/2 := by
  rw [Set.uIcc_of_le (by norm_num)] at hv; exact abs_le.2 hv

lemma cov_G_zero (H : cov_Cut N h f) {t : ℝ} (ht : 0 < t) {l j : ℤ}
    (hk : l ∉ cov_S t ∨ j ∉ cov_S t) : cov_G h t l j = 0 := by
  rw [cov_G, intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro v hv
    rcases hk with hk | hk <;> simp [cov_a_zero H ht (cov_abs_half hv) hk]

/-- Splitting the integral over `s` in `∫ h(s) h(m/t - s) ds` into cells of length `1/t`. -/
lemma cov_cells (H : cov_Cut N h f) {t : ℝ} (ht : 0 < t) (m : ℤ) :
    HasSum (fun l : ℤ => cov_G h t l (l - m)) (t⁻¹ * cov_conv h h (m / t)) := by
  set F : ℝ → ℝ := fun s => h (s / t) * h ((s - m) / t) with hF
  have hc := H.cont
  have hFc : Continuous F := by fun_prop
  have hFi : Integrable F := by
    refine hFc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := -(t/2)) (b := t/2)) fun x hx => ?_
    have : h (x / t) = 0 := by
      apply H.supp
      by_contra hh
      push Not at hh
      rw [abs_div, abs_of_pos ht, div_lt_iff₀ ht] at hh
      exact hx (abs_le.1 (by linarith))
    simp [hF, this]
  have h1 : cov_conv h h (m / t) = t⁻¹ * ∫ s, F s := by
    rw [cov_conv]
    have := Measure.integral_comp_div (fun s => h s * h (m / t - s)) t
    rw [abs_of_pos ht, smul_eq_mul] at this
    rw [eq_inv_mul_iff_mul_eq₀ ht.ne', ← this]
    congr 1; ext s
    rw [hF]; simp only
    rw [← H.even ((s - m) / t)]; congr 2; ring
  have h3 := (hFi.hasSum_intervalIntegral (-(1/2))).mul_left (t⁻¹ * t⁻¹)
  rw [h1, ← mul_assoc]
  convert h3 using 1
  ext l
  rw [cov_G, ← intervalIntegral.integral_const_mul,
    show (-(1/2) + (l:ℝ) + 1) = 1/2 + l by ring,
    ← intervalIntegral.integral_comp_add_right (fun s => t⁻¹ * t⁻¹ * F s)]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [hF, cov_a]
  rw [show (v + (l:ℝ)) = l + v by ring, show ((l:ℝ) + v - m) = ((l - m : ℤ) : ℝ) + v by push_cast; ring]
  ring

/-- **Lemma `lem:split`, first claim**: `φ*_t(θ) = ∫_{-1/2}^{1/2} |Q_{t,v}(θ)|² dv`. -/
theorem cov_split (H : cov_Cut N h f) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    cov_phi f t θ = ∫ v in (-(1/2):ℝ)..(1/2), ‖cov_Q h t v θ‖ ^ 2 := by
  set e : ℤ → ℤ → ℂ := fun l j => (cov_G h t l j : ℂ) * cexp ((((l - j : ℤ) * θ : ℝ) : ℂ) * I) with he
  have hR : ((∫ v in (-(1/2):ℝ)..(1/2), ‖cov_Q h t v θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ l ∈ cov_S t, ∑ j ∈ cov_S t, e l j := by
    rw [← intervalIntegral.integral_ofReal]
    have h1 : ∀ v ∈ Set.uIcc (-(1/2):ℝ) (1/2), ((‖cov_Q h t v θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ l ∈ cov_S t, ∑ j ∈ cov_S t,
          ((cov_a h t v l * cov_a h t v j : ℝ) : ℂ) * cexp ((((l - j : ℤ) * θ : ℝ) : ℂ) * I) := by
      intro v hv
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, cov_Q_sum H ht (cov_abs_half hv),
        map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_mul_mul_comm, ← Complex.exp_add]
      push_cast; congr 2; ring
    rw [intervalIntegral.integral_congr h1]
    have hc : ∀ l j : ℤ, Continuous fun v => ((cov_a h t v l * cov_a h t v j : ℝ) : ℂ) *
        cexp ((((l - j : ℤ) * θ : ℝ) : ℂ) * I) := fun l j =>
      (Complex.continuous_ofReal.comp ((cov_a_cont H t l).mul (cov_a_cont H t j))).mul_const _
    rw [intervalIntegral.integral_finsetSum fun l _ =>
      (continuous_finsetSum _ fun j _ => hc l j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (hc l j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]; rfl
  have hz : ∀ l j, (l ∉ cov_S t ∨ j ∉ cov_S t) → e l j = 0 := fun l j hk => by
    rw [he]; simp only; rw [cov_G_zero H ht hk]; simp
  have hrow : ∀ m : ℤ, ∑' l, e l (l - m) =
      ((t⁻¹ * cov_conv h h (m / t) : ℝ) : ℂ) * cexp (((m * θ : ℝ) : ℂ) * I) := by
    intro m
    have h1 := (Complex.hasSum_ofReal.2 (cov_cells H ht m)).mul_right (cexp (((m * θ : ℝ) : ℂ) * I))
    rw [← h1.tsum_eq]
    refine tsum_congr fun l => ?_
    rw [he]; simp only; rw [sub_sub_cancel]
  have hsum : Summable (Function.uncurry fun m l : ℤ => e l (l - m)) := by
    refine summable_of_ne_finset_zero (s := ((cov_S t ×ˢ cov_S t).image fun p => (p.1 - p.2, p.1))) ?_
    rintro ⟨m, l⟩ hml
    refine hz _ _ ?_
    by_contra hc
    push Not at hc
    exact hml (Finset.mem_image.2 ⟨(l, l - m), Finset.mem_product.2 hc, by simp⟩)
  have key : (cov_phi f t θ : ℂ) = ∑ l ∈ cov_S t, ∑ j ∈ cov_S t, e l j := by
    rw [cov_phi_sum H hN ht, ← tsum_eq_sum (L := SummationFilter.unconditional ℤ) (s := cov_S t) (f := fun m : ℤ =>
      ((t⁻¹ * cov_conv h h (m / t) : ℝ) : ℂ) * cexp (((m * θ : ℝ) : ℂ) * I))]
    · simp only [← hrow]
      rw [← Summable.tsum_comm hsum]
      have h2 : ∀ l, ∑' m, e l (l - m) = ∑' j, e l j := fun l =>
        (Equiv.subLeft l).tsum_eq (e l)
      simp only [h2]
      rw [tsum_eq_sum (s := cov_S t)]
      · exact Finset.sum_congr rfl fun l _ => tsum_eq_sum fun j hj => hz _ _ (Or.inr hj)
      · intro l hl
        simp [hz l _ (Or.inl hl)]
    · intro k hk
      rw [H.conv_supp, mul_zero, ofReal_zero, zero_mul]
      rw [abs_div, abs_of_pos ht, le_div_iff₀ ht, one_mul]
      exact cov_notMem_S ht hk
  exact_mod_cast key.trans hR.symm

/-! ### Cosine and sine parts -/

/-- `Q'` as a polynomial in `λ`. -/
noncomputable def cov_A (h : ℝ → ℝ) (t v : ℝ) : ℝ[X] := ∑ k ∈ cov_S t, C (cov_a h t v k) * cov_T k

/-- `Q''/sin θ` as a polynomial in `λ`. -/
noncomputable def cov_B (h : ℝ → ℝ) (t v : ℝ) : ℝ[X] := ∑ k ∈ cov_S t, C (cov_a h t v k) * cov_U k

/-- `Q' = A(λ)`, `Q'' = sin θ · B(λ)`. -/
theorem cov_Q_parts (H : cov_Cut N h f) {t v : ℝ} (ht : 0 < t) (hv : |v| ≤ 1/2) (θ : ℝ) :
    (cov_Q h t v θ).re = (cov_A h t v).eval (2 - 2 * Real.cos θ) ∧
      (cov_Q h t v θ).im = Real.sin θ * (cov_B h t v).eval (2 - 2 * Real.cos θ) := by
  rw [cov_Q_sum H ht hv, Complex.re_sum, Complex.im_sum, cov_A, cov_B, eval_finsetSum,
    eval_finsetSum, Finset.mul_sum]
  constructor <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [eval_mul, eval_C, cov_T_eval, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [eval_mul, eval_C, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, ← cov_U_eval]; ring

/-- The identity for `sin²` in the text, `λ = 2 - 2 cos θ`. -/
theorem cov_sin_sq (θ : ℝ) : let x := 2 - 2 * Real.cos θ
    Real.sin θ ^ 2 = 1/4 * (x * (4 - x)) ∧
      1/4 * (x * (4 - x)) = 1/16 * (x * (4 - x) ^ 2 + (4 - x) * x ^ 2) := by
  intro x
  refine ⟨?_, by ring⟩
  rw [Real.sin_sq]; simp only [x]; ring

/-- The two factors from the sine part. -/
noncomputable def cov_D (h : ℝ → ℝ) (t v : ℝ) : ℝ[X] := C (1/4) * (4 - X) * cov_B h t v
/-- The two factors from the sine part. -/
noncomputable def cov_E (h : ℝ → ℝ) (t v : ℝ) : ℝ[X] := C (1/4) * X * cov_B h t v

/-- `A² + λ D² + (4 - λ) E²`. -/
noncomputable def cov_R (h : ℝ → ℝ) (t v : ℝ) : ℝ[X] :=
  cov_A h t v ^ 2 + X * cov_D h t v ^ 2 + (4 - X) * cov_E h t v ^ 2

/-- `|Q|²` is a sum of squares of polynomials in `λ`, times `1`, `λ` and `4 - λ`. -/
theorem cov_Q_sos (H : cov_Cut N h f) {t v : ℝ} (ht : 0 < t) (hv : |v| ≤ 1/2) (θ : ℝ) :
    let x := 2 - 2 * Real.cos θ
    ‖cov_Q h t v θ‖ ^ 2 = (cov_A h t v).eval x ^ 2 + x * (cov_D h t v).eval x ^ 2
      + (4 - x) * (cov_E h t v).eval x ^ 2 := by
  intro x
  obtain ⟨h1, h2⟩ := cov_Q_parts H ht hv θ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1, h2, cov_D, cov_E]
  simp only [eval_mul, eval_C, eval_sub, eval_X, eval_ofNat]
  have h3 := (cov_sin_sq θ).1
  linear_combination (cov_B h t v).eval x ^ 2 * h3

lemma cov_A_deg (h : ℝ → ℝ) (t v : ℝ) : (cov_A h t v).natDegree ≤ cov_K t :=
  natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_C_mul_le _ _).trans ((cov_T_deg k).trans (cov_mem_S.1 hk))

lemma cov_B_deg (h : ℝ → ℝ) (t v : ℝ) : (cov_B h t v).natDegree ≤ cov_K t - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_C_mul_le _ _).trans ((cov_U_deg k).trans (Nat.sub_le_sub_right (cov_mem_S.1 hk) 1))

/-- For `t ≤ 1` the sine part is zero: `Q` is a constant. -/
lemma cov_B_zero (h : ℝ → ℝ) (t v : ℝ) (h0 : cov_K t = 0) : cov_B h t v = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  have : k = 0 := by have := cov_mem_S.1 hk; omega
  subst this; simp [cov_U]

lemma cov_D_deg (h : ℝ → ℝ) (t v : ℝ) : (cov_D h t v).natDegree ≤ cov_K t := by
  by_cases h0 : cov_K t = 0
  · simp [cov_D, cov_B_zero h t v h0]
  · have h1 : (C (1/4) * (4 - X) : ℝ[X]).natDegree ≤ 1 := by compute_degree
    have := cov_B_deg h t v
    exact natDegree_mul_le.trans (by omega)

lemma cov_E_deg (h : ℝ → ℝ) (t v : ℝ) : (cov_E h t v).natDegree ≤ cov_K t := by
  by_cases h0 : cov_K t = 0
  · simp [cov_E, cov_B_zero h t v h0]
  · have h1 : (C (1/4) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    have := cov_B_deg h t v
    exact natDegree_mul_le.trans (by omega)

/-- With a further factor of range one: `t ≤ 1` gives a diagonal kernel, otherwise the range is
below `t + 1 ≤ 2t`. -/
lemma cov_K_range {t : ℝ} (ht : 0 < t) : cov_K t = 0 ∨ (1 < t ∧ (cov_K t : ℝ) + 1 < 2 * t) := by
  by_cases h0 : cov_K t = 0
  · exact Or.inl h0
  · right
    have h1 := cov_K_lt ht
    have h2 : (1:ℝ) ≤ cov_K t := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    constructor <;> linarith

/-! ### The identity for the polynomials -/

/-- Coefficientwise continuity of a family of polynomials. -/
def cov_CC (p : ℝ → ℝ[X]) : Prop := ∀ n, Continuous fun v => (p v).coeff n

lemma cov_CC.add {p q : ℝ → ℝ[X]} (hp : cov_CC p) (hq : cov_CC q) : cov_CC fun v => p v + q v :=
  fun n => by simp only [coeff_add]; exact (hp n).add (hq n)

lemma cov_CC.mul {p q : ℝ → ℝ[X]} (hp : cov_CC p) (hq : cov_CC q) : cov_CC fun v => p v * q v :=
  fun n => by
    simp only [coeff_mul]
    exact continuous_finsetSum _ fun x _ => (hp x.1).mul (hq x.2)

lemma cov_CC_const (p : ℝ[X]) : cov_CC fun _ => p := fun _ => continuous_const

lemma cov_CC_sum (H : cov_Cut N h f) (t : ℝ) (T : ℤ → ℝ[X]) :
    cov_CC fun v => ∑ k ∈ cov_S t, C (cov_a h t v k) * T k := fun n => by
  simp only [finsetSum_coeff, coeff_C_mul]
  exact continuous_finsetSum _ fun k _ => (cov_a_cont H t k).mul_const _

lemma cov_R_cc (H : cov_Cut N h f) (t : ℝ) : cov_CC fun v => cov_R h t v := by
  have hA : cov_CC fun v => cov_A h t v := cov_CC_sum H t _
  have hB : cov_CC fun v => cov_B h t v := cov_CC_sum H t _
  simp only [cov_R, cov_D, cov_E, pow_two]
  have hD := (cov_CC_const (C (1/4) * (4 - X))).mul hB
  have hE := (cov_CC_const (C (1/4) * X)).mul hB
  exact ((hA.mul hA).add ((cov_CC_const X).mul (hD.mul hD))).add ((cov_CC_const (4 - X)).mul (hE.mul hE))

lemma cov_R_deg (h : ℝ → ℝ) (t v : ℝ) : (cov_R h t v).natDegree ≤ 2 * cov_K t + 1 := by
  have h1 := cov_A_deg h t v
  have h2 := cov_D_deg h t v
  have h3 := cov_E_deg h t v
  have h4 : (4 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  have h5 : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
  have s1 : (cov_A h t v ^ 2).natDegree ≤ 2 * cov_K t + 1 := natDegree_pow_le.trans (by omega)
  have s2 : (cov_D h t v ^ 2).natDegree ≤ 2 * cov_K t := natDegree_pow_le.trans (by omega)
  have s3 : (cov_E h t v ^ 2).natDegree ≤ 2 * cov_K t := natDegree_pow_le.trans (by omega)
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le s1 ?_) ?_
  · exact natDegree_mul_le.trans (by omega)
  · exact natDegree_mul_le.trans (by omega)

/-- The identity `P_t = ∫ (A² + λD² + (4-λ)E²) dv` holds for the polynomials, coefficient by
coefficient. So it holds for every operator in the place of `λ`. -/
theorem cov_split_coeff (H : cov_Cut N h f) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (cov_P h t).coeff n = ∫ v in (-(1/2):ℝ)..(1/2), (cov_R h t v).coeff n := by
  set D := 2 * cov_K t + 2 with hD
  set p : ℝ[X] := ∑ i ∈ Finset.range D,
    C (∫ v in (-(1/2):ℝ)..(1/2), (cov_R h t v).coeff i) * X ^ i with hp
  have hev : ∀ x : ℝ, p.eval x = ∫ v in (-(1/2):ℝ)..(1/2), (cov_R h t v).eval x := by
    intro x
    have h1 : ∀ v, (cov_R h t v).eval x = ∑ i ∈ Finset.range D, (cov_R h t v).coeff i * x ^ i :=
      fun v => eval_eq_sum_range' (by have := cov_R_deg h t v; omega) x
    simp only [h1]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      ((cov_R_cc H t i).mul_const _).intervalIntegrable _ _, hp, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_mul_const]; simp
  have heq : cov_P h t = p := by
    refine eq_of_infinite_eval_eq _ _ ((Set.Icc_infinite (by norm_num : (0:ℝ) < 4)).mono ?_)
    intro x hx
    obtain ⟨θ, rfl⟩ := cov_exists_angle hx.1 hx.2
    change _ = _
    rw [← cov_phi_eq_P H hN ht, cov_split H hN ht, hev]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [cov_Q_sos H ht (cov_abs_half hv), cov_R]; simp
  by_cases hn : n < D
  · conv_lhs => rw [heq, hp]
    simp [coeff_X_pow, hn]
  · have h1 := cov_P_natDegree_le h t
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have : ∀ v, (cov_R h t v).coeff n = 0 := fun v =>
      coeff_eq_zero_of_natDegree_lt (by have := cov_R_deg h t v; omega)
    simp [this]

end Rg
