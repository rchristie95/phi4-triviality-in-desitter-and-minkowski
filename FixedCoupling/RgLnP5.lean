import FixedCoupling.RgLnP4
import FixedCoupling.RgLnC2
/-!
Package S4a, the consequence of Lemma 2 in `laststep.md`: `‖∑_{x ∈ B} c_x (P_x - E P_x)‖_q` for `P_x = ∏_i D^{l_i} ζ(x)`.
-/
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
local notation "ℝ≥0∞" => ENNReal
namespace Rg

/-- The bound (Γ2) as a hypothesis on a covariance matrix; `ln_cov_dec` gives it for `Γ`. -/
def ln_Dec {n : ℕ} [NeZero n] (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (C r : ℝ) (K : ℕ) : Prop :=
  ∀ l l' : List (Fin 4 × Bool), l.length + l'.length ≤ K → ∀ x x' : norm_Site 4 n,
    |mom_DD Γ l l' x x'| ≤ C * ((r + cov_len (x' - x)) ^ (l.length + l'.length + 2))⁻¹

section
variable {V : Type} [Fintype V] [DecidableEq V] {I : Type}

lemma ln_ga_mean_le (S : Matrix V V ℝ) (L : I → (V → ℝ) →L[ℝ] ℝ) (B : Finset I) :
    |∫ w, ∏ i ∈ B, L i w ∂(mom_ga S)| ≤ ln_M B.card * ∏ i ∈ B, √(∫ w, L i w * L i w ∂(mom_ga S)) := by
  have h := ln_mean_le (X := Unit) (fun i _ => ln_vec S (L i)) B ()
  rw [ln_ga_std S (by fun_prop)]
  simp only [ln_mean, ln_pr, ln_vec_apply] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← ln_vec_inner, norm_eq_sqrt_real_inner]

lemma ln_ga_odd (S : Matrix V V ℝ) (L : I → (V → ℝ) →L[ℝ] ℝ) {B : Finset I} (hB : Odd B.card) :
    ∫ w, ∏ i ∈ B, L i w ∂(mom_ga S) = 0 := by
  have h := ln_mean_odd (X := Unit) (fun i _ => ln_vec S (L i)) hB ()
  rw [ln_ga_std S (by fun_prop)]
  simpa only [ln_mean, ln_pr, ln_vec_apply] using h
end

section
variable {n : ℕ} [NeZero n]

/-- `ζ ↦ D^l ζ(x)`. -/
noncomputable def ln_ev (l : List (Fin 4 × Bool)) (x : norm_Site 4 n) : (norm_Site 4 n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj x : (norm_Site 4 n → ℝ) →ₗ[ℝ] ℝ).comp (mom_D l))

@[simp] lemma ln_ev_apply (l : List (Fin 4 × Bool)) (x : norm_Site 4 n) (z : norm_Site 4 n → ℝ) : ln_ev l x z = mom_D l z x := rfl

/-- `mom_DD` is the covariance of the differences. -/
lemma ln_ev_cov {S : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ} (hS : S.PosSemidef) (l l' : List (Fin 4 × Bool)) (x x' : norm_Site 4 n) :
    ∫ z, mom_D l z x * mom_D l' z x' ∂(mom_ga S) = mom_DD S l l' x x' := by
  have hi : ∀ v w, Integrable (fun z : norm_Site 4 n → ℝ => z v * z w) (mom_ga S) := fun v w => by
    have h1 := (IsGaussian.memLp_dual (mom_ga S) (ContinuousLinearMap.proj v : (norm_Site 4 n → ℝ) →L[ℝ] ℝ) 2 (by simp))
    have h2 := (IsGaussian.memLp_dual (mom_ga S) (ContinuousLinearMap.proj w : (norm_Site 4 n → ℝ) →L[ℝ] ℝ) 2 (by simp))
    exact h1.integrable_mul h2
  have h : ∀ z, mom_D l z x * mom_D l' z x' = ∑ v', ∑ v, mom_D l (Pi.single v 1) x * mom_D l' (Pi.single v' 1) x' * (z v * z v') := fun z => by
    rw [mom_lin (mom_D l) z x, mom_lin (mom_D l') z x', sum_mul_sum, sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  simp only [h]
  rw [mom_DD_eq, integral_finsetSum _ fun v' _ => integrable_finsetSum _ fun v _ => (hi v v').const_mul _]
  refine sum_congr rfl fun v' _ => ?_
  rw [integral_finsetSum _ fun v _ => (hi v v').const_mul _, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [integral_const_mul, mom_ga_cov hS]; ring

/-- `P_x = ∏_i D^{l_i} ζ(x)` minus its mean, summed with coefficients. -/
noncomputable def ln_poly {m : ℕ} (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (l : Fin m → List (Fin 4 × Bool)) (c : norm_Site 4 n → ℝ)
    (z : norm_Site 4 n → ℝ) : ℝ := ∑ x, c x * (∏ i, mom_D (l i) z x - ∫ w, ∏ i, mom_D (l i) w x ∂(mom_ga Γ))

/-- The constant for `m` fields. -/
noncomputable def ln_Cp (q C : ℝ) (m : ℕ) : ℝ :=
  (ln_Dn q m).toReal * 2 ^ m * √(1000 * (∑ k ∈ range (m + 1), ln_M k) ^ 2 * C ^ m)

/-- **The consequence of Lemma 2.** `R` bounds `∑_{x,y} |E D^J P|²` per point `x` for every admissible set `J` of contracted fields. -/
theorem ln_poly_bound {Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ} (hΓ : Γ.PosSemidef) {C r T : ℝ} {K m : ℕ} (hC : 1 ≤ C)
    (hr : 1/2 ≤ r) (hrT : r ≤ T) (hD : ln_Dec Γ C r K) (l : Fin m → List (Fin 4 × Bool)) (hl : ∀ i, 2 * (l i).length ≤ K)
    (B : Finset (norm_Site 4 n)) (hB : ∀ x ∈ B, ∀ y ∈ B, (cov_len (y - x) : ℝ) < T) (c : norm_Site 4 n → ℝ) (hc : ∀ x, |c x| ≤ 1)
    (hc0 : ∀ x ∉ B, c x = 0) {R : ℝ} (hR : ∀ J : Finset (Fin m), J.Nonempty → Even (Jᶜ).card →
      (r ^ (2 * ∑ i ∈ Jᶜ, ((l i).length + 1)))⁻¹ * ln_W r T (2 * ∑ i ∈ J, ((l i).length + 1)) ≤ R) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (ln_poly Γ l c) (ENNReal.ofReal q) (mom_ga Γ) ≤ ENNReal.ofReal (ln_Cp q C m * √(B.card * R)) := by
  classical
  have hr0 : 0 < r := by linarith
  have hC0 : 0 ≤ C := by linarith
  set μ := mom_ga Γ with hμ
  set M := ∑ k ∈ range (m + 1), ln_M k with hM
  have hMk : ∀ B : Finset (Fin m), ln_M B.card ≤ M := fun B =>
    single_le_sum (f := ln_M) (fun k _ => zero_le_one.trans (ln_M_one k)) (mem_range.2 (Nat.lt_succ_of_le (by simpa using card_le_univ B)))
  have hM1 : 0 ≤ M := (zero_le_one.trans (ln_M_one _)).trans (hMk ∅)
  have h := ln_prod_ga Γ (fun i x => ln_ev (l i) x) c univ hq
  simp only [ln_ev_apply] at h
  set s : Fin m → ℝ := fun i => √C * (r ^ ((l i).length + 1))⁻¹ with hs
  have hsd : ∀ i x, √(∫ w, mom_D (l i) w x * mom_D (l i) w x ∂μ) ≤ s i := fun i x => by
    rw [ln_ev_cov hΓ]
    have h1 := (le_abs_self _).trans (hD (l i) (l i) (by have := hl i; omega) x x)
    have h0 : (cov_len (x - x) : ℝ) = 0 := by simp [cov_len]
    rw [h0, add_zero] at h1
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hC0, hs]
    congr 1
    rw [show r ^ ((l i).length + (l i).length + 2) = (r ^ ((l i).length + 1)) ^ 2 by ring, ← inv_pow, Real.sqrt_sq (by positivity)]
  have hs0 : ∀ i, 0 ≤ s i := fun i => by positivity
  have hmean : ∀ (D : Finset (Fin m)) x, |∫ w, ∏ i ∈ D, mom_D (l i) w x ∂μ| ≤ M * ∏ i ∈ D, s i := fun D x => by
    refine (ln_ga_mean_le Γ (fun i => ln_ev (l i) x) D).trans ?_
    simp only [ln_ev_apply]
    exact mul_le_mul (hMk D) (prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ => hsd i x) (prod_nonneg fun i _ => Real.sqrt_nonneg _) hM1
  -- one set `J`
  have key : ∀ J : Finset (Fin m), J.Nonempty → (∑ x, ∑ y, (∫ w, ∏ i ∈ univ \ J, mom_D (l i) w x ∂μ) * (∫ w, ∏ i ∈ univ \ J, mom_D (l i) w y ∂μ) *
      (c x * c y) * ∏ i ∈ J, ∫ w, mom_D (l i) w x * mom_D (l i) w y ∂μ) ≤ 1000 * M ^ 2 * C ^ m * (B.card * R) := by
    intro J hJ
    rw [← compl_eq_univ_sdiff]
    have hR0 : 0 ≤ R := by
      refine le_trans ?_ (hR univ ?_ (by simp))
      · exact mul_nonneg (by positivity) (ln_W_nonneg hr0 hrT _)
      · obtain ⟨j, hj⟩ := hJ; exact ⟨j, mem_univ j⟩
    rcases Nat.even_or_odd (Jᶜ).card with he | ho
    swap
    · have h0 : ∀ x, ∫ w, ∏ i ∈ Jᶜ, mom_D (l i) w x ∂μ = 0 := fun x => ln_ga_odd Γ (fun i => ln_ev (l i) x) ho
      simp only [h0, zero_mul, sum_const_zero]
      have : 0 ≤ C ^ m := by positivity
      positivity
    set e := 2 * ∑ i ∈ J, ((l i).length + 1) with he'
    have he2 : 2 ≤ e := by
      obtain ⟨j, hj⟩ := hJ
      have := single_le_sum (f := fun i => (l i).length + 1) (fun _ _ => Nat.zero_le _) hj
      omega
    set Q := M ^ 2 * C ^ m * (r ^ (2 * ∑ i ∈ Jᶜ, ((l i).length + 1)))⁻¹ with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hterm : ∀ x y, (∫ w, ∏ i ∈ Jᶜ, mom_D (l i) w x ∂μ) * (∫ w, ∏ i ∈ Jᶜ, mom_D (l i) w y ∂μ) * (c x * c y) *
        ∏ i ∈ J, ∫ w, mom_D (l i) w x * mom_D (l i) w y ∂μ ≤ if x ∈ B ∧ y ∈ B then Q * ((r + cov_len (y - x)) ^ e)⁻¹ else 0 := by
      intro x y
      split_ifs with hxy
      swap
      · rcases not_and_or.1 hxy with h1 | h1 <;> simp [hc0 _ h1]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_prod]
      have h1 : ∏ i ∈ J, |∫ w, mom_D (l i) w x * mom_D (l i) w y ∂μ| ≤ C ^ J.card * ((r + cov_len (y - x)) ^ e)⁻¹ := by
        refine (prod_le_prod₀ (g := fun i => C * ((r + cov_len (y - x)) ^ (2 * ((l i).length + 1)))⁻¹) (fun i _ => abs_nonneg _) fun i _ => ?_).trans (le_of_eq ?_)
        · rw [ln_ev_cov hΓ]
          refine (hD (l i) (l i) (by have := hl i; omega) x y).trans (le_of_eq ?_)
          congr 3; ring
        · rw [prod_mul_distrib, prod_const, prod_inv_distrib, prod_pow_eq_pow_sum, he', mul_sum]
      have h2 : |c x| * |c y| ≤ 1 := mul_le_one₀ (hc x) (abs_nonneg _) (hc y)
      have hS0 : 0 ≤ M * ∏ i ∈ Jᶜ, s i := mul_nonneg hM1 (prod_nonneg fun i _ => hs0 i)
      calc _ ≤ (M * ∏ i ∈ Jᶜ, s i) * (M * ∏ i ∈ Jᶜ, s i) * 1 * (C ^ J.card * ((r + cov_len (y - x)) ^ e)⁻¹) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul (hmean _ x) (hmean _ y) (abs_nonneg _) hS0) h2 (by positivity) (by positivity)) h1
              (prod_nonneg fun i _ => abs_nonneg _) (by positivity)
        _ = Q * ((r + cov_len (y - x)) ^ e)⁻¹ := by
            have h3 : (∏ i ∈ Jᶜ, s i) * (∏ i ∈ Jᶜ, s i) = C ^ (Jᶜ).card * (r ^ (2 * ∑ i ∈ Jᶜ, ((l i).length + 1)))⁻¹ := by
              rw [← prod_mul_distrib, ← prod_const, mul_sum, ← prod_pow_eq_pow_sum, ← prod_inv_distrib, ← prod_mul_distrib]
              refine prod_congr rfl fun i _ => ?_
              rw [hs, pow_mul']
              have := Real.mul_self_sqrt hC0
              calc _ = (√C * √C) * ((r ^ ((l i).length + 1)) ^ 2)⁻¹ := by rw [sq, mul_inv]; ring
                _ = _ := by rw [this]
            have h4 : C ^ m = C ^ (Jᶜ).card * C ^ J.card := by rw [← pow_add, card_compl_add_card, Fintype.card_fin]
            rw [hQ, h4]
            linear_combination M ^ 2 * C ^ J.card * ((r + cov_len (y - x)) ^ e)⁻¹ * h3
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hterm x y).trans ?_
    have h5 : ∀ x, ∑ y, (if x ∈ B ∧ y ∈ B then Q * ((r + cov_len (y - x)) ^ e)⁻¹ else 0) ≤ if x ∈ B then Q * (1000 * ln_W r T e) else 0 := by
      intro x
      by_cases hx : x ∈ B
      · simp only [hx, true_and, ite_true]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hQ0
        have e7 : ∑ y ∈ B, ((r + cov_len (y - x)) ^ e)⁻¹ = ∑ z ∈ B.map (Equiv.subRight x).toEmbedding, ((r + cov_len z) ^ e)⁻¹ := by
          rw [sum_map]; rfl
        rw [e7]
        refine ln_sum_W hr hrT he2 _ fun z hz => ?_
        obtain ⟨y, hy, rfl⟩ := mem_map.1 hz
        exact hB x hx y hy
      · simp [hx]
    refine (sum_le_sum fun x _ => h5 x).trans ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    have h6 := hR J hJ he
    calc _ = (B.card * (1000 * M ^ 2 * C ^ m)) * ((r ^ (2 * ∑ i ∈ Jᶜ, ((l i).length + 1)))⁻¹ * ln_W r T e) := by rw [hQ]; ring
      _ ≤ (B.card * (1000 * M ^ 2 * C ^ m)) * R := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  refine h.trans ?_
  rw [card_univ, Fintype.card_fin]
  have h7 : ∑ J ∈ (univ : Finset (Fin m)).powerset.erase ∅, ENNReal.ofReal √(∑ x, ∑ y,
        (∫ w, ∏ i ∈ univ \ J, mom_D (l i) w x ∂μ) * (∫ w, ∏ i ∈ univ \ J, mom_D (l i) w y ∂μ) * (c x * c y) *
          ∏ i ∈ J, ∫ w, mom_D (l i) w x * mom_D (l i) w y ∂μ) ≤
      (2 ^ m : ℕ) * ENNReal.ofReal √(1000 * M ^ 2 * C ^ m * (B.card * R)) := by
    refine (sum_le_card_nsmul _ _ _ fun J hJ => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (key J ?_))).trans ?_
    · exact nonempty_iff_ne_empty.2 (ne_of_mem_erase hJ)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_left ?_ _
      have : ((univ : Finset (Fin m)).powerset.erase ∅).card ≤ 2 ^ m := (card_le_card (erase_subset _ _)).trans (by simp)
      exact_mod_cast this
  refine (mul_le_mul_right h7 _).trans (le_of_eq ?_)
  rw [ln_Cp, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal (ln_Dn_ne q m), Real.sqrt_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  push_cast
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]; ring
end
end Rg
