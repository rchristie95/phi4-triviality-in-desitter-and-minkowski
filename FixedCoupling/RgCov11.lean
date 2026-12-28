import FixedCoupling.RgCov10

/-!
notes/t3_covariance.md, Section 2, Lemma 1 (b) on `ℤ⁴`: `cov_lemma1b`, for any `T` as upper limit (the text has
`T_j < T ≤ T_{j+1}`) and real `L ≥ 2`. `d_j = 2^{-(j-j_m)₊}`; of the interval of `a` in the text only
`L^{2j} a ≥ L^{2(j-j_m)}/2` for `j > j_m` is used, and this is the hypothesis. For `a = 0` take `j_m = j`.
-/

open MeasureTheory Filter Topology Polynomial
open scoped Real

namespace Rg

variable {N : ℕ} {h f : ℝ → ℝ}

/-! ### Differences and integrals -/

section diffs
variable {G : Type*} [Add G]

lemma cov_diffs_integral {g : ℝ → G → ℝ} {s : Set ℝ} (hg : ∀ z, IntegrableOn (fun t => g t z) s)
    (as : List G) (z : G) : IntegrableOn (fun t => cov_diffs as (g t) z) s ∧
      cov_diffs as (fun z => ∫ t in s, g t z) z = ∫ t in s, cov_diffs as (g t) z := by
  induction as generalizing z with
  | nil => exact ⟨hg z, rfl⟩
  | cons a as ih =>
    refine ⟨(ih _).1.sub (ih _).1, ?_⟩
    rw [cov_diffs, cov_diff, (ih _).2, (ih _).2, ← integral_sub (ih _).1 (ih _).1]
    rfl

lemma cov_diffs_mul (c : ℝ) (g : G → ℝ) (as : List G) (z : G) :
    cov_diffs as (fun z => c * g z) z = c * cov_diffs as g z := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih => rw [cov_diffs, cov_diff, ih, ih, cov_diffs, cov_diff, mul_sub]

lemma cov_diffs_bound {g : G → ℝ} {B : ℝ} (hB : ∀ z, |g z| ≤ B) (as : List G) (z : G) :
    |cov_diffs as g z| ≤ 2 ^ as.length * B := by
  induction as generalizing z with
  | nil => simpa [cov_diffs] using hB z
  | cons a as ih =>
    rw [cov_diffs, cov_diff, List.length_cons, pow_succ]
    refine (abs_sub _ _).trans ?_
    linarith [ih (z + a), ih z]

end diffs

lemma cov_Gam_diffs (H : cov_Cut N h f) (aD a : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1)
    (as : List (Fin 4 → ℤ)) (z : Fin 4 → ℤ) :
    IntegrableOn (fun t => t * cov_diffs as (cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t)) z)
      (Set.Ioc T1 T2) ∧
    cov_diffs as (cov_Gam h f cov_unitZ aD a T1 T2) z = (7 * cov_c f * (1 + aD))⁻¹ *
      ∫ t in Set.Ioc T1 T2, t * cov_diffs as (cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t)) z := by
  have h1 := cov_diffs_integral
    (fun z => cov_Gam_int (T2 := T2) H cov_unitZ (1/7) (a / (1 + aD)) hT z) as z
  simp only [cov_diffs_mul] at h1
  refine ⟨h1.1, ?_⟩
  rw [← h1.2, ← cov_diffs_mul]
  rfl

lemma cov_q_le {c aD : ℝ} (hc : 0 < c) (hD : |aD| ≤ 1/2) :
    0 ≤ (7 * c * (1 + aD))⁻¹ ∧ (7 * c * (1 + aD))⁻¹ ≤ c⁻¹ := by
  have hD' := abs_le.1 hD
  have : 0 < 1 + aD := by linarith
  refine ⟨by positivity, inv_anti₀ hc ?_⟩
  nlinarith

lemma cov_rpow_int {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun t : ℝ => (t ^ (k + 3))⁻¹) (Set.Ioi c) ∧
      ∫ t in Set.Ioi c, (t ^ (k + 3))⁻¹ ≤ (c ^ (k + 2))⁻¹ := by
  have e : ∀ t ∈ Set.Ioi c, t ^ (-((k:ℝ) + 3)) = (t ^ (k + 3))⁻¹ := fun t ht => by
    have ht : 0 < t := hc.trans ht
    rw [Real.rpow_neg ht.le]; congr 1
    exact_mod_cast Real.rpow_natCast t (k + 3)
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hlt : -((k:ℝ) + 3) < -1 := by linarith
  refine ⟨(integrableOn_Ioi_rpow_of_lt hlt hc).congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt hlt hc]
  have e2 : c ^ (-((k:ℝ) + 3) + 1) = (c ^ (k + 2))⁻¹ := by
    rw [show -((k:ℝ) + 3) + 1 = -((k + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hc.le,
      Real.rpow_natCast]
  rw [e2, show -(c ^ (k + 2))⁻¹ / (-((k:ℝ) + 3) + 1) = (c ^ (k + 2))⁻¹ / (k + 2) by
    rw [show -((k:ℝ) + 3) + 1 = -(k + 2) by ring, neg_div_neg_eq]]
  exact div_le_self (by positivity) (by linarith)

/-! ### Lemma 1 (b) -/

/-- **Lemma 1 (b), `j ≥ 1`**: `|D^α D^β Γ_{T₁,T₂}| ≤ C T₁^{-2-k} (1 + T₁² a)⁻¹` for `T₁ ≥ 1/2`,
`k = |α| + |β| ≤ 2N - 7`. -/
theorem cov_Gam_bound (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {k : ℕ} (hk : k + 7 ≤ 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ aD a T1 T2 : ℝ, |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ T1 →
      ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length = k → ∀ z,
      |cov_diffs as (cov_Gam h f cov_unitZ aD a T1 T2) z| ≤ C / (T1 ^ (k + 2) * (1 + T1 ^ 2 * a)) := by
  obtain ⟨C, hC0, hC⟩ := cov_ker_decay H hk
  have hc := H.c_pos (by omega) h0
  refine ⟨(cov_c f)⁻¹ * C, by positivity, fun aD a T1 T2 hD ha ha1 hT as has hlen z => ?_⟩
  have hT0 : 0 < T1 := by linarith
  obtain ⟨hi, he⟩ := cov_Gam_diffs (T2 := T2) H aD a hT0.le as z
  obtain ⟨hq0, hq1⟩ := cov_q_le hc hD
  obtain ⟨hr1, hr2⟩ := cov_rpow_int hT0 k
  have hd : 0 < 1 + T1 ^ 2 * a := by positivity
  rw [he, abs_mul, abs_of_nonneg hq0, mul_div_assoc]
  have hbd : |∫ t in Set.Ioc T1 T2, t * cov_diffs as
      (cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t)) z| ≤
      C / (T1 ^ (k + 2) * (1 + T1 ^ 2 * a)) := by
    have hG : IntegrableOn (fun t : ℝ => C / (1 + T1 ^ 2 * a) * (t ^ (k + 3))⁻¹) (Set.Ioi T1) :=
      hr1.const_mul _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hG.mono_set Set.Ioc_subset_Ioi_self) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := hT0.trans ht.1
      have h1 := hC aD a t hD ha ha1 (hT.trans ht.1.le) as has hlen z
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
      refine (mul_le_mul_of_nonneg_left h1 ht0.le).trans ?_
      have h2 : 1 + T1 ^ 2 * a ≤ 1 + t ^ 2 * a := by
        have : T1 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hT0.le ht.1.le 2
        nlinarith
      calc t * (C / (t ^ (k + 4) * (1 + t ^ 2 * a))) = C / (1 + t ^ 2 * a) * (t ^ (k + 3))⁻¹ := by
            rw [pow_succ t (k + 3)]; field_simp
        _ ≤ _ := by gcongr
    · refine (setIntegral_mono_set hG ?_ (ae_of_all _ Set.Ioc_subset_Ioi_self)).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := hT0.trans ht
        simp only [Pi.zero_apply]; positivity
      · rw [integral_const_mul]
        calc _ ≤ C / (1 + T1 ^ 2 * a) * (T1 ^ (k + 2))⁻¹ := by gcongr
          _ = _ := by field_simp
  exact mul_le_mul hq1 hbd (abs_nonneg _) (by positivity)

/-- An integrable bound of the `t`-integrand on all of `(0,∞)`. -/
lemma cov_dominate (H : cov_Cut N h f) {k : ℕ} (hk : k + 7 ≤ 2 * N) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioi 0) ∧ (∀ t, 0 < t → 0 ≤ g t) ∧
      ∀ aD a t : ℝ, |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 0 < t → ∀ as : List (Fin 4 → ℤ),
      (∀ b ∈ as, cov_IsStep b) → as.length = k → ∀ z,
      |t * cov_diffs as (cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t)) z| ≤ g t := by
  obtain ⟨C, hC0, hC⟩ := cov_ker_decay H hk
  set A := 2 ^ k * |cov_conv h h 0| with hA
  refine ⟨fun t => if t ≤ 1 then A else C * (t ^ (k + 3))⁻¹, ?_, ?_, ?_⟩
  · rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)), integrableOn_union]
    constructor
    · exact (integrableOn_const (C := A) (by simp)).congr_fun
        (fun t ht => by simp [ht.2]) measurableSet_Ioc
    · have h1 : IntegrableOn (fun t : ℝ => C * (t ^ (k + 3))⁻¹) (Set.Ioi 1) :=
        (cov_rpow_int one_pos k).1.const_mul C
      exact h1.congr_fun (fun t ht => by simp [not_le.2 (Set.mem_Ioi.1 ht)]) measurableSet_Ioi
  · intro t ht
    simp only; split_ifs <;> positivity
  · intro aD a t hD ha ha1 ht as has hlen z
    simp only
    split_ifs with h1
    · have h2 : ∀ z, |t * cov_ker cov_unitZ (1/7) (a / (1 + aD)) (cov_P h t) z| ≤
          |cov_conv h h 0| := fun z => by
        have hS : cov_S ((1:ℕ):ℝ) = {0} := by simp [cov_S, cov_K]
        rw [cov_ker_P H _ _ _ ht (by simpa using h1 : t ≤ ((1:ℕ):ℝ)), hS, Finset.sum_singleton,
          Int.cast_zero, zero_div, abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        have h3 : cov_T 0 = 1 := by simp [cov_T]
        rw [cov_ker, h3, map_one, ← cov_s_zero, cov_s, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        split_ifs <;> simp
      rw [← cov_diffs_mul, hA, ← hlen]
      exact cov_diffs_bound h2 as z
    · push Not at h1
      have h2 := hC aD a t hD ha ha1 (by linarith) as has hlen z
      rw [abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left h2 ht.le).trans ?_
      have h3 : 1 ≤ 1 + t ^ 2 * a := by nlinarith [mul_nonneg (sq_nonneg t) ha]
      calc t * (C / (t ^ (k + 4) * (1 + t ^ 2 * a))) = C / (1 + t ^ 2 * a) * (t ^ (k + 3))⁻¹ := by
            rw [pow_succ t (k + 3)]; field_simp
        _ ≤ C / 1 * (t ^ (k + 3))⁻¹ := by gcongr
        _ = _ := by rw [div_one]

/-- **Lemma 1 (b), `j = 0`**: the piece with `0 < t ≤ T₂` and its differences are bounded. -/
theorem cov_Gam_bound0 (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {k : ℕ} (hk : k + 7 ≤ 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ aD a T2 : ℝ, |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 →
      ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length = k → ∀ z,
      |cov_diffs as (cov_Gam h f cov_unitZ aD a 0 T2) z| ≤ C := by
  obtain ⟨g, hg, hg0, hgb⟩ := cov_dominate H hk
  have hc := H.c_pos (by omega) h0
  have hnn : 0 ≤ ∫ t in Set.Ioi (0:ℝ), g t := setIntegral_nonneg measurableSet_Ioi fun t ht => hg0 t ht
  refine ⟨(cov_c f)⁻¹ * ∫ t in Set.Ioi (0:ℝ), g t, by positivity,
    fun aD a T2 hD ha ha1 as has hlen z => ?_⟩
  obtain ⟨_, he⟩ := cov_Gam_diffs (T2 := T2) H aD a le_rfl as z
  obtain ⟨hq0, hq1⟩ := cov_q_le hc hD
  rw [he, abs_mul, abs_of_nonneg hq0]
  refine mul_le_mul hq1 ?_ (abs_nonneg _) (by positivity)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hg.mono_set Set.Ioc_subset_Ioi_self) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hgb aD a t hD ha ha1 ht.1 as has hlen z
  · refine setIntegral_mono_set hg ?_ (ae_of_all _ Set.Ioc_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hg0 t ht

/-- The lower end of the integral for step `j`: zero for `j = 0`, `σL^j/2` otherwise. -/
noncomputable def cov_Tj (L σ : ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else σ * L ^ j / 2

/-- **Lemma 1 (b) in the form of the text**, on `ℤ⁴`: for `L ≥ 2`, `σ ∈ (L⁻¹, 1]`, at most `K ≤ 2N - 7`
differences, and any upper limit `T` of the integral,
`|D^α D^β Γ_{j+1}| ≤ C σ^{-2-k} d_j L^{-(2+k)j}`, `d_j = 2^{-(j - j_m)₊}`. The interval of `a` in the
text gives `L^{2j} a ≥ L^{2(j - j_m)}/2` for `j > j_m`, which is all that is used of it. -/
theorem cov_lemma1b (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {K : ℕ} (hK : K + 7 ≤ 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (L σ aD a T : ℝ) (j jm : ℕ), 2 ≤ L → L⁻¹ < σ → σ ≤ 1 → |aD| ≤ 1/2 → 0 ≤ a →
      a ≤ 1 → (jm < j → 1/2 * L ^ (2 * (j - jm)) ≤ L ^ (2 * j) * a) →
      ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ K → ∀ z,
      |cov_diffs as (cov_Gam h f cov_unitZ aD a (cov_Tj L σ j) T) z| ≤
        C * (σ ^ (2 + as.length))⁻¹ * (2 ^ (j - jm))⁻¹ * (L ^ ((2 + as.length) * j))⁻¹ := by
  have hA := fun k : Fin (K + 1) => cov_Gam_bound H h0 (k := k) (by omega)
  have hB := fun k : Fin (K + 1) => cov_Gam_bound0 H h0 (k := k) (by omega)
  choose A hA0 hA using hA
  choose B hB0 hB using hB
  refine ⟨∑ k, (B k + 2 ^ ((k:ℕ) + 2) * 8 * A k), Finset.sum_nonneg fun k _ => by
    have := hA0 k; have := hB0 k; positivity, ?_⟩
  intro L σ aD a T j jm hL hσ hσ1 hD ha ha1 hjm as has hlen z
  set k : Fin (K + 1) := ⟨as.length, by omega⟩ with hk
  have hkv : (k:ℕ) = as.length := rfl
  have hL0 : 0 < L := by linarith
  have hσ0 : 0 < σ := (inv_pos.2 hL0).trans hσ
  have hsum : B k + 2 ^ ((k:ℕ) + 2) * 8 * A k ≤ ∑ k, (B k + 2 ^ ((k:ℕ) + 2) * 8 * A k) :=
    Finset.single_le_sum (f := fun k : Fin (K + 1) => B k + 2 ^ ((k:ℕ) + 2) * 8 * A k)
      (fun k _ => by have := hA0 k; have := hB0 k; positivity) (Finset.mem_univ k)
  have hAk := hA0 k
  have hBk := hB0 k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsum (by positivity)) (by positivity)) (by positivity))
  by_cases hj : j = 0
  · subst hj
    have h1 := hB k aD a T hD ha ha1 as has rfl z
    rw [cov_Tj, ite_eq_left rfl]
    refine h1.trans ?_
    simp only [Nat.zero_sub, pow_zero, inv_one, mul_one, mul_zero]
    have h2 : 1 ≤ (σ ^ (2 + as.length))⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hσ0.le hσ1)
    have h3 : 0 ≤ 2 ^ ((k:ℕ) + 2) * 8 * A k := by positivity
    nlinarith
  · have hLj : L ≤ L ^ j := le_self_pow₀ (by linarith) hj
    have hσL : 1 ≤ σ * L := by
      have := mul_lt_mul_of_pos_right hσ hL0
      rw [inv_mul_cancel₀ hL0.ne'] at this; exact this.le
    have hT : 1/2 ≤ σ * L ^ j / 2 := by nlinarith
    have h1 := hA k aD a (σ * L ^ j / 2) T hD ha ha1 hT as has rfl z
    rw [cov_Tj, ite_eq_right hj]
    refine h1.trans ?_
    -- the factor `d_j`
    have hd : (2:ℝ) ^ (j - jm) ≤ 8 * (1 + (σ * L ^ j / 2) ^ 2 * a) := by
      have hnn : 0 ≤ (σ * L ^ j / 2) ^ 2 * a := by positivity
      by_cases hjj : jm < j
      · obtain ⟨n, hn⟩ : ∃ n, j - jm = n + 1 := ⟨j - jm - 1, by omega⟩
        have h2 := hjm hjj
        rw [hn] at h2 ⊢
        have h3 : (σ * L ^ j / 2) ^ 2 * a = σ ^ 2 / 4 * (L ^ (2 * j) * a) := by
          rw [pow_mul']; ring
        have h4 : σ ^ 2 / 4 * (1/2 * L ^ (2 * (n + 1))) = (σ * L) ^ 2 / 8 * L ^ (2 * n) := by ring
        have h5 : L ^ (2 * n) / 8 ≤ (σ * L ^ j / 2) ^ 2 * a := by
          rw [h3]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
          rw [h4]
          have : 1 ≤ (σ * L) ^ 2 := one_le_pow₀ hσL
          have h6 : 0 ≤ L ^ (2 * n) := by positivity
          nlinarith
        have h6 : (2:ℝ) ^ (2 * n) ≤ L ^ (2 * n) := pow_le_pow_left₀ (by norm_num) hL _
        have h7 : (2:ℝ) ^ (n + 1) ≤ 8 + 2 ^ (2 * n) := by
          rw [pow_succ, mul_comm 2 n, pow_mul]
          nlinarith [sq_nonneg ((2:ℝ) ^ n - 1)]
        linarith
      · rw [Nat.sub_eq_zero_of_le (not_lt.1 hjj), pow_zero]; linarith
    set D := 1 + (σ * L ^ j / 2) ^ 2 * a with hDdef
    have hD0 : 0 < D := by
      have : (0:ℝ) < 2 ^ (j - jm) := by positivity
      linarith
    have h2 : (σ * L ^ j / 2) ^ ((k:ℕ) + 2) =
        σ ^ (2 + as.length) * L ^ ((2 + as.length) * j) / 2 ^ ((k:ℕ) + 2) := by
      rw [div_pow, mul_pow, ← pow_mul, hkv]
      congr 2
      · congr 1; ring
      · congr 1; ring
    have h3 : D⁻¹ ≤ 8 * (2 ^ (j - jm))⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hD0, mul_assoc, mul_comm, mul_assoc, ← div_eq_inv_mul,
        le_div_iff₀ (by positivity)]
      linarith
    rw [h2]
    have e : A k / (σ ^ (2 + as.length) * L ^ ((2 + as.length) * j) / 2 ^ ((k:ℕ) + 2) * D) =
        2 ^ ((k:ℕ) + 2) * A k * (σ ^ (2 + as.length))⁻¹ * D⁻¹ * (L ^ ((2 + as.length) * j))⁻¹ := by
      field_simp
    rw [e]
    calc _ ≤ 2 ^ ((k:ℕ) + 2) * A k * (σ ^ (2 + as.length))⁻¹ * (8 * (2 ^ (j - jm))⁻¹) *
          (L ^ ((2 + as.length) * j))⁻¹ := by gcongr
      _ = (2 ^ ((k:ℕ) + 2) * 8 * A k) * (σ ^ (2 + as.length))⁻¹ * (2 ^ (j - jm))⁻¹ *
          (L ^ ((2 + as.length) * j))⁻¹ := by ring
      _ ≤ _ := by gcongr; linarith

end Rg
