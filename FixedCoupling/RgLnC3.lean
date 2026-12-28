import FixedCoupling.RgLnC2
/-!
Package S4a: the integrals of the covariance used in Lemma 14 of `laststep.md`, in lattice units. `T₁ = 1/Λ₀`, `T₂ = 1/Λ` up to constants, so
`∑ Γ³ ≤ C T₁⁻²` is `∫Γ³ ≤ CΛ₀²`, and so on. `ln_int` is the general product; every named integral is the sum over the second and the
sum over the first point (rows and columns). `D^α D^β Γ(x,y)` is `mom_DD Γ l l' x y`.
-/
open Finset MeasureTheory
namespace Rg
variable {N : ℕ} {h f : ℝ → ℝ}

lemma ln_W_scale {r T c : ℝ} (hr : 0 < r) (hT : r ≤ T) (hc : 1 ≤ c) (e : ℕ) : ln_W r (c * T) e ≤ c ^ 2 * ln_W r T e := by
  have hT0 : 0 < T := hr.trans_le hT
  have hc2 : c ≤ c ^ 2 := by nlinarith
  have hL : 0 ≤ Real.log (T / r) := Real.log_nonneg ((one_le_div hr).2 hT)
  unfold ln_W
  split_ifs
  · rw [mul_pow]
  · exact mul_le_mul_of_nonneg_right hc2 hT0.le
  · rw [mul_div_assoc, Real.log_mul (by positivity) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < c)
    nlinarith
  · exact le_mul_of_one_le_left (by positivity) (by nlinarith)

/-- Sums over the noise range of products of `Γ` and its differences. -/
theorem ln_int (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {K : ℕ} (hK : K + 7 ≤ 2 * N) :
    ∃ C, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a T1 T2 : ℝ), |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ T1 → T1 ≤ T2 → 2 * (K + T2) < n →
      ∀ (ι : Type) (s : Finset ι) (l l' : ι → List (Fin 4 × Bool)), s.Nonempty → (∀ i ∈ s, (l i).length + (l' i).length ≤ K) →
      ∀ x : norm_Site 4 n,
      ∑ y, ∏ i ∈ s, |mom_DD (ln_cov h f n aD a T1 T2) (l i) (l' i) x y| ≤
        C ^ s.card * (1000 * (1 + 2 * K) ^ 2 * ln_W T1 T2 (∑ i ∈ s, ((l i).length + (l' i).length + 2))) ∧
      ∑ y, ∏ i ∈ s, |mom_DD (ln_cov h f n aD a T1 T2) (l i) (l' i) y x| ≤
        C ^ s.card * (1000 * (1 + 2 * K) ^ 2 * ln_W T1 T2 (∑ i ∈ s, ((l i).length + (l' i).length + 2))) := by
  classical
  obtain ⟨C, hC0, hC⟩ := ln_cov_dec H h0 hK
  refine ⟨max C 1, le_max_right _ _, fun n _ aD a T1 T2 hD ha ha1 hT hT12 hn ι s l l' hs hl x => ?_⟩
  set e := ∑ i ∈ s, ((l i).length + (l' i).length + 2) with he
  have hT0 : 0 < T1 := by linarith
  obtain ⟨i₀, hi₀⟩ := hs
  have he2 : 2 ≤ e := by
    have := single_le_sum (f := fun i => (l i).length + (l' i).length + 2) (fun _ _ => Nat.zero_le _) hi₀
    omega
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  -- pointwise
  have hp : ∀ x y, ∏ i ∈ s, |mom_DD (ln_cov h f n aD a T1 T2) (l i) (l' i) x y| ≤
      if (cov_len (y - x) : ℝ) < T2 + K then max C 1 ^ s.card * ((T1 + cov_len (y - x)) ^ e)⁻¹ else 0 := by
    intro x y
    split_ifs with hxy
    · calc _ ≤ ∏ i ∈ s, max C 1 * ((T1 + cov_len (y - x)) ^ ((l i).length + (l' i).length + 2))⁻¹ := by
            refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => (hC n aD a T1 T2 hD ha ha1 hT _ _ (hl i hi) hn x y).trans ?_
            gcongr; exact le_max_left _ _
        _ = _ := by rw [prod_mul_distrib, prod_const, prod_inv_distrib, prod_pow_eq_pow_sum]
    · refine (prod_eq_zero hi₀ ?_).le
      have h1 : (((l i₀).length + (l' i₀).length : ℕ) : ℝ) ≤ K := by exact_mod_cast hl i₀ hi₀
      push_cast at h1
      rw [ln_cov_zero n aD a hT0.le _ _ x y (by linarith [not_lt.1 hxy]), abs_zero]
  have hz : ∑ z : norm_Site 4 n, (if (cov_len z : ℝ) < T2 + K then max C 1 ^ s.card * ((T1 + cov_len z) ^ e)⁻¹ else 0) ≤
      max C 1 ^ s.card * (1000 * (1 + 2 * K) ^ 2 * ln_W T1 T2 e) := by
    rw [← sum_filter, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : T2 + K ≤ (1 + 2 * K) * T2 := by nlinarith
    have h3 : T1 ≤ (1 + 2 * K) * T2 := by nlinarith
    refine (ln_sum_W hT h3 he2 _ fun z hz => (mem_filter.1 hz).2.trans_le h2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ln_W_scale hT0 hT12 (by linarith) e) (by norm_num)
  constructor
  · refine le_trans (sum_le_sum fun y _ => hp x y) ?_
    exact (Equiv.sum_comp (Equiv.subRight x) fun z : norm_Site 4 n => if (cov_len z : ℝ) < T2 + K then
      max C 1 ^ s.card * ((T1 + cov_len z) ^ e)⁻¹ else 0).trans_le hz
  · refine le_trans (sum_le_sum fun y _ => hp y x) ?_
    exact (Equiv.sum_comp (Equiv.subLeft x) fun z : norm_Site 4 n => if (cov_len z : ℝ) < T2 + K then
      max C 1 ^ s.card * ((T1 + cov_len z) ^ e)⁻¹ else 0).trans_le hz

/-- Row and column sums of a kernel are at most `B`. -/
def ln_RC {n : ℕ} [NeZero n] (k : norm_Site 4 n → norm_Site 4 n → ℝ) (B : ℝ) : Prop :=
  ∀ x, ∑ y, |k x y| ≤ B ∧ ∑ y, |k y x| ≤ B

/-- **The integrals of Lemma 14** of `laststep.md` (`k₁ ≤ 1`, `k₂ = 2` differences, placed at will on the two points):
`∑|Γ| ≤ CT₂²`, `∑Γ² ≤ C(1+log(T₂/T₁))`, `∑|Γ|³ ≤ CT₁⁻²`, `∑|D²Γ| ≤ C(1+log(T₂/T₁))`, `∑|DΓ| ≤ CT₂`, `∑|Γ||D²Γ| ≤ CT₁⁻²`,
`∑|Γ||DΓ| ≤ CT₁⁻¹`, and the products of two differentiated factors with two derivatives in all. -/
theorem ln_integrals (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (hN : 5 ≤ N) :
    ∃ C, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a T1 T2 : ℝ), |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ T1 → T1 ≤ T2 → 2 * (2 + T2) < n →
      let Γ := ln_cov h f n aD a T1 T2
      ln_RC Γ (C * T2 ^ 2) ∧ ln_RC (fun x y => Γ x y ^ 2) (C * (1 + Real.log (T2 / T1))) ∧ ln_RC (fun x y => Γ x y ^ 3) (C * (T1 ^ 2)⁻¹) ∧
      (∀ l l' : List (Fin 4 × Bool), l.length + l'.length = 1 → ln_RC (mom_DD Γ l l') (C * T2) ∧
        ln_RC (fun x y => Γ x y * mom_DD Γ l l' x y) (C * T1⁻¹)) ∧
      (∀ l l' : List (Fin 4 × Bool), l.length + l'.length = 2 → ln_RC (mom_DD Γ l l') (C * (1 + Real.log (T2 / T1))) ∧
        ln_RC (fun x y => Γ x y * mom_DD Γ l l' x y) (C * (T1 ^ 2)⁻¹)) ∧
      ∀ l l' m m' : List (Fin 4 × Bool), l.length + l'.length = 1 → m.length + m'.length = 1 →
        ln_RC (fun x y => mom_DD Γ l l' x y * mom_DD Γ m m' x y) (C * (T1 ^ 2)⁻¹) := by
  obtain ⟨C, hC1, hC⟩ := ln_int H h0 (K := 2) (by omega)
  refine ⟨C ^ 3 * (1000 * (1 + 2 * (2:ℕ)) ^ 2), ?_, fun n _ aD a T1 T2 hD ha ha1 hT hT12 hn => ?_⟩
  · have := one_le_pow₀ (n := 3) hC1; push_cast; nlinarith
  intro Γ
  have hT0 : 0 < T1 := by linarith
  have key : ∀ (m : ℕ) (l l' : Fin m → List (Fin 4 × Bool)) (e : ℕ), 0 < m → m ≤ 3 → (∀ i, (l i).length + (l' i).length ≤ 2) →
      ∑ i, ((l i).length + (l' i).length + 2) = e → ln_RC (fun x y => ∏ i, mom_DD Γ (l i) (l' i) x y)
        (C ^ 3 * (1000 * (1 + 2 * (2:ℕ)) ^ 2) * ln_W T1 T2 e) := by
    intro m l l' e hm hm3 hl he x
    have h1 := hC n aD a T1 T2 hD ha ha1 hT hT12 (by push_cast; exact hn) (Fin m) univ l l' ⟨⟨0, hm⟩, mem_univ _⟩ (fun i _ => hl i) x
    have h2 : C ^ (univ : Finset (Fin m)).card * (1000 * (1 + 2 * ((2:ℕ):ℝ)) ^ 2 * ln_W T1 T2 e) ≤
        C ^ 3 * (1000 * (1 + 2 * ((2:ℕ):ℝ)) ^ 2) * ln_W T1 T2 e := by
      have h3 := ln_W_nonneg hT0 hT12 e
      have h4 : C ^ (univ : Finset (Fin m)).card ≤ C ^ 3 := by rw [card_univ, Fintype.card_fin]; exact pow_le_pow_right₀ hC1 hm3
      calc _ ≤ C ^ 3 * (1000 * (1 + 2 * ((2:ℕ):ℝ)) ^ 2 * ln_W T1 T2 e) := by gcongr
        _ = _ := by ring
    simp only [abs_prod]
    rw [he] at h1
    exact ⟨h1.1.trans h2, h1.2.trans h2⟩
  have e0 : ∀ x y, mom_DD Γ [] [] x y = Γ x y := fun x y => rfl
  refine ⟨?_, ?_, ?_, fun l l' hl => ⟨?_, ?_⟩, fun l l' hl => ⟨?_, ?_⟩, fun l l' m m' hl hm => ?_⟩
  · simpa [e0, ln_W] using key 1 (fun _ => []) (fun _ => []) 2 (by norm_num) (by norm_num) (by simp) (by simp)
  · simpa [e0, ln_W] using key 2 (fun _ => []) (fun _ => []) 4 (by norm_num) (by norm_num) (by simp) (by simp)
  · simpa [e0, ln_W] using key 3 (fun _ => []) (fun _ => []) 6 (by norm_num) (by norm_num) (by simp) (by simp)
  · simpa [ln_W] using key 1 (fun _ => l) (fun _ => l') 3 (by norm_num) (by norm_num) (by simp; omega) (by simp; omega)
  · simpa [e0, ln_W, Fin.prod_univ_two] using key 2 ![[], l] ![[], l'] 5 (by norm_num) (by norm_num) (by simp [Fin.forall_fin_two]; omega)
      (by simp [Fin.sum_univ_two]; omega)
  · simpa [ln_W] using key 1 (fun _ => l) (fun _ => l') 4 (by norm_num) (by norm_num) (by simp; omega) (by simp; omega)
  · simpa [e0, ln_W, Fin.prod_univ_two] using key 2 ![[], l] ![[], l'] 6 (by norm_num) (by norm_num) (by simp [Fin.forall_fin_two]; omega)
      (by simp [Fin.sum_univ_two]; omega)
  · simpa [ln_W, Fin.prod_univ_two] using key 2 ![l, m] ![l', m'] 6 (by norm_num) (by norm_num) (by simp [Fin.forall_fin_two]; omega)
      (by simp [Fin.sum_univ_two]; omega)
end Rg
