import FixedCoupling.RgMom5
/-!
Package S4a, `laststep.md`, facts (Γ1), (Γ2): the covariance `Γ` = part `T₁ < t ≤ T₂` of the decomposition, on the torus.
* `ln_cov` is `Γ(x,y)`; `ln_cov_zero` is (Γ1), also for differences; `ln_cov_dec` is (Γ2):
  `|D^α D^β Γ(x,y)| ≤ C (T₁ + |x-y|)^(-2-|α|-|β|)`, also without differences, if `2(k + T₂) < n`.
The distance `cov_len` is the graph distance.
-/
open Finset MeasureTheory
namespace Rg
variable {N : ℕ} {h f : ℝ → ℝ}

/-- The covariance of the noise, `Γ(x,y)`. -/
noncomputable def ln_cov (h f : ℝ → ℝ) (n : ℕ) (aD a T1 T2 : ℝ) : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ :=
  fun x y => cov_Gam h f (cov_unit n) aD a T1 T2 (y - x)

lemma ln_diffsZ_range {g : (Fin 4 → ℤ) → ℝ} {t : ℝ} (hg : ∀ z, t ≤ cov_lenZ z → g z = 0) (as : List (Fin 4 → ℤ))
    (has : ∀ b ∈ as, cov_IsStep b) (z : Fin 4 → ℤ) (hz : t + as.length ≤ cov_lenZ z) : cov_diffs as g z = 0 := by
  induction as generalizing z with
  | nil => exact hg z (by simpa using hz)
  | cons b as ih =>
    have L := cov_lenZ_ok
    have hb : cov_lenZ b ≤ 1 := by
      obtain ⟨i, rfl | rfl⟩ := has b List.mem_cons_self
      · exact L.step i
      · rw [L.neg]; exact L.step i
    have h2 : cov_lenZ z ≤ cov_lenZ (z + b) + 1 := by
      have := L.add (z + b) (-b)
      rw [add_neg_cancel_right, L.neg] at this
      omega
    have h3 : (cov_lenZ z : ℝ) ≤ cov_lenZ (z + b) + 1 := by exact_mod_cast h2
    rw [List.length_cons] at hz; push_cast at hz
    have ih' := ih fun b hb => has b (List.mem_cons_of_mem _ hb)
    rw [cov_diffs, cov_diff, ih' z (by linarith), ih' _ (by linarith), sub_zero]

/-- (Γ2) on `ℤ⁴`. -/
theorem ln_Gam_decZ (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {k : ℕ} (hk : k + 7 ≤ 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ aD a T1 T2 : ℝ, |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ T1 →
      ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length = k → ∀ z,
      |cov_diffs as (cov_Gam h f cov_unitZ aD a T1 T2) z| ≤ C * ((T1 + cov_lenZ z) ^ (k + 2))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := cov_Gam_bound H h0 hk
  refine ⟨C * (2 + 2 * k) ^ (k + 2), by positivity, fun aD a T1 T2 hD ha ha1 hT as has hlen z => ?_⟩
  set m : ℝ := max T1 (cov_lenZ z - k) with hm
  have hm1 : T1 ≤ m := le_max_left _ _
  have hm2 : (cov_lenZ z : ℝ) - k ≤ m := le_max_right _ _
  have hT0 : 0 < T1 := by linarith
  have hm0 : 0 < m := hT0.trans_le hm1
  have key : cov_diffs as (cov_Gam h f cov_unitZ aD a T1 T2) z = cov_diffs as (cov_Gam h f cov_unitZ aD a m T2) z := by
    rw [(cov_Gam_diffs H aD a hT0.le as z).2, (cov_Gam_diffs H aD a hm0.le as z).2]
    congr 1
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Set.Ioc_subset_Ioc_left hm1) ?_)
    intro t ht
    have ht1 : T1 < t := ht.1.1
    have ht2 : t ≤ m := by
      by_contra hc
      exact ht.2 ⟨not_le.1 hc, ht.1.2⟩
    have ht3 : t ≤ cov_lenZ z - k := by
      rcases le_max_iff.1 (hm ▸ ht2) with h | h
      · linarith
      · exact h
    have ht0 : 0 < t := hT0.trans ht1
    rw [ln_diffsZ_range (t := t) (fun y hy => ?_) as has z (by rw [hlen]; linarith), mul_zero]
    refine cov_ker_rng cov_lenZ_ok _ _ _ y ?_
    exact_mod_cast (cov_P_degree h ht0).trans_le hy
  rw [key]
  refine (hC aD a m T2 hD ha ha1 (hT.trans hm1) as has hlen z).trans ?_
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hl0 : (0:ℝ) ≤ cov_lenZ z := Nat.cast_nonneg _
  have h2 : T1 + cov_lenZ z ≤ (2 + 2 * k) * m := by
    have h3 : (1:ℝ)/2 ≤ m := hT.trans hm1
    nlinarith
  have h4 : (T1 + cov_lenZ z) ^ (k + 2) ≤ (2 + 2 * k) ^ (k + 2) * m ^ (k + 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 _
  calc C / (m ^ (k + 2) * (1 + m ^ 2 * a)) ≤ C / m ^ (k + 2) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg m, mul_nonneg (sq_nonneg m) ha])
    _ ≤ C * (2 + 2 * k) ^ (k + 2) * ((T1 + cov_lenZ z) ^ (k + 2))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
        exact mul_le_mul_of_nonneg_left h4 hC0

/-- (Γ2) for the kernel on the torus. -/
theorem ln_Gam_dec (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {K : ℕ} (hK : K + 7 ≤ 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a T1 T2 : ℝ), |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ T1 →
      ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ K → 2 * (as.length + T2) < n → ∀ z : norm_Site 4 n,
      |cov_diffs (as.map (mom_pr n)) (cov_Gam h f (cov_unit n) aD a T1 T2) z| ≤
        C * ((T1 + cov_len z) ^ (as.length + 2))⁻¹ := by
  have hA := fun k : Fin (K + 1) => ln_Gam_decZ H h0 (k := k) (by omega)
  choose A hA0 hA using hA
  refine ⟨∑ k, A k, sum_nonneg fun k _ => hA0 k, fun n _ aD a T1 T2 hD ha ha1 hT as has hlen hn z => ?_⟩
  set x : Fin 4 → ℤ := fun i => (z i).valMinAbs with hx
  have hz : cov_pr n x = z := funext fun i => ZMod.coe_valMinAbs _
  have hl : cov_lenZ x = cov_len z := rfl
  have h1 := cov_diffs_torus (h := h) (f := f) n aD a (T1 := T1) (T2 := T2) (by linarith) as has x fun i => by
    have h2 : 2 * (x i).natAbs ≤ n := by
      have := ZMod.natAbs_valMinAbs_le (z i)
      simp only [hx]; omega
    have h2' : (2 * (x i).natAbs : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  rw [hz] at h1
  change |cov_diffs (as.map (cov_pr n)) _ z| ≤ _
  rw [h1, ← hl]
  refine (hA ⟨as.length, by omega⟩ aD a T1 T2 hD ha ha1 hT as has rfl x).trans ?_
  have h3 : 0 < T1 + cov_lenZ x := by have : (0:ℝ) ≤ cov_lenZ x := Nat.cast_nonneg _
                                      linarith
  gcongr
  exact single_le_sum (f := A) (fun k _ => hA0 k) (mem_univ _)

lemma ln_cov_DD (n : ℕ) [NeZero n] (aD a T1 T2 : ℝ) (l l' : List (Fin 4 × Bool)) (x x' : norm_Site 4 n) :
    mom_DD (ln_cov h f n aD a T1 T2) l l' x x' =
      cov_diffs ((mom_steps l l').map (mom_pr n)) (cov_Gam h f (cov_unit n) aD a T1 T2) (x' - x) :=
  mom_DD_ker (cov_Gam h f (cov_unit n) aD a T1 T2) l l' x x'

/-- **(Γ2)**, with or without differences. -/
theorem ln_cov_dec (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {K : ℕ} (hK : K + 7 ≤ 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a T1 T2 : ℝ), |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ T1 →
      ∀ l l' : List (Fin 4 × Bool), l.length + l'.length ≤ K → 2 * (K + T2) < n → ∀ x x' : norm_Site 4 n,
      |mom_DD (ln_cov h f n aD a T1 T2) l l' x x'| ≤ C * ((T1 + cov_len (x' - x)) ^ (l.length + l'.length + 2))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := ln_Gam_dec H h0 hK
  refine ⟨C, hC0, fun n _ aD a T1 T2 hD ha ha1 hT l l' hl hn x x' => ?_⟩
  have h1 := hC n aD a T1 T2 hD ha ha1 hT (mom_steps l l') (mom_steps_ok l l') (by rw [mom_steps_length]; exact hl)
    (by rw [mom_steps_length]
        have : ((l.length + l'.length : ℕ) : ℝ) ≤ K := by exact_mod_cast hl
        linarith) (x' - x)
  rwa [mom_steps_length, ← ln_cov_DD] at h1

/-- **(Γ1)**, also for differences. -/
theorem ln_cov_zero (n : ℕ) [NeZero n] (aD a : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1) (l l' : List (Fin 4 × Bool))
    (x x' : norm_Site 4 n) (hx : T2 + (l.length + l'.length) ≤ cov_len (x' - x)) :
    mom_DD (ln_cov h f n aD a T1 T2) l l' x x' = 0 := by
  rw [ln_cov_DD]
  refine mom_diffs_range (fun z hz => cov_Gam_range cov_len_ok aD a hT z hz) _ (mom_steps_ok l l') _ ?_
  rw [mom_steps_length]; push_cast; exact hx

end Rg
