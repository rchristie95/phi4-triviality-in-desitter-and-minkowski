import FixedCoupling.RgLnA5
import FixedCoupling.RgStDef
/-!
Package S4a, **Lemma 4** of `laststep.md`: the size of one block, for the potentials of the repository (27 monomials `st_mon`). `P ≥ 6`, not `P ≥ 4`: a field `χ` can carry
two differences, and Lemma 3 needs four more.
-/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
section
variable {n : ℕ} [NeZero n] {Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ} {C r : ℝ} {S : ℕ} {h : ℝ≥0} {P : ℕ} {q : ℝ}

lemma ln_lin_le {r s S : ℝ} (hr : 0 < r) (hrS : r ≤ S) (hs0 : 0 ≤ s) (hs : r * s ≤ 4 * S) {a b : ℕ} (hb : b ≤ 2) :
    S⁻¹ ^ a * r ^ (a + b) * (if b = 0 then 4 * S else if b = 1 then s else r⁻¹) ≤ 4 * S := by
  have hS : 0 < S := by linarith
  have h1 : S⁻¹ ^ a * r ^ a ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) (by rw [inv_mul_le_iff₀ hS]; linarith)
  have h2 : r ^ b * (if b = 0 then 4 * S else if b = 1 then s else r⁻¹) ≤ 4 * S := by
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · simp
    · simpa using hs
    · norm_num
      have : r ^ 2 * r⁻¹ = r := by field_simp
      rw [this]; linarith
  have h3 : 0 ≤ r ^ b * (if b = 0 then 4 * S else if b = 1 then s else r⁻¹) := by split_ifs <;> positivity
  calc _ = (S⁻¹ ^ a * r ^ a) * (r ^ b * (if b = 0 then 4 * S else if b = 1 then s else r⁻¹)) := by rw [pow_add]; ring
    _ ≤ 1 * (4 * S) := mul_le_mul h1 h2 h3 zero_le_one
    _ = _ := one_mul _

/-- **A quadratic term** with `|a| + |b| ≤ 2` differences and `|v| ≤ G r^{|a|+|b|-2}`. -/
theorem ln_OK_Qd (hΓ : Γ.PosSemidef) (hC : 1 ≤ C) (hr : 1/2 ≤ r) (hrS : r ≤ S) (hD : ln_Dec Γ C r 4) (hSn : S ≤ n) (z : norm_Site 4 n)
    (hh : h ≠ 0) (hP : 6 ≤ P) (hq : 2 ≤ q) {a b : List (Fin 4 × Bool)} (hab : a.length + b.length ≤ 2) {v : norm_Site 4 n → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hv : ∀ x, |v x| ≤ G * (r ^ (a.length + b.length) * (r ^ 2)⁻¹)) :
    ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_Qd Γ z S v a b) (2 ^ 20 * ln_Kq q C * G * ln_Eps S r h) := by
  have hr0 : 0 < r := by linarith
  have hS0 : (0:ℝ) < S := by linarith
  have hS : 1 ≤ S := by exact_mod_cast hS0
  have hq1 : 1 ≤ q := by linarith
  have hl := ln_Cp_nonneg q C
  have T := fun c hc hc0 => ln_Set_box (c := c) hΓ hC hr hrS hD z hc hc0
  obtain ⟨hs1, hs2⟩ := ln_lam_facts hr0 hrS
  have hKn := ln_Kq_nonneg q C
  have hh0 : (0:ℝ) ≤ h := h.2
  -- the two terms linear in `ζ`
  have lin : ∀ a b : List (Fin 4 × Bool), a.length + b.length ≤ 2 → (∀ x, |v x| ≤ G * (r ^ (a.length + b.length) * (r ^ 2)⁻¹)) →
      ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_Fz Γ z S v (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) (1024 * ln_Kq q C * G * (h * S ^ 3 * (r ^ 2)⁻¹)) := by
    intro a b hab hv
    have hX : 0 ≤ (if b.length = 0 then 4 * (S:ℝ) else if b.length = 1 then √(ln_lam r (4 * S)) else r⁻¹) := by split_ifs <;> positivity
    refine (ln_OK_Fz (by norm_num) z hS hSn hv (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) hh (fun _ => by omega) hq1
      (K := ln_Cp q C 1 * ((S:ℝ) ^ 2 * if b.length = 0 then 4 * (S:ℝ) else if b.length = 1 then √(ln_lam r (4 * S)) else r⁻¹)) (by have := hl 1; positivity)
      fun c hc hc0 => ln_z1 (T c hc hc0) b (by omega) hq).mono ?_
    have h1 := ln_lin_le hr0 hrS (by linarith) hs2 (a := a.length) (b := b.length) (by omega)
    set X := (if b.length = 0 then 4 * (S:ℝ) else if b.length = 1 then √(ln_lam r (4 * S)) else r⁻¹)
    have c1 := ln_Cp_le q C (m := 1) (by norm_num)
    have := hl 1
    simp only [pow_one, univ_unique, sum_const, card_singleton, one_smul]
    calc _ = 256 * h * G * (r ^ 2)⁻¹ * ln_Cp q C 1 * S ^ 2 * ((S:ℝ)⁻¹ ^ a.length * r ^ (a.length + b.length) * X) := by ring
      _ ≤ 256 * h * G * (r ^ 2)⁻¹ * ln_Kq q C * S ^ 2 * (4 * S) := by gcongr
      _ = _ := by ring
  have t1 := lin a b hab hv
  have t2 := lin b a (by omega) (by simpa [add_comm] using hv)
  have t3 : ln_OK Γ (norm_Phi h (S : ℝ≥0) P) q (ln_Fz Γ z S v (fun _ : Fin 0 => []) ![a, b]) (16 * ln_Kq q C * G * (S ^ 2 * (r ^ 2)⁻¹ * √(ln_lam r (4 * S)))) := by
    refine (ln_OK_Fz (by norm_num) z hS hSn hv (fun _ : Fin 0 => []) ![a, b] hh (by simp) hq1
      (K := ln_Cp q C 2 * ((S:ℝ) ^ 2 * ((r ^ (a.length + b.length))⁻¹ * √(ln_lam r (4 * S))))) (by have := hl 2; positivity) fun c hc hc0 => ?_).mono ?_
    · by_cases h0 : a.length + b.length = 0
      · have ha : a = [] := List.length_eq_zero_iff.1 (by omega)
        have hb : b = [] := List.length_eq_zero_iff.1 (by omega)
        subst ha; subst hb
        have e : (![[], []] : Fin 2 → List (Fin 4 × Bool)) = fun _ => [] := by funext i; fin_cases i <;> rfl
        rw [e]; simpa using ln_z2 (T c hc hc0) hq
      · refine (ln_zz (T c hc hc0) a b (by omega) hab hq).trans (ENNReal.ofReal_le_ofReal ?_)
        have := hl 2
        gcongr
        exact le_mul_of_one_le_right (by positivity) hs1
    · have c2 := ln_Cp_le q C (m := 2) (by norm_num)
      simp only [pow_zero, univ_eq_empty, sum_empty, one_mul]
      have hrk : r ^ (a.length + b.length) ≠ 0 := by positivity
      have hs0 : 0 ≤ √(ln_lam r (4 * S)) := Real.sqrt_nonneg _
      calc _ = 16 * G * (r ^ 2)⁻¹ * ln_Cp q C 2 * S ^ 2 * √(ln_lam r (4 * S)) := by field_simp
        _ ≤ 16 * G * (r ^ 2)⁻¹ * ln_Kq q C * S ^ 2 * √(ln_lam r (4 * S)) := by gcongr
        _ = _ := by ring
  have e : ln_Qd Γ z S v a b = fun ζ χ => (ln_Fz Γ z S v (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ζ χ + ln_Fz Γ z S v (fun _ : Fin 1 => b) (fun _ : Fin 1 => a) ζ χ) +
      ln_Fz Γ z S v (fun _ : Fin 0 => []) ![a, b] ζ χ := by funext ζ χ; exact ln_Qd_eq Γ z S v a b ζ χ
  rw [e]
  refine ((t1.add hq1 t2).add hq1 t3).mono ?_
  have hs0 : 0 ≤ √(ln_lam r (4 * S)) := Real.sqrt_nonneg _
  calc _ = ln_Kq q C * G * (2048 * (h * S ^ 3 * (r ^ 2)⁻¹) + 16 * (S ^ 2 * (r ^ 2)⁻¹ * √(ln_lam r (4 * S)))) := by ring
    _ ≤ ln_Kq q C * G * (1048576 * (h * S ^ 3 * (r ^ 2)⁻¹) + 1048576 * (S ^ 2 * (r ^ 2)⁻¹ * √(ln_lam r (4 * S))) +
        (1048576 * (h ^ 2 * S ^ 2 * √(ln_lam r (4 * S))) + 1048576 * (h ^ 3 * S ^ 3))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ 1048576 * ((h:ℝ) ^ 2 * S ^ 2 * √(ln_lam r (4 * S))) + 1048576 * (h ^ 3 * S ^ 3) := by positivity
        refine (add_le_add ?_ ?_).trans (le_add_of_nonneg_right this) <;> gcongr <;> norm_num
    _ = _ := by rw [ln_Eps]; ring

/-- The quadratic monomials as sums of products of differences. -/
lemma ln_mon_list (s : sY_Idx 4) (h1 : s ≠ one) (h4 : s ≠ four) : ∃ (c : Fin 4 → ℝ) (a b : Fin 4 → List (Fin 4 × Bool)), (∀ i, |c i| ≤ 1) ∧
    (∀ i, (a i).length + (b i).length = sY_dif s) ∧ ∀ (f : norm_Site 4 n → ℝ) x, st_mon s f x = ∑ i, c i * (mom_D (a i) f x * mom_D (b i) f x) := by
  have ht : ∀ (μ : Fin 4) (f : norm_Site 4 n → ℝ) x, norm_diff (μ, true) f x = f (x + Pi.single μ 1) - f x := fun _ _ _ => rfl
  have hf : ∀ (μ : Fin 4) (f : norm_Site 4 n → ℝ) x, norm_diff (μ, false) f x = f (x - Pi.single μ 1) - f x := fun μ f x => by
    change f (x + Pi.single μ (-1)) - f x = _; rw [Pi.single_neg, sub_eq_add_neg x]
  cases s with
  | one => exact absurd rfl h1
  | four => exact absurd rfl h4
  | two => exact ⟨![1, 0, 0, 0], fun _ => [], fun _ => [], fun i => by fin_cases i <;> simp, fun i => rfl, fun f x => by simp [Fin.sum_univ_four, st_mon]; ring⟩
  | d1 μ =>
    refine ⟨![1/2, -1/2, 0, 0], fun _ => [], ![[(μ, true)], [(μ, false)], [(μ, true)], [(μ, true)]], fun i => by fin_cases i <;> norm_num [abs_le], fun i => by fin_cases i <;> rfl, fun f x => ?_⟩
    simp [Fin.sum_univ_four, st_mon, st_D, mom_D_cons, ht, hf, -mom_diff_apply]; ring
  | dd p =>
    obtain ⟨⟨μ, ν⟩, hp⟩ := p
    by_cases e : μ = ν
    · subst e
      refine ⟨![-1, 0, 0, 0], fun _ => [], fun _ => [(μ, true), (μ, false)], fun i => by fin_cases i <;> simp, fun i => rfl, fun f x => ?_⟩
      simp [Fin.sum_univ_four, st_mon, st_L, mom_D_cons, ht, hf, -mom_diff_apply]; ring
    · refine ⟨![1/4, -1/4, -1/4, 1/4], fun _ => [], ![[(μ, true), (ν, true)], [(μ, true), (ν, false)], [(μ, false), (ν, true)], [(μ, false), (ν, false)]],
        fun i => by fin_cases i <;> norm_num [abs_le], fun i => by fin_cases i <;> rfl, fun f x => ?_⟩
      simp [Fin.sum_univ_four, st_mon, e, st_D, mom_D_cons, ht, hf, -mom_diff_apply]; ring
  | gg p =>
    obtain ⟨⟨μ, ν⟩, hp⟩ := p
    by_cases e : μ = ν
    · subst e
      refine ⟨![1/2, 1/2, 0, 0], ![[(μ, true)], [(μ, false)], [(μ, true)], [(μ, true)]], ![[(μ, true)], [(μ, false)], [(μ, true)], [(μ, true)]],
        fun i => by fin_cases i <;> norm_num [abs_le], fun i => by fin_cases i <;> rfl, fun f x => ?_⟩
      simp [Fin.sum_univ_four, st_mon, mom_D_cons, ht, hf, -mom_diff_apply]; ring
    · refine ⟨![1/4, -1/4, -1/4, 1/4], ![[(μ, true)], [(μ, true)], [(μ, false)], [(μ, false)]], ![[(ν, true)], [(ν, false)], [(ν, true)], [(ν, false)]],
        fun i => by fin_cases i <;> norm_num [abs_le], fun i => by fin_cases i <;> rfl, fun f x => ?_⟩
      simp [Fin.sum_univ_four, st_mon, e, st_D, mom_D_cons, ht, hf, -mom_diff_apply]; ring
end
end Rg
