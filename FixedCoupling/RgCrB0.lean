import FixedCoupling.RgStFinal
import FixedCoupling.RgMom10
/-!
# Package C8, part 0: the kernel on the torus for large `t`, with two powers fewer than `mom_ker_torus`

`mom_ker_torus` needs `k + 10 ≤ 2N`; with `2N ≥ 2P + 15` and `k = 2P + 8` only `k + 8 ≤ 2N` is available. Here
`|D^w φ*_t| ≤ C t^{-(k+2)} T^{-2}` for `t ≥ T`, `1/2 ≤ T ≤ n`, `k ≥ 1`, `k + 8 ≤ 2N`: enough for the integral over `t ≥ T`.
-/
open Finset MeasureTheory Complex Polynomial
open scoped Real
namespace Rg
variable {n : ℕ} [NeZero n] {N : ℕ} {h f : ℝ → ℝ}

lemma crB_summand (H : cov_Cut N h f) {k : ℕ} (hk : k + 8 ≤ 2 * N) : ∃ C, 0 ≤ C ∧
    ∀ aD a t : ℝ, |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ t → ∀ p ∈ cov_box4,
      |(cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) p)| * ‖p‖ ^ k ≤
        C * (t ^ k)⁻¹ * ((1 + t / 5 * ‖p‖) ^ 8)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := cov_P_decay H (by omega)
  refine ⟨5 ^ k * C, by positivity, fun aD a t hD ha ha1 ht p hp => ?_⟩
  obtain ⟨h1, -⟩ := cov_sym_ge hD ha hp
  obtain ⟨h3, h4⟩ := cov_sym_mem hD ha ha1 p
  set x := cov_sym (1/7) (a / (1 + aD)) p with hx
  have ht0 : 0 < t := by linarith
  have hP := cov_P_nonneg H (by omega) ht0 h3 h4
  have h5 := hC t x ht h3 h4
  have hs := Real.sqrt_nonneg x
  set Pv := (cov_P h t).eval x
  set u := 1 + t * √x with hu
  have hu1 : 1 ≤ u := by rw [hu]; nlinarith [mul_nonneg ht0.le hs]
  set b := 1 + t / 5 * ‖p‖ with hb
  have hb0 : 0 < b := by positivity
  have hbu : b ≤ u := by rw [hb, hu]; nlinarith
  have hpk : t ^ k * ‖p‖ ^ k ≤ 5 ^ k * b ^ k := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [hb]; linarith
  rw [abs_of_nonneg hP, mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc Pv * ‖p‖ ^ k * (t ^ k * b ^ 8) = Pv * (t ^ k * ‖p‖ ^ k) * b ^ 8 := by ring
    _ ≤ Pv * (5 ^ k * b ^ k) * b ^ 8 := by gcongr
    _ = 5 ^ k * (Pv * b ^ (k + 8)) := by ring
    _ ≤ 5 ^ k * (Pv * u ^ (k + 8)) := by gcongr
    _ ≤ 5 ^ k * (Pv * u ^ (2 * N)) := by gcongr
    _ ≤ 5 ^ k * C := by gcongr

theorem crB_ker (H : cov_Cut N h f) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 8 ≤ 2 * N) : ∃ C, 0 ≤ C ∧
    ∀ (n : ℕ) [NeZero n] (aD a T t : ℝ), |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ T → T ≤ n → T ≤ t → ∀ as : List (Fin 4 → ℤ),
      (∀ b ∈ as, cov_IsStep b) → as.length = k → ∀ z,
      |cov_diffs (as.map (mom_pr n)) (cov_ker (cov_unit n) (1/7) (a / (1 + aD)) (cov_P h t)) z| ≤
        C * ((t ^ (k + 2))⁻¹ * (T ^ 2)⁻¹) := by
  obtain ⟨C, hC0, hC⟩ := crB_summand H hk
  refine ⟨C * 6 ^ 4, by positivity, fun n _ aD a T t hD ha ha1 hT hTn hTt as has hlen z => ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hT0 : 0 < T := by linarith
  have ht : 1/2 ≤ t := hT.trans hTt
  have ht0 : 0 < t := by linarith
  refine (mom_kerT_le _ _ _ as has z).trans ?_
  rw [hlen]
  set κ := t / n with hκ
  have hκ0 : 0 < κ := by positivity
  set ρ : norm_Site 4 n → ℝ := fun p => n / 5 * ‖mom_th p‖ with hρ
  have hρ0 : ∀ p, 0 ≤ ρ p := fun p => by positivity
  have hb : ∀ p, t / 5 * ‖mom_th p‖ = κ * ρ p := fun p => by simp only [hκ, hρ]; field_simp
  have key : ∀ m : ℝ, 0 < m → m ≤ κ → ∀ p : norm_Site 4 n,
      |(cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) (mom_th p))| * ‖mom_th p‖ ^ k ≤
        C * (t ^ k)⁻¹ * ((max 1 κ) ^ 2)⁻¹ * ((1 + m * ρ p) ^ 6)⁻¹ := by
    intro m hm0 hm p
    by_cases hp : p = 0
    · have : mom_th p = 0 := by ext i; simp [mom_th, hp]
      rw [this, norm_zero, zero_pow (by omega), mul_zero]; positivity
    refine (hC aD a t hD ha ha1 ht _ (mom_th_box p)).trans ?_
    rw [hb]
    have h1 : 1 ≤ ρ p := by
      obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
        by_contra hc; push Not at hc; exact hp (funext hc)
      refine le_trans ?_ (mom_th_norm p i)
      have : 1 ≤ (p i).valMinAbs.natAbs := by
        rw [Nat.one_le_iff_ne_zero, Int.natAbs_ne_zero]
        exact fun h => hi ((ZMod.valMinAbs_eq_zero _).1 h)
      exact_mod_cast this
    have h2 : max 1 κ ≤ 1 + κ * ρ p := by
      refine max_le (by nlinarith [hρ0 p]) (by nlinarith)
    have h3 : 1 + m * ρ p ≤ 1 + κ * ρ p := by nlinarith [hρ0 p]
    have h4 : 0 < 1 + m * ρ p := by nlinarith [hρ0 p]
    rw [mul_assoc (C * (t ^ k)⁻¹), ← mul_inv]
    have h5 : (max 1 κ) ^ 2 * (1 + m * ρ p) ^ 6 ≤ (1 + κ * ρ p) ^ 8 := by
      rw [show 8 = 2 + 6 by rfl, pow_add]
      gcongr
    gcongr
  have fin : ∀ m : ℝ, 0 < m → m ≤ κ → ((n:ℝ) ^ 4)⁻¹ * ((max 1 κ) ^ 2)⁻¹ * (2 + 4 / m) ^ 4 ≤ 6 ^ 4 * ((t ^ 2)⁻¹ * (T ^ 2)⁻¹) →
      ((n:ℝ) ^ 4)⁻¹ * ∑ p : norm_Site 4 n, |(cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) (mom_th p))| *
        ‖mom_th p‖ ^ k ≤ C * 6 ^ 4 * ((t ^ (k + 2))⁻¹ * (T ^ 2)⁻¹) := by
    intro m hm0 hm hs
    calc _ ≤ ((n:ℝ) ^ 4)⁻¹ * ∑ p : norm_Site 4 n, C * (t ^ k)⁻¹ * ((max 1 κ) ^ 2)⁻¹ * ((1 + m * ρ p) ^ 6)⁻¹ := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => key m hm0 hm p) (by positivity)
      _ = C * (t ^ k)⁻¹ * (((n:ℝ) ^ 4)⁻¹ * ((max 1 κ) ^ 2)⁻¹ * ∑ p : norm_Site 4 n, ((1 + m * ρ p) ^ 6)⁻¹) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ C * (t ^ k)⁻¹ * (((n:ℝ) ^ 4)⁻¹ * ((max 1 κ) ^ 2)⁻¹ * (2 + 4 / m) ^ 4) := by
          gcongr; exact mom_sum_torus hm0 ρ mom_th_norm
      _ ≤ C * (t ^ k)⁻¹ * (6 ^ 4 * ((t ^ 2)⁻¹ * (T ^ 2)⁻¹)) := by gcongr
      _ = _ := by rw [pow_add, mul_inv]; ring
  have ek : t = κ * n := by rw [hκ]; field_simp
  rcases le_total κ 1 with hc | hc
  · refine fin κ hκ0 le_rfl ?_
    rw [max_eq_left hc, one_pow, inv_one, mul_one]
    have a1 : 2 + 4 / κ ≤ 6 / κ := by
      have : 2 ≤ 2 / κ := by rw [le_div_iff₀ hκ0]; linarith
      calc _ ≤ 2 / κ + 4 / κ := by linarith
        _ = _ := by ring
    calc _ ≤ ((n:ℝ) ^ 4)⁻¹ * (6 / κ) ^ 4 := by gcongr
      _ = 6 ^ 4 * ((t ^ 2)⁻¹ * (t ^ 2)⁻¹) := by rw [ek]; field_simp
      _ ≤ _ := by gcongr
  · refine fin 1 one_pos hc ?_
    rw [max_eq_right hc]
    calc _ = 6 ^ 4 * ((t ^ 2)⁻¹ * ((n:ℝ) ^ 2)⁻¹) := by rw [ek]; norm_num; field_simp
      _ ≤ _ := by gcongr
end Rg
