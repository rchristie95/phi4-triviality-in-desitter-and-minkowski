module

public import DSTriviality.ModeLim

/-!
# The average and the other modes, for all bounded test functions

`Sq.full`: the plain average `Y = λ^{1/4} V⁻¹∑ m φ` in place of the lowest mode in the non-Gaussian factor, and test functions `f + c` without a condition on the support.
-/

@[expose] public section

open MeasureTheory Real Finset Filter Topology

set_option linter.unusedSectionVars false

namespace DSTriviality.Light1

open PhiFour
open Weak4 (ls ls_tame npow_tame newman0)

/-- The plain average. -/
noncomputable def Yp {ι : Type} [Fintype ι] (lam : ℝ) (m : ι → ℝ) (φ : ι → ℝ) : ℝ := zz lam * (ls m φ / ∑ x, m x)

section one
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {lam : ℝ} {m b : ι → ℝ} {J : Matrix ι ι ℝ} {ρ : ι → ℝ} {A : Finset ι} {e B κ c V1 V2 : ℝ} {u : ι → ℝ} {θ X : ℝ}

/-- The sum of `|u - 1| G`. -/
lemma Bs.dev (H : Bs lam m b J ρ A e B κ c V1 V2 u θ X) {t : ℝ} (t0 : 0 ≤ t) (t3 : t ≤ 3) :
    ∑ x, m x * (|u x - 1| * br m (GG lam m b J u t 0) x) ≤ Eu B κ V1 V2 * e * (kb B V1 V2 * (1 + tt m (GG lam m b J u t 0))) := by
  have T := H.sys (a := t) (β := 0) t0 t3 le_rfl zero_le_one
  have P1 := T.P1; have kb0 := T.kb0
  calc _ ≤ ∑ x, m x * |u x - 1| * (kb B V1 V2 * (1 + tt m (GG lam m b J u t 0))) := sum_le_sum fun x _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (T.br_P x) (mul_nonneg (T.m0 x) (abs_nonneg _))
    _ = (∑ x, m x * |u x - 1|) * (kb B V1 V2 * (1 + tt m (GG lam m b J u t 0))) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right H.M.one (by positivity)

lemma Bs.uu_tt (H : Bs lam m b J ρ A e B κ c V1 V2 u θ X) {t : ℝ} (t0 : 0 ≤ t) (t3 : t ≤ 3) :
    |uu m u (GG lam m b J u t 0) - tt m (GG lam m b J u t 0)| ≤ (Cu B V2 + 1) * (Eu B κ V1 V2 * e * (kb B V1 V2 * (1 + tt m (GG lam m b J u t 0)))) := by
  have T := H.sys (a := t) (β := 0) t0 t3 le_rfl zero_le_one
  have C0 := H.L.Cu0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.dev t0 t3) (by linarith))
  set G := GG lam m b J u t 0
  have e1 : uu m u G - tt m G = ∑ y, ∑ x, m y * m x * ((u y * u x - 1) * G x y) := by
    unfold uu tt ug br; rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  have e2 : (Cu B V2 + 1) * ∑ x, m x * (|u x - 1| * br m G x) = ∑ y, ∑ x, m y * m x * ((Cu B V2 * |u x - 1|) * G x y) + ∑ y, ∑ x, m y * m x * (|u y - 1| * G x y) := by
    have s1 : ∑ y, ∑ x, m y * m x * (|u y - 1| * G x y) = ∑ x, m x * (|u x - 1| * br m G x) := by
      unfold br; refine sum_congr rfl fun y _ => ?_
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have s2 : ∑ y, ∑ x, m y * m x * ((Cu B V2 * |u x - 1|) * G x y) = Cu B V2 * ∑ x, m x * (|u x - 1| * br m G x) := by
      rw [← s1, sum_comm, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [T.D.s y x]; ring
    rw [s1, s2]; ring
  rw [e1, e2, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have p := T.D.p x y; have mx := T.m0 x; have my := T.m0 y
  rw [abs_mul (m y * m x), abs_mul (u y * u x - 1), abs_of_nonneg (mul_nonneg my mx), abs_of_nonneg p, ← mul_add, ← add_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ p) (mul_nonneg my mx)
  have : u y * u x - 1 = u y * (u x - 1) + (u y - 1) := by ring
  rw [this]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_of_nonneg (H.M.u0 y)]; exact mul_le_mul_of_nonneg_right (H.M.bd y) (abs_nonneg _)

/-- The second moment of the plain average. -/
lemma Bs.yp2 (H : Bs lam m b J ρ A e B κ c V1 V2 u θ X) (t : ℝ) :
    avg (fun x => lam * m x) b (J + vb m u t 0) (fun φ => Yp lam m φ ^ 2) = √lam * tt m (GG lam m b J u t 0) / (∑ x, m x) ^ 2 := by
  have e1 : ∀ φ, Yp lam m φ ^ 2 = √lam / (∑ x, m x) ^ 2 * ls m φ ^ 2 := fun φ => by unfold Yp; rw [mul_pow, H.z2, div_pow]; ring
  simp only [e1]
  rw [avg_const_mul, avg_ls2 H.hl]
  have : ∑ x, ∑ y, m x * m y * S2 (fun x => lam * m x) b (J + vb m u t 0) x y = tt m (GG lam m b J u t 0) := by
    unfold tt br; rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun x _ => by unfold GG; ring
  rw [this]; ring

/-- The lowest mode is close to the plain average. -/
lemma Bs.yd2 (H : Bs lam m b J ρ A e B κ c V1 V2 u θ X) {t : ℝ} (t0 : 0 ≤ t) (t3 : t ≤ 3) :
    avg (fun x => lam * m x) b (J + vb m u t 0) (fun φ => (Yu lam m u φ - Yp lam m φ) ^ 2)
      ≤ (Cu B V2 + 1) * (Eu B κ V1 V2 * e * (kb B V1 V2 * (√lam + √lam * tt m (GG lam m b J u t 0)))) / V1 ^ 2 := by
  have T := H.sys (a := t) (β := 0) t0 t3 le_rfl zero_le_one
  have C0 := H.L.Cu0
  have e1 : ∀ φ, (Yu lam m u φ - Yp lam m φ) ^ 2 = √lam / (∑ x, m x) ^ 2 * ls (fun x => m x * (u x - 1)) φ ^ 2 := fun φ => by
    have : ls (mu m u) φ - ls m φ = ls (fun x => m x * (u x - 1)) φ := by
      unfold ls; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by unfold mu; ring
    unfold Yu Yp
    rw [← mul_sub, ← sub_div, this, mul_pow, H.z2, div_pow]; ring
  simp only [e1]
  rw [avg_const_mul, avg_ls2 H.hl]
  have a1 : ∑ x, ∑ y, m x * (u x - 1) * (m y * (u y - 1)) * S2 (fun x => lam * m x) b (J + vb m u t 0) x y ≤ (Cu B V2 + 1) * ∑ x, m x * (|u x - 1| * br m (GG lam m b J u t 0) x) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold br; rw [mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have p := T.D.p x y
    have k1 : (u x - 1) * (u y - 1) ≤ |u x - 1| * (Cu B V2 + 1) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; have := H.M.u0 y; have := H.M.bd y; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k1 p) (mul_nonneg (T.m0 x) (T.m0 y))
    rw [T.D.s y x]
    change _ * GG lam m b J u t 0 x y ≤ _
    linarith
  have r0 := sqrt_nonneg lam
  have a2 := mul_le_mul_of_nonneg_left (a1.trans (mul_le_mul_of_nonneg_left (H.dev t0 t3) (by linarith))) r0
  have v0 := H.L.v0
  rw [div_mul_eq_mul_div]
  refine div_le_div₀ ?_ (a2.trans (le_of_eq (by ring))) (by positivity) (pow_le_pow_left₀ v0.le H.L.vol1 2)
  have := T.T0; have := T.kb0; have := H.L.Eu0; have := H.L.e0
  positivity
end one

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]

/-- Two functions that differ by a small random variable have close means. -/
lemma lim_close {l b : ∀ n, ι n → ℝ} (hl : ∀ n i, 0 < l n i) (K : ∀ n, Matrix (ι n) (ι n) ℝ) {p q Z : ∀ n, (ι n → ℝ) → ℝ} (hp : ∀ n, Tame (p n)) (hq : ∀ n, Tame (q n)) (hZ : ∀ n, Tame (Z n)) {C : ℝ}
    (h : ∀ n φ, |p n φ - q n φ| ≤ C * |Z n φ|) (Z0 : Tendsto (fun n => avg (l n) (b n) (K n) fun φ => Z n φ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => avg (l n) (b n) (K n) (p n) - avg (l n) (b n) (K n) (q n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ω ω0 => ?_
  have h1 : Tendsto (fun n => C ^ 2 / (2 * ω) * avg (l n) (b n) (K n) fun φ => Z n φ ^ 2) atTop (𝓝 0) := by simpa using Z0.const_mul (C ^ 2 / (2 * ω))
  filter_upwards [h1.eventually_lt_const (half_pos ω0)] with n hn
  have am : ∀ φ, |p n φ - q n φ| ≤ ω / 2 + C ^ 2 / (2 * ω) * Z n φ ^ 2 := fun φ => by
    refine (h n φ).trans ?_
    have : ω / 2 + C ^ 2 / (2 * ω) * Z n φ ^ 2 - C * |Z n φ| = (ω - C * |Z n φ|) ^ 2 / (2 * ω) := by rw [← sq_abs (Z n φ)]; field_simp; ring
    have : 0 ≤ (ω - C * |Z n φ|) ^ 2 / (2 * ω) := by positivity
    linarith
  have T : Tame fun φ => ω / 2 + C ^ 2 / (2 * ω) * Z n φ ^ 2 := (Tame.const _).add ((Tame.const _).mul (npow_tame (hZ n) 2))
  have e : avg (l n) (b n) (K n) (fun φ => ω / 2 + C ^ 2 / (2 * ω) * Z n φ ^ 2) = ω / 2 + C ^ 2 / (2 * ω) * avg (l n) (b n) (K n) fun φ => Z n φ ^ 2 := by
    rw [avg_add' (hl n) _ (Tame.const _) ((Tame.const _).mul (npow_tame (hZ n) 2)), avg_const (hl n), avg_const_mul]
  have T2 : Tame fun φ => p n φ - q n φ := by
    have := (hp n).add ((Tame.const (-1)).mul (hq n))
    have e : (fun φ => p n φ - q n φ) = fun φ => p n φ + -1 * q n φ := funext fun φ => by ring
    rw [e]; exact this
  rw [Real.dist_eq, sub_zero, ← avg_sub' (hl n) _ (hp n) (hq n), abs_lt]
  have u1 := avg_mono' (b := b n) (hl n) (K n) T2 T fun φ => (le_abs_self _).trans (am φ)
  have u2 := avg_mono' (b := b n) (hl n) (K n) ((Tame.const (-1)).mul T) T2 fun φ => by have := (neg_abs_le (p n φ - q n φ)); have := am φ; linarith
  rw [avg_const_mul] at u2
  rw [e] at u1 u2
  constructor <;> linarith

variable {lam : ℕ → ℝ} {m b : ∀ n, ι n → ℝ} {J : ∀ n, Matrix (ι n) (ι n) ℝ} {ρ : ∀ n, ι n → ℝ} {A : ∀ n, Finset (ι n)} {e : ℕ → ℝ} {B κ c V1 V2 : ℝ} {u : ∀ n, ι n → ℝ} {θ X t : ℕ → ℝ}

lemma tent_lip {ε : ℝ} (ε0 : 0 < ε) (x y : ℝ) : |tent ε x - tent ε y| ≤ 1 / ε * |x - y| := by
  have h1 : ∀ p q : ℝ, |max 0 p - max 0 q| ≤ |p - q| := fun p q => by
    rw [abs_le]; have := le_abs_self (p - q); have := neg_abs_le (p - q)
    rcases max_cases 0 p with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases max_cases 0 q with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [h, k] <;> constructor <;> linarith [abs_nonneg (p - q)]
  have h2 : ∀ p q : ℝ, |min 1 p - min 1 q| ≤ |p - q| := fun p q => by
    rw [abs_le]; have := le_abs_self (p - q); have := neg_abs_le (p - q)
    rcases min_cases 1 p with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases min_cases 1 q with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [h, k] <;> constructor <;> linarith [abs_nonneg (p - q)]
  refine (h1 _ _).trans ((h2 _ _).trans ?_)
  have : 3 - |x| / ε - (3 - |y| / ε) = -(1 / ε * (|x| - |y|)) := by ring
  rw [this, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / ε)]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (by positivity)

namespace Sq
variable (S : Sq lam m b J ρ A e B κ c V1 V2 u θ X t)
include S

/-- **The plain average and the other modes, for all bounded test functions.** -/
theorem full {𝓛 : (ℝ → ℝ) → ℝ} {σ : ℝ} (σ0 : 0 < σ)
    (hY : ∀ F : ℝ → ℝ, Continuous F → (∀ y, |F y| ≤ 1) → Tendsto (fun n => avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n) 0) fun φ => F (Yp (lam n) (m n) φ)) atTop (𝓝 (𝓛 F)))
    (hS : Tendsto (fun n => avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n) 0) fun φ => Yp (lam n) (m n) φ ^ 2) atTop (𝓝 σ))
    (hL : Tendsto (fun ε => 𝓛 (tent ε)) (𝓝[>] 0) (𝓝 0))
    {f q : ∀ n, ι n → ℝ} {F Qb Q : ℝ} (fF : ∀ n x, |f n x| ≤ F) (qF : ∀ n x, |q n x| ≤ Qb)
    (eq : Tendsto (fun n => L1 (m n) fun x => q n x - 2 * ap (m n) (S2 (fun x => lam n * m n x) (b n) (J n)) (q n) x - ap (m n) (S2 (fun x => lam n * m n x) (b n) (J n)) (f n) x) atTop (𝓝 0))
    (hq : Tendsto (fun n => ∑ x, m n x * (f n x * q n x)) atTop (𝓝 Q)) (hf : Tendsto (fun n => ∑ x, m n x * f n x) atTop (𝓝 0)) (k s : ℝ) :
    Tendsto (fun n => avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n) 0) fun φ => cos (s * Yp (lam n) (m n) φ + ls (fun x => m n x * pr (m n) (u n) (fun z => f n z + k) x) φ)) atTop
      (𝓝 (exp (-(Q / 2)) * 𝓛 fun y => cos (s * y))) := by
  classical
  have L0 := (S.H 0).L
  have v0 := L0.v0; have V20 := L0.V20; have C0 := L0.Cu0; have E0 := L0.Eu0
  have T0' := (S.H 0).sys (a := 0) (β := 0) le_rfl (by norm_num) le_rfl zero_le_one
  have kb0 := T0'.kb0
  have F0 : 0 ≤ F := by obtain ⟨x0⟩ := L0.ne; exact (abs_nonneg _).trans (fF 0 x0)
  have Qb0 : 0 ≤ Qb := by obtain ⟨x0⟩ := L0.ne; exact (abs_nonneg _).trans (qF 0 x0)
  have tt0 : ∀ᶠ n in atTop, 0 ≤ t n ∧ t n ≤ 3 := (S.t2.eventually_const_le (by norm_num : (0 : ℝ) < 2)).and (S.t2.eventually_le_const (by norm_num : (2 : ℝ) < 3))
  set a0 : ∀ n, ((ι n → ℝ) → ℝ) → ℝ := fun n p => avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n) 0) p with ha0
  set Tt : ℕ → ℝ := fun n => √(lam n) * tt (m n) (GG (lam n) (m n) (b n) (J n) (u n) (t n) 0) with hTt
  -- the sum of the two-point function
  have b1 : ∀ᶠ n in atTop, σ / 2 * V1 ^ 2 ≤ Tt n ∧ Tt n ≤ 2 * σ * V2 ^ 2 := by
    filter_upwards [hS.eventually_const_le (half_lt_self σ0), hS.eventually_le_const (by linarith : σ < 2 * σ)] with n h1 h2
    rw [(S.H n).yp2] at h1 h2
    have V0 := (S.H n).L.V0
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)] at h2
    exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0.le (S.H n).L.vol1 2) (by positivity)).trans h1, h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ V0.le (S.H n).L.vol2 2) (by positivity))⟩
  have small : Tendsto (fun n => (Cu B V2 + 1) * (Eu B κ V1 V2 * e n * (kb B V1 V2 * (1 + 2 * σ * V2 ^ 2)))) atTop (𝓝 0) := by
    simpa using ((S.e0.const_mul (Eu B κ V1 V2)).mul_const (kb B V1 V2 * (1 + 2 * σ * V2 ^ 2))).const_mul (Cu B V2 + 1)
  have er : ∀ᶠ n in atTop, (Cu B V2 + 1) * (Eu B κ V1 V2 * e n * (kb B V1 V2 * (√(lam n) + Tt n))) ≤ (Cu B V2 + 1) * (Eu B κ V1 V2 * e n * (kb B V1 V2 * (1 + 2 * σ * V2 ^ 2))) := by
    filter_upwards [b1] with n h
    have := (S.H n).L.e0
    have r1 : √(lam n) ≤ 1 := sqrt_le_one.2 (S.H n).l1
    have := h.2
    gcongr
  -- the lowest mode
  have sgb : ∀ᶠ n in atTop, σ / 4 * V1 ^ 2 ≤ sg (lam n) (m n) (b n) (J n) (u n) (t n) 0 ∧ sg (lam n) (m n) (b n) (J n) (u n) (t n) 0 + 1 ≤ 2 * σ * V2 ^ 2 + σ / 4 * V1 ^ 2 + 1 := by
    filter_upwards [b1, er, small.eventually_le_const (by positivity : 0 < σ / 4 * V1 ^ 2), tt0] with n h1 h2 h3 h4
    have h := mul_le_mul_of_nonneg_left ((S.H n).uu_tt h4.1 h4.2) (sqrt_nonneg (lam n))
    rw [← abs_of_nonneg (sqrt_nonneg (lam n)), ← abs_mul, abs_of_nonneg (sqrt_nonneg (lam n)), mul_sub] at h
    have h' : |√(lam n) * uu (m n) (u n) (GG (lam n) (m n) (b n) (J n) (u n) (t n) 0) - Tt n| ≤ σ / 4 * V1 ^ 2 := h.trans ((le_of_eq (by simp only [hTt]; ring)).trans (h2.trans h3))
    have := abs_le.1 h'
    unfold sg; rw [sub_zero]
    constructor <;> linarith [h1.1, h1.2]
  have g1 := sgb.mono fun n h => h.1
  have g2 := sgb.mono fun n h => h.2
  have hl := fun n => (S.H n).hl
  -- `Yu - Yp`
  have dY : Tendsto (fun n => a0 n fun φ => (Yu (lam n) (m n) (u n) φ - Yp (lam n) (m n) φ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => avg_nonneg' (hl n) _ fun _ => sq_nonneg _) ?_ (by simpa using small.div_const (V1 ^ 2))
    filter_upwards [er, tt0] with n h1 h2
    exact ((S.H n).yd2 h2.1 h2.2).trans (div_le_div_of_nonneg_right h1 (by positivity))
  have TY : ∀ n, Tame (Yp (lam n) (m n)) := fun n => by
    have e : Yp (lam n) (m n) = fun φ => zz (lam n) / (∑ x, m n x) * ls (m n) φ := funext fun φ => by unfold Yp; ring
    rw [e]; exact (Tame.const _).mul (ls_tame _)
  have TU : ∀ n, Tame (Yu (lam n) (m n) (u n)) := fun n => by
    have e : Yu (lam n) (m n) (u n) = fun φ => zz (lam n) / (∑ x, m n x) * ls (mu (m n) (u n)) φ := funext fun φ => by unfold Yu; ring
    rw [e]; exact (Tame.const _).mul (ls_tame _)
  have TD : ∀ n, Tame fun φ => Yu (lam n) (m n) (u n) φ - Yp (lam n) (m n) φ := fun n => by
    have e : (fun φ => Yu (lam n) (m n) (u n) φ - Yp (lam n) (m n) φ) = fun φ => Yu (lam n) (m n) (u n) φ + -1 * Yp (lam n) (m n) φ := funext fun φ => by ring
    rw [e]; exact (TU n).add ((Tame.const _).mul (TY n))
  have cY : ∀ n, Continuous (Yu (lam n) (m n) (u n)) := fun n => by unfold Yu ls; fun_prop
  have cP : ∀ n, Continuous (Yp (lam n) (m n)) := fun n => by unfold Yp ls; fun_prop
  have cL : ∀ n (r : ι n → ℝ), Continuous (ls r) := fun n r => by unfold ls; fun_prop
  have TF : ∀ n {G : (ι n → ℝ) → ℝ}, Continuous G → (∀ φ, |G φ| ≤ 1) → Tame G := fun n G cG hG => ⟨cG.measurable, 1, 0, zero_le_one, fun φ => by simpa using hG φ⟩
  have cc : ∀ x y : ℝ, |cos x - cos y| ≤ 1 * |x - y| := fun x y => by rw [one_mul]; exact abs_cos_sub_cos_le x y
  have t1 : ∀ ε y, |tent ε y| ≤ 1 := fun ε y => by rw [abs_of_nonneg (tent_nn _ _).1]; exact (tent_nn _ _).2
  -- the law of `Yu`
  have ht : ∀ ε, 0 < ε → Tendsto (fun n => a0 n fun φ => tent ε (Yu (lam n) (m n) (u n) φ)) atTop (𝓝 (𝓛 (tent ε))) := fun ε ε0 => by
    have h := lim_close (b := b) hl (fun n => J n + vb (m n) (u n) (t n) 0) (p := fun n φ => tent ε (Yu (lam n) (m n) (u n) φ)) (q := fun n φ => tent ε (Yp (lam n) (m n) φ)) (fun n => TF n (by have := cY n; fun_prop) fun φ => t1 _ _) (fun n => TF n (by have := cP n; fun_prop) fun φ => t1 _ _) TD (C := 1 / ε) (fun n φ => tent_lip ε0 _ _) dY
    have := h.add (hY (tent ε) (tent_cont ε) (t1 ε))
    rw [zero_add] at this
    exact this.congr fun n => by simp only [ha0]; ring
  have hc : Tendsto (fun n => a0 n fun φ => cos (s * Yu (lam n) (m n) (u n) φ)) atTop (𝓝 (𝓛 fun y => cos (s * y))) := by
    have h := lim_close (b := b) hl (fun n => J n + vb (m n) (u n) (t n) 0) (p := fun n φ => cos (s * Yu (lam n) (m n) (u n) φ)) (q := fun n φ => cos (s * Yp (lam n) (m n) φ)) (fun n => TF n (by have := cY n; fun_prop) fun φ => abs_cos_le_one _) (fun n => TF n (by have := cP n; fun_prop) fun φ => abs_cos_le_one _) TD (C := |s|)
      (fun n φ => by refine (abs_cos_sub_cos_le _ _).trans (le_of_eq ?_); rw [← mul_sub, abs_mul]) dY
    have := h.add (hY (fun y => cos (s * y)) (by fun_prop) fun y => abs_cos_le_one _)
    rw [zero_add] at this
    exact this.congr fun n => by simp only [ha0]; ring
  -- the cut-off
  set f1 : ∀ n, ι n → ℝ := fun n x => if u n x < 1 / 2 then 0 else f n x with hf1
  set f2 : ∀ n, ι n → ℝ := fun n x => if u n x < 1 / 2 then f n x else 0 with hf2
  have f12 : ∀ n x, f n x = f1 n x + f2 n x := fun n x => by simp only [hf1, hf2]; split_ifs <;> ring
  have m0 := fun n x => ((S.H n).L.m0 x).le
  have one0 : Tendsto (fun n => L1 (m n) fun x => u n x - 1) atTop (𝓝 0) :=
    squeeze_zero (fun n => L1_nn (S.H n).L.m0 _) (fun n => (S.H n).M.one) (by simpa using S.e0.const_mul (Eu B κ V1 V2))
  have f2l : Tendsto (fun n => L1 (m n) (f2 n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => L1_nn (S.H n).L.m0 _) (fun n => ?_) (by simpa using one0.const_mul (2 * F))
    unfold L1; rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have : |f2 n x| ≤ 2 * F * |u n x - 1| := by
      simp only [hf2]; split_ifs with h
      · have h1 : 1 / 2 ≤ |u n x - 1| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
        have := mul_le_mul_of_nonneg_left h1 F0; have := fF n x; linarith
      · rw [abs_zero]; positivity
    have := mul_le_mul_of_nonneg_left this (m0 n x); linarith
  have f1F : ∀ n x, |f1 n x| ≤ F := fun n x => by simp only [hf1]; split_ifs; exacts [by rw [abs_zero]; exact F0, fF n x]
  have f2F : ∀ n x, |f2 n x| ≤ F := fun n x => by simp only [hf2]; split_ifs; exacts [fF n x, by rw [abs_zero]; exact F0]
  -- pairing with bounded functions
  have pq : ∀ {g h : ∀ n, ι n → ℝ} {D : ℝ}, 0 ≤ D → (∀ n x, |h n x| ≤ D) → Tendsto (fun n => L1 (m n) (g n)) atTop (𝓝 0) → Tendsto (fun n => ∑ x, m n x * (g n x * h n x)) atTop (𝓝 0) := fun {g h D} D0 hD hg => by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hg.const_mul D)
    rw [norm_eq_abs]; unfold L1; rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (m0 n x)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD n x) (abs_nonneg (g n x))) (m0 n x); linarith
  have Ts : S.Ts f1 q F (V2 * Qb) Q := by
    refine ⟨f1F, fun n x h => by simp only [hf1]; rw [if_pos h], Eventually.of_forall fun n => ?_, ?_, ?_⟩
    · calc L1 (m n) (q n) ≤ ∑ x, m n x * Qb := L1_mono (S.H n).L.m0 (qF n)
        _ = (∑ x, m n x) * Qb := by rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (S.H n).L.vol2 Qb0
    · have := eq.add f2l
      rw [add_zero] at this
      refine squeeze_zero (fun n => L1_nn (S.H n).L.m0 _) (fun n => ?_) this
      have L := (S.H n).L
      set G0 := S2 (fun x => lam n * m n x) (b n) (J n) with hG0
      have e1 : (fun x => q n x - 2 * ap (m n) G0 (q n) x - ap (m n) G0 (f1 n) x) = fun x => (q n x - 2 * ap (m n) G0 (q n) x - ap (m n) G0 (f n) x) + ap (m n) G0 (f2 n) x := by
        ext x
        have : f n = fun x => f1 n x + f2 n x := funext (f12 n)
        rw [this, ap_add]; ring
      rw [e1]
      refine (L1_add L.m0 _ _).trans (add_le_add le_rfl ?_)
      have := L1_ap L.m0 L.p0 L.s0 (L.up1 (by linarith [(S.H n).e1])) (f2 n)
      rwa [one_mul] at this
    · -- the covariance
      have a1 := pq Qb0 qF f2l
      have a2 : Tendsto (fun n => ∑ x, m n x * (u n x * f1 n x)) atTop (𝓝 0) := by
        have h1 := pq F0 f1F one0
        have h2 := pq zero_le_one (h := fun n x => 1) (fun n x => by rw [abs_one]) f2l
        have h3 := (h1.add hf).sub h2
        simp only [add_zero, sub_zero] at h3
        refine h3.congr fun n => ?_
        rw [← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by rw [f12 n x]; ring
      have a3 : Tendsto (fun n => (∑ x, m n x * (u n x * f1 n x)) / (∑ x, m n x) * ∑ x, m n x * (u n x * q n x)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n => |∑ x, m n x * (u n x * f1 n x)| * (Cu B V2 * Qb)) (fun n => ?_) (by simpa using a2.abs.mul_const (Cu B V2 * Qb))
        have V0 := (S.H n).L.V0
        rw [norm_eq_abs, abs_mul, abs_div, abs_of_pos V0, div_mul_eq_mul_div, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [div_le_iff₀ V0, mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (m0 n x), abs_of_nonneg ((S.H n).M.u0 x)]
        have := mul_le_mul_of_nonneg_left (mul_le_mul ((S.H n).M.bd x) (qF n x) (abs_nonneg _) C0) (m0 n x); linarith
      have a4 := (hq.sub a1).sub a3
      simp only [sub_zero] at a4
      refine a4.congr fun n => ?_
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by unfold pr; rw [f12 n x]; ring
  have J1 := S.joint (by positivity : 0 < σ / 4 * V1 ^ 2) g1 g2 Ts hL ht hc
  -- the rest
  set g : ∀ n, ι n → ℝ := fun n x => f2 n x + (-k) * (u n x - 1) with hg
  have gl : Tendsto (fun n => L1 (m n) (g n)) atTop (𝓝 0) := by
    have := f2l.add (one0.const_mul |(-k)|)
    simp only [mul_zero, add_zero] at this
    refine squeeze_zero (fun n => L1_nn (S.H n).L.m0 _) (fun n => ?_) this
    refine (L1_add (S.H n).L.m0 _ _).trans (add_le_add le_rfl (le_of_eq (L1_smul _ _)))
  have gF : ∀ n x, |g n x| ≤ F + |(-k)| * (Cu B V2 + 1) := fun n x => by
    refine (abs_add_le _ _).trans (add_le_add (f2F n x) ?_)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]; have := (S.H n).M.u0 x; have := (S.H n).M.bd x; constructor <;> linarith
  have ti := S.tiny g2 gF gl
  have pg : ∀ n x, pr (m n) (u n) (fun z => f n z + k) x = pr (m n) (u n) (f1 n) x + pr (m n) (u n) (g n) x := fun n x => by
    have e1 : (fun z => f n z + k) = fun z => f1 n z + (g n z + k * u n z) := funext fun z => by rw [f12 n z]; simp only [hg]; ring
    rw [e1, pr_add, pr_add, pr_smul, pr_u (S.H n).L (S.H n).M]; ring
  set r1 : ∀ n, ι n → ℝ := fun n x => m n x * pr (m n) (u n) (f1 n) x with hr1
  set r2 : ∀ n, ι n → ℝ := fun n x => m n x * pr (m n) (u n) (g n) x with hr2
  have lsa : ∀ n φ, ls (fun x => m n x * pr (m n) (u n) (fun z => f n z + k) x) φ = ls (r1 n) φ + ls (r2 n) φ := fun n φ => by
    unfold ls; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by simp only [hr1, hr2]; rw [pg]; ring
  have d1 := lim_close (b := b) hl (fun n => J n + vb (m n) (u n) (t n) 0) (p := fun n φ => cos (s * Yu (lam n) (m n) (u n) φ + ls (r1 n) φ)) (q := fun n φ => cos (s * Yp (lam n) (m n) φ + ls (r1 n) φ))
    (fun n => TF n (by have := cY n; have := cL n; fun_prop) fun φ => abs_cos_le_one _) (fun n => TF n (by have := cP n; have := cL n; fun_prop) fun φ => abs_cos_le_one _) TD (C := |s|)
    (fun n φ => by refine (abs_cos_sub_cos_le _ _).trans (le_of_eq ?_); rw [← abs_mul]; congr 1; ring) dY
  have d2 := lim_close (b := b) hl (fun n => J n + vb (m n) (u n) (t n) 0) (p := fun n φ => cos (s * Yp (lam n) (m n) φ + (ls (r1 n) φ + ls (r2 n) φ))) (q := fun n φ => cos (s * Yp (lam n) (m n) φ + ls (r1 n) φ)) (Z := fun n => ls (r2 n))
    (fun n => TF n (by have := cP n; have := cL n; fun_prop) fun φ => abs_cos_le_one _) (fun n => TF n (by have := cP n; have := cL n; fun_prop) fun φ => abs_cos_le_one _) (fun n => ls_tame _) (C := 1)
    (fun n φ => by refine (cc _ _).trans (le_of_eq ?_); congr 2; ring) ti
  have fin := (d2.sub d1).add J1
  rw [sub_zero, zero_add] at fin
  refine fin.congr fun n => ?_
  simp only [lsa]; ring

end Sq

end DSTriviality.Light1
