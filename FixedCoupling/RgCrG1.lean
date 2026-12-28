import FixedCoupling.RgCrDef2
import FixedCoupling.RgCrA8
/-!
# Package C7, second half: the growth of `1/ḡ_j`

* `crG_rec`: for the recursion `g' = g - β g²` the error `1/g_n - 1/g_0 - ∑ β_i` is between `0` and `2 B log (g_0/g_n)`. No lower bound of `β` is used.
* `crG_core`: `|1/ḡ_j - 1/lam - β' j| ≤ T (1 + log (1 + lam j))` for every flow with `crit_Good`; `T` depends on `Nc, L, C` only.
* `crG_asy_log`, `crG_asy : crit_asy`.
-/
open Finset
set_option linter.unusedVariables false
namespace Rg

/-- One step of the recursion. -/
theorem crG_step {x y β B : ℝ} (hx : 0 < x) (hy : 0 < y) (e : y = x - β * x ^ 2) (h1 : x / 2 ≤ y) (h2 : y ≤ x) (hB : β ≤ B) :
    0 ≤ 1 / y - 1 / x - β ∧ 1 / y - 1 / x - β ≤ 2 * B * Real.log (x / y) ∧ 1 / y - 1 / x ≤ 2 * B := by
  have hβ : 0 ≤ β := by
    have : 0 ≤ β * x ^ 2 := by linarith
    exact nonneg_of_mul_nonneg_left this (by positivity)
  obtain ⟨t, ht⟩ : ∃ t, t = β * x := ⟨_, rfl⟩
  have ey : y = x * (1 - t) := by rw [e, ht]; ring
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1 / 2 := by
    rw [ey] at h1
    by_contra h; push Not at h
    nlinarith
  have hu : 0 < 1 - t := by linarith
  have hn : (1 - t) ≠ 0 := hu.ne'
  have eb : β = t / x := by rw [ht]; field_simp
  have d : 1 / y - 1 / x = β / (1 - t) := by
    rw [ey, eb, div_div, one_div, mul_inv]
    have : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ hn
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    linear_combination (x⁻¹) * this
  have d2 : β / (1 - t) - β = β * t / (1 - t) := by field_simp; ring
  have hl : t ≤ Real.log (x / y) := by
    have : x / y = (1 - t)⁻¹ := by rw [ey]; field_simp
    rw [this, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hu]
  rw [d]
  refine ⟨by rw [d2]; positivity, ?_, ?_⟩
  · rw [d2]
    calc β * t / (1 - t) ≤ 2 * β * t := by rw [div_le_iff₀ hu]; nlinarith [mul_nonneg hβ t0]
      _ ≤ 2 * B * Real.log (x / y) := by gcongr; linarith
  · rw [div_le_iff₀ hu]; nlinarith

/-- The recursion, summed. -/
theorem crG_rec {g β : ℕ → ℝ} {n : ℕ} {B : ℝ} (pos : ∀ j ≤ n, 0 < g j) (hr : ∀ j < n, g (j + 1) = g j - β j * g j ^ 2)
    (h2 : ∀ j < n, g j / 2 ≤ g (j + 1) ∧ g (j + 1) ≤ g j) (hB : ∀ j < n, β j ≤ B) :
    0 ≤ 1 / g n - 1 / g 0 - ∑ i ∈ range n, β i ∧ 1 / g n - 1 / g 0 - ∑ i ∈ range n, β i ≤ 2 * B * Real.log (g 0 / g n) ∧
      1 / g n ≤ 1 / g 0 + 2 * B * n := by
  induction n with
  | zero => simp [div_self (pos 0 le_rfl).ne']
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih (fun j hj => pos j (by omega)) (fun j hj => hr j (by omega)) (fun j hj => h2 j (by omega)) (fun j hj => hB j (by omega))
    have p0 := pos 0 (by omega); have p1 := pos n (by omega); have p2 := pos (n + 1) le_rfl
    obtain ⟨a', b', c'⟩ := crG_step p1 p2 (hr n (by omega)) (h2 n (by omega)).1 (h2 n (by omega)).2 (hB n (by omega))
    have e : Real.log (g 0 / g (n + 1)) = Real.log (g 0 / g n) + Real.log (g n / g (n + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    rw [sum_range_succ, e]
    push_cast
    exact ⟨by linarith, by linarith, by linarith⟩

/-- `∑_{i<j} β_i` for the coefficients of the actual map telescopes. -/
theorem crG_sum (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ) (n : ℕ) : ∑ i ∈ range n, (crit_coef Nc L N i σ m2).β =
    9 * ∑ x : norm_Site 4 (L ^ N), crit_w Nc L N n σ m2 0 x ^ 2 - 9 * ∑ x : norm_Site 4 (L ^ N), crit_w Nc L N 0 σ m2 0 x ^ 2 := by
  rw [← sum_range_sub (fun j => 9 * ∑ x : norm_Site 4 (L ^ N), crit_w Nc L N j σ m2 0 x ^ 2) n]
  refine sum_congr rfl fun i _ => ?_
  show 9 * ∑ x : norm_Site 4 (L ^ N), (crit_w Nc L N (i + 1) σ m2 0 x ^ 2 - crit_w Nc L N i σ m2 0 x ^ 2) = _
  rw [sum_sub_distrib, mul_sub]

/-- The first coupling is comparable with `lam`. -/
theorem crG_g0 {Nc L N : ℕ} [NeZero L] {q : st_Prm} {Cp CR C lam σ m2 : ℝ} {gb : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} {K : ∀ j, st_Act L N j}
    (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (hN : 0 < N) (hl : 0 < lam) (hs : 2 * C * lam ≤ 1) :
    lam / 2 ≤ gb 0 ∧ gb 0 ≤ 2 * lam ∧ |1 / gb 0 - 1 / lam| ≤ C := by
  have a := h.asy 0 hN
  have e : ((0 : ℕ) : ℝ) / C = 0 := by simp
  rw [e] at a
  push_cast at a
  have p := h.pos 0 hN
  refine ⟨?_, h.g0 hN hl hs, abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩⟩
  have h2 : 1 / gb 0 ≤ 2 / lam := by
    have : C ≤ 1 / lam := by rw [le_div_iff₀ hl]; nlinarith [h.C0 hN]
    have e2 : 2 / lam = 1 / lam + 1 / lam := by ring
    linarith [a.2]
  rw [div_le_div_iff₀ p hl] at h2
  linarith

/-- **The growth of `1/ḡ`**, with a logarithmic error that is bounded as long as `lam j ≤ 1`. -/
theorem crG_core {Nc L : ℕ} (hNc : 4 ≤ Nc) (hL : 81 ≤ L) [NeZero L] {C : ℝ} (hC : 0 < C) : ∃ T : ℝ, 0 < T ∧
    ∀ (q : st_Prm) (Cp CR lam : ℝ), 0 < lam → 2 * C * lam ≤ 1 → ∀ (N : ℕ) (σ m2 : ℝ), (L : ℝ)⁻¹ < σ → σ ≤ 1 → 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ →
    ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → ∀ j < N,
      |1 / gb j - 1 / lam - crit_bt L * j| ≤ T * (1 + Real.log (1 + lam * j)) := by
  obtain ⟨c, B, hc, hAB⟩ := crA_A1 Nc hNc L hL
  obtain ⟨T, hT0, hT⟩ := crA_sb (by omega : 2 ≤ Nc) hL
  set B' := max B 1 with hB'
  have B1 : 1 ≤ B' := le_max_right _ _
  have l4 : 0 ≤ Real.log (1 + 4 * B') := Real.log_nonneg (by linarith)
  refine ⟨C + 2 * T + 2 * B' + 2 * B' * Real.log (1 + 4 * B'), by positivity, fun q Cp CR lam hl hs N σ m2 h1 h2 h3 h4 gb V K h j hj => ?_⟩
  obtain ⟨g1, g2, g3⟩ := crG_g0 h (by omega) hl hs
  have p0 := h.pos 0 (by omega); have pj := h.pos j hj
  obtain ⟨r1, r2, r3⟩ := crG_rec (g := gb) (β := fun i => (crit_coef Nc L N i σ m2).β) (n := j) (B := B') (fun i hi => h.pos i (by omega))
    (fun i hi => h.recur i (by omega)) (fun i hi => h.ratio i (by omega))
    (fun i hi => ((hAB N i σ m2 (by omega) h1 h2 h3 h4 inferInstance).2).trans (le_max_left _ _))
  rw [crG_sum] at r1 r2
  have s1 := abs_le.1 (hT N j σ m2 hj h1 h2 h3 h4 inferInstance)
  have s0 := abs_le.1 (hT N 0 σ m2 (by omega) h1 h2 h3 h4 inferInstance)
  have eb : crit_bt L = 9 * Real.log L / (8 * Real.pi ^ 2) := rfl
  rw [← eb] at s1 s0
  simp only [Nat.cast_zero, mul_zero, sub_zero] at s0
  have x0 : 0 ≤ lam * j := by positivity
  have hl0 : 0 ≤ Real.log (1 + lam * j) := Real.log_nonneg (by linarith)
  have hlog : Real.log (gb 0 / gb j) ≤ Real.log (1 + 4 * B') + Real.log (1 + lam * j) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    calc gb 0 / gb j = gb 0 * (1 / gb j) := by ring
      _ ≤ gb 0 * (1 / gb 0 + 2 * B' * j) := by gcongr
      _ = 1 + 2 * B' * j * gb 0 := by field_simp
      _ ≤ 1 + 2 * B' * j * (2 * lam) := by gcongr
      _ ≤ (1 + 4 * B') * (1 + lam * j) := by nlinarith
  have r4 := r2.trans (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * B'))
  have g3 := abs_le.1 g3
  have k1 : 0 ≤ (C + 2 * T + 2 * B' * Real.log (1 + 4 * B')) * Real.log (1 + lam * j) := by positivity
  have k2 : 0 ≤ 2 * B' * Real.log (1 + 4 * B') := by positivity
  have k3 : 0 ≤ 2 * B' * Real.log (1 + lam * j) := by positivity
  rw [abs_le]
  constructor
  · nlinarith [s1.1, s1.2, s0.1, s0.2, g3.1, g3.2]
  · nlinarith [s1.1, s1.2, s0.1, s0.2, g3.1, g3.2]

/-- `log (1+x)` is smaller than any multiple of `x`, up to a constant. -/
theorem crG_log {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) : Real.log (1 + x) ≤ ε * x + (ε + |Real.log ε|) := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ε * (1 + x))
  rw [Real.log_mul hε.ne' (by positivity)] at h
  linarith [neg_abs_le (Real.log ε)]

/-- `crit_asy` with a logarithmic error. -/
theorem crG_asy_log : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ C : ℝ, 0 < C → ∃ ls T : ℝ, 0 < ls ∧ 0 < T ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ ls → ∀ N : ℕ, 2 ≤ N → ∀ σ m2 : ℝ, (L : ℝ)⁻¹ < σ → σ ≤ 1 → 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ →
    ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → ∀ j < N,
      |1 / gb j - 1 / lam - crit_bt L * j| ≤ T * (1 + Real.log (1 + lam * j)) := by
  refine fun P hP Nc hNc k₀ _ _ => ⟨1, one_pos, fun κ _ _ => ⟨81, fun L _ hL l₀ _ => ⟨1, le_rfl, fun Cp _ => ⟨1, one_pos, fun ρ _ _ =>
    ⟨1, one_pos, fun CL CR Cc _ _ _ Mc _ C hC => ?_⟩⟩⟩⟩⟩
  obtain ⟨T, hT, H⟩ := crG_core (by omega : 4 ≤ Nc) hL hC
  refine ⟨1 / (2 * C), T, by positivity, hT, fun lam hl hs N _ σ m2 => H _ Cp CR lam hl ?_ N σ m2⟩
  rw [le_div_iff₀ (by positivity)] at hs; linarith

/-- **The frozen statement `crit_asy`**. -/
theorem crG_asy : crit_asy := by
  refine fl_mono crG_asy_log fun Nc L _ q Cp CL CR Cc Mc _ _ _ _ _ H C hC => ?_
  obtain ⟨ls, T, h1, hT, H⟩ := H C hC
  refine ⟨min ls 1, lt_min h1 one_pos, fun ε hε => ⟨T * (1 + (ε / T + |Real.log (ε / T)|)), fun lam hl hs N hN σ m2 a1 a2 a3 a4 gb V K h j hj => ?_⟩⟩
  refine (H lam hl (hs.trans (min_le_left _ _)) N hN σ m2 a1 a2 a3 a4 gb V K h j hj).trans ?_
  have l1 : lam * j ≤ j := mul_le_of_le_one_left (Nat.cast_nonneg _) (hs.trans (min_le_right _ _))
  have x0 : 0 ≤ lam * j := by positivity
  have h2 : Real.log (1 + lam * j) ≤ Real.log (1 + j) := Real.log_le_log (by positivity) (by linarith)
  have h3 := h2.trans (crG_log (div_pos hε hT) (Nat.cast_nonneg j))
  calc _ ≤ T * (1 + (ε / T * j + (ε / T + |Real.log (ε / T)|))) := by gcongr
    _ = _ := by field_simp; ring
end Rg
