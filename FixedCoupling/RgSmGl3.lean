import FixedCoupling.RgSmGl1

/-!
# Glue, part 3: the choice of the side `L^N`, of the scale `J` and of the length `m`; `g_J 𝖫 → 8π²/9`
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
set_option linter.unusedVariables false
namespace Rg

lemma sm_inv : Tendsto (fun a : ℝ => 1 / a) (𝓝[>] 0) atTop := by
  simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
lemma sm_logo : Tendsto (fun a => Real.log (bx_LL a) / bx_LL a) (𝓝[>] 0) (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp sm_LL

/-- The side. -/
theorem sm_N {L : ℕ} (hL : 3 ≤ L) (p : ℕ) : ∃ N : ℝ → ℕ, (∀ a, 2 ≤ N a) ∧ ∀ᶠ a in 𝓝[>] 0, bx_LL a ^ p ≤ a * (L : ℝ) ^ N a ∧ a * (L : ℝ) ^ N a ≤ L * bx_LL a ^ p ∧ (N a : ℝ) ≤ 2 * bx_LL a := by
  have L3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact Real.exp_one_lt_three.le.trans L3
  have ex : ∀ᶠ a in 𝓝[>] 0, ∃ N : ℕ, 2 ≤ N ∧ bx_LL a ^ p ≤ a * (L : ℝ) ^ N ∧ a * (L : ℝ) ^ N ≤ L * bx_LL a ^ p ∧ (N : ℝ) ≤ 2 * bx_LL a := by
    have s1 := (sm_logo.const_mul (p : ℝ)).eventually (gt_mem_nhds (show (p : ℝ) * 0 < 1 / 2 by norm_num))
    filter_upwards [sm_pos, sm_LL.eventually_ge_atTop (2 * Real.log L + 1), sm_inv.eventually_ge_atTop (L : ℝ), s1] with a a0 l1 i1 s1
    have l0 : 1 ≤ bx_LL a := by linarith
    have lp : 1 ≤ bx_LL a ^ p := one_le_pow₀ l0
    have hx : (L : ℝ) ≤ bx_LL a ^ p / a := by
      calc (L : ℝ) ≤ 1 * (1 / a) := by linarith
        _ ≤ bx_LL a ^ p * (1 / a) := by gcongr
        _ = _ := by ring
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (show 1 ≤ bx_LL a ^ p / a by linarith) (show 1 < (L : ℝ) by linarith)
    rw [le_div_iff₀ a0] at h1
    rw [div_lt_iff₀ a0] at h2
    have n1 : n ≠ 0 := by
      rintro rfl
      rw [zero_add, pow_one] at h2
      have := (le_div_iff₀ a0).1 hx
      linarith
    have up : a * (L : ℝ) ^ (n + 1) ≤ L * bx_LL a ^ p := by
      calc _ = L * ((L : ℝ) ^ n * a) := by ring
        _ ≤ _ := by gcongr
    refine ⟨n + 1, by omega, by linarith, up, ?_⟩
    have k := Real.log_le_log (by positivity) up
    rw [Real.log_mul a0.ne' (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at k
    have e : Real.log a = -bx_LL a := by unfold bx_LL; rw [one_div, Real.log_inv]; ring
    have s2 : (p : ℝ) * Real.log (bx_LL a) ≤ bx_LL a / 2 := by
      have : (p : ℝ) * Real.log (bx_LL a) / bx_LL a < 1 / 2 := by rw [mul_div_assoc]; exact s1
      rw [div_lt_iff₀ (by linarith)] at this; linarith
    rw [e] at k
    have : ((n + 1 : ℕ) : ℝ) * 1 ≤ ((n + 1 : ℕ) : ℝ) * Real.log L := by gcongr
    linarith
  classical
  refine ⟨fun a => if h : ∃ N : ℕ, 2 ≤ N ∧ bx_LL a ^ p ≤ a * (L : ℝ) ^ N ∧ a * (L : ℝ) ^ N ≤ L * bx_LL a ^ p ∧ (N : ℝ) ≤ 2 * bx_LL a then h.choose else 2, fun a => ?_, ?_⟩
  · dsimp only; split
    · next h => exact h.choose_spec.1
    · exact le_rfl
  · filter_upwards [ex] with a h
    simp only [dite_eq_left h]; exact h.choose_spec.2

/-- The scale `J` with `a² L^{2J} ≍ g_J`, and the size of `g_J`. -/
theorem sm_J {L : ℕ} (hL : 3 ≤ L) {l C : ℝ} (l0 : 0 < l) (C0 : 0 < C) {N : ℝ → ℕ} {gb : ℝ → ℕ → ℝ}
    (hN : ∀ᶠ a in 𝓝[>] 0, bx_LL a ≤ a * (L : ℝ) ^ N a ∧ (N a : ℝ) ≤ 2 * bx_LL a)
    (hg : ∀ᶠ a in 𝓝[>] 0, (∀ j, j < N a → 0 < gb a j ∧ gb a j ≤ 1 ∧ 1 / gb a j - 1 / l ≤ C * (j + 1)) ∧ ∀ j, j + 1 < N a → gb a j / 2 ≤ gb a (j + 1))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ᶠ a in 𝓝[>] 0, ∀ j < N a, |1 / gb a j - 1 / l - crit_bt L * j| ≤ ε * j + T) :
    ∃ J : ℝ → ℕ, (∀ᶠ a in 𝓝[>] 0, 1 ≤ J a ∧ J a + 2 ≤ N a ∧ a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ gb a (J a) ∧ gb a (J a) ≤ 2 * L ^ 2 * (a ^ 2 * (L : ℝ) ^ (2 * J a))) ∧
      Tendsto (fun a => gb a (J a) * bx_LL a) (𝓝[>] 0) (𝓝 (8 * Real.pi ^ 2 / 9)) := by
  have L3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact Real.exp_one_lt_three.le.trans L3
  classical
  let J : ℝ → ℕ := fun a => Nat.findGreatest (fun j => a ^ 2 * (L : ℝ) ^ (2 * j) ≤ gb a j) (N a - 2)
  have hJ : ∀ᶠ a in 𝓝[>] 0, 1 ≤ J a ∧ J a + 2 ≤ N a ∧ a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ gb a (J a) ∧ gb a (J a) ≤ 2 * L ^ 2 * (a ^ 2 * (L : ℝ) ^ (2 * J a)) := by
    filter_upwards [sm_pos, sm_LL.eventually_gt_atTop ((L : ℝ) ^ 2), sm_inv.eventually_ge_atTop ((L : ℝ) ^ 2 * (1 / l + 2 * C + 1)), hN, hg] with a a0 l1 i1 ⟨n1, n2⟩ ⟨g1, g2⟩
    have i2 : a * ((L : ℝ) ^ 2 * (1 / l + 2 * C + 1)) ≤ 1 := by rw [le_div_iff₀ a0] at i1; linarith
    have q : 0 < 1 / l := by positivity
    have L9 : 1 ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have a1 : a ≤ 1 := by
      have : 1 ≤ (L : ℝ) ^ 2 * (1 / l + 2 * C + 1) := by nlinarith
      nlinarith
    have N3 : 3 ≤ N a := by
      by_contra hn
      have : (L : ℝ) ^ N a ≤ (L : ℝ) ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
      have : a * (L : ℝ) ^ N a ≤ 1 * (L : ℝ) ^ 2 := by gcongr
      linarith
    have P1 : a ^ 2 * (L : ℝ) ^ (2 * 1) ≤ gb a 1 := by
      obtain ⟨u, -, w⟩ := g1 1 (by omega)
      have w : 1 / gb a 1 ≤ 1 / l + 2 * C := by push_cast at w; linarith
      rw [div_le_iff₀ u] at w
      have : a ^ 2 * (L : ℝ) ^ (2 * 1) * (1 / l + 2 * C) ≤ 1 := by
        calc _ ≤ a * (a * ((L : ℝ) ^ 2 * (1 / l + 2 * C + 1))) := by
              rw [mul_one]; have : 0 ≤ a ^ 2 * (L : ℝ) ^ 2 := by positivity
              nlinarith
          _ ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
      by_contra hn
      push Not at hn
      have := mul_lt_mul_of_pos_left hn (show 0 < 1 / l + 2 * C by positivity)
      linarith
    have J1 : 1 ≤ J a := Nat.le_findGreatest (by omega) P1
    have J2 : J a ≤ N a - 2 := Nat.findGreatest_le _
    have PJ : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ gb a (J a) := Nat.findGreatest_spec (P := fun j => a ^ 2 * (L : ℝ) ^ (2 * j) ≤ gb a j) (show 1 ≤ N a - 2 by omega) P1
    have big : 1 < a ^ 2 * (L : ℝ) ^ (2 * (N a - 2)) := by
      have e : a ^ 2 * (L : ℝ) ^ (2 * (N a - 2)) * (L : ℝ) ^ 4 = (a * (L : ℝ) ^ N a) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]; congr 2; omega
      have : ((L : ℝ) ^ 2) ^ 2 < (a * (L : ℝ) ^ N a) ^ 2 := by gcongr; linarith
      rw [← e, ← pow_mul] at this
      have L4 : 0 < (L : ℝ) ^ (2 * 2) := by positivity
      norm_num at this L4 ⊢
      nlinarith
    have Jn : J a ≠ N a - 2 := fun h => by rw [h] at PJ; linarith [(g1 (N a - 2) (by omega)).2.1]
    have np : ¬ a ^ 2 * (L : ℝ) ^ (2 * (J a + 1)) ≤ gb a (J a + 1) :=
      Nat.findGreatest_is_greatest (P := fun j => a ^ 2 * (L : ℝ) ^ (2 * j) ≤ gb a j) (n := N a - 2) (Nat.lt_succ_self _) (by omega)
    refine ⟨J1, by omega, PJ, ?_⟩
    have := g2 (J a) (by omega)
    push Not at np
    have e : a ^ 2 * (L : ℝ) ^ (2 * (J a + 1)) = L ^ 2 * (a ^ 2 * (L : ℝ) ^ (2 * J a)) := by ring
    rw [e] at np; linarith
  refine ⟨J, hJ, ?_⟩
  -- `J / 𝖫 → 1 / log L`
  have lim : Tendsto (fun a => (J a : ℝ) / bx_LL a) (𝓝[>] 0) (𝓝 (1 / Real.log L)) := by
    have b1 : Tendsto (fun a => (Real.log (1 / l + 5 * C) + Real.log (bx_LL a) + Real.log (2 * L ^ 2)) / bx_LL a) (𝓝[>] 0) (𝓝 0) := by
      have := ((tendsto_const_nhds (x := Real.log (1 / l + 5 * C) + Real.log (2 * L ^ 2))).div_atTop sm_LL).add sm_logo
      rw [add_zero] at this
      refine this.congr fun a => ?_
      ring
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ b1
    filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, hN, hg, hJ] with a a0 l1 ⟨n1, n2⟩ ⟨g1, _⟩ ⟨j1, j2, j3, j4⟩
    have L0 : 0 < bx_LL a := by linarith
    obtain ⟨g0, g1, w⟩ := g1 (J a) (by omega)
    have q : 0 < 1 / l := by positivity
    have jN : (J a : ℝ) + 2 ≤ N a := by exact_mod_cast j2
    have hi : 1 / gb a (J a) ≤ (1 / l + 5 * C) * bx_LL a := by nlinarith
    have lg : -Real.log (gb a (J a)) ≤ Real.log (1 / l + 5 * C) + Real.log (bx_LL a) := by
      rw [← Real.log_mul (by positivity) L0.ne', ← Real.log_inv, ← one_div]
      exact Real.log_le_log (by positivity) hi
    have e : Real.log a = -bx_LL a := by unfold bx_LL; rw [one_div, Real.log_inv]; ring
    have el : Real.log (a ^ 2 * (L : ℝ) ^ (2 * J a)) = 2 * (J a * Real.log L - bx_LL a) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, e]; push_cast; ring
    have k1 := Real.log_le_log (by positivity) j3
    have k2 := Real.log_le_log g0 j4
    rw [Real.log_mul (by positivity) (by positivity), el] at k2
    rw [el] at k1
    have k3 := Real.log_nonpos g0.le g1
    have k4 : 0 ≤ Real.log (2 * L ^ 2) := Real.log_nonneg (by nlinarith)
    have : |(J a : ℝ) * Real.log L - bx_LL a| ≤ Real.log (1 / l + 5 * C) + Real.log (bx_LL a) + Real.log (2 * L ^ 2) := by rw [abs_le]; constructor <;> linarith
    rw [Real.dist_eq]
    have e2 : (J a : ℝ) / bx_LL a - 1 / Real.log L = (J a * Real.log L - bx_LL a) / (bx_LL a * Real.log L) := by field_simp
    rw [e2, abs_div, abs_of_pos (by positivity : 0 < bx_LL a * Real.log L)]
    calc _ ≤ |(J a : ℝ) * Real.log L - bx_LL a| / (bx_LL a * 1) := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  have bt : crit_bt L * (1 / Real.log L) = 9 / (8 * Real.pi ^ 2) := by unfold crit_bt; field_simp
  have bt0 : 0 < crit_bt L := by unfold crit_bt; positivity
  have key : Tendsto (fun a => (1 / gb a (J a)) / bx_LL a) (𝓝[>] 0) (𝓝 (9 / (8 * Real.pi ^ 2))) := by
    rw [Metric.tendsto_nhds]
    intro ε ε0
    obtain ⟨T, hT⟩ := ha (ε / 8) (by positivity)
    have t1 := (tendsto_const_nhds (x := |T| + 1 / l)).div_atTop sm_LL
    have t2 := (lim.sub_const (1 / Real.log L)).abs.const_mul (crit_bt L)
    rw [sub_self, abs_zero, mul_zero] at t2
    filter_upwards [hT, hN, hJ, sm_LL.eventually_ge_atTop 1, t1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)), t2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))]
      with a hT ⟨n1, n2⟩ ⟨j1, j2, j3, j4⟩ l1 t1 t2
    have L0 : 0 < bx_LL a := by linarith
    have hT := hT (J a) (by omega)
    have jN : (J a : ℝ) + 2 ≤ N a := by exact_mod_cast j2
    rw [Real.dist_eq, ← bt]
    have e : 1 / gb a (J a) / bx_LL a - crit_bt L * (1 / Real.log L) =
      (1 / gb a (J a) - 1 / l - crit_bt L * J a) / bx_LL a + 1 / l / bx_LL a + crit_bt L * ((J a : ℝ) / bx_LL a - 1 / Real.log L) := by ring
    rw [e]
    have x1 : |(1 / gb a (J a) - 1 / l - crit_bt L * J a) / bx_LL a| ≤ ε / 4 + |T| / bx_LL a := by
      rw [abs_div, abs_of_pos L0, div_le_iff₀ L0]
      have := le_abs_self T
      have e : (ε / 4 + |T| / bx_LL a) * bx_LL a = ε / 4 * bx_LL a + |T| := by field_simp
      rw [e]; nlinarith
    have x2 : |1 / l / bx_LL a| = 1 / l / bx_LL a := abs_of_pos (by positivity)
    have x3 : |crit_bt L * ((J a : ℝ) / bx_LL a - 1 / Real.log L)| = crit_bt L * |(J a : ℝ) / bx_LL a - 1 / Real.log L| := by rw [abs_mul, abs_of_pos bt0]
    have x4 : (|T| + 1 / l) / bx_LL a = |T| / bx_LL a + 1 / l / bx_LL a := by ring
    have y1 := abs_add_le ((1 / gb a (J a) - 1 / l - crit_bt L * J a) / bx_LL a + 1 / l / bx_LL a) (crit_bt L * ((J a : ℝ) / bx_LL a - 1 / Real.log L))
    have y2 := abs_add_le ((1 / gb a (J a) - 1 / l - crit_bt L * J a) / bx_LL a) (1 / l / bx_LL a)
    linarith
  have := key.inv₀ (by positivity)
  rw [inv_div] at this
  refine this.congr fun a => ?_
  simp [mul_comm]

/-- The length `m` of the last step. -/
theorem sm_mm {L : ℕ} (hL : 3 ≤ L) {N J : ℝ → ℕ} {g : ℝ → ℝ} (hN : ∀ᶠ a in 𝓝[>] 0, bx_LL a ≤ a * (L : ℝ) ^ N a) (g0 : Tendsto g (𝓝[>] 0) (𝓝[>] 0))
    (hJ : ∀ᶠ a in 𝓝[>] 0, a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ g a) : ∃ mm : ℝ → ℝ → ℕ, ∀ k, 0 < k → k < 1 / 2 → ∀ᶠ a in 𝓝[>] 0, J a + mm k a + 2 ≤ N a ∧
      a * (L : ℝ) ^ (J a + mm k a) ≤ 1 ∧ g a ^ (-k) ≤ (L : ℝ) ^ (2 * mm k a) ∧ (L : ℝ) ^ (2 * mm k a) ≤ (L : ℝ) ^ 2 * g a ^ (-k) := by
  have L3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have ex : ∀ k a : ℝ, ∃ m : ℕ, g a ^ (-k) ≤ (L : ℝ) ^ (2 * m) := fun k a => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (g a ^ (-k)) (show 1 < (L : ℝ) by linarith)
    exact ⟨n, hn.le.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩
  classical
  refine ⟨fun k a => Nat.find (ex k a), fun k k0 k1 => ?_⟩
  have g0' : Tendsto g (𝓝[>] 0) (𝓝 0) := g0.mono_right nhdsWithin_le_nhds
  have t : Tendsto (fun a => (L : ℝ) ^ 2 * g a ^ (1 - k)) (𝓝[>] 0) (𝓝 0) := by
    have := (g0'.rpow_const (p := 1 - k) (Or.inr (by linarith))).const_mul ((L : ℝ) ^ 2)
    rwa [Real.zero_rpow (by linarith), mul_zero] at this
  filter_upwards [sm_pos, hN, hJ, g0.eventually self_mem_nhdsWithin, g0'.eventually (gt_mem_nhds one_pos), t.eventually (gt_mem_nhds one_pos), sm_LL.eventually_ge_atTop ((L : ℝ) ^ 2)]
    with a a0 hN hJ gp g1 ht l1
  have gp : 0 < g a := gp
  have lo := Nat.find_spec (ex k a)
  set m := Nat.find (ex k a) with hm
  have gk : 1 ≤ g a ^ (-k) := by rw [Real.rpow_neg gp.le]; exact one_le_inv₀ (by positivity) |>.2 (Real.rpow_le_one gp.le g1.le k0.le)
  have hi : (L : ℝ) ^ (2 * m) ≤ (L : ℝ) ^ 2 * g a ^ (-k) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero, pow_zero]
      have : 1 ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    · have := Nat.find_min (ex k a) (show m - 1 < Nat.find (ex k a) by omega)
      push Not at this
      have e : (L : ℝ) ^ (2 * m) = (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * (m - 1)) := by rw [← pow_add]; congr 1; omega
      rw [e]; gcongr
  have s : a * (L : ℝ) ^ (J a + m) ≤ 1 := by
    have : (a * (L : ℝ) ^ (J a + m)) ^ 2 ≤ 1 := by
      calc (a * (L : ℝ) ^ (J a + m)) ^ 2 = a ^ 2 * (L : ℝ) ^ (2 * J a) * (L : ℝ) ^ (2 * m) := by ring
        _ ≤ g a * ((L : ℝ) ^ 2 * g a ^ (-k)) := by gcongr
        _ = (L : ℝ) ^ 2 * g a ^ (1 - k) := by rw [sub_eq_add_neg, Real.rpow_add gp, Real.rpow_one]; ring
        _ ≤ 1 := ht.le
    exact (sq_le_one_iff₀ (by positivity)).1 this
  refine ⟨?_, s, lo, hi⟩
  rw [← pow_le_pow_iff_right₀ (show 1 < (L : ℝ) by linarith)]
  have : a * (L : ℝ) ^ (J a + m + 2) ≤ a * (L : ℝ) ^ N a := by
    calc _ = a * (L : ℝ) ^ (J a + m) * (L : ℝ) ^ 2 := by ring
      _ ≤ 1 * (L : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left this a0
end Rg
