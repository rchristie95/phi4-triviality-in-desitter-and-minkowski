import FixedCoupling.RgSmDef3
import FixedCoupling.RgBxTor
import FixedCoupling.RgBxMom

/-!
# Glue, part 1: from Prop. A to the equation for `S` and to the end of the path

`sm_key` : `|2(1-τ)X - 𝗏| ≤ ε(a)(1+X)`, `X = S/r_a`, uniformly on the path (Prop. A with `m = 0`).
`sm_hit` : the path ends where `S = K 𝖫^{1/2}`, with `τ ≤ 3/2`; there `τ → 1`.
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
set_option linter.unusedVariables false
namespace Rg

lemma sm_LL : Tendsto bx_LL (𝓝[>] 0) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  refine (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun x => ?_
  rw [one_div]
lemma sm_LLp {c : ℝ} (hc : 0 < c) : Tendsto (fun a => bx_LL a ^ (-c)) (𝓝[>] 0) (𝓝 0) := (tendsto_rpow_neg_atTop hc).comp sm_LL
lemma sm_pos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := eventually_mem_nhdsWithin
lemma sm_LLinv : Tendsto (fun a => (√(bx_LL a))⁻¹) (𝓝[>] 0) (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp sm_LL)

variable {F : sm_Fam} (B : sm_Base F)
include B

/-- Eventually `r_a ∈ [1/4, 4]`, `z_* > 0`. -/
lemma sm_ev : ∀ᶠ a in 𝓝[>] 0, 0 < a ∧ 1 ≤ bx_LL a ∧ 1 / 4 ≤ F.ra a ∧ F.ra a ≤ 4 ∧ 0 < F.zs a ∧ 0 < F.G a := by
  obtain ⟨c, C, c0, hz⟩ := B.zs
  have h1 := B.ra.eventually (Ioo_mem_nhds (show 1 / 4 < F.r by linarith [B.r0.1]) (show F.r < 4 by linarith [B.r0.2]))
  have h2 := B.G.eventually (lt_mem_nhds (show 0 < 8 * Real.pi ^ 2 / 9 by positivity))
  filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, h1, hz, h2] with a a0 l h z g
  have l0 : 0 < bx_LL a := by linarith
  exact ⟨a0, l, h.1.le, h.2.le, lt_of_lt_of_le (by positivity) z.1, pos_of_mul_pos_left g l0.le⟩

lemma sm_S_cont (a : ℝ) : Continuous (F.S a) := bx_S_continuous (F.T 0) B.l0 F.νc a
lemma sm_S_mono (a : ℝ) : Monotone (F.S a) := bx_S_mono (F.T 0) B.l0 F.νc a fun _ => zero_le_one
omit B in
lemma sm_S_nn (a t : ℝ) : 0 ≤ F.S a t := integral_nonneg fun _ => sq_nonneg _

omit B in
lemma sm_Mo1 {a t : ℝ} : F.Mo a t 1 = F.S a t / F.ra a := by unfold sm_Fam.Mo sm_Fam.S bx_Sys.S; simp only [mul_one, pow_one]
lemma sm_Mo0 {a t : ℝ} : F.Mo a t 0 = 1 := by
  have h : ((F.T 0).sys F.l F.νc a t).P.real Set.univ = 1 := by have := bx_torP_prob (n := (F.T 0).n a) B.l0 ((F.T 0).mass F.νc a t); exact probReal_univ (μ := bx_torP F.l ((F.T 0).mass F.νc a t))
  unfold sm_Fam.Mo; simp only [mul_zero, pow_zero, integral_const, h, smul_eq_mul, mul_one, div_one]
omit B in
lemma sm_Mo_nn {a t : ℝ} (r : 0 ≤ F.ra a) (m : ℕ) : 0 ≤ F.Mo a t m := div_nonneg (integral_nonneg fun _ => by rw [pow_mul]; positivity) (by positivity)

open DSTriviality DSTriviality.PhiFour DSTriviality.Src in
/-- Gaussian growth of the moments. -/
lemma sm_mom {a t s : ℝ} (a0 : 0 < a) (r : 0 < F.ra a) (hs : F.S a t ≤ s) (s0 : 0 < s) (m : ℕ) : F.Mo a t m ≤ 4 * (2 * m).factorial * (s / F.ra a) ^ m := by
  have e : ∀ k : ℕ, ∫ o, ((F.T 0).sys F.l F.νc a t).fld 1 o ^ k ∂((F.T 0).sys F.l F.νc a t).P = avg (fun _ => F.l) (fun x => (F.T 0).mass F.νc a t x + 8 + (0 : Tor ((F.T 0).n a) → ℝ) x)
      (bx_tK ((F.T 0).n a) + Matrix.diagonal 0) fun φ => lin (bx_tw ((F.T 0).n a) a) φ ^ k := fun k => by
    rw [← bx_tor_avg]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    exact congrArg (· ^ k) (bx_tfld_one (a := a) φ)
  have d0 : Matrix.diagonal (0 : Tor ((F.T 0).n a) → ℝ) = 0 := Matrix.diagonal_zero
  have nn : EntryNonneg (bx_tK ((F.T 0).n a) + Matrix.diagonal (0 : Tor ((F.T 0).n a) → ℝ)) := by rw [d0, add_zero]; exact bx_tK_nn
  have sy : (bx_tK ((F.T 0).n a) + Matrix.diagonal (0 : Tor ((F.T 0).n a) → ℝ)).IsSymm := by rw [d0, add_zero]; exact bx_tK_symm
  have h2 := e 2
  have k := bx_mom_even (lam := fun _ => F.l) (b := fun x => (F.T 0).mass F.νc a t x + 8 + (0 : Tor ((F.T 0).n a) → ℝ) x) (fun _ => B.l0) nn sy
    (H := bx_tw ((F.T 0).n a) a) (fun x => by unfold bx_tw; have := bx_conf_pos (bx_torY a x); positivity) s0 (h2.symm.le.trans hs) m
  rw [← e] at k
  unfold sm_Fam.Mo
  rw [div_le_iff₀ (by positivity)]
  refine k.trans (le_of_eq ?_)
  rw [div_pow]; field_simp

/-- **Prop. A with `m = 0`**: the equation for the second moment. -/
theorem sm_key {K : ℝ} (hK : 0 < K) (A : sm_Av F K) : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ a in 𝓝[>] 0, 0 ≤ ε a ∧ ∀ t, F.Path K a t →
    |2 * (1 - F.tau a t) * (F.S a t / F.ra a) - bx_vv| ≤ ε a * (1 + F.S a t / F.ra a) := by
  obtain ⟨c, ⟨C1, h1⟩, h2⟩ := A
  obtain ⟨C2, h2⟩ := h2 0
  have v := bx_vv_pos
  refine ⟨fun a => |C1| * bx_LL a ^ (-(1 / 4) : ℝ) + |C2| * bx_LL a ^ (-(1 / 200) : ℝ) + 5000 / bx_vv ^ 2 * (1 + K) * (F.G a * bx_LL a) * (√(bx_LL a))⁻¹, ?_, ?_⟩
  · have := ((sm_LLp (c := 1 / 4) (by norm_num)).const_mul |C1|).add ((sm_LLp (c := 1 / 200) (by norm_num)).const_mul |C2|)
    have := this.add ((B.G.const_mul (5000 / bx_vv ^ 2 * (1 + K))).mul sm_LLinv)
    simpa using this
  filter_upwards [sm_ev B, h1, h2] with a ⟨a0, l1, r1, r2, z0, G0⟩ h1 h2
  have l0 : 0 < bx_LL a := by linarith
  have q0 : 0 < √(bx_LL a) := Real.sqrt_pos.2 l0
  have q1 : 1 ≤ √(bx_LL a) := Real.one_le_sqrt.2 l1
  have e1 : 0 ≤ bx_LL a ^ (-(1 / 4) : ℝ) := by positivity
  have e2 : 0 ≤ bx_LL a ^ (-(1 / 200) : ℝ) := by positivity
  refine ⟨by positivity, fun t ht => ?_⟩
  have r0 : 0 < F.ra a := by linarith
  have S0 := sm_S_nn (F := F) a t
  set X := F.S a t / F.ra a with hX
  have X0 : 0 ≤ X := by positivity
  have h1 := h1 t ht
  have h2 := h2 t ht
  rw [zero_add, zero_add, sm_Mo1, sm_Mo0 B, ← hX, pow_zero, mul_one, mul_one] at h2
  have m2 : F.Mo a t 2 ≤ 96 * ((F.S a t + 1) / F.ra a) ^ 2 := by
    have := sm_mom B a0 r0 (show F.S a t ≤ F.S a t + 1 by linarith) (by linarith) 2
    refine this.trans (le_of_eq ?_); norm_num [Nat.factorial]
  have b1 : (F.S a t + 1) / F.ra a ≤ 4 * (1 + X) := by
    rw [add_div]
    have : 1 / F.ra a ≤ 4 := by rw [div_le_iff₀ r0]; linarith
    linarith
  have b2 : (F.S a t + 1) / F.ra a ≤ 4 * ((1 + K) * √(bx_LL a)) := by
    rw [div_le_iff₀ r0]
    have : F.S a t + 1 ≤ (1 + K) * √(bx_LL a) := by linarith [ht.2]
    have w : 0 ≤ (1 + K) * √(bx_LL a) := by positivity
    nlinarith
  have b0 : 0 ≤ (F.S a t + 1) / F.ra a := by positivity
  have m3 : F.Mo a t 2 ≤ 5000 * ((1 + K) * √(bx_LL a)) * (1 + X) := by
    refine m2.trans ?_
    have := mul_le_mul b1 b2 b0 (by linarith)
    have w : 0 ≤ (1 + K) * √(bx_LL a) * (1 + X) := by positivity
    nlinarith
  have m0 := sm_Mo_nn (F := F) (t := t) r0.le 2
  have s : F.G a / bx_vv ^ 2 * F.Mo a t 2 ≤ 5000 / bx_vv ^ 2 * (1 + K) * (F.G a * bx_LL a) * (√(bx_LL a))⁻¹ * (1 + X) := by
    calc F.G a / bx_vv ^ 2 * F.Mo a t 2 ≤ F.G a / bx_vv ^ 2 * (5000 * ((1 + K) * √(bx_LL a)) * (1 + X)) := by gcongr
      _ = 5000 / bx_vv ^ 2 * (1 + K) * (F.G a * √(bx_LL a)) * (1 + X) := by ring
      _ = _ := by
        have : F.G a * bx_LL a * (√(bx_LL a))⁻¹ = F.G a * √(bx_LL a) := by
          nth_rw 1 [← Real.mul_self_sqrt l0.le]; field_simp
        rw [mul_assoc _ (F.G a * bx_LL a), this]
  have s0 : 0 ≤ F.G a / bx_vv ^ 2 * F.Mo a t 2 := by positivity
  have k1 : |(c a t - 2 * (1 - F.tau a t)) * X| ≤ |C1| * bx_LL a ^ (-(1 / 4) : ℝ) * X := by
    rw [abs_mul, abs_of_nonneg X0]
    exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) e1)) X0
  have k2 := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) e2)
  have k3 : 0 ≤ |C2| * bx_LL a ^ (-(1 / 200) : ℝ) * X := by positivity
  have k4 : 0 ≤ |C1| * bx_LL a ^ (-(1 / 4) : ℝ) := by positivity
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at k2
  rw [abs_le] at k1 k2 ⊢
  constructor <;> nlinarith

/-- **The path and its end.** -/
theorem sm_hit {K : ℝ} (hK : 0 < K) (H0 : sm_S0 F) (A : sm_Av F K) : ∃ t1 : ℝ → ℝ, (∀ᶠ a in 𝓝[>] 0, 0 < t1 a ∧ F.S a (t1 a) = K * √(bx_LL a) ∧ ∀ t ∈ Set.Icc 0 (t1 a), F.Path K a t) ∧
    Tendsto (fun a => F.tau a (t1 a)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨ε, e0, hε⟩ := sm_key B hK A
  obtain ⟨C, hC⟩ := H0
  have v := bx_vv_pos
  have sq := (Real.tendsto_sqrt_atTop.comp sm_LL).const_mul_atTop hK
  have ex : ∀ᶠ a in 𝓝[>] 0, ∃ t, 0 < t ∧ F.S a t = K * √(bx_LL a) ∧ ∀ s ∈ Set.Icc 0 t, F.Path K a s := by
    filter_upwards [sm_ev B, hε, hC, e0.eventually (gt_mem_nhds (show 0 < min 1 bx_vv from lt_min one_pos v)), sq.eventually_gt_atTop C] with a ⟨a0, l1, r1, r2, z0, G0⟩ ⟨ε0, h⟩ hC he hs
    have r0 : 0 < F.ra a := by linarith
    have hs : C < K * √(bx_LL a) := hs
    set tm := 3 * F.zs a / F.ra a with htm
    have tm0 : 0 ≤ tm := by positivity
    have top : K * √(bx_LL a) ≤ F.S a tm := by
      by_contra hn
      have hp : F.Path K a tm := ⟨⟨tm0, by rw [htm]; field_simp; exact le_rfl⟩, (not_le.1 hn).le⟩
      have k := h tm hp
      have τ : F.tau a tm = 3 / 2 := by unfold sm_Fam.tau; rw [htm]; field_simp
      rw [τ] at k
      have X0 : 0 ≤ F.S a tm / F.ra a := div_nonneg (sm_S_nn _ _) r0.le
      have := (abs_le.1 k).1
      have e1 := lt_of_lt_of_le he (min_le_left _ _)
      have e2 := lt_of_lt_of_le he (min_le_right _ _)
      nlinarith
    obtain ⟨t, ht, hS⟩ := intermediate_value_Icc tm0 (sm_S_cont B a).continuousOn ⟨(hC.trans hs.le), top⟩
    refine ⟨t, lt_of_le_of_ne ht.1 fun h0 => ?_, hS, fun s hs' => ⟨⟨hs'.1, ?_⟩, ?_⟩⟩
    · rw [← h0] at hS; linarith
    · have := mul_le_mul_of_nonneg_left (hs'.2.trans ht.2) r0.le
      refine this.trans (le_of_eq ?_); rw [htm]; field_simp
    · exact (sm_S_mono B a hs'.2).trans hS.le
  classical
  set t1 : ℝ → ℝ := fun a => if h : ∃ t, 0 < t ∧ F.S a t = K * √(bx_LL a) ∧ ∀ s ∈ Set.Icc 0 t, F.Path K a s then h.choose else 0 with ht1
  have ev : ∀ᶠ a in 𝓝[>] 0, 0 < t1 a ∧ F.S a (t1 a) = K * √(bx_LL a) ∧ ∀ t ∈ Set.Icc 0 (t1 a), F.Path K a t := by
    filter_upwards [ex] with a h
    simp only [ht1, dite_eq_left h]; exact h.choose_spec
  refine ⟨t1, ev, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have lim : Tendsto (fun a => (bx_vv + 1) * (4 / K) * (√(bx_LL a))⁻¹ + ε a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (sm_LLinv.const_mul ((bx_vv + 1) * (4 / K))).add e0
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [sm_ev B, hε, ev, e0.eventually (gt_mem_nhds one_pos)] with a ⟨a0, l1, r1, r2, z0, G0⟩ ⟨ε0, h⟩ ⟨p, hS, hP⟩ he
  have r0 : 0 < F.ra a := by linarith
  have q0 : 0 < √(bx_LL a) := Real.sqrt_pos.2 (by linarith)
  have k := h _ (hP _ ⟨p.le, le_rfl⟩)
  set X := F.S a (t1 a) / F.ra a with hX
  have Xl : K * √(bx_LL a) / 4 ≤ X := by rw [hX, hS]; gcongr
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) Xl
  rw [dist_comm, Real.dist_eq]
  have k2 : |1 - F.tau a (t1 a)| * (2 * X) ≤ (bx_vv + 1) + ε a * X := by
    have e : |1 - F.tau a (t1 a)| * (2 * X) = |2 * (1 - F.tau a (t1 a)) * X| := by rw [abs_mul, abs_mul, abs_two, abs_of_pos X0]; ring
    rw [e]
    have t := abs_sub_abs_le_abs_sub (2 * (1 - F.tau a (t1 a)) * X) bx_vv
    rw [abs_of_pos v] at t
    linarith
  have k3 : (bx_vv + 1) ≤ (bx_vv + 1) * (4 / K) * (√(bx_LL a))⁻¹ * X := by
    have : 1 ≤ 4 / K * (√(bx_LL a))⁻¹ * X := by
      calc (1 : ℝ) = 4 / K * (√(bx_LL a))⁻¹ * (K * √(bx_LL a) / 4) := by field_simp
        _ ≤ _ := by gcongr
    calc _ = (bx_vv + 1) * 1 := (mul_one _).symm
      _ ≤ (bx_vv + 1) * (4 / K * (√(bx_LL a))⁻¹ * X) := by gcongr
      _ = _ := by ring
  have k4 : |1 - F.tau a (t1 a)| * (2 * X) ≤ ((bx_vv + 1) * (4 / K) * (√(bx_LL a))⁻¹ + ε a) * X := by linarith
  have k5 : |1 - F.tau a (t1 a)| * 2 ≤ (bx_vv + 1) * (4 / K) * (√(bx_LL a))⁻¹ + ε a := le_of_mul_le_mul_right (by linarith) X0
  linarith [abs_nonneg (1 - F.tau a (t1 a))]
end Rg
