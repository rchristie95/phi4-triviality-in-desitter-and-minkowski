import FixedCoupling.RgSmcB8
import FixedCoupling.RgSmcB10
import FixedCoupling.RgSmbB7
import FixedCoupling.RgSmChk
/-!
# Prop. S, part B11: the lump near `|y| ≤ 16A`; the remainder of the score equation on typical fields, `smc_alg`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The lump is `-2τΩ²` up to `𝖫³/side²`. -/
theorem smc_tl (B : sm_Base F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → (0 ≤ 2 * F.tau a t ∧ 2 * F.tau a t ≤ 3) ∧ ∀ y : F.Site a, F.nr a y ≤ 16 * sm_A a →
    |F.p a * F.tl a t y + a ^ 2 * (2 * F.tau a t * F.Om a y ^ 2)| ≤ a ^ 2 * (C * (bx_LL a ^ 3 / F.side a ^ 2)) := by
  obtain ⟨C, hC⟩ := B.cr
  obtain ⟨c, c1, hQ⟩ := smc_Q_ev B
  refine ⟨32 * |C|, by positivity, ?_⟩
  filter_upwards [hC, hQ, smb_ok B, sm_LL.eventually_ge_atTop (16 * F.L + 16), smc_len_ev B 1, smc_small (Real.log c + (F.pw + 3)) 1 one_pos one_pos] with a hC Q O big l1 sml t ht
  have O := O t ht.1
  have a0 := O.a0; have z0 := O.z0
  have z1 := Q.z1
  have L1 : (81 : ℝ) ≤ F.L := by exact_mod_cast B.L1
  have l1' : 1 ≤ bx_LL a := by linarith
  have L0 : 0 < bx_LL a := by linarith
  have r0 : 0 ≤ F.ra a := by linarith [O.r1]
  have P0 : 0 < F.side a := lt_of_lt_of_le (by positivity) Q.P1
  refine ⟨⟨?_, ?_⟩, fun y hy => ?_⟩
  · unfold sm_Fam.tau; have := O.t0; positivity
  · unfold sm_Fam.tau; rw [show 2 * (F.ra a * t / (2 * F.zs a)) = F.ra a * t / F.zs a by field_simp, div_le_iff₀ z0]; exact ht.2
  have h := sm_lump_form (F := F) (t := t) a0.ne' z0.ne' y
  have w0 : F.w a y = 0 := by
    have q : F.nr a y / bx_LL a ^ F.pw ≤ 1 := by
      rw [div_le_one (by positivity)]
      refine hy.trans ?_
      calc 16 * sm_A a ≤ bx_LL a * bx_LL a := by
            refine mul_le_mul (by linarith) ?_ (by linarith [l1.2.2.2.2.1]) L0.le
            rw [smc_A_eq l1']; have := Real.rpow_le_rpow_of_exponent_le l1' (show (5 / 16 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
        _ = bx_LL a ^ 2 := by ring
        _ ≤ _ := pow_le_pow_right₀ l1' (by have := B.pw; omega)
    unfold sm_Fam.w
    rw [max_eq_left (by rw [mul_div_assoc]; linarith), min_eq_right zero_le_one, mul_zero]
  have pz : F.p a = (F.zs a)⁻¹ := (inv_inv _).symm
  have e : F.p a * F.tl a t y + a ^ 2 * (2 * F.tau a t * F.Om a y ^ 2) = a ^ 2 * (F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0)) / (a ^ 2 * F.zs a)) := by
    rw [w0, zero_div, mul_zero, add_zero] at h
    have : F.p a * F.tl a t y = a ^ 2 * (F.tl a t y / (a ^ 2 * F.zs a)) := by rw [pz]; field_simp
    rw [this, h]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have N1 : (F.N a : ℝ) ≤ 2 * bx_LL a := by
    have e1 : (F.L : ℝ) ^ F.N a = F.side a / a := by unfold sm_Fam.side; field_simp
    have h1 : (F.N a : ℝ) * Real.log F.L = Real.log (F.side a) + bx_LL a := by
      rw [← Real.log_pow, e1, Real.log_div P0.ne' a0.ne']; unfold bx_LL; rw [one_div, Real.log_inv]; ring
    have h2 : 1 ≤ Real.log F.L := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have h3 : Real.log (F.side a) ≤ bx_LL a := by
      have hl := Q.lg
      calc _ ≤ Real.log (c * bx_LL a ^ (F.pw + 3)) := Real.log_le_log P0 Q.P2
        _ = Real.log c * 1 + (F.pw + 3) * Real.log (bx_LL a) := by rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ Real.log c * Real.log (bx_LL a) + (F.pw + 3) * Real.log (bx_LL a) := by gcongr; exact Real.log_nonneg c1
        _ = ((Real.log c + (F.pw + 3)) * sm_pl a 1 * bx_LL a ^ (-1 : ℝ)) * bx_LL a := by unfold sm_pl; rw [Real.rpow_neg_one]; field_simp
        _ ≤ 1 * bx_LL a := by gcongr
        _ = _ := one_mul _
    nlinarith [(Nat.cast_nonneg (F.N a) : (0 : ℝ) ≤ _)]
  have e2 : (F.side a) ^ 2 = a ^ 2 * (F.L : ℝ) ^ (2 * F.N a) := by unfold sm_Fam.side; rw [mul_pow, ← pow_mul, mul_comm (F.N a)]
  rw [abs_div, abs_mul, abs_of_nonneg r0, abs_of_pos (by positivity : 0 < a ^ 2 * F.zs a), abs_sub_comm]
  calc _ ≤ 4 * (|C| * (2 * bx_LL a) ^ 3 / (F.L : ℝ) ^ (2 * F.N a)) / (a ^ 2 * 1) := by
        gcongr; exacts [O.r2, hC.trans (by gcongr; exact le_abs_self C)]
    _ = _ := by rw [e2]; field_simp; ring

/-- The remainder of the score equation on a typical field. -/
theorem smc_alg (B : sm_Base F) (ok : sma_Ok F a) (K : smb_Kn F a k) (Kd : smb_Kd F a k) (a0 : 0 < a) {C M w : ℝ} {c' : ℕ} {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ}
    {ωQ : F.Site a → ℝ} {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ}
    (L : sh_LastStep' (F.par a) (F.m a) C M (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY)
    (T : sh_J (F.par a) (F.m a) C c' M (F.g a) (F.p a) (F.om a) (sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3) (sh_EE (F.par a) (F.m a) EY) ωQ Ker)
    (Co : sh_Coef (F.par a) (F.m a) a C (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) (F.fl a t).1 ϖ zb) (C0 : 0 ≤ C) (g0 : 0 ≤ F.g a)
    (hw : ∀ x, 0 ≤ F.p a * F.om a x ∧ F.p a * F.om a x ≤ w) (u0 : 0 < sh_u M (F.g a)) {g e v : F.Site a → ℝ} {τ θ : ℝ} (τ0 : 0 ≤ τ)
    (hθ : ∀ y : F.Site a, F.nr a y ≤ 16 * sm_A a → |F.p a * F.tl a t y + a ^ 2 * (τ * F.Om a y ^ 2)| ≤ a ^ 2 * θ) (sU : ∀ y, smc_U F a g y ≠ 0 → F.nr a y ≤ 16 * sm_A a)
    {χ : F.Fld a} (hχ : χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a)) :
    |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ (smc_U F a g)
      + ∑ y, (a ^ 3 * v y + a ^ 3 * e y - a * smc_H g y) * χ y + F.G a * ∑ y, (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * smc_U F a g y| ≤
    sh_u M (F.g a) / smb_s F a * (a ^ 3 * ∑ y, |smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - v y - e y| + τ * a ^ 2 * ∑ y, F.Om a y ^ 2 * |smc_U F a g y - a * g y| + a ^ 2 * θ * ∑ y, |smc_U F a g y|
      + |zb| * ∑ y, |∑ μ, st_L μ (smc_U F a g) y|) +
    ∑ y, smc_Hm F a k g y * (smc_f0 ((F.L : ℝ) ^ F.J a) (sh_u M (F.g a) / smb_s F a) C c' (sh_u M (F.g a)) (F.g a) + smc_f1 ((F.L : ℝ) ^ F.J a) (smb_s F a) (sh_u M (F.g a) / smb_s F a) C c' (sh_u M (F.g a)) (F.g a) a w * (F.p a * F.om a y)) := by
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast K.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have P2 : 2 ≤ (F.par a).q.P := by have := B.P8; change 2 ≤ F.q.P; omega
  have f := smc_force P2 L T Co C0 g0 a0.le hw u0 (by rw [es]; exact s1) hχ (smc_U_dir K Kd a0 g)
  rw [es] at f
  have hx := fun y => smb_Typ_le u0 K.s1 hχ y
  set U := smc_U F a g with hU
  set X := sh_u M (F.g a) / smb_s F a with hX
  have X0 : 0 < X := by positivity
  set D1 := fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U with hD1
  have ec : sh_c1 (F.par a) (F.m a) = F.C1 a 0 0 := rfl
  rw [ec] at f
  have id1 : ∑ y, (a ^ 3 * v y + a ^ 3 * e y - a * smc_H g y) * χ y = ∑ x, F.p a * F.tl a t x * χ x * U x
      - (∑ y, a ^ 3 * (smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - v y - e y) * χ y) + (∑ y, τ * a ^ 2 * (F.Om a y ^ 2 * (U y - a * g y)) * χ y)
      - ∑ y, (F.p a * F.tl a t y + a ^ 2 * (τ * F.Om a y ^ 2)) * U y * χ y := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    have : a * smc_H g y = a ^ 3 * (smc_H g y / a ^ 2) := by field_simp
    rw [this]; ring
  have b1 : |∑ y, a ^ 3 * (smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - v y - e y) * χ y| ≤ X * (a ^ 3 * ∑ y, |smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - v y - e y|) := by
    rw [mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3), mul_comm X]
    exact mul_le_mul_of_nonneg_left (hx y) (by positivity)
  have b2 : |∑ y, τ * a ^ 2 * (F.Om a y ^ 2 * (U y - a * g y)) * χ y| ≤ X * (τ * a ^ 2 * ∑ y, F.Om a y ^ 2 * |U y - a * g y|) := by
    rw [mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ * a ^ 2), abs_mul, abs_of_nonneg (sq_nonneg (F.Om a y)), mul_comm X]
    exact mul_le_mul_of_nonneg_left (hx y) (by positivity)
  have b3 : |∑ y, (F.p a * F.tl a t y + a ^ 2 * (τ * F.Om a y ^ 2)) * U y * χ y| ≤ X * (a ^ 2 * θ * ∑ y, |U y|) := by
    rw [mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    by_cases h : U y = 0
    · rw [h]; simp
    have h1 := hθ y (sU y h)
    have h2 : 0 ≤ a ^ 2 * θ := (abs_nonneg _).trans h1
    rw [abs_mul, abs_mul, mul_comm X]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (hx y) (abs_nonneg _) (by positivity)
  have b4 : |zb * ∑ x, χ x * ∑ μ, st_L μ U x| ≤ X * (|zb| * ∑ y, |∑ μ, st_L μ U y|) := by
    rw [abs_mul, mul_left_comm, mul_sum]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)) (abs_nonneg _)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hx y) (abs_nonneg _)
  rw [id1]
  set s1' := ∑ x, F.p a * F.tl a t x * χ x * U x
  set q1 := ∑ y, a ^ 3 * (smc_H g y / a ^ 2 - τ * F.Om a y ^ 2 * g y - v y - e y) * χ y
  set q2 := ∑ y, τ * a ^ 2 * (F.Om a y ^ 2 * (U y - a * g y)) * χ y
  set q3 := ∑ y, (F.p a * F.tl a t y + a ^ 2 * (τ * F.Om a y ^ 2)) * U y * χ y
  set q4 := zb * ∑ x, χ x * ∑ μ, st_L μ U x
  set q5 := F.G a * ∑ y, (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * U y
  have id2 : D1 + (s1' - q1 + q2 - q3) + q5 = (D1 + s1' + q5 - q4) + (-q1 + q2 - q3 + q4) := by ring
  rw [id2]
  have t1 : |-q1 + q2 - q3 + q4| ≤ |q1| + |q2| + |q3| + |q4| := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le q1, neg_abs_le q2, neg_abs_le q3, neg_abs_le q4, le_abs_self q1, le_abs_self q2, le_abs_self q3, le_abs_self q4]
  refine (abs_add_le _ _).trans ((add_le_add f t1).trans ?_)
  have := add_le_add (add_le_add (add_le_add b1 b2) b3) b4
  rw [mul_add, mul_add, mul_add]
  linarith
end Rg
