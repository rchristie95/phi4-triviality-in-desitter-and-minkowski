import RealTime.AdsMVb
/-!
# A bounded potential, a function of the distance from a plane: the score equation
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.AdsM.V
open Rg RealTime.Mass
open RealTime.Mass.N (form_le cen_ar cen_ar2 kh kh_sum kh_TT Th_ev)
open MeasureTheory ProbabilityTheory Filter Topology Finset FlatTriviality
open scoped ENNReal NNReal Matrix
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {Pv : Prof} {a t : ℝ} {k k' : ℕ}
open scoped Nat

/-- The remainder of the score equation on a typical field, `τ` of either sign. -/
theorem smc_alg (B : sm_Base F) (ok : sma_Ok F a) (K : smb_Kn F a k) (Kd : smb_Kd F a k) (a0 : 0 < a) {C M w : ℝ} {c' : ℕ} {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ}
    {ωQ : F.Site a → ℝ} {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ}
    (L : sh_LastStep' (F.par a) (F.m a) C M (F.g a) V₀ ((flV F Pv a t)).1 ((flV F Pv a t)).2 QW Q3 EY)
    (T : sh_J (F.par a) (F.m a) C c' M (F.g a) (F.p a) (oW F a) (sh_Q (F.par a) (F.m a) ((flV F Pv a t)).1 QW Q3) (sh_EE (F.par a) (F.m a) EY) ωQ Ker)
    (Co : sh_Coef (F.par a) (F.m a) a C (F.g a) (F.G a) (F.p a) ((tlV F Pv a t)) (oW F a) ((flV F Pv a t)).1 ϖ zb) (C0 : 0 ≤ C) (g0 : 0 ≤ F.g a)
    (hw : ∀ x, 0 ≤ F.p a * oW F a x ∧ F.p a * oW F a x ≤ w) (u0 : 0 < sh_u M (F.g a)) {g e v : F.Site a → ℝ} {τ θ : ℝ}
    (hθ : ∀ y : F.Site a, F.nr a y ≤ 16 * sm_A a → |F.p a * (tlV F Pv a t) y + a ^ 2 * (τ * Wq F Pv a y)| ≤ a ^ 2 * θ) (sU : ∀ y, smc_U F a g y ≠ 0 → F.nr a y ≤ 16 * sm_A a)
    {χ : F.Fld a} (hχ : χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a)) :
    |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) ((flV F Pv a t)).1 χ + sh_Q (F.par a) (F.m a) ((flV F Pv a t)).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ (smc_U F a g)
      + ∑ y, (a ^ 3 * v y + a ^ 3 * e y - a * smc_H g y) * χ y + F.G a * ∑ y, (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * smc_U F a g y| ≤
    sh_u M (F.g a) / smb_s F a * (a ^ 3 * ∑ y, |smc_H g y / a ^ 2 - τ * Wq F Pv a y * g y - v y - e y| + |τ| * a ^ 2 * ∑ y, Wq F Pv a y * |smc_U F a g y - a * g y| + a ^ 2 * θ * ∑ y, |smc_U F a g y|
      + |zb| * ∑ y, |∑ μ, st_L μ (smc_U F a g) y|) +
    ∑ y, smc_Hm F a k g y * (smc_f0 ((F.L : ℝ) ^ F.J a) (sh_u M (F.g a) / smb_s F a) C c' (sh_u M (F.g a)) (F.g a) + smc_f1 ((F.L : ℝ) ^ F.J a) (smb_s F a) (sh_u M (F.g a) / smb_s F a) C c' (sh_u M (F.g a)) (F.g a) a w * (F.p a * oW F a y)) := by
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
  set D1 := fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) ((flV F Pv a t)).1 χ + sh_Q (F.par a) (F.m a) ((flV F Pv a t)).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U with hD1
  have ec : sh_c1 (F.par a) (F.m a) = F.C1 a 0 0 := rfl
  rw [ec] at f
  have id1 : ∑ y, (a ^ 3 * v y + a ^ 3 * e y - a * smc_H g y) * χ y = ∑ x, F.p a * (tlV F Pv a t) x * χ x * U x
      - (∑ y, a ^ 3 * (smc_H g y / a ^ 2 - τ * Wq F Pv a y * g y - v y - e y) * χ y) + (∑ y, τ * a ^ 2 * (Wq F Pv a y * (U y - a * g y)) * χ y)
      - ∑ y, (F.p a * (tlV F Pv a t) y + a ^ 2 * (τ * Wq F Pv a y)) * U y * χ y := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    have : a * smc_H g y = a ^ 3 * (smc_H g y / a ^ 2) := by field_simp
    rw [this]; ring
  have b1 : |∑ y, a ^ 3 * (smc_H g y / a ^ 2 - τ * Wq F Pv a y * g y - v y - e y) * χ y| ≤ X * (a ^ 3 * ∑ y, |smc_H g y / a ^ 2 - τ * Wq F Pv a y * g y - v y - e y|) := by
    rw [mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3), mul_comm X]
    exact mul_le_mul_of_nonneg_left (hx y) (by positivity)
  have b2 : |∑ y, τ * a ^ 2 * (Wq F Pv a y * (U y - a * g y)) * χ y| ≤ X * (|τ| * a ^ 2 * ∑ y, Wq F Pv a y * |U y - a * g y|) := by
    rw [mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, abs_mul τ, abs_of_pos (by positivity : 0 < a ^ 2), abs_mul, abs_of_nonneg (Wq_nn Pv y), mul_comm X]
    have := Wq_nn (F := F) Pv (a := a) y
    exact mul_le_mul_of_nonneg_left (hx y) (by positivity)
  have b3 : |∑ y, (F.p a * (tlV F Pv a t) y + a ^ 2 * (τ * Wq F Pv a y)) * U y * χ y| ≤ X * (a ^ 2 * θ * ∑ y, |U y|) := by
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
  set s1' := ∑ x, F.p a * (tlV F Pv a t) x * χ x * U x
  set q1 := ∑ y, a ^ 3 * (smc_H g y / a ^ 2 - τ * Wq F Pv a y * g y - v y - e y) * χ y
  set q2 := ∑ y, τ * a ^ 2 * (Wq F Pv a y * (U y - a * g y)) * χ y
  set q3 := ∑ y, (F.p a * (tlV F Pv a t) y + a ^ 2 * (τ * Wq F Pv a y)) * U y * χ y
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

/-- The right side of `smc_alg`, bounded by five products. -/
theorem smc_rem1q (K : smb_Kn F a k) (B : sm_Base F) (ok : sma_Ok F a) (Z : smb_Sz F a) {κ τ} {v g : F.Site a → ℝ} {R₀ : ℝ} (R : DqV F Pv R₀ a κ τ v g) (hU : ∀ y, smc_U F a g y ≠ 0 → F.nr a y ≤ R₀ + 1) (κ0 : 0 ≤ κ) (τ3 : |τ| ≤ Pv.Λ) (A1 : 1 ≤ sm_A a) (AP : sm_A a ≤ F.side a)
    {C M Kw Ct Cw θ zb y : ℝ} {c' : ℕ} (C0 : 0 ≤ C) (u1 : 1 ≤ sh_u M (F.g a)) (Kw0 : 0 ≤ Kw) (Ct0 : 0 ≤ Ct) (Cw0 : 0 ≤ Cw) (θ0 : 0 ≤ θ) (hy : y = a * smb_s F a) (LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a)
    (hW : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then Kw * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0)
    (hz : |zb| ≤ C * F.g a) (hp0 : ∀ y : F.Site a, 0 ≤ F.p a * oW F a y) (hp : ∀ y, F.p a * oW F a y ≤ Ct * a ^ 2) (g1 : F.g a ≤ 1) :
    sh_u M (F.g a) / smb_s F a * (a ^ 3 * ∑ y, |smc_H g y / a ^ 2 - τ * Wq F Pv a y * g y - v y - 0| + |τ| * a ^ 2 * ∑ y, Wq F Pv a y * |smc_U F a g y - a * g y| + a ^ 2 * θ * ∑ y, |smc_U F a g y|
      + |zb| * ∑ y, |∑ μ, st_L μ (smc_U F a g) y|) +
    ∑ y, smc_Hm F a k g y * (smc_f0 ((F.L : ℝ) ^ F.J a) (sh_u M (F.g a) / smb_s F a) C c' (sh_u M (F.g a)) (F.g a) + smc_f1 ((F.L : ℝ) ^ F.J a) (smb_s F a) (sh_u M (F.g a) / smb_s F a) C c' (sh_u M (F.g a)) (F.g a) a (Cw * a ^ 2) * (F.p a * oW F a y)) ≤
    sh_u M (F.g a) * κ * (y⁻¹ * bx_LL a ^ (-(5 / 8) : ℝ) + 256000 * (Pv.Λ * kR R₀) * Kw * y + 81 * k ^ 5 * (y⁻¹ * (θ * sm_A a ^ 2)) + 162 * k ^ 5 * C * (y⁻¹ * F.g a)) +
      smc_cH k F.q.P * smc_cE * κ * (8 * F.L ^ 3 * C * sh_u M (F.g a) ^ (c' + 9) * (y⁻¹ * F.g a * sm_A a ^ 2)) +
      C * sh_u M (F.g a) ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y) * (Ct * (smc_cH k F.q.P * smc_cE * kR R₀ * κ)) := by
  have kR0 := kR1 R₀
  have a0 := Z.a0; have g0 := Z.g0
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast K.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : y ≤ 1 := by rw [hy]; exact Z.hs
  have cH0 : 0 ≤ smc_cH k F.q.P := by unfold smc_cH; positivity
  have cE0 : 0 ≤ smc_cE := by unfold smc_cE; norm_num
  have cO0 : 0 ≤ smc_kO := by unfold smc_kO; norm_num
  have J1 : a ^ 2 * ((F.L : ℝ) ^ F.J a) ^ 2 ≤ F.g a := by rw [← pow_mul, mul_comm (F.J a) 2]; exact Z.J1
  have J2 : F.g a ≤ 2 * F.L ^ 2 * (a ^ 2 * ((F.L : ℝ) ^ F.J a) ^ 2) := by rw [← pow_mul, mul_comm (F.J a) 2]; exact Z.J2
  have f0 := smc_f0_le (c' := c') a0 s0 (by positivity : 0 < (F.L : ℝ) ^ F.J a) hy y1 C0 g0 g1 u1 L1 J2
  have f1 := smc_f1_le (c' := c') a0 s0 (by positivity : 0 < (F.L : ℝ) ^ F.J a) hy C0 g0 g1 u1 J1 LS Cw0 rfl
  set u := sh_u M (F.g a) with hu
  have u0 : 0 < u := by linarith
  have X : u / smb_s F a = a * u * y⁻¹ := by rw [hy]; field_simp
  have a4 : 0 < a ^ 4 := by positivity
  have P0 : 0 < F.side a := by linarith
  -- sums of `g`
  have G1 : ∑ y, |g y| ≤ κ * sm_A a ^ 2 / a ^ 4 := by rw [le_div_iff₀ a4]; linarith [R.g1]
  have G2 : ∑ y, F.Om a y ^ 2 * |g y| ≤ κ / a ^ 4 := by rw [le_div_iff₀ a4]; linarith [R.g2]
  have G3 : ∑ y, |smc_H g y| ≤ κ / a ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith [R.Hg]
  have t1 : u / smb_s F a * (a ^ 3 * ∑ y, |smc_H g y / a ^ 2 - τ * Wq F Pv a y * g y - v y - 0|) ≤ u * κ * (y⁻¹ * bx_LL a ^ (-(5 / 8) : ℝ)) := by
    rw [X]
    calc _ = u * y⁻¹ * (a ^ 4 * ∑ y, |smc_H g y / a ^ 2 - τ * Wq F Pv a y * g y - v y - 0|) := by ring
      _ ≤ u * y⁻¹ * (κ * bx_LL a ^ (-(5 / 8) : ℝ)) := mul_le_mul_of_nonneg_left R.rem (by positivity)
      _ = _ := by ring
  have t2 : u / smb_s F a * (|τ| * a ^ 2 * ∑ y, Wq F Pv a y * |smc_U F a g y - a * g y|) ≤ u * κ * (256000 * (Pv.Λ * kR R₀) * Kw * y) := by
    have h1 : ∑ y, Wq F Pv a y * |smc_U F a g y - a * g y| ≤ kR R₀ * (a * (64000 * Kw * (smb_s F a : ℝ) ^ 2) * ∑ z, F.Om a z ^ 2 * |smc_H g z|) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (smc_Ug_O2 a0 K.s1 Z.hs Kw0 hW g) kR0.le)
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases h : F.nr a y ≤ R₀ + 1
      · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (Wq_le Pv h) (abs_nonneg _)
      · have u0 : smc_U F a g y = 0 := by by_contra q; exact h (hU y q)
        have v0 : g y = 0 := R.sR y (by linarith [not_le.1 h])
        rw [u0, v0]; simp
    have Λ1 := Pv.Λ1
    have h0 : 0 ≤ ∑ y, Wq F Pv a y * |smc_U F a g y - a * g y| := sum_nonneg fun y _ => mul_nonneg (Wq_nn Pv y) (abs_nonneg _)
    have h2 : ∑ z, F.Om a z ^ 2 * |smc_H g z| ≤ 4 * (κ / a ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left G3 (by norm_num)); rw [mul_sum]
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (smb_Om_pos z).le (smc_O_le z) 2
        _ = 4 := by norm_num
    calc _ ≤ u / smb_s F a * (Pv.Λ * a ^ 2 * (kR R₀ * (a * (64000 * Kw * (smb_s F a : ℝ) ^ 2) * (4 * (κ / a ^ 2))))) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by rw [hy]; field_simp; ring
  have t3 : u / smb_s F a * (a ^ 2 * θ * ∑ y, |smc_U F a g y|) ≤ u * κ * (81 * k ^ 5 * (y⁻¹ * (θ * sm_A a ^ 2))) := by
    calc _ ≤ u / smb_s F a * (a ^ 2 * θ * (a * (81 * k ^ 5 * (κ * sm_A a ^ 2 / a ^ 4)))) := by gcongr; exact (smc_U_l1 K a0 g).trans (by gcongr)
      _ = _ := by rw [hy]; field_simp
  have t4 : u / smb_s F a * (|zb| * ∑ y, |∑ μ, st_L μ (smc_U F a g) y|) ≤ u * κ * (162 * k ^ 5 * C * (y⁻¹ * F.g a)) := by
    have h1 := smc_LU B ok K a0 g
    have h2 : (((F.L ^ F.N a : ℕ) : ℝ) ^ 2)⁻¹ * ∑ z, |g z| ≤ κ / a ^ 2 := by
      have e1 : (((F.L ^ F.N a : ℕ) : ℝ) ^ 2)⁻¹ = a ^ 2 / F.side a ^ 2 := by rw [smc_side_eq]; field_simp
      rw [e1]
      calc _ ≤ a ^ 2 / F.side a ^ 2 * (κ * F.side a ^ 2 / a ^ 4) := by gcongr; exact G1.trans (by gcongr)
        _ = _ := by field_simp
    calc _ ≤ u / smb_s F a * (C * F.g a * (a * (81 * k ^ 5) * (κ / a ^ 2 + κ / a ^ 2))) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by rw [hy]; field_simp; ring
  have H0 : ∀ y, 0 ≤ smc_Hm F a k g y := fun y => smc_Hm_nn a0.le g y
  have S1 : ∑ y, smc_Hm F a k g y ≤ smc_cH k F.q.P * smc_cE * κ * sm_A a ^ 2 / a ^ 3 := by
    refine (smc_Hm_sum K.s1 a0.le g).trans ?_
    calc _ ≤ smc_cH k F.q.P * smc_cE * a * (κ * sm_A a ^ 2 / a ^ 4) := by gcongr
      _ = _ := by field_simp
  have G4 : ∑ y, |g y| ≤ kR R₀ * κ / a ^ 4 := by
    calc _ ≤ ∑ y, kR R₀ * (F.Om a y ^ 2 * |g y|) := sum_le_sum fun y _ => by
          by_cases h : F.nr a y ≤ R₀ + 1
          · rw [← mul_assoc]; exact le_mul_of_one_le_left (abs_nonneg _) (Om_low h)
          · rw [R.sR y (by linarith [not_le.1 h])]; simp
      _ = kR R₀ * ∑ y, F.Om a y ^ 2 * |g y| := (mul_sum _ _ _).symm
      _ ≤ kR R₀ * (κ / a ^ 4) := by gcongr
      _ = _ := by ring
  have S3 : ∑ y, smc_Hm F a k g y * (F.p a * oW F a y) ≤ Ct * (smc_cH k F.q.P * smc_cE * kR R₀ * κ) / a := by
    calc _ ≤ ∑ y, smc_Hm F a k g y * (Ct * a ^ 2) := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hp y) (H0 y)
      _ = Ct * a ^ 2 * ∑ y, smc_Hm F a k g y := by rw [← sum_mul, mul_comm]
      _ ≤ Ct * a ^ 2 * (smc_cH k F.q.P * smc_cE * a * (kR R₀ * κ / a ^ 4)) := by
          refine mul_le_mul_of_nonneg_left ((smc_Hm_sum K.s1 a0.le g).trans (mul_le_mul_of_nonneg_left G4 (by positivity))) (by positivity)
      _ = _ := by field_simp
  have r0 : 0 ≤ C * u ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y) := by positivity
  have t5 : ∑ y, smc_Hm F a k g y * (smc_f0 ((F.L : ℝ) ^ F.J a) (u / smb_s F a) C c' u (F.g a) + smc_f1 ((F.L : ℝ) ^ F.J a) (smb_s F a) (u / smb_s F a) C c' u (F.g a) a (Cw * a ^ 2) * (F.p a * oW F a y)) ≤
      smc_cH k F.q.P * smc_cE * κ * (8 * F.L ^ 3 * C * u ^ (c' + 9) * (y⁻¹ * F.g a * sm_A a ^ 2)) + C * u ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y) * (Ct * (smc_cH k F.q.P * smc_cE * kR R₀ * κ)) := by
    calc _ ≤ ∑ z, (a ^ 3 * (8 * F.L ^ 3 * C * u ^ (c' + 9) * (y⁻¹ * F.g a)) * smc_Hm F a k g z + a * (C * u ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y)) * (smc_Hm F a k g z * (F.p a * oW F a z))) := sum_le_sum fun z _ => by
          have h1 := mul_le_mul_of_nonneg_left f0 (H0 z)
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f1 (hp0 z)) (H0 z)
          rw [mul_add]; linarith
      _ = a ^ 3 * (8 * F.L ^ 3 * C * u ^ (c' + 9) * (y⁻¹ * F.g a)) * ∑ y, smc_Hm F a k g y + a * (C * u ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y)) * ∑ y, smc_Hm F a k g y * (F.p a * oW F a y) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ a ^ 3 * (8 * F.L ^ 3 * C * u ^ (c' + 9) * (y⁻¹ * F.g a)) * (smc_cH k F.q.P * smc_cE * κ * sm_A a ^ 2 / a ^ 3) + a * (C * u ^ (c' + 3) * (138 * (y⁻¹ * √(F.g a)) + Cw * y)) * (Ct * (smc_cH k F.q.P * smc_cE * kR R₀ * κ) / a) := by gcongr
      _ = _ := by field_simp
  rw [mul_add (u / _), mul_add (u / _), mul_add (u / _)]
  linarith

set_option maxHeartbeats 1000000 in
/-- The remainder is at most `ε₀`, `-3/2 ≤ τ ≤ 0`. -/
theorem smc_remq (B : sm_Base F) (D : sm_Dict F) {k : ℕ} (hA : ∀ᶠ a : ℝ in 𝓝[>] 0, (∀ t, F.Rng a t → Rg.smb_At F a t k) ∧ smb_Kd F a k) {C M Cκ : ℝ} (C0 : 0 ≤ C) (M1 : 1 ≤ M) (Cκ0 : 0 ≤ Cκ) {ε0 : ℝ} (ε00 : 0 < ε0) (c' n : ℕ) {R₀ : ℝ} (hR0 : 0 ≤ R₀) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, RngV F Pv a t → ∀ {κ : ℝ} {v g : F.Site a → ℝ}, 0 ≤ κ → κ ≤ Cκ * sm_pl a n → DqV F Pv R₀ a κ (2 * F.tau a t) v g →
      ∀ {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ} {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ},
      sh_LastStep' (F.par a) (F.m a) C M (F.g a) V₀ ((flV F Pv a t)).1 ((flV F Pv a t)).2 QW Q3 EY →
      sh_J (F.par a) (F.m a) C c' M (F.g a) (F.p a) (oW F a) (sh_Q (F.par a) (F.m a) ((flV F Pv a t)).1 QW Q3) (sh_EE (F.par a) (F.m a) EY) ωQ Ker →
      sh_Coef (F.par a) (F.m a) a C (F.g a) (F.G a) (F.p a) ((tlV F Pv a t)) (oW F a) ((flV F Pv a t)).1 ϖ zb →
      ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a),
      |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) ((flV F Pv a t)).1 χ + sh_Q (F.par a) (F.m a) ((flV F Pv a t)).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ (smc_U F a g)
        + ∑ y, (a ^ 3 * v y + a ^ 3 * 0 - a * smc_H g y) * χ y + F.G a * ∑ y, (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * smc_U F a g y| ≤ ε0 := by
  obtain ⟨Cθ, Cθ0, hθ⟩ := smc_tl B
  obtain ⟨Kw, Kw0, hW⟩ := smc_Wk B D
  obtain ⟨c, c1, hs⟩ := smc_sizes B
  have Ct0 := B.Ct.le
  have Λ1 := Pv.Λ1
  have kR0 := kR1 R₀
  have cH0 : 0 ≤ smc_cH k F.q.P := by unfold smc_cH; positivity
  have cE0 : 0 ≤ smc_cE := by unfold smc_cE; norm_num
  have cO0 : 0 ≤ smc_kO := by unfold smc_kO; norm_num
  have L0 : (0 : ℝ) ≤ F.L := Nat.cast_nonneg _
  have c0 : 0 ≤ c := by linarith
  set W1 := (c + 256000 * (Pv.Λ * kR R₀) * Kw * c + 81 * (k : ℝ) ^ 5 * (Cθ * c) + 162 * (k : ℝ) ^ 5 * C * c) + smc_cH k F.q.P * smc_cE * (8 * F.L ^ 3 * C * c) + C * (138 * c + 6 * F.Ct * c) * (6 * F.Ct * (smc_cH k F.q.P * smc_cE * kR R₀)) with hW1
  have W0 : 0 ≤ W1 := by positivity
  set N := c' + 9 with hN
  filter_upwards [hA, hθ, hW, hs, smb_sz B, sma_ok B, smb_lump B, smb_pom B, smc_pl1, smc_len_ev B 1, smc_len_ev B (4 * k), smc_small (W1 * M ^ N * Cκ) (N + n) (show (0 : ℝ) < 1 / 10 by norm_num) ε00, tl_zero B, sm_ev B]
    with a hA hθ hW hs Z ok lu pom lg l1 lk sml htl ev t ht κ v g κ0 κ1 R V₀ QW Q3 EY ωQ Ker ϖ zb L T Co χ hχ
  have h0 : F.Rng a 0 := ⟨le_rfl, by rw [mul_zero]; have := ev.2.2.2.2.1; positivity⟩
  have A := hA.1 0 h0
  have Λ1 := Pv.Λ1
  have τ3 : |2 * F.tau a t| ≤ Pv.Λ := by
    have z0 := ev.2.2.2.2.1; have r1 := ev.2.2.1
    have h2 : 2 * F.tau a t = F.ra a * t / F.zs a := by unfold sm_Fam.tau; field_simp
    rw [h2, abs_le]
    refine ⟨by rw [le_div_iff₀ z0]; linarith [ht.2], (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) ht.1) z0.le).trans (by linarith)⟩
  have a0 := Z.a0; have g0 := Z.g0
  have lu := lu 0 h0
  obtain ⟨-, hθ⟩ := hθ 0 h0
  simp only [← htl t] at hθ
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := hs
  have LL0 : 0 < bx_LL a := by linarith [Z.l1]
  have P0 : 0 < F.side a := by linarith [l1.2.2.2.2.2]
  have A1 := l1.2.2.2.2.1
  have u1 := smb_u1 Z M1
  have sU : ∀ y, smc_U F a g y ≠ 0 → F.nr a y ≤ 16 * sm_A a := fun y hy => by
    obtain ⟨z, hz, gz⟩ := smc_U_supp A.K g y hy
    have h1 := smb_nr_cu a0 (smb_cu_symm.1 hz)
    have h2 : F.nr a z < 12 * sm_A a := by by_contra h; exact gz (R.sg z (not_lt.1 h))
    push_cast at h1
    have := lk.2.1; have := lk.2.2.1
    have : sm_Rb a ≤ 1 := by linarith [l1.2.2.1]
    nlinarith
  have hU1 : ∀ y, smc_U F a g y ≠ 0 → F.nr a y ≤ R₀ + 1 := fun y hy => by
    obtain ⟨z, hz, gz⟩ := smc_U_supp A.K g y hy
    have h1 := smb_nr_cu a0 (smb_cu_symm.1 hz)
    have h2 : F.nr a z < R₀ := by by_contra h; exact gz (R.sR z (not_lt.1 h))
    push_cast at h1
    have := lk.2.1
    have : sm_Rb a ≤ 1 := by linarith [l1.2.2.1]
    linarith
  have poW : ∀ y : F.Site a, F.p a * oW F a y = 6 * F.Ct * a ^ 2 := fun y => by
    have z0 := ev.2.2.2.2.1
    have pz : F.p a * F.zs a = 1 := by rw [show F.zs a = (F.p a)⁻¹ from rfl]; exact mul_inv_cancel₀ fun h => by rw [show F.zs a = (F.p a)⁻¹ from rfl, h, inv_zero] at z0; exact lt_irrefl _ z0
    unfold oW; linear_combination 6 * F.Ct * a ^ 2 * pz
  have h1 := smc_alg B ok A.K hA.2 a0 L T Co C0 g0.le (w := 6 * F.Ct * a ^ 2) (fun x => by rw [poW]; exact ⟨by positivity, le_rfl⟩) (by linarith) (g := g) (e := fun _ => 0) (v := v) hθ sU hχ
  refine h1.trans ?_
  have LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a := by
    unfold smb_s; push_cast; exact pow_le_pow_right₀ (by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)) (by omega)
  have h2 := smc_rem1q (c' := c') (M := M) (Cw := 6 * F.Ct) (Ct := 6 * F.Ct) (θ := Cθ * (bx_LL a ^ 3 / F.side a ^ 2)) A.K B ok Z R hU1 κ0 τ3 A1 (by linarith [l1.2.2.2.1]) C0 u1 Kw0 (by positivity) (by positivity) (by positivity) rfl LS hW Co.zbb
    (fun y => by rw [poW]; positivity) (fun y => (poW y).le) (by linarith [Z.g3])
  refine h2.trans ?_
  -- sizes
  set u := sh_u M (F.g a) with hu
  set l := bx_LL a ^ (-(1 / 10) : ℝ) with hl
  have l0 : 0 < l := by positivity
  set P := Real.log (bx_LL a) with hP
  have uP : u ≤ M * P := smc_u_le Z lg M1
  have MP : 1 ≤ M * P := one_le_mul_of_one_le_of_one_le M1 lg
  set U := (M * P) ^ N with hU
  have U1 : u ≤ U := uP.trans (le_self_pow₀ MP (by omega))
  have U3 : u ^ (c' + 3) ≤ U := (pow_le_pow_left₀ (by linarith) uP _).trans (pow_le_pow_right₀ MP (by omega))
  have U9 : u ^ N ≤ U := pow_le_pow_left₀ (by linarith) uP _
  have U0 : 0 < U := by positivity
  set y := a * (smb_s F a : ℝ) with hy
  have u0 : 0 < u := by linarith
  have k0 : (0 : ℝ) ≤ 81 * (k : ℝ) ^ 5 := by positivity
  have y3' : y⁻¹ * (Cθ * (bx_LL a ^ 3 / F.side a ^ 2) * sm_A a ^ 2) ≤ Cθ * (c * l) := by
    calc _ = Cθ * (y⁻¹ * (bx_LL a ^ 3 / F.side a ^ 2 * sm_A a ^ 2)) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ U * κ * (c * l + 256000 * (Pv.Λ * kR R₀) * Kw * (c * l) + 81 * k ^ 5 * (Cθ * (c * l)) + 162 * k ^ 5 * C * (c * l)) +
      smc_cH k F.q.P * smc_cE * κ * (8 * F.L ^ 3 * C * U * (c * l)) +
      C * U * (138 * (c * l) + 6 * F.Ct * (c * l)) * (6 * F.Ct * (smc_cH k F.q.P * smc_cE * kR R₀ * κ)) := by gcongr
    _ = W1 * U * κ * l := by rw [hW1]; ring
    _ ≤ W1 * U * (Cκ * sm_pl a n) * l := by gcongr
    _ = W1 * M ^ N * Cκ * sm_pl a (N + n) * l := by rw [hU]; unfold sm_pl; ring
    _ ≤ ε0 := sml

/-- The score equation with a general function in front, `t ≤ 0`. -/
theorem smc_scoreq (B : sm_Base F) (A : smb_At F Pv a t k) (hK : (F.C1 a)⁻¹.IsSymm) {C C₀ M : ℝ} {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ}
    (H : sh_LastStep' (F.par a) (F.m a) C (4 * M) (F.g a) V₀ ((flV F Pv a t)).1 ((flV F Pv a t)).2 QW Q3 EY) (C0 : 0 ≤ C₀) {Θ : F.Fld a → ℝ}
    (hΘ : sh1_Cut (sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a))) C₀ Θ) (oΘ : ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), Θ χ = 1) (sΘ : tsupport Θ ⊆ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a))
    {X D : F.Fld a → ℝ} (pX : smc_Po X) (dX : ContDiff ℝ 1 X) (pD : smc_Po D)
    {β h U : F.Site a → ℝ} (hU : ∀ y, (F.C1 a)⁻¹.mulVec U y = h y) (fX : ∀ χ, fderiv ℝ X χ U = D χ) {ε : ℝ} (ε0 : 0 ≤ ε) {Pq : F.Fld a → ℝ} (hP : smc_Po Pq)
    (hf : ∀ χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a), |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) ((flV F Pv a t)).1 χ + sh_Q (F.par a) (F.m a) ((flV F Pv a t)).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U
      + ∑ x, (β x - h x) * χ x + Pq χ| ≤ ε) :
    |∫ χ, X χ * (∑ x, β x * χ x) ∂(lawV F Pv a t) - ∫ χ, D χ ∂(lawV F Pv a t) + ∫ χ, X χ * Pq χ ∂(lawV F Pv a t)| ≤ ε * ∫ χ, |X χ| ∂(lawV F Pv a t)
      + (√(∫ χ, (X χ * (∑ x, β x * χ x)) ^ 2 ∂(lawV F Pv a t)) + √(∫ χ, D χ ^ 2 ∂(lawV F Pv a t)) + √(∫ χ, (X χ * Pq χ) ^ 2 ∂(lawV F Pv a t))
        + C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * √(∫ χ, X χ ^ 2 ∂(lawV F Pv a t))) * √(((lawV F Pv a t)).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) := by
  have := A.pr
  set μ := (lawV F Pv a t) with hμ
  set Ty := sh_Typ (F.par a) (F.m a) M (F.g a) with hTy
  have mT : MeasurableSet Tyᶜ := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.measurableSet.compl
  set P := μ.real Tyᶜ with hP'
  set Z : F.Fld a → ℝ := fun χ => ∑ x, β x * χ x with hZ
  set Y : F.Fld a → ℝ := fun χ => ∑ x, h x * χ x with hY
  have pY : smc_Po Y := smc_Po.lin h
  have pZ : smc_Po Z := smc_Po.lin β
  have Z1 : ContDiff ℝ 1 ((Z1V F Pv a t)) := H.smooth.of_le (by norm_cast)
  have Θ1 : ContDiff ℝ 1 Θ := hΘ.smooth.of_le (by norm_cast)
  have cΘ := Θ1.continuous
  have ci : ∀ {f : F.Fld a → ℝ}, Continuous f → HasCompactSupport f → Integrable f μ := fun hf hc => sh1_coarse_int Z1.continuous hf hc
  obtain ⟨c, hc⟩ := H.log_eq
  have main := sh1_score_cut hK H.pos Z1 Θ1 hΘ.comp dX U
  change ∫ χ, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) * (X χ * Θ χ) ∂μ = ∫ χ, fderiv ℝ X χ U * Θ χ ∂μ + ∫ χ, X χ * fderiv ℝ Θ χ U ∂μ + ∫ χ, X χ * Θ χ * (fderiv ℝ ((Z1V F Pv a t)) χ U / (Z1V F Pv a t) χ) ∂μ at main
  have e1 : ∀ χ : F.Fld a, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) * (X χ * Θ χ) = Y χ * (X χ * Θ χ) := fun χ => by
    have : χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U = Y χ := by rw [hY]; unfold dotProduct; exact sum_congr rfl fun y _ => by rw [hU]; ring
    rw [this]
  simp only [e1, fX] at main
  have aΘ : ∀ χ, |Θ χ| ≤ 1 := fun χ => abs_le.2 ⟨by linarith [hΘ.nn χ], hΘ.le χ⟩
  have bd : ∀ {f : F.Fld a → ℝ}, smc_Po f → Integrable (fun χ => f χ * Θ χ) μ := fun hf => ci (hf.1.mul cΘ) hΘ.comp.mul_left
  set W : F.Fld a → ℝ := fun χ => X χ * Θ χ * (fderiv ℝ ((Z1V F Pv a t)) χ U / (Z1V F Pv a t) χ) with hW
  have iW : Integrable W μ := by
    have c1 : Continuous fun χ => fderiv ℝ ((Z1V F Pv a t)) χ U / (Z1V F Pv a t) χ := ((Z1.continuous_fderiv one_ne_zero).clm_apply continuous_const).div Z1.continuous fun χ => (H.pos χ).ne'
    exact ci ((pX.1.mul cΘ).mul c1) (hΘ.comp.mul_left.mul_right)
  have i4 : Integrable (fun χ => |X χ|) μ := pX.abs.intW A
  have b4 : |∫ χ, (W χ + (X χ * (Z χ - Y χ + Pq χ)) * Θ χ) ∂μ| ≤ ε * ∫ χ, |X χ| ∂μ := by
    refine (smb_absint (i4.const_mul ε) fun χ => ?_).trans (by rw [integral_const_mul])
    by_cases h0 : Θ χ = 0
    · simp only [hW, h0, mul_zero, zero_mul, add_zero, abs_zero]; exact mul_nonneg ε0 (abs_nonneg _)
    have hχ := sΘ (subset_tsupport Θ h0)
    have U4 := (sh_Typ_ok (F.par a) (F.m a) (4 * M) (F.g a)).1.mem_nhds hχ
    have d : fderiv ℝ ((Z1V F Pv a t)) χ U / (Z1V F Pv a t) χ = fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) ((flV F Pv a t)).1 χ + sh_Q (F.par a) (F.m a) ((flV F Pv a t)).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U := by
      have h1 : fderiv ℝ (fun χ => Real.log ((Z1V F Pv a t) χ)) χ = ((Z1V F Pv a t) χ)⁻¹ • fderiv ℝ ((Z1V F Pv a t)) χ := fderiv.log (Z1.differentiable one_ne_zero χ) (H.pos χ).ne'
      have h2 : (fun χ => Real.log ((Z1V F Pv a t) χ)) =ᶠ[𝓝 χ] fun χ => c + (-sh_V1 (F.par a) (F.m a) ((flV F Pv a t)).1 χ + sh_Q (F.par a) (F.m a) ((flV F Pv a t)).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) := by
        filter_upwards [U4] with ψ hψ
        refine (hc ψ hψ).trans ?_
        unfold sh_Q sh_EE; ring
      have h3 := h2.fderiv_eq (𝕜 := ℝ)
      rw [h1, fderiv_const_add] at h3
      rw [← h3]; simp [div_eq_inv_mul]
    have h1 := hf χ hχ
    simp only [hW]
    rw [d]
    set ℓ : ℝ := (fderiv ℝ (fun χ : F.Fld a => -sh_V1 (F.par a) (F.m a) ((flV F Pv a t)).1 χ + sh_Q (F.par a) (F.m a) ((flV F Pv a t)).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ) U
    have e5 : ∑ x, (β x - h x) * χ x = Z χ - Y χ := by
      simp only [hY, hZ, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [e5] at h1
    have e6 : X χ * Θ χ * ℓ + X χ * (Z χ - Y χ + Pq χ) * Θ χ = X χ * Θ χ * (ℓ + (Z χ - Y χ) + Pq χ) := by ring
    rw [e6, abs_mul, abs_mul]
    calc _ ≤ |X χ| * 1 * ε := mul_le_mul (mul_le_mul_of_nonneg_left (aΘ χ) (abs_nonneg _)) h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have iY := bd (pX.mul pY)
  have iZ := bd (pX.mul pZ)
  have iP := bd (pX.mul hP)
  have split : ∫ χ, (W χ + (X χ * (Z χ - Y χ + Pq χ)) * Θ χ) ∂μ = ∫ χ, W χ ∂μ + ∫ χ, X χ * Z χ * Θ χ ∂μ - ∫ χ, X χ * Y χ * Θ χ ∂μ + ∫ χ, X χ * Pq χ * Θ χ ∂μ := by
    have : (fun χ => W χ + (X χ * (Z χ - Y χ + Pq χ)) * Θ χ) = fun χ => W χ + X χ * Z χ * Θ χ - X χ * Y χ * Θ χ + X χ * Pq χ * Θ χ := by funext χ; ring
    have a1 : Integrable (fun χ => W χ + X χ * Z χ * Θ χ) μ := iW.add iZ
    have a2 : Integrable (fun χ => W χ + X χ * Z χ * Θ χ - X χ * Y χ * Θ χ) μ := a1.sub iY
    rw [this, integral_add a2 iP, integral_sub a1 iY, integral_add iW iZ]
  have eY : ∫ χ, X χ * Y χ * Θ χ ∂μ = ∫ χ, Y χ * (X χ * Θ χ) ∂μ := integral_congr_ae (ae_of_all _ fun χ => by ring)
  have b3' : ∫ χ, |X χ| * (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ ∂μ ≤ √(∫ χ, X χ ^ 2 ∂μ) * √P := by
    have h := smc_tail A pX.abs (w := (Tyᶜ).indicator (1 : F.Fld a → ℝ)) (T := Tyᶜ) ((measurable_one.indicator mT).aestronglyMeasurable) mT (fun χ => by
      by_cases hχ : χ ∈ Tyᶜ
      · rw [Set.indicator_of_mem hχ]; simp
      · rw [Set.indicator_of_notMem hχ]; simp) fun χ hχ => Set.indicator_of_notMem hχ _
    simp only [sq_abs] at h
    exact (le_abs_self _).trans h
  have j3 : Integrable (fun χ => |X χ| * (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ) μ := by
    have : (fun χ => |X χ| * (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ) = (Tyᶜ).indicator fun χ => |X χ| := by
      funext χ
      by_cases hχ : χ ∈ Tyᶜ
      · rw [Set.indicator_of_mem hχ, Set.indicator_of_mem hχ]; simp
      · rw [Set.indicator_of_notMem hχ, Set.indicator_of_notMem hχ]; simp
    rw [this]; exact i4.indicator mT
  have b3 : |∫ χ, X χ * fderiv ℝ Θ χ U ∂μ| ≤ C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * (√(∫ χ, X χ ^ 2 ∂μ) * √P) := by
    have p0 : 0 ≤ C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U := mul_nonneg C0 (apply_nonneg _ _)
    refine (smb_absint (j3.const_mul (C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U)) fun χ => ?_).trans ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left b3' p0))
    rw [abs_mul]
    by_cases hχ : χ ∈ Ty
    · rw [hΘ.d0 χ U (le_of_lt hχ), abs_zero, mul_zero, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hχ)]; simp
    · have : (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem (s := Tyᶜ) hχ 1
      rw [this, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hΘ.d χ U) (abs_nonneg _)
  have drop : ∀ {f : F.Fld a → ℝ}, smc_Po f → |∫ χ, f χ ∂μ - ∫ χ, f χ * Θ χ ∂μ| ≤ √(∫ χ, f χ ^ 2 ∂μ) * √P := fun {f} hf => by
    rw [← integral_sub (hf.intW A) (bd hf)]
    have : (fun χ => f χ - f χ * Θ χ) = fun χ => f χ * (1 - Θ χ) := by funext χ; ring
    rw [this]
    refine smc_tail (w := fun χ => 1 - Θ χ) A hf (continuous_const.sub cΘ).aestronglyMeasurable mT (fun χ => abs_le.2 ⟨by linarith [hΘ.le χ], by linarith [hΘ.nn χ]⟩) fun χ hχ => ?_
    rw [oΘ χ (Set.notMem_compl_iff.1 hχ), sub_self]
  have b5 := drop (pX.mul pZ)
  have b6 := drop (pX.mul hP)
  have b7 := drop pD
  rw [split, eY, main] at b4
  have := abs_le.1 b3; have := abs_le.1 b4; have := abs_le.1 b5; have := abs_le.1 b6; have := abs_le.1 b7
  have eW : ∫ χ, X χ * Θ χ * (fderiv ℝ ((Z1V F Pv a t)) χ U / (Z1V F Pv a t) χ) ∂μ = ∫ χ, W χ ∂μ := rfl
  rw [eW] at *
  rw [abs_le]; constructor <;> linarith
end RealTime.AdsM.V
