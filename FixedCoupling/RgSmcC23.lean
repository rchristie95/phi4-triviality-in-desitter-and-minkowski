import FixedCoupling.RgSmcC22
/-!
# Prop. A, part C23: `∫Ω⁴ = 𝗏` in the forms that are used
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_vvA : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : sm_Fam) (a R : ℝ), 0 < a → a ≤ 1 → 1 ≤ R → 8 * R ≤ F.side a → |a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ R then F.Om a x ^ 4 else 0) - bx_vv| ≤ C * (a + (R ^ 2)⁻¹) := by
  obtain ⟨C, C0, h⟩ := smc_S45 (Or.inl rfl)
  refine ⟨C, C0, fun F a R a0 a1 R1 hR => ?_⟩
  have h1 := h (F.L ^ F.N a) a R a0 a1 R1 (by have e : F.side a = a * (F.L ^ F.N a : ℕ) := by push_cast; rfl
                                              rw [← e]; exact hR)
  unfold smc_B at h1
  rw [sum_filter] at h1; exact h1

lemma smc_Yy.O34 (Y : smc_Yy F K0 k Pl a t) : a ^ 4 * ∑ x : F.Site a, F.O3 a x ≤ 40000 := by
  have a0 := Y.a0
  have h2 := smb_O3_sum (F := F) a0 (by linarith [Y.a4])
  rw [le_div_iff₀ (by positivity)] at h2; linarith
lemma smc_Yy.a200 (Y : smc_Yy F K0 k Pl a t) : a ≤ 1 / smb_y a ^ 200 := by
  have l1 := Y.Z.l1; have a0 := Y.a0
  have l0 : 0 < bx_LL a := by linarith
  rw [smb_y200 l1, le_div_iff₀ l0]
  have := Real.log_le_sub_one_of_pos (show 0 < a⁻¹ by positivity)
  have e : bx_LL a = Real.log a⁻¹ := by unfold bx_LL; simp
  calc a * bx_LL a ≤ a * a⁻¹ := by gcongr; linarith
    _ = 1 := mul_inv_cancel₀ a0.ne'
lemma smc_Yy.sd8 (Y : smc_Yy F K0 k Pl a t) {R : ℝ} (h : R ≤ 4 * √(bx_LL a)) : 8 * R ≤ F.side a := by
  have l1 := Y.Z.l1
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have : bx_LL a ^ 2 ≤ F.side a := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) Y.sd
  nlinarith

set_option maxRecDepth 20000 in
/-- `U/a = Ω (1 + O((aS)²))` where the cut-off is `1`. -/
lemma smc_Yy.Ua (Y : smc_Yy F K0 k Pl a t) {Cd : ℝ} {g : F.Site a → ℝ} (R : smc_Dir F a √(bx_LL a) Cd g) {x : F.Site a} (hx : F.nr a x ≤ 2 * √(bx_LL a)) : |smc_U F a g x / a - F.Om a x| ≤ Cd * K0 ^ 2 / smb_y a ^ 102 * F.Om a x := by
  have a0 := Y.a0; have y1 := Y.y1; have Cd1 := R.C1; have s1 := Y.s1
  have h5 : (a * smb_s F a) ^ 2 ≤ K0 ^ 2 / smb_y a ^ 102 := by
    refine (pow_le_pow_left₀ (by positivity) Y.ls 2).trans (le_of_eq ?_)
    rw [div_pow, ← pow_mul]
  have h := R.Ug x
  rw [R.g1 x hx] at h
  have e : smc_U F a g x / a - F.Om a x = (smc_U F a g x - a * F.Om a x) / a := by field_simp
  have o := smb_Om_pos x
  rw [e, abs_div, abs_of_pos a0, div_le_iff₀ a0]
  calc _ ≤ a * (Cd * (K0 ^ 2 / smb_y a ^ 102) * F.Om a x) := h.trans (by gcongr)
    _ = _ := by ring

set_option maxRecDepth 20000 in
theorem smc_hU (F : sm_Fam) (K0 Cd : ℝ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {k Pl : ℕ}, smc_Yy F K0 k Pl a t → ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → |∑ x, smb_hX F a x * smc_U F a g x - bx_vv| ≤ Cr * (smb_y a)⁻¹ := by
  obtain ⟨C, C0, hv⟩ := smc_vvA
  refine ⟨40000 * (|Cd| + 2 * |Cd| * K0 ^ 2) + 2 * C, by positivity, fun {a t k Pl} Y {g} R => ?_⟩
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have Cd1 := R.C1
  rw [abs_of_nonneg (by linarith : 0 ≤ Cd)]
  have y0 : 0 < smb_y a := by linarith
  have l0 : 0 < bx_LL a := by linarith
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have h := hv F a (2 * √(bx_LL a)) a0 Y.Z.a1 (by linarith) (Y.sd8 (by linarith))
  have pn : ∀ n : ℕ, 1 ≤ n → 1 / smb_y a ^ n ≤ (smb_y a)⁻¹ := fun n hn => by rw [one_div]; exact inv_anti₀ y0 (le_self_pow₀ y1 (by omega))
  have loc : ∀ x : F.Site a, |smb_hX F a x * smc_U F a g x - a ^ 4 * (if F.nr a x ≤ 2 * √(bx_LL a) then F.Om a x ^ 4 else 0)| ≤ a ^ 4 * F.O3 a x * ((Cd + 2 * Cd * K0 ^ 2) * (smb_y a)⁻¹) := fun x => by
    have o := smb_Om_pos x; have o2 := smb_Om2 x
    have O30 := (smb_O3_pos x).le
    by_cases hx : F.nr a x ≤ 2 * √(bx_LL a)
    · rw [ite_eq_left hx]
      have e : smb_hX F a x * smc_U F a g x - a ^ 4 * F.Om a x ^ 4 = a ^ 4 * F.O3 a x * (smc_U F a g x / a - F.Om a x) := by unfold smb_hX sm_Fam.O3; field_simp
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Y.Ua R hx).trans ?_) (by positivity)
      calc _ = Cd * K0 ^ 2 * F.Om a x * (1 / smb_y a ^ 102) := by ring
        _ ≤ Cd * K0 ^ 2 * 2 * (smb_y a)⁻¹ := by gcongr; exact pn 102 (by norm_num)
        _ ≤ _ := by
            have : 0 ≤ Cd * (smb_y a)⁻¹ := by positivity
            linarith
    · rw [ite_eq_right hx, mul_zero, sub_zero]
      push Not at hx
      have ox : F.Om a x ≤ (smb_y a)⁻¹ := by
        rw [smb_Om_eq]
        calc _ ≤ 2 / (bx_LL a * 4) := by
              refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
              nlinarith
          _ ≤ 1 / bx_LL a := by rw [div_le_div_iff₀ (by positivity) l0]; linarith
          _ = 1 / smb_y a ^ 200 := by rw [smb_y200 l1]
          _ ≤ _ := pn 200 (by norm_num)
      unfold smb_hX
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ a ^ 3 * F.O3 a x * (a * (Cd * (smb_y a)⁻¹)) := by gcongr; exact (R.Ub x).trans (by gcongr)
        _ = a ^ 4 * F.O3 a x * (Cd * (smb_y a)⁻¹) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : 0 ≤ 2 * Cd * K0 ^ 2 * (smb_y a)⁻¹ := by positivity
            linarith
  have h2 : |∑ x, smb_hX F a x * smc_U F a g x - a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ 2 * √(bx_LL a) then F.Om a x ^ 4 else 0)| ≤ 40000 * ((Cd + 2 * Cd * K0 ^ 2) * (smb_y a)⁻¹) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => loc x).trans ?_)
    rw [← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right Y.O34 (by positivity)
  have h3 : a + ((2 * √(bx_LL a)) ^ 2)⁻¹ ≤ 2 * (smb_y a)⁻¹ := by
    have := Y.a200.trans (pn 200 (by norm_num))
    have e : ((2 * √(bx_LL a)) ^ 2)⁻¹ ≤ (smb_y a)⁻¹ := by
      rw [mul_pow, q2, ← smb_y200 l1]
      refine inv_anti₀ y0 ?_
      have := le_self_pow₀ y1 (show 200 ≠ 0 by norm_num)
      linarith
    linarith
  have h4 := h.trans (mul_le_mul_of_nonneg_left h3 C0)
  rw [abs_le] at h2 h4 ⊢
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]

set_option maxRecDepth 20000 in
/-- `∫_{|x| ≤ A} (U/a) Ω_J³ = 𝗏 + O(R_b²)`. -/
theorem smc_ΩJ3 (F : sm_Fam) (K0 Cd Cj : ℝ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {k Pl : ℕ}, smc_Yy F K0 k Pl a t → ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → 0 ≤ Cj → ∀ w : F.Site a → ℝ, (∀ x, F.nr a x ≤ sm_A a → |w x - F.Om a x| ≤ Cj / smb_y a ^ 8 * F.Om a x) →
    |a ^ 4 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x / a * w x ^ 3 else 0) - bx_vv| ≤ Cr / smb_y a ^ 8 := by
  obtain ⟨C, C0, hv⟩ := smc_vvA
  refine ⟨40000 * (2 * (|Cd| * K0 ^ 2 * (1 + |Cj|) ^ 3 + 3 * (1 + |Cj|) ^ 2 * |Cj|)) + 2 * C, by positivity, fun {a t k Pl} Y {g} R Cj0 w hw => ?_⟩
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have Cd1 := R.C1
  rw [abs_of_nonneg (by linarith : 0 ≤ Cd), abs_of_nonneg Cj0]
  have y0 : 0 < smb_y a := by linarith
  have l0 : 0 < bx_LL a := by linarith
  obtain ⟨eA, A0, A1⟩ := smc_A2 (a := a) l1
  have As : 1 ≤ sm_A a := by
    have : 1 ≤ sm_A a ^ 2 := by rw [eA]; exact one_le_pow₀ y1
    nlinarith
  have q1 := Real.sqrt_nonneg (bx_LL a)
  have h := hv F a (sm_A a) a0 Y.Z.a1 As (Y.sd8 (by linarith))
  have pn : ∀ n : ℕ, 8 ≤ n → 1 / smb_y a ^ n ≤ 1 / smb_y a ^ 8 := fun n hn => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ y1 hn)
  set Q := Cd * K0 ^ 2 * (1 + Cj) ^ 3 + 3 * (1 + Cj) ^ 2 * Cj with hQ
  have Q0 : 0 ≤ Q := by positivity
  have d8 : Cj / smb_y a ^ 8 ≤ Cj := div_le_self Cj0 (one_le_pow₀ y1)
  have loc : ∀ x : F.Site a, |a ^ 4 * (if F.nr a x ≤ sm_A a then smc_U F a g x / a * w x ^ 3 else 0) - a ^ 4 * (if F.nr a x ≤ sm_A a then F.Om a x ^ 4 else 0)| ≤ a ^ 4 * F.O3 a x * (2 * Q / smb_y a ^ 8) := fun x => by
    have o := smb_Om_pos x; have o2 := smb_Om2 x
    have O30 := (smb_O3_pos x).le
    by_cases hx : F.nr a x ≤ sm_A a
    · rw [ite_eq_left hx, ite_eq_left hx]
      have h1 := Y.Ua R (hx.trans (A1.trans (by linarith)))
      have h2 := hw x hx
      set o' := F.Om a x
      set v := smc_U F a g x / a
      have hw1 : |w x| ≤ (1 + Cj) * o' := by
        have h3 := h2.trans (mul_le_mul_of_nonneg_right d8 o.le)
        rw [abs_le] at h3 ⊢; constructor <;> nlinarith [h3.1, h3.2, mul_nonneg Cj0 o.le]
      have e : a ^ 4 * (v * w x ^ 3) - a ^ 4 * o' ^ 4 = a ^ 4 * ((v - o') * w x ^ 3 + o' * ((w x - o') * (w x ^ 2 + w x * o' + o' ^ 2))) := by ring
      have t1 : |(v - o') * w x ^ 3| ≤ (Cd * K0 ^ 2 / smb_y a ^ 102 * o') * ((1 + Cj) * o') ^ 3 := by
        rw [abs_mul, abs_pow]; gcongr
      have t2 : |w x ^ 2 + w x * o' + o' ^ 2| ≤ 3 * ((1 + Cj) * o') ^ 2 := by
        have p1 : o' ≤ (1 + Cj) * o' := by nlinarith
        have p2 : |w x| ^ 2 ≤ ((1 + Cj) * o') ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw1 2
        have p3 : |w x| * o' ≤ ((1 + Cj) * o') * ((1 + Cj) * o') := mul_le_mul hw1 p1 o.le (by positivity)
        have p4 : o' ^ 2 ≤ ((1 + Cj) * o') ^ 2 := pow_le_pow_left₀ o.le p1 2
        calc _ ≤ |w x| ^ 2 + |w x| * o' + o' ^ 2 := by
              refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (by rw [abs_pow]) (by rw [abs_mul, abs_of_pos o]))) (by rw [abs_of_nonneg (by positivity)]))
          _ ≤ _ := by linarith
      have t3 : |o' * ((w x - o') * (w x ^ 2 + w x * o' + o' ^ 2))| ≤ o' * ((Cj / smb_y a ^ 8 * o') * (3 * ((1 + Cj) * o') ^ 2)) := by
        rw [abs_mul, abs_mul, abs_of_pos o]; gcongr
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 4), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ (Cd * K0 ^ 2 / smb_y a ^ 102 * o') * ((1 + Cj) * o') ^ 3 + o' * ((Cj / smb_y a ^ 8 * o') * (3 * ((1 + Cj) * o') ^ 2)) := (abs_add_le _ _).trans (add_le_add t1 t3)
        _ = o' ^ 3 * o' * (Cd * K0 ^ 2 * (1 + Cj) ^ 3 * (1 / smb_y a ^ 102) + 3 * (1 + Cj) ^ 2 * Cj * (1 / smb_y a ^ 8)) := by ring
        _ ≤ o' ^ 3 * 2 * (Cd * K0 ^ 2 * (1 + Cj) ^ 3 * (1 / smb_y a ^ 8) + 3 * (1 + Cj) ^ 2 * Cj * (1 / smb_y a ^ 8)) := by gcongr ?_ * ?_ * (?_ * ?_ + ?_) <;> first | exact pn 102 (by norm_num) | exact le_rfl
        _ = _ := by rw [hQ]; unfold sm_Fam.O3; ring
    · rw [ite_eq_right hx, ite_eq_right hx, sub_self, abs_zero]; positivity
  have h2 : |a ^ 4 * ∑ x, (if F.nr a x ≤ sm_A a then smc_U F a g x / a * w x ^ 3 else 0) - a ^ 4 * ∑ x : F.Site a, (if F.nr a x ≤ sm_A a then F.Om a x ^ 4 else 0)| ≤ 40000 * (2 * Q / smb_y a ^ 8) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => loc x).trans ?_)
    rw [← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right Y.O34 (by positivity)
  have h3 : a + (sm_A a ^ 2)⁻¹ ≤ 2 * (1 / smb_y a ^ 8) := by
    have h5 := Y.a200.trans (pn 200 (by norm_num))
    have h6 := pn 125 (by norm_num)
    rw [eA, ← one_div]; linarith
  have h4 := h.trans (mul_le_mul_of_nonneg_left h3 C0)
  have e2 : (40000 * (2 * Q) + 2 * C) / smb_y a ^ 8 = 40000 * (2 * Q / smb_y a ^ 8) + C * (2 * (1 / smb_y a ^ 8)) := by ring
  rw [e2]
  rw [abs_le] at h2 h4 ⊢
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]
end Rg
