import FixedCoupling.RgSmGl4
import FixedCoupling.RgSmaB7

/-!
# Package P2, part 9: `-ΔΩ = 2Ω³ + O(a²Ω³)` on the torus away from the faces, and the average of `Ω` with `J`

The first four lemmas are copies of `smc_two`, `smc_pt`, `smc_lap_lo`, `smc_lap_up` (`RgSmcA4`).
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

lemma sma_two {D s a : ℝ} (hD : 0 < D) (a0 : 0 ≤ a) (hs : 0 ≤ s) (h : 2 * s ≤ D ^ 2) : 1 / D + s / D ^ 3 ≤ D / (D ^ 2 - s) ∧ D / (D ^ 2 - s) ≤ 1 / D + s / D ^ 3 + 2 * s ^ 2 / D ^ 5 := by
  have p : 0 < D ^ 2 - s := by have := pow_pos hD 2; linarith
  constructor
  · rw [div_add_div _ _ hD.ne' (by positivity), div_le_div_iff₀ (by positivity) p]
    nlinarith [mul_nonneg hD.le (sq_nonneg s)]
  · have e : 1 / D + s / D ^ 3 + 2 * s ^ 2 / D ^ 5 = (D ^ 4 + s * D ^ 2 + 2 * s ^ 2) / D ^ 5 := by field_simp
    rw [e, div_le_div_iff₀ p (by positivity)]
    have : (D ^ 4 + s * D ^ 2 + 2 * s ^ 2) * (D ^ 2 - s) = D ^ 6 + s ^ 2 * (D ^ 2 - 2 * s) := by ring
    rw [this]
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 h)]

section
variable {t : Fin 4 → ℝ} {R a : ℝ} (hR : ∑ i, t i ^ 2 = R) (a0 : 0 < a) (ha : a ≤ 1 / 4)
include hR a0 ha
lemma sma_pt (i : Fin 4) : 2 / (1 + (R + 2 * a * t i + a ^ 2)) + 2 / (1 + (R - 2 * a * t i + a ^ 2)) = 4 * ((1 + R + a ^ 2) / ((1 + R + a ^ 2) ^ 2 - 4 * a ^ 2 * t i ^ 2)) ∧ 2 * (4 * a ^ 2 * t i ^ 2) ≤ (1 + R + a ^ 2) ^ 2 := by
  have h1 : t i ^ 2 ≤ R := by rw [← hR]; exact single_le_sum (f := fun i => t i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have R0 : 0 ≤ R := (sq_nonneg _).trans h1
  have a2 : a ^ 2 ≤ 1 / 16 := by nlinarith
  have q1 : 0 < 1 + (R + 2 * a * t i + a ^ 2) := by nlinarith [sq_nonneg (t i + a)]
  have q2 : 0 < 1 + (R - 2 * a * t i + a ^ 2) := by nlinarith [sq_nonneg (t i - a)]
  have e : (1 + R + a ^ 2) ^ 2 - 4 * a ^ 2 * t i ^ 2 = (1 + (R + 2 * a * t i + a ^ 2)) * (1 + (R - 2 * a * t i + a ^ 2)) := by ring
  refine ⟨?_, ?_⟩
  · rw [e, div_add_div _ _ q1.ne' q2.ne', mul_div_assoc']; congr 1; ring
  · have : a ^ 2 * t i ^ 2 ≤ 1 / 16 * R := mul_le_mul a2 h1 (sq_nonneg _) (by norm_num)
    nlinarith [sq_nonneg R, sq_nonneg a, mul_nonneg R0 (sq_nonneg a)]

lemma sma_lap_lo : ∑ i, (2 * (2 / (1 + R)) - 2 / (1 + (R + 2 * a * t i + a ^ 2)) - 2 / (1 + (R - 2 * a * t i + a ^ 2))) ≤ a ^ 2 * (1 + 3 * a ^ 2) * (2 * (2 / (1 + R)) ^ 3) := by
  have R0 : 0 ≤ R := by rw [← hR]; exact sum_nonneg fun _ _ => sq_nonneg _
  set D := 1 + R with hD
  set D' := 1 + R + a ^ 2 with hD'
  have D1 : 1 ≤ D := by linarith
  have DD : D ≤ D' := by rw [hD', hD]; nlinarith [sq_nonneg a]
  have D0 : 0 < D' := by linarith
  have s : ∑ i, (2 * (2 / D) - 2 / (1 + (R + 2 * a * t i + a ^ 2)) - 2 / (1 + (R - 2 * a * t i + a ^ 2))) ≤ ∑ i, (4 / D - 4 / D' - 16 * a ^ 2 / D' ^ 3 * t i ^ 2) := sum_le_sum fun i _ => by
    obtain ⟨h1, h2⟩ := sma_pt hR a0 ha i
    have h3 := (sma_two (a := a) D0 a0.le (by positivity) h2).1
    rw [sub_sub, h1]
    have e : 4 * (1 / D' + 4 * a ^ 2 * t i ^ 2 / D' ^ 3) = 4 / D' + 16 * a ^ 2 / D' ^ 3 * t i ^ 2 := by ring
    have : 2 * (2 / D) = 4 / D := by ring
    linarith
  refine s.trans ?_
  rw [sum_sub_distrib, ← mul_sum, hR, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : ((4 : ℕ) : ℝ) * (4 / D - 4 / D') - 16 * a ^ 2 / D' ^ 3 * R = 16 * a ^ 2 * ((D' ^ 2 - R * D) / (D * D' ^ 3)) := by
    have : D' = D + a ^ 2 := by rw [hD', hD]
    have h : a ^ 2 = D' - D := by linarith
    rw [h]; push_cast; field_simp; ring
  rw [e]
  have k : (D' ^ 2 - R * D) / (D * D' ^ 3) ≤ (1 + 3 * a ^ 2) / D ^ 3 := by
    have k1 : D' ^ 2 - R * D ≤ D * (1 + 3 * a ^ 2) := by
      have : D' = D + a ^ 2 := by rw [hD', hD]
      have h : R = D - 1 := by linarith
      rw [this, h]; nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) (sub_nonneg.2 D1), mul_nonneg (sq_nonneg a) (sub_nonneg.2 (show a ^ 2 ≤ 1 by nlinarith))]
    calc _ ≤ D * (1 + 3 * a ^ 2) / (D * D' ^ 3) := by gcongr
      _ = (1 + 3 * a ^ 2) / D' ^ 3 := by field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ 16 * a ^ 2 * ((1 + 3 * a ^ 2) / D ^ 3) := by gcongr
    _ = _ := by rw [div_pow]; ring

lemma sma_lap_up : a ^ 2 * (1 - 10 * a ^ 2) * (2 * (2 / (1 + R)) ^ 3) ≤ ∑ i, (2 * (2 / (1 + R)) - 2 / (1 + (R + 2 * a * t i + a ^ 2)) - 2 / (1 + (R - 2 * a * t i + a ^ 2))) := by
  have R0 : 0 ≤ R := by rw [← hR]; exact sum_nonneg fun _ _ => sq_nonneg _
  set D := 1 + R with hD
  set D' := 1 + R + a ^ 2 with hD'
  have D1 : 1 ≤ D := by linarith
  have DD : D ≤ D' := by rw [hD', hD]; nlinarith [sq_nonneg a]
  have D0 : 0 < D' := by linarith
  have eD : D' = D + a ^ 2 := by rw [hD', hD]
  have s : ∑ i, (4 / D - 4 / D' - 16 * a ^ 2 / D' ^ 3 * t i ^ 2 - 128 * a ^ 4 * R / D' ^ 5 * t i ^ 2) ≤ ∑ i, (2 * (2 / D) - 2 / (1 + (R + 2 * a * t i + a ^ 2)) - 2 / (1 + (R - 2 * a * t i + a ^ 2))) := sum_le_sum fun i _ => by
    obtain ⟨h1, h2⟩ := sma_pt hR a0 ha i
    have h3 := (sma_two (a := a) D0 a0.le (by positivity) h2).2
    rw [← hD'] at h1
    have ti : t i ^ 2 ≤ R := by rw [← hR]; exact single_le_sum (f := fun i => t i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have e : 4 * (1 / D' + 4 * a ^ 2 * t i ^ 2 / D' ^ 3 + 2 * (4 * a ^ 2 * t i ^ 2) ^ 2 / D' ^ 5) = 4 / D' + 16 * a ^ 2 / D' ^ 3 * t i ^ 2 + 128 * a ^ 4 * t i ^ 2 / D' ^ 5 * t i ^ 2 := by ring
    have e2 : 128 * a ^ 4 * t i ^ 2 / D' ^ 5 * t i ^ 2 ≤ 128 * a ^ 4 * R / D' ^ 5 * t i ^ 2 := by gcongr
    have : 2 * (2 / D) = 4 / D := by ring
    linarith
  refine le_trans ?_ s
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hR, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : ((4 : ℕ) : ℝ) * (4 / D - 4 / D') = 16 * a ^ 2 / (D * D') := by rw [eD]; push_cast; field_simp; ring
  have k1 : 128 * a ^ 4 * R / D' ^ 5 * R ≤ 128 * a ^ 4 / D ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : R * R * D ^ 3 ≤ D' ^ 5 := by
      calc _ ≤ D' * D' * D' ^ 3 := by gcongr <;> linarith
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 128 * a ^ 4)]
  have k2 : 16 * a ^ 2 * (1 - 2 * a ^ 2) / D ^ 3 ≤ 16 * a ^ 2 / (D * D') - 16 * a ^ 2 / D' ^ 3 * R := by
    have : 16 * a ^ 2 / (D * D') - 16 * a ^ 2 / D' ^ 3 * R = 16 * a ^ 2 * (D' ^ 2 - R * D) / (D * D' ^ 3) := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_assoc (16 * a ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h : R = D - 1 := by linarith
    have a2 : a ^ 2 ≤ 1 := by nlinarith
    set b := a ^ 2 with hb
    have b0 : 0 ≤ b := sq_nonneg a
    have j1 : (1 - 2 * b) * D' ^ 2 ≤ D ^ 2 := by
      rw [eD]
      nlinarith [mul_nonneg b0 (mul_nonneg (by linarith : 0 ≤ D) (sub_nonneg.2 D1)), mul_nonneg b0 b0, mul_nonneg (mul_nonneg b0 b0) b0, mul_nonneg (mul_nonneg b0 b0) (by linarith : 0 ≤ D)]
    have j2 : D' ≤ D' ^ 2 - R * D := by rw [eD, h]; nlinarith [mul_nonneg b0 (by linarith : 0 ≤ D)]
    calc (1 - 2 * b) * (D * D' ^ 3) = ((1 - 2 * b) * D' ^ 2) * (D * D') := by ring
      _ ≤ D ^ 2 * (D * D') := by gcongr
      _ = D' * D ^ 3 := by ring
      _ ≤ _ := by gcongr
  rw [e]
  have : a ^ 2 * (1 - 10 * a ^ 2) * (2 * (2 / D) ^ 3) = 16 * a ^ 2 * (1 - 2 * a ^ 2) / D ^ 3 - 128 * a ^ 4 / D ^ 3 := by rw [div_pow]; ring
  linarith
end

variable {M : ℕ} [NeZero M]

lemma sma_vma {z : ZMod M} {e : ℤ} (he : |e| ≤ 1) (h : 2 * (|z.valMinAbs| + 1) < M) : (z + (e : ZMod M)).valMinAbs = z.valMinAbs + e := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨by push_cast; rfl, ?_⟩
  have := abs_le.1 (le_refl |z.valMinAbs|)
  have := abs_le.1 he
  rw [Set.mem_Ioc]; constructor <;> linarith

lemma sma_conf_pos (y : Fin 4 → ℝ) : 0 < conf y := by unfold conf; positivity

lemma sma_conf_nr (y : Fin 4 → ℝ) : conf y = 2 / (1 + bx_nr y ^ 2) := by
  unfold conf bx_nr; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

lemma sma_conf_st {a : ℝ} (y : Fin 4 → ZMod M) (h : ∀ i, 2 * (|(y i).valMinAbs| + 1) < (M : ℤ)) (i : Fin 4) {e : ℤ} (he : |e| ≤ 1) :
    conf (bx_torY a (y + Pi.single i (e : ZMod M))) = 2 / (1 + (∑ j, bx_torY a y j ^ 2 + 2 * a * (e * bx_torY a y i) + (a * e) ^ 2)) := by
  unfold conf
  congr 2
  have k : ∀ j, bx_torY a (y + Pi.single i (e : ZMod M)) j ^ 2 = bx_torY a y j ^ 2 + if j = i then 2 * a * (e * bx_torY a y i) + (a * e) ^ 2 else 0 := fun j => by
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl]
      unfold bx_torY
      rw [Pi.add_apply, Pi.single_eq_same, sma_vma he (h j)]; push_cast; ring
    · rw [ite_eq_right hj, add_zero]
      unfold bx_torY
      rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
  rw [sum_congr rfl fun j _ => k j, sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i)]; ring

lemma sma_lapO {a : ℝ} (a0 : 0 < a) (ha : a ≤ 1 / 4) (y : Fin 4 → ZMod M) (h : ∀ i, 2 * (|(y i).valMinAbs| + 1) < (M : ℤ)) :
    |∑ i, (2 * conf (bx_torY a y) - conf (bx_torY a (y + cov_unit M i)) - conf (bx_torY a (y - cov_unit M i)))| ≤ 3 * a ^ 2 * conf (bx_torY a y) ^ 3 := by
  have e1 : ∀ i, conf (bx_torY a (y + cov_unit M i)) = 2 / (1 + (∑ j, bx_torY a y j ^ 2 + 2 * a * bx_torY a y i + a ^ 2)) := fun i => by
    have := sma_conf_st (a := a) y h i (e := 1) (by norm_num)
    simpa [cov_unit] using this
  have e2 : ∀ i, conf (bx_torY a (y - cov_unit M i)) = 2 / (1 + (∑ j, bx_torY a y j ^ 2 - 2 * a * bx_torY a y i + a ^ 2)) := fun i => by
    have := sma_conf_st (a := a) y h i (e := -1) (by norm_num)
    rw [sub_eq_add_neg, cov_unit, ← Pi.single_neg]
    simpa [sub_eq_add_neg] using this
  simp only [e1, e2]
  have lo := sma_lap_lo (t := bx_torY a y) rfl a0 ha
  have up := sma_lap_up (t := bx_torY a y) rfl a0 ha
  have p : 0 < conf (bx_torY a y) ^ 3 := pow_pos (sma_conf_pos _) 3
  have e : 2 / (1 + ∑ i, bx_torY a y i ^ 2) = conf (bx_torY a y) := rfl
  rw [e] at lo up
  have a2 : a ^ 2 ≤ 1 / 16 := by nlinarith
  have a3 : 0 < a ^ 2 * conf (bx_torY a y) ^ 3 := by positivity
  rw [abs_le]
  constructor
  · refine le_trans ?_ up
    nlinarith
  · refine lo.trans ?_
    nlinarith

/-- `Ω` slowly varying. -/
lemma sma_Om_slow {a : ℝ} (a0 : 0 < a) (x y : Fin 4 → ZMod M) {D : ℝ} (hD : a * cov_len (y - x) ≤ D) : conf (bx_torY a y) ≤ 2 * (1 + D) ^ 2 * conf (bx_torY a x) := by
  have h := sm_nr_tri a0 y x
  rw [cov_len_ok.symm] at h
  rw [sma_conf_nr, sma_conf_nr]
  have r0 : 0 ≤ bx_nr (bx_torY a x) := Real.sqrt_nonneg _
  have s0 : 0 ≤ bx_nr (bx_torY a y) := Real.sqrt_nonneg _
  set r := bx_nr (bx_torY a x)
  set s := bx_nr (bx_torY a y)
  have d0 : 0 ≤ D := le_trans (by positivity) hD
  have k : 1 + r ^ 2 ≤ 2 * (1 + D) ^ 2 * (1 + s ^ 2) := by
    have := pow_le_pow_left₀ r0 (h.trans (add_le_add le_rfl hD)) 2
    have := sq_nonneg (s - D); have := mul_nonneg d0 (sq_nonneg s); have := mul_nonneg (sq_nonneg D) (sq_nonneg s)
    nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

lemma sma_parts2 (m2 : ℝ) (f g : (Fin 4 → ZMod M) → ℝ) (x : Fin 4 → ZMod M) : ∑ w, sma_kg m2 f w * g (x + w) = ∑ w, f w * sma_kg m2 g (x + w) := by
  have h := sma_kg_parts m2 f (fun w => g (-w)) (-x)
  have k : ∀ u, sma_kg m2 (fun w => g (-w)) u = sma_kg m2 g (-u) := fun u => by
    unfold sma_kg
    congr 1
    refine sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [neg_add, neg_sub, show -u + -cov_unit M i = -u - cov_unit M i by abel, show cov_unit M i - u = -u + cov_unit M i by abel]; ring
  unfold sma_cv at h
  simp only [k, neg_sub, sub_neg_eq_add] at h
  simpa only [add_comm x] using h

/-- `|∑ J Ω - Ω| ≤ C R² Ω³`. -/
theorem sma_JO {a m2 D X : ℝ} (a0 : 0 < a) (ha : a ≤ 1 / 4) (hm : 0 ≤ m2) (D0 : 0 ≤ D) {J V : (Fin 4 → ZMod M) → ℝ} (V0 : ∀ z, 0 ≤ V z) (hV : ∀ z, sma_kg m2 V z = (if z = 0 then 1 else 0) - J z)
    (Vr : ∀ z, V z ≠ 0 → a * (cov_len z : ℝ) ≤ D) (Vs : ∑ z, V z ≤ X) (x : Fin 4 → ZMod M) (hx : 2 * (bx_nr (bx_torY a x) + D + a) < a * M)
    (hm2 : m2 ≤ a ^ 2 * conf (bx_torY a x) ^ 2) :
    |∑ y, J (y - x) * conf (bx_torY a y) - conf (bx_torY a x)| ≤ X * (26 * (1 + D) ^ 6 * a ^ 2 * conf (bx_torY a x) ^ 3) := by
  set O : (Fin 4 → ZMod M) → ℝ := fun y => conf (bx_torY a y) with hO
  have Op : ∀ y, 0 < O y := fun y => sma_conf_pos _
  have e : ∑ y, J (y - x) * O y - O x = -∑ w, V w * sma_kg m2 O (x + w) := by
    rw [← sma_parts2]
    simp only [hV, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, add_zero]
    have : ∑ y, J (y - x) * O y = ∑ w, J w * O (x + w) := by
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      exact sum_congr rfl fun w _ => by simp only [Equiv.coe_addLeft, add_sub_cancel_left]
    rw [this]; ring
  change |∑ y, J (y - x) * O y - O x| ≤ X * (26 * (1 + D) ^ 6 * a ^ 2 * O x ^ 3)
  rw [e, abs_neg]
  have t : ∀ w, |V w * sma_kg m2 O (x + w)| ≤ V w * (26 * (1 + D) ^ 6 * a ^ 2 * O x ^ 3) := fun w => by
    rw [abs_mul, abs_of_nonneg (V0 w)]
    by_cases hw : V w = 0
    · rw [hw, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (V0 w)
    have d := Vr w hw
    have d1 : a * (cov_len (x + w - x) : ℝ) ≤ D := by rwa [add_sub_cancel_left]
    have s := sma_Om_slow a0 x (x + w) d1
    have nr := (sm_nr_tri a0 x (x + w)).trans (add_le_add le_rfl d1)
    have far : ∀ i, 2 * (|((x + w) i).valMinAbs| + 1) < (M : ℤ) := fun i => by
      have h1 : a * |((((x + w) i).valMinAbs : ℤ) : ℝ)| ≤ bx_nr (bx_torY a (x + w)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have := single_le_sum (f := fun i => (a * ((((x + w) i).valMinAbs : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
        refine le_trans (le_of_eq ?_) this
        simp only [mul_pow, sq_abs]
      have h2 : a * (2 * (|((((x + w) i).valMinAbs : ℤ) : ℝ)| + 1)) < a * M := by linarith
      have h3 := lt_of_mul_lt_mul_left h2 a0.le
      exact_mod_cast h3
    have l := sma_lapO a0 ha (x + w) far
    change |∑ i, (2 * O (x + w) - O (x + w + cov_unit M i) - O (x + w - cov_unit M i))| ≤ 3 * a ^ 2 * O (x + w) ^ 3 at l
    change O (x + w) ≤ 2 * (1 + D) ^ 2 * O x at s
    have Ox := Op x
    have Oy := Op (x + w)
    have c1 : O (x + w) ^ 3 ≤ 8 * (1 + D) ^ 6 * O x ^ 3 := (pow_le_pow_left₀ Oy.le s 3).trans (le_of_eq (by ring))
    have c2 : (1 + D) ^ 2 ≤ (1 + D) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have c3 : m2 * O (x + w) ≤ 2 * (1 + D) ^ 6 * a ^ 2 * O x ^ 3 := by
      calc _ ≤ (a ^ 2 * O x ^ 2) * (2 * (1 + D) ^ 6 * O x) := mul_le_mul hm2 (s.trans (by gcongr)) Oy.le (by positivity)
        _ = _ := by ring
    unfold sma_kg
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hm Oy.le)]
    have c4 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 3 * a ^ 2)
    linarith
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => t w).trans ?_)
  rw [← sum_mul]
  have := Op x
  exact mul_le_mul_of_nonneg_right Vs (by positivity)
end Rg
