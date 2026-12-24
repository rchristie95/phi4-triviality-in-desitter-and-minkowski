module

public import DSTriviality.PhiInd
public import DSTriviality.PowSuper
public import DSTriviality.BridgeBF

/-!
# The row bound below a height, at small coupling

`row_slab`: for a finite set `V` of sites with heights between `1` and `H`, the function `pc q (x/L)`, `1 < q < 2`, is a supersolution, so that `∑ v, J G_V(x, v) Fc q (v/L) ≤ A L² pc q (x/L)`.
The only input is that the exit kernels of the cubes of radius at most `H` have mass at most `1 + δ`.  There is no condition on the extent of `V` along the boundary.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open GS (nphi nphi_law)
open Real (rpow_nonneg)

variable {l mu : ℝ} {J : ℝ≥0}

/-! ### Averages of quadratic functions -/

section
variable (hl : 0 < l)
include hl

lemma av_lin (c : Fin 4 → ℝ) (r : ℕ) : ∑ z ∈ zb r, E l mu J r z * ∑ i, c i * (z i : ℝ) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  exact sum_odd hl i r fun z => by rw [flip_ap, ite_eq_left rfl]; push_cast; ring

lemma av_cross {i j : Fin 4} (h : i ≠ j) (r : ℕ) : ∑ z ∈ zb r, E l mu J r z * ((z i : ℝ) * z j) = 0 :=
  sum_odd hl i r fun z => by rw [flip_ap, flip_ap, ite_eq_left rfl, ite_eq_right h.symm]; push_cast; ring

lemma av_two (c : Fin 4 → ℝ) (j : Fin 4) (r : ℕ) : ∑ z ∈ zb r, E l mu J r z * ((z j : ℝ) * ∑ i, c i * (z i : ℝ)) = c j * (mo l mu J r / 4) := by
  have e : ∀ z : Z4, E l mu J r z * ((z j : ℝ) * ∑ i, c i * (z i : ℝ)) = ∑ i, c i * (E l mu J r z * ((z j : ℝ) * z i)) := fun z => by
    simp only [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl fun z _ => e z, sum_comm, sum_eq_single j]
  · rw [← mul_sum, ← mo_one hl j]; congr 1; exact sum_congr rfl fun z _ => by ring
  · intro i _ h; rw [← mul_sum, av_cross hl h.symm, mul_zero]
  · intro h; exact absurd (mem_univ j) h

lemma av_sq (c : Fin 4 → ℝ) (r : ℕ) : ∑ z ∈ zb r, E l mu J r z * (∑ i, c i * (z i : ℝ)) ^ 2 = (∑ i, c i ^ 2) * (mo l mu J r / 4) := by
  have e : ∀ z : Z4, E l mu J r z * (∑ i, c i * (z i : ℝ)) ^ 2 = ∑ j, c j * (E l mu J r z * ((z j : ℝ) * ∑ i, c i * (z i : ℝ))) := fun z => by
    rw [sq, sum_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl fun z _ => e z, sum_comm, sum_mul]
  exact sum_congr rfl fun j _ => by rw [← mul_sum, av_two hl]; ring

end

/-! ### The supersolution -/

open _root_.FlatTriviality (Fc pc pc_pos)

lemma pc_eq {q : ℝ} (hq : 1 < q) {y : Fin 4 → ℝ} (h : 0 ≤ y 3) : pc q y = 2 ^ q * (y 3 ^ (q - 1) * (1 + ∑ i, y i ^ 2) ^ (-q)) := by
  have D : 0 < 1 + ∑ i, y i ^ 2 := by have : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
                                      linarith
  unfold pc BF.om
  rcases h.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith : q - 1 ≠ 0)]; simp
  rw [Real.div_rpow (by positivity) D.le, Real.mul_rpow zero_le_two h.le, Real.rpow_neg D.le, Real.rpow_sub_one h.ne']
  field_simp

lemma Fc_eq (q : ℝ) (y : Fin 4 → ℝ) : Fc q y = (y 3 ^ 2)⁻¹ * pc q y := by unfold Fc pc; rw [← mul_assoc, ← mul_inv, ← pow_succ]

/-- The increments. -/
lemma incr {y d : Fin 4 → ℝ} {ρ : ℝ} (y3 : 0 < y 3) (ρ0 : 0 ≤ ρ) (hd : ∀ i, |d i| ≤ ρ) :
    (|(∑ i, 2 * y i * d i) / (1 + ∑ i, y i ^ 2)| ≤ 4 * min ρ (ρ / y 3)) ∧ (∑ i, d i ^ 2) / (1 + ∑ i, y i ^ 2) ≤ 4 * min ρ (ρ / y 3) ^ 2 := by
  have D0 : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have D3 : y 3 ^ 2 ≤ ∑ i, y i ^ 2 := single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 3)
  have D : 0 < 1 + ∑ i, y i ^ 2 := by linarith
  have ab : |∑ i, 2 * y i * d i| ≤ ρ * ∑ i, 2 * |y i| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_mul, abs_two, mul_comm ρ]
    exact mul_le_mul_of_nonneg_left (hd i) (by positivity)
  have sd : ∑ i, d i ^ 2 ≤ 4 * ρ ^ 2 := by
    refine (sum_le_sum fun i _ => (show d i ^ 2 ≤ ρ ^ 2 by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have a1 : ∑ i, 2 * |y i| ≤ 4 * (1 + ∑ i, y i ^ 2) := by
    have : ∑ i, 2 * |y i| ≤ ∑ i, (1 + y i ^ 2) := sum_le_sum fun i _ => by nlinarith [sq_nonneg (|y i| - 1), sq_abs (y i)]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith
  have a2 : y 3 * ∑ i, 2 * |y i| ≤ 4 * (1 + ∑ i, y i ^ 2) := by
    have : y 3 * ∑ i, 2 * |y i| ≤ ∑ i, (1 / 2 * y 3 ^ 2 + 2 * y i ^ 2) := by
      rw [mul_sum]; exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (y 3 / 2 - |y i|), sq_abs (y i)]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum (f := fun i => y i ^ 2)] at this
    push_cast at this; linarith
  rw [abs_div, abs_of_pos D, div_le_iff₀ D, div_le_iff₀ D]
  rcases min_choice ρ (ρ / y 3) with e | e <;> rw [e]
  · refine ⟨ab.trans ((mul_le_mul_of_nonneg_left a1 ρ0).trans (le_of_eq (by ring))), sd.trans (le_mul_of_one_le_right (by positivity) (by linarith))⟩
  · constructor
    · refine ab.trans ?_
      have := mul_le_mul_of_nonneg_left a2 (div_nonneg ρ0 y3.le)
      have e : ρ / y 3 * (y 3 * ∑ i, 2 * |y i|) = ρ * ∑ i, 2 * |y i| := by field_simp
      rw [e] at this; linarith
    · refine sd.trans ?_
      have e : 4 * ρ ^ 2 = 4 * (ρ / y 3) ^ 2 * y 3 ^ 2 := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The ratio of the supersolution at two points. -/
lemma pc_ratio {q : ℝ} (hq : 1 < q) {y d : Fin 4 → ℝ} (y3 : 0 < y 3) (h : -1 ≤ d 3 / y 3) :
    pc q (d + y) = pc q y * ((1 + d 3 / y 3) ^ (q - 1) * (1 + ((∑ i, 2 * y i * d i) / (1 + ∑ i, y i ^ 2) + (∑ i, d i ^ 2) / (1 + ∑ i, y i ^ 2))) ^ (-q)) := by
  have D : 0 < 1 + ∑ i, y i ^ 2 := by have : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
                                      linarith
  have D' : 0 < 1 + ∑ i, (d + y) i ^ 2 := by have : 0 ≤ ∑ i, (d + y) i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
                                             linarith
  have e3 : (d + y) 3 = y 3 * (1 + d 3 / y 3) := by rw [Pi.add_apply]; field_simp; ring
  have eD : 1 + ∑ i, (d + y) i ^ 2 = (1 + ∑ i, y i ^ 2) * (1 + ((∑ i, 2 * y i * d i) / (1 + ∑ i, y i ^ 2) + (∑ i, d i ^ 2) / (1 + ∑ i, y i ^ 2))) := by
    have : ∑ i, (d + y) i ^ 2 = ∑ i, y i ^ 2 + (∑ i, 2 * y i * d i + ∑ i, d i ^ 2) := by
      rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
    rw [this]; field_simp; ring
  have p1 : 0 ≤ 1 + d 3 / y 3 := by linarith
  have p2 : 0 < 1 + ((∑ i, 2 * y i * d i) / (1 + ∑ i, y i ^ 2) + (∑ i, d i ^ 2) / (1 + ∑ i, y i ^ 2)) := by rw [eD] at D'; exact pos_of_mul_pos_right D' D.le
  rw [pc_eq hq (show 0 ≤ (d + y) 3 by rw [e3]; positivity), pc_eq hq y3.le, e3, eD, Real.mul_rpow y3.le p1, Real.mul_rpow D.le p2.le]
  ring

section
variable (hl : 0 < l)
include hl

lemma av_poly (c : Fin 4 → ℝ) (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) (r : ℕ) :
    ∑ z ∈ zb r, E l mu J r z * (a₀ + a₁ * z 3 - a₂ * (z 3 : ℝ) ^ 2 + a₃ * (z 3 : ℝ) ^ 3 - a₄ * ∑ i, c i * (z i : ℝ) - a₅ * ∑ i, (z i : ℝ) ^ 2 + a₆ * (∑ i, c i * (z i : ℝ)) ^ 2 - a₇ * ((z 3 : ℝ) * ∑ i, c i * (z i : ℝ)))
      = a₀ * ph l mu J r - a₂ * (mo l mu J r / 4) - a₅ * mo l mu J r + a₆ * ((∑ i, c i ^ 2) * (mo l mu J r / 4)) - a₇ * (c 3 * (mo l mu J r / 4)) := by
  have o1 : ∑ z ∈ zb r, E l mu J r z * (z 3 : ℝ) = 0 := sum_odd hl 3 r fun z => by rw [flip_ap, ite_eq_left rfl]; push_cast; ring
  have o3 : ∑ z ∈ zb r, E l mu J r z * (z 3 : ℝ) ^ 3 = 0 := sum_odd hl 3 r fun z => by rw [flip_ap, ite_eq_left rfl]; push_cast; ring
  have e : ∀ z : Z4, E l mu J r z * (a₀ + a₁ * z 3 - a₂ * (z 3 : ℝ) ^ 2 + a₃ * (z 3 : ℝ) ^ 3 - a₄ * ∑ i, c i * (z i : ℝ) - a₅ * ∑ i, (z i : ℝ) ^ 2 + a₆ * (∑ i, c i * (z i : ℝ)) ^ 2 - a₇ * ((z 3 : ℝ) * ∑ i, c i * (z i : ℝ)))
      = a₀ * E l mu J r z + a₁ * (E l mu J r z * z 3) - a₂ * (E l mu J r z * (z 3 : ℝ) ^ 2) + a₃ * (E l mu J r z * (z 3 : ℝ) ^ 3) - a₄ * (E l mu J r z * ∑ i, c i * (z i : ℝ)) - a₅ * (E l mu J r z * ∑ i, (z i : ℝ) ^ 2)
        + a₆ * (E l mu J r z * (∑ i, c i * (z i : ℝ)) ^ 2) - a₇ * (E l mu J r z * ((z 3 : ℝ) * ∑ i, c i * (z i : ℝ))) := fun z => by ring
  rw [sum_congr rfl fun z _ => e z, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib]
  rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, o1, o3, mo_one hl, av_lin hl, av_sq hl, av_two hl]
  unfold ph mo
  ring

/-- One step of the exit walk applied to the supersolution. -/
lemma pc_step {q : ℝ} (q1 : 1 < q) (q2 : q < 2) {L : ℕ} (hL : 0 < L) {x : Z4} (hx : 1 ≤ x 3) {r : ℕ} (hr : 0 < r) (rx : (r : ℤ) ≤ x 3) (k1 : min ((r : ℝ) / L) (r / x 3) ≤ 1 / 32) :
    ∑ z ∈ zb r, E l mu J r z * pc q (fun i => ((z + x) i : ℝ) / L) ≤ pc q (fun i => (x i : ℝ) / L) *
      ((1 + 16000 * min ((r : ℝ) / L) (r / x 3) * ((r : ℝ) / x 3) ^ 2) * ph l mu J r - (q - 1) * (2 - q) / 8 * (mo l mu J r / (x 3 : ℝ) ^ 2)) := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h0 : (0 : ℝ) < x 3 := by exact_mod_cast (by omega : 0 < x 3)
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have rx' : (r : ℝ) ≤ x 3 := by exact_mod_cast rx
  set y : Fin 4 → ℝ := fun i => (x i : ℝ) / L with hy
  set D := 1 + ∑ i, y i ^ 2 with hD
  have S0 : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have D0 : 0 < D := by linarith
  have y3 : 0 < y 3 := div_pos h0 l0
  have ek : (r : ℝ) / L / y 3 = r / x 3 := by simp only [hy]; field_simp
  set κ := min ((r : ℝ) / L) (r / x 3) with hκ
  set u := (r : ℝ) / x 3 with hu
  have pcx := pc_pos (q := q) y3
  set c : Fin 4 → ℝ := fun i => 2 * y i / (L * D) with hc
  -- the pointwise bound
  have pt : ∀ z ∈ zb r, pc q (fun i => ((z + x) i : ℝ) / L) ≤ pc q y * ((1 + 16000 * κ * u ^ 2) + (q - 1) / x 3 * z 3 - (q - 1) * (1 - (q - 1)) / 2 / (x 3 : ℝ) ^ 2 * (z 3 : ℝ) ^ 2
      + (q - 1) * (1 - (q - 1)) * (2 - (q - 1)) / 6 / (x 3 : ℝ) ^ 3 * (z 3 : ℝ) ^ 3 - q * ∑ i, c i * (z i : ℝ) - q / ((L : ℝ) ^ 2 * D) * ∑ i, (z i : ℝ) ^ 2 + q * (q + 1) / 2 * (∑ i, c i * (z i : ℝ)) ^ 2
      - (q - 1) * q / x 3 * ((z 3 : ℝ) * ∑ i, c i * (z i : ℝ))) := fun z hz => by
    have zr : ∀ i, |(z i : ℝ)| ≤ r := fun i => by
      have h : ((z i).natAbs : ℝ) ≤ r := by exact_mod_cast (le_nrm z i).trans (mem_zb.1 hz)
      rwa [Nat.cast_natAbs, Int.cast_abs] at h
    set d : Fin 4 → ℝ := fun i => (z i : ℝ) / L with hd
    have dr : ∀ i, |d i| ≤ (r : ℝ) / L := fun i => by
      simp only [hd]; rw [abs_div, abs_of_pos l0]; exact div_le_div_of_nonneg_right (zr i) l0.le
    have t3 : d 3 / y 3 = (z 3 : ℝ) / x 3 := by simp only [hd, hy]; field_simp
    have tu : |d 3 / y 3| ≤ u := by rw [t3, abs_div, abs_of_pos h0]; exact div_le_div_of_nonneg_right (zr 3) h0.le
    have u1 : u ≤ 1 := (div_le_one h0).2 rx'
    obtain ⟨i1, i2⟩ := incr y3 (div_nonneg r0.le l0.le) dr
    rw [ek] at i1 i2
    have ee : (fun i => ((z + x) i : ℝ) / L) = d + y := by ext i; simp only [hd, hy, Pi.add_apply]; push_cast; ring
    rw [ee, pc_ratio q1 y3 ((abs_le.1 (tu.trans u1)).1)]
    refine mul_le_mul_of_nonneg_left ?_ pcx.le
    refine (pq_up (q := q) (p := q - 1) (by ring) (by linarith) (by linarith) tu u1 i1 (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) D0.le) i2 (le_min (by positivity) (by positivity)) (min_le_right _ _) k1).trans (le_of_eq ?_)
    have e1 : (∑ i, 2 * y i * d i) / (1 + ∑ i, y i ^ 2) = ∑ i, c i * (z i : ℝ) := by
      rw [sum_div]; refine sum_congr rfl fun i _ => ?_
      simp only [hd, hc]; rw [← hD]; field_simp
    have e2 : (∑ i, d i ^ 2) / (1 + ∑ i, y i ^ 2) = 1 / ((L : ℝ) ^ 2 * D) * ∑ i, (z i : ℝ) ^ 2 := by
      rw [sum_div, mul_sum]; refine sum_congr rfl fun i _ => ?_
      simp only [hd]; rw [← hD]; field_simp
    rw [e1, e2, t3]
    field_simp
    ring
  refine (sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (pt z hz) (E_nn hl r z)).trans ?_
  have f : ∀ z P, E l mu J r z * (pc q y * P) = pc q y * (E l mu J r z * P) := fun z P => mul_left_comm _ _ _
  simp only [f]
  rw [← mul_sum, av_poly hl]
  refine mul_le_mul_of_nonneg_left ?_ pcx.le
  have m0 : 0 ≤ mo l mu J r := sum_nonneg fun z _ => mul_nonneg (E_nn hl r z) (sum_nonneg fun _ _ => sq_nonneg _)
  have c2 : ∑ i, c i ^ 2 = 4 * (∑ i, y i ^ 2) / ((L : ℝ) ^ 2 * D ^ 2) := by
    rw [mul_sum, sum_div]; refine sum_congr rfl fun i _ => ?_
    simp only [hc]; field_simp; ring
  have c3 : c 3 = 2 * (x 3 : ℝ) / ((L : ℝ) ^ 2 * D) := by simp only [hc, hy]; field_simp
  rw [c2, c3]
  have q0 : 0 < q := by linarith
  have key : q * (q + 1) / 2 * (4 * (∑ i, y i ^ 2) / ((L : ℝ) ^ 2 * D ^ 2) * (mo l mu J r / 4)) ≤ q / ((L : ℝ) ^ 2 * D) * mo l mu J r + (q - 1) * q / x 3 * (2 * (x 3 : ℝ) / ((L : ℝ) ^ 2 * D) * (mo l mu J r / 4)) := by
    have a : q * (q + 1) / 2 * (4 * (∑ i, y i ^ 2) / ((L : ℝ) ^ 2 * D ^ 2) * (mo l mu J r / 4)) = q * (q + 1) / 2 * (mo l mu J r / ((L : ℝ) ^ 2 * D)) * ((∑ i, y i ^ 2) / D) := by field_simp
    have b : q / ((L : ℝ) ^ 2 * D) * mo l mu J r + (q - 1) * q / x 3 * (2 * (x 3 : ℝ) / ((L : ℝ) ^ 2 * D) * (mo l mu J r / 4)) = q * (q + 1) / 2 * (mo l mu J r / ((L : ℝ) ^ 2 * D)) * 1 := by field_simp; ring
    rw [a, b]
    exact mul_le_mul_of_nonneg_left ((div_le_one D0).2 (by linarith)) (by positivity)
  have g : (q - 1) * (1 - (q - 1)) / 2 / (x 3 : ℝ) ^ 2 * (mo l mu J r / 4) = (q - 1) * (2 - q) / 8 * (mo l mu J r / (x 3 : ℝ) ^ 2) := by ring
  rw [g]
  linarith

/-- The source in the first cube. -/
lemma src_le {q : ℝ} (q1 : 1 < q) (q2 : q < 2) {L : ℕ} (hL : 0 < L) {x v : Z4} (hx : 1 ≤ x 3) {r : ℕ} (rx : 32 * ((r : ℤ) - 1) ≤ x 3) (k1 : (min ((r : ℝ) / L) (r / x 3)) ≤ 1 / 32) (hv : v ∈ cu x r) :
    Fc q (fun i => (v i : ℝ) / L) ≤ 32 * (L : ℝ) ^ 2 / (x 3 : ℝ) ^ 2 * pc q (fun i => (x i : ℝ) / L) := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h0 : (0 : ℝ) < x 3 := by exact_mod_cast (by omega : 0 < x 3)
  set y : Fin 4 → ℝ := fun i => (x i : ℝ) / L with hy
  set d : Fin 4 → ℝ := fun i => ((v - x) i : ℝ) / L with hd
  have y3 : 0 < y 3 := div_pos h0 l0
  have n := mem_cu.1 hv
  have n3 := (le_nrm (v - x) 3).trans_lt n
  have half : (x 3 : ℝ) ≤ 2 * v 3 := by
    have : x 3 ≤ 2 * v 3 := by rw [Pi.sub_apply] at n3; omega
    exact_mod_cast this
  have v0 : (0 : ℝ) < v 3 := by linarith
  have up : (v 3 : ℝ) ≤ 2 * x 3 := by
    have : v 3 ≤ 2 * x 3 := by rw [Pi.sub_apply] at n3; omega
    exact_mod_cast this
  have ek : (r : ℝ) / L / y 3 = r / x 3 := by simp only [hy]; field_simp
  have dr : ∀ i, |d i| ≤ (r : ℝ) / L := fun i => by
    have h : (((v - x) i).natAbs : ℝ) ≤ r := by exact_mod_cast (le_nrm (v - x) i).trans n.le
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    simp only [hd]; rw [abs_div, abs_of_pos l0]; exact div_le_div_of_nonneg_right h l0.le
  have t3 : 1 + d 3 / y 3 = (v 3 : ℝ) / x 3 := by simp only [hd, hy, Pi.sub_apply]; push_cast; field_simp; ring
  obtain ⟨i1, -⟩ := incr y3 (div_nonneg (Nat.cast_nonneg r) l0.le) dr
  rw [ek] at i1
  have ee : (fun i => (v i : ℝ) / L) = d + y := by ext i; simp only [hd, hy, Pi.add_apply, Pi.sub_apply]; push_cast; ring
  have tm : -1 ≤ d 3 / y 3 := by have : 0 < (v 3 : ℝ) / x 3 := by positivity
                                 linarith
  rw [Fc_eq, ee, pc_ratio q1 y3 tm]
  set s1 := (∑ i, 2 * y i * d i) / (1 + ∑ i, y i ^ 2)
  set s2 := (∑ i, d i ^ 2) / (1 + ∑ i, y i ^ 2)
  have s20 : 0 ≤ s2 := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (add_nonneg zero_le_one (sum_nonneg fun _ _ => sq_nonneg _))
  have b : 1 / 2 ≤ 1 + (s1 + s2) := by have := (abs_le.1 i1).1; linarith
  have w1 : (1 + d 3 / y 3) ^ (q - 1) ≤ 2 := by
    rw [t3]
    have a : (v 3 : ℝ) / x 3 ≤ 2 := (div_le_iff₀ h0).2 up
    calc _ ≤ (2 : ℝ) ^ (q - 1) := Real.rpow_le_rpow (by positivity) a (by linarith)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have w2 : (1 + (s1 + s2)) ^ (-q) ≤ 4 := by
    calc _ ≤ (1 / 2 : ℝ) ^ (-q) := Real.rpow_le_rpow_of_nonpos (by norm_num) b (by linarith)
      _ ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = 4 := by rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have p0 := (pc_pos (q := q) y3).le
  have e3 : (((v 3 : ℝ) / L) ^ 2)⁻¹ ≤ 4 * (L : ℝ) ^ 2 / (x 3 : ℝ) ^ 2 := by
    have : (((v 3 : ℝ) / L) ^ 2)⁻¹ = (L : ℝ) ^ 2 / (v 3 : ℝ) ^ 2 := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ h0.le half 2
    nlinarith [sq_nonneg (L : ℝ)]
  have w3 : (1 + d 3 / y 3) ^ (q - 1) * (1 + (s1 + s2)) ^ (-q) ≤ 2 * 4 := mul_le_mul w1 w2 (rpow_nonneg (by linarith) _) zero_le_two
  calc _ ≤ 4 * (L : ℝ) ^ 2 / (x 3 : ℝ) ^ 2 * (pc q y * (2 * 4)) := mul_le_mul e3 (mul_le_mul_of_nonneg_left w3 p0) (mul_nonneg p0 (mul_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg (by linarith) _))) (by positivity)
    _ = _ := by ring

/-- **The row bound below a height.** -/
theorem row_slab {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {q : ℝ} (q1 : 1 < q) (q2 : q < 2) {θ : ℝ} (hθ : θ = (q - 1) * (2 - q) / 512000) {L H : ℕ} (Lθ : 1 ≤ θ * L) {V : Finset Z4} (hV : ∀ x ∈ V, 1 ≤ x 3 ∧ x 3 ≤ H)
    (P : ∀ r : ℕ, 0 < r → r ≤ H → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + (q - 1) * (2 - q) / 256 * θ ^ 2) :
    ∀ x ∈ V, ∑ v ∈ V, gg l mu J V x v * Fc q (fun i => (v i : ℝ) / L) ≤ 1024 * C / ((q - 1) * (2 - q)) * (L : ℝ) ^ 2 * pc q (fun i => (x i : ℝ) / L) := by
  have C1 := I.one
  set g := (q - 1) * (2 - q) with hg
  have g0 : 0 < g := mul_pos (by linarith) (by linarith)
  have g1 : g ≤ 1 / 4 := by rw [hg]; nlinarith [sq_nonneg (q - 3 / 2)]
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : θ ≤ 1 / 32 := by rw [hθ]; linarith
  have hL : 0 < L := by rcases Nat.eq_zero_or_pos L with h | h
                        · subst h; norm_num at Lθ
                        · exact h
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  set R : Z4 → ℕ := fun x => max 1 ⌊θ * x 3⌋₊ with hR
  have R0 : ∀ x, 0 < R x := fun x => lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : ∀ x ∈ V, (1 : ℝ) ≤ x 3 := fun x hx => by exact_mod_cast (hV x hx).1
  have Rcase : ∀ x ∈ V, R x = 1 ∨ (R x : ℝ) ≤ θ * x 3 := fun x hx => by
    rcases max_choice 1 ⌊θ * x 3⌋₊ with h | h
    · exact Or.inl h
    · right; simp only [hR]; rw [h]; exact Nat.floor_le (mul_nonneg θ0.le (by linarith [h1 x hx]))
  have Rup : ∀ x ∈ V, (R x : ℤ) ≤ x 3 ∧ 32 * ((R x : ℤ) - 1) ≤ x 3 := fun x hx => by
    rcases Rcase x hx with h | h
    · rw [h]; have := (hV x hx).1; constructor <;> push_cast <;> omega
    · have a : (32 * R x : ℝ) ≤ x 3 := by nlinarith [h1 x hx]
      have : (32 * R x : ℤ) ≤ x 3 := by exact_mod_cast a
      omega
  have Rlow : ∀ x ∈ V, θ * x 3 ≤ 2 * R x := fun x hx => by
    have a : (1 : ℝ) ≤ R x := by exact_mod_cast R0 x
    have b : θ * x 3 < ⌊θ * x 3⌋₊ + 1 := Nat.lt_floor_add_one _
    have c : ((⌊θ * x 3⌋₊ : ℕ) : ℝ) ≤ R x := by exact_mod_cast le_max_right _ _
    linarith
  have kθ : ∀ x ∈ V, min ((R x : ℝ) / L) (R x / x 3) ≤ θ := fun x hx => by
    rcases Rcase x hx with h | h
    · refine (min_le_left _ _).trans ?_
      rw [h, div_le_iff₀ l0]; push_cast; exact Lθ
    · exact (min_le_right _ _).trans ((div_le_iff₀ (by linarith [h1 x hx])).2 h)
  have pp : ∀ x ∈ V, 0 < pc q (fun i => (x i : ℝ) / L) := fun x hx => pc_pos (div_pos (by linarith [h1 x hx]) l0)
  set A := 1024 * C / g * (L : ℝ) ^ 2 with hA
  have A0 : 0 < A := by positivity
  refine maxp (l := l) (mu := mu) (J := J) hl (a := fun x => 32 * C * (L : ℝ) ^ 2 * ((R x : ℝ) / x 3) ^ 2 * pc q (fun i => (x i : ℝ) / L)) (R := R) (fun x hx => mul_pos A0 (pp x hx))
    (fun x hx => mul_nonneg (by positivity) (pp x hx).le) (fun x hx z hz m => ?_) (fun x hx => ?_) fun x hx => ?_
  · have t : (0 : ℝ) ≤ ((z + x) 3 : ℤ) := by
      have a := (le_nrm z 3).trans hz.le
      have b := (Rup x hx).1
      have : 0 ≤ (z + x) 3 := by rw [Pi.add_apply]; omega
      exact_mod_cast this
    have o : 0 ≤ pc q (fun i => ((z + x) i : ℝ) / L) := by
      rw [pc_eq q1 (div_nonneg t l0.le)]
      exact mul_nonneg (rpow_nonneg zero_le_two _) (mul_nonneg (rpow_nonneg (div_nonneg t l0.le) _) (rpow_nonneg (add_nonneg zero_le_one (sum_nonneg fun _ _ => sq_nonneg _)) _))
    refine ⟨mul_nonneg A0.le o, ?_⟩
    rw [sum_eq_zero fun v _ => by rw [gg_out (Or.inl m), zero_mul]]
    exact mul_nonneg A0.le o
  · refine (sum_step hl J0 hx (R0 x) fun v hv => (_root_.FlatTriviality.Fc_pos (div_pos (by linarith [h1 v hv]) l0)).le).trans (add_le_add_left ?_ _)
    have := first_le hl I (V := V) (R0 x) x (F := fun v => Fc q (fun i => (v i : ℝ) / L)) (M := 32 * (L : ℝ) ^ 2 / (x 3 : ℝ) ^ 2 * pc q (fun i => (x i : ℝ) / L)) (mul_nonneg (by positivity) (pp x hx).le)
      fun v _ hv => src_le hl q1 q2 hL (hV x hx).1 (Rup x hx).2 ((kθ x hx).trans θ1) hv
    refine this.trans (le_of_eq ?_)
    rw [div_pow]; ring
  · have hh := h1 x hx
    have h0 : (0 : ℝ) < x 3 := by linarith
    have S := pc_step (mu := mu) (J := J) hl q1 q2 hL (hV x hx).1 (R0 x) (Rup x hx).1 ((kθ x hx).trans θ1)
    obtain ⟨p1, p2⟩ := P (R x) (R0 x) (by have := (Rup x hx).1; have := (hV x hx).2; omega)
    have k := kθ x hx
    have k0 : 0 ≤ min ((R x : ℝ) / L) (R x / x 3) := le_min (by positivity) (by positivity)
    set κ := min ((R x : ℝ) / L) (R x / x 3)
    set u := (R x : ℝ) / x 3 with hu
    set W := pc q (fun i => (x i : ℝ) / L)
    have W0 : 0 < W := pp x hx
    have u2 : θ / 2 ≤ u := by rw [hu, le_div_iff₀ h0]; linarith [Rlow x hx]
    have u2' : θ ^ 2 / 4 ≤ u ^ 2 := by have := pow_le_pow_left₀ (by positivity) u2 2; linarith
    have mm : u ^ 2 ≤ mo l mu J (R x) / (x 3 : ℝ) ^ 2 := by
      rw [hu, div_pow]
      refine div_le_div_of_nonneg_right ((le_mul_of_one_le_right (sq_nonneg _) p1).trans (mo_ge hl _)) (sq_nonneg _)
    have ph2 : ph l mu J (R x) ≤ 2 := by
      have : g / 256 * θ ^ 2 ≤ 1 := by nlinarith
      linarith
    have b1 : 16000 * κ * u ^ 2 * ph l mu J (R x) ≤ g / 16 * u ^ 2 := by
      calc _ ≤ 16000 * θ * u ^ 2 * 2 := by gcongr
        _ = _ := by rw [hθ]; ring
    have b2 : g / 8 * u ^ 2 ≤ g / 8 * (mo l mu J (R x) / (x 3 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left mm (by positivity)
    have b3 : g / 256 * θ ^ 2 ≤ g / 64 * u ^ 2 := by have := mul_le_mul_of_nonneg_left u2' (by positivity : 0 ≤ g / 64); linarith
    have tot : (1 + 16000 * κ * u ^ 2) * ph l mu J (R x) - g / 8 * (mo l mu J (R x) / (x 3 : ℝ) ^ 2) ≤ 1 - g * (3 / 64) * u ^ 2 := by linarith
    have S' := S.trans (mul_le_mul_of_nonneg_left tot W0.le)
    have e : ∑ z ∈ zb (R x), E l mu J (R x) z * (A * pc q (fun i => ((z + x) i : ℝ) / L)) = A * ∑ z ∈ zb (R x), E l mu J (R x) z * pc q (fun i => ((z + x) i : ℝ) / L) := by
      rw [mul_sum]; exact sum_congr rfl fun z _ => mul_left_comm _ _ _
    rw [e]
    have T := mul_le_mul_of_nonneg_left S' A0.le
    have u0 : 0 < u ^ 2 := lt_of_lt_of_le (by positivity) u2'
    have f : A * (W * (g * (3 / 64) * u ^ 2)) = 48 * C * (L : ℝ) ^ 2 * u ^ 2 * W := by rw [hA]; field_simp; ring
    have pos : 0 < C * (L : ℝ) ^ 2 * u ^ 2 * W := by positivity
    have : A * (W * (1 - g * (3 / 64) * u ^ 2)) = A * W - 48 * C * (L : ℝ) ^ 2 * u ^ 2 * W := by rw [← f]; ring
    rw [this] at T
    linarith

end

end DSTriviality.Exit
