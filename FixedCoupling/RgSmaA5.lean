import FixedCoupling.RgSmaA4
import FixedCoupling.RgSmaA3

/-!
# Package P1, part 5: the matrices `C = C₁ + W`, `𝔨`, `𝔇` on the torus of side `M`: positivity, convolution form, range
-/
open Finset MeasureTheory Filter Topology Matrix Polynomial
namespace Rg

/-- Schur complement. -/
theorem sma_schur {V : Type*} [Fintype V] [DecidableEq V] {C C1 W : Matrix V V ℝ} (hC : C.PosDef) (h1 : C1.PosSemidef) (hW : W.PosSemidef) (e : C = C1 + W) :
    (C1 - C1 * C⁻¹ * C1).PosSemidef := by
  have s1 : C1ᵀ = C1 := by simpa [IsHermitian] using h1.isHermitian
  have sC : Cᵀ = C := by simpa [IsHermitian] using hC.isHermitian
  have uC : IsUnit C.det := hC.det_pos.ne'.isUnit
  have sI : (C⁻¹)ᵀ = C⁻¹ := by rw [transpose_nonsing_inv, sC]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_mul, s1, sI, mul_assoc]
  · set y := C⁻¹ *ᵥ (C1 *ᵥ x) with hy
    have a := h1.dotProduct_mulVec_nonneg (x - y)
    have b := hW.dotProduct_mulVec_nonneg y
    simp only [star_trivial] at a b ⊢
    have c : C *ᵥ y = C1 *ᵥ x := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ uC, one_mulVec]
    have sy : y ⬝ᵥ C1 *ᵥ x = x ⬝ᵥ C1 *ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, s1, dotProduct_comm]
    have d : y ⬝ᵥ C1 *ᵥ y + y ⬝ᵥ W *ᵥ y = y ⬝ᵥ C1 *ᵥ x := by rw [← dotProduct_add, ← add_mulVec, ← e, c]
    have f : x ⬝ᵥ (C1 - C1 * C⁻¹ * C1) *ᵥ x = x ⬝ᵥ C1 *ᵥ x - x ⬝ᵥ C1 *ᵥ y := by
      rw [sub_mulVec, dotProduct_sub, hy, mulVec_mulVec, mulVec_mulVec, mul_assoc]
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at a
    rw [f]; linarith

section
variable (Nc M : ℕ) [NeZero M] (m2 T : ℝ)
/-- The kernel of `C₁`, and `W`. -/
noncomputable def sma_g : (Fin 4 → ZMod M) → ℝ := crB_G (st_cuth Nc) (cov_f0 Nc) M m2 T
noncomputable def sma_C1 : Matrix (Fin 4 → ZMod M) (Fin 4 → ZMod M) ℝ := Matrix.of fun x y => sma_g Nc M m2 T (y - x)
noncomputable def sma_W : Matrix (Fin 4 → ZMod M) (Fin 4 → ZMod M) ℝ := fun x y => cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit M) 0 m2 0 T (y - x)
end

variable {Nc M : ℕ} [NeZero M] {m2 T : ℝ}

lemma sma_C (hm : 0 < m2) : (cov_C M 0 m2).PosDef ∧ (cov_C M 0 m2)⁻¹ = cov_lam (cov_unit M) 1 m2 := by
  have d : cov_C M 0 m2 = (cov_lam (cov_unit M) 1 m2)⁻¹ := by rw [cov_C, cov_lam, one_smul, add_zero, one_smul]
  have p := cov_lam_pos (cov_unit M) one_pos hm
  exact ⟨by rw [d]; exact p.inv, by rw [d, nonsing_inv_nonsing_inv _ p.det_pos.ne'.isUnit]⟩

lemma sma_add (hN : 2 ≤ Nc) (hm : 0 < m2) (hm1 : m2 ≤ 1) (hT : 0 ≤ T) : cov_C M 0 m2 = sma_C1 Nc M m2 T + sma_W Nc M m2 T := by
  have d : cov_C M 0 m2 = (cov_lam (cov_unit M) 1 m2)⁻¹ := by rw [cov_C, cov_lam, one_smul, add_zero, one_smul]
  ext x y
  rw [d, crB_G_eq (cov_cut_f0 hN) hN (cov_f0_zero Nc) hm hm1 hT x y, add_comm]
  rfl

lemma sma_W_psd (hN : 2 ≤ Nc) (hm : 0 < m2) (hm1 : m2 ≤ 1) : (sma_W Nc M m2 T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext x y
    simp only [Matrix.conjTranspose_apply, sma_W, star_trivial]
    rw [← cov_Gam_neg, neg_sub]
  · refine (cov_Gam_psd (cov_cut_f0 hN) hN (cov_f0_zero Nc) M (aD := 0) (by norm_num) hm.le hm1 le_rfl (T2 := T) w).trans (le_of_eq ?_)
    simp only [dotProduct, Matrix.mulVec, star_trivial, sma_W, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma sma_kk_eq (hm : 0 < m2) (x y : Fin 4 → ZMod M) : (sma_C1 Nc M m2 T * (cov_C M 0 m2)⁻¹) x y = sma_kg m2 (sma_g Nc M m2 T) (y - x) := by
  rw [(sma_C hm).2]
  have s : (cov_lam (cov_unit M) 1 m2)ᵀ = cov_lam (cov_unit M) 1 m2 := by simpa [IsHermitian] using (cov_lam_pos (cov_unit M) one_pos hm).1
  have e : (sma_C1 Nc M m2 T * cov_lam (cov_unit M) 1 m2) x y = (cov_lam (cov_unit M) 1 m2 *ᵥ fun z => sma_g Nc M m2 T (z - x)) y := by
    rw [Matrix.mul_apply, mulVec, dotProduct]
    refine sum_congr rfl fun z _ => ?_
    rw [show cov_lam (cov_unit M) 1 m2 z y = cov_lam (cov_unit M) 1 m2 y z from congrFun (congrFun s y) z, mul_comm]; rfl
  rw [e, cov_lam, one_smul, add_mulVec, Pi.add_apply, cov_lap_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, sma_kg]
  simp only [add_sub_right_comm, sub_right_comm]

lemma sma_DD_eq (hm : 0 < m2) (x y : Fin 4 → ZMod M) : (sma_C1 Nc M m2 T - sma_C1 Nc M m2 T * (cov_C M 0 m2)⁻¹ * sma_C1 Nc M m2 T) x y = sma_dg m2 (sma_g Nc M m2 T) (y - x) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, sma_dg]
  congr 1
  refine (Equiv.sum_comp (Equiv.addRight x) _).symm.trans (sum_congr rfl fun u _ => ?_)
  rw [sma_kk_eq hm]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, sma_C1, Matrix.of_apply]
  congr 2; abel

lemma sma_W_rng (hT : 0 ≤ T) {x y : Fin 4 → ZMod M} (h : sma_W Nc M m2 T x y ≠ 0) : (cov_len (y - x) : ℝ) ≤ T := by
  by_contra hc
  exact h (cov_Gam_range cov_len_ok 0 m2 le_rfl _ (not_le.1 hc).le)

lemma sma_kg_rng (hN : 2 ≤ Nc) (hm : 0 < m2) (hm1 : m2 ≤ 1) (hT : 0 ≤ T) {z : Fin 4 → ZMod M} (h : sma_kg m2 (sma_g Nc M m2 T) z ≠ 0) : (cov_len z : ℝ) ≤ T + 1 := by
  have L := cov_len_ok (n := M)
  have e : sma_kg m2 (sma_g Nc M m2 T) z = ((1 : Matrix (Fin 4 → ZMod M) (Fin 4 → ZMod M) ℝ) - sma_W Nc M m2 T * cov_lam (cov_unit M) 1 m2) 0 z := by
    have a := sma_kk_eq (Nc := Nc) (T := T) hm 0 z
    rw [sub_zero] at a
    rw [← a, ← (sma_C hm).2, ← mul_nonsing_inv _ (sma_C (M := M) hm).1.det_pos.ne'.isUnit, ← sub_mul]
    congr 2
    rw [sma_add hN hm hm1 hT, add_sub_cancel_right]
  rw [e, Matrix.sub_apply] at h
  by_cases hz : z = 0
  · rw [hz, L.zero]; push_cast; linarith
  rw [one_apply_ne (Ne.symm hz), zero_sub, neg_ne_zero, Matrix.mul_apply] at h
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := sma_W_rng hT (left_ne_zero_of_mul hu)
  have h2 := cov_lam_rng L 1 m2 u z (right_ne_zero_of_mul hu)
  simp only [L.symm u z] at h2
  rw [sub_zero] at h1
  have h3 := L.add u (z - u)
  rw [add_sub_cancel] at h3
  have h4 : (cov_len z : ℝ) ≤ cov_len u + cov_len (z - u) := by exact_mod_cast h3
  have h5 : (cov_len (z - u) : ℝ) ≤ 1 := by exact_mod_cast h2
  linarith

lemma sma_dg_rng (hN : 2 ≤ Nc) (hm : 0 < m2) (hm1 : m2 ≤ 1) (hT : 0 ≤ T) {z : Fin 4 → ZMod M} (h : sma_dg m2 (sma_g Nc M m2 T) z ≠ 0) : (cov_len z : ℝ) ≤ 2 * T + 1 := by
  have L := cov_len_ok (n := M)
  have e : sma_dg m2 (sma_g Nc M m2 T) z = ((sma_C1 Nc M m2 T * (cov_C M 0 m2)⁻¹) * sma_W Nc M m2 T) 0 z := by
    have a := sma_DD_eq (Nc := Nc) (T := T) hm 0 z
    rw [sub_zero] at a
    rw [← a]
    have b : sma_W Nc M m2 T = cov_C M 0 m2 - sma_C1 Nc M m2 T := by rw [sma_add hN hm hm1 hT, add_sub_cancel_left]
    rw [b, mul_sub, mul_assoc _ _ (cov_C M 0 m2), nonsing_inv_mul _ (sma_C (M := M) hm).1.det_pos.ne'.isUnit, mul_one]
  rw [e, Matrix.mul_apply] at h
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  have h0 := left_ne_zero_of_mul hu
  rw [sma_kk_eq hm, sub_zero] at h0
  have h1 := sma_kg_rng hN hm hm1 hT h0
  have h2 := sma_W_rng hT (right_ne_zero_of_mul hu)
  have h3 := L.add u (z - u)
  rw [add_sub_cancel] at h3
  have h4 : (cov_len z : ℝ) ≤ cov_len u + cov_len (z - u) := by exact_mod_cast h3
  linarith
end Rg
