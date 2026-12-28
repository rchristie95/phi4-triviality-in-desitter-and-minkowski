import FixedCoupling.RgCrS2
/-!
# Second-order map, part 3: the values of the functionals on the four blocks of `F_C[V_x; V_y]`
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSimpArgs false
namespace Rg
open sY_Idx
section three
variable {L N : ℕ} [NeZero L] {C : st_Cov L N} (hC : ∀ x y, C y x = C x y) (l m k h : crS_Lf L N)
include hC
theorem crS_v44 : ContDiff ℝ ∞ (st_FC C (crS_P4 l) (crS_P4 k)) ∧ st_flq 4 (st_FC C (crS_P4 l) (crS_P4 k)) = 72 * crS_c C l k ^ 2 * l 1 ^ 2 * k 1 ^ 2 ∧
    ∀ v w, stA_B (st_FC C (crS_P4 l) (crS_P4 k)) v w = 96 * crS_c C l k ^ 3 * (l v * k w + l w * k v) := by
  set c := crS_c C l k with hc
  have g1 : ContDiff ℝ ∞ (fun _ => 1 : st_Fn L N) := contDiff_const
  have g2 : ContDiff ℝ ∞ (fun φ => k φ * k φ : st_Fn L N) := k.contDiff.mul k.contDiff
  have g3 : ContDiff ℝ ∞ (fun φ => l φ * k φ * (k φ * k φ) : st_Fn L N) := (l.contDiff.mul k.contDiff).mul g2
  have g0 : ContDiff ℝ ∞ (fun _ => 24 * c ^ 4 : st_Fn L N) := contDiff_const
  have t1 := crS_T_sm l k g1
  have t2 := crS_T_sm l l g2
  have t3 := crS_T_sm l l g3
  have e : st_FC C (crS_P4 l) (crS_P4 k) = (96 * c ^ 3) • crS_T l k (fun _ => 1) + ((72 * c ^ 2) • crS_T l l (fun φ => k φ * k φ) +
      ((16 * c) • crS_T l l (fun φ => l φ * k φ * (k φ * k φ)) + fun _ => 24 * c ^ 4)) := by
    funext φ; rw [crS_F44 hC l k φ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, crS_T_ap]; ring
  have s1 := stA_sma (st_fl_smul_sm (16 * c) t3) g0
  have s2 := stA_sma (st_fl_smul_sm (72 * c ^ 2) t2) s1
  rw [e]
  refine ⟨stA_sma (st_fl_smul_sm _ t1) s2, ?_, fun v w => ?_⟩
  · rw [st_flq_lin 4 _ t1 s2, st_flq_lin 4 _ t2 s1, st_flq_lin 4 _ t3 g0, crS_q_const, crS_q_T l k g1 0 1 (fun t => by simp),
      crS_q_T l l g2 2 (k 1 * k 1) (fun t => by simp only [map_smul, Complex.real_smul]; ring),
      crS_q_T l l g3 4 (l 1 * k 1 * (k 1 * k 1)) (fun t => by simp only [map_smul, Complex.real_smul]; ring)]
    norm_num; ring
  · rw [crS_B_lin _ t1 s2, crS_B_lin _ t2 s1, crS_B_lin _ t3 g0, crS_B_const, crS_B_T l k g1, crS_B_T l l g2, crS_B_T l l g3]
    simp only [map_zero]; ring
theorem crS_v42 : ContDiff ℝ ∞ (st_FC C (crS_P4 l) (crS_P2 k h)) ∧
    st_flq 4 (st_FC C (crS_P4 l) (crS_P2 k h)) = 4 * l 1 ^ 3 * (crS_c C l k * h 1 + crS_c C l h * k 1) ∧
    ∀ v w, stA_B (st_FC C (crS_P4 l) (crS_P2 k h)) v w = 24 * crS_c C l k * crS_c C l h * (l v * l w) := by
  set c := crS_c C l k with hc
  set c' := crS_c C l h with hc'
  have g1 : ContDiff ℝ ∞ (fun _ => 1 : st_Fn L N) := contDiff_const
  have g2 : ContDiff ℝ ∞ (fun φ => l φ * h φ : st_Fn L N) := l.contDiff.mul h.contDiff
  have g3 : ContDiff ℝ ∞ (fun φ => l φ * k φ : st_Fn L N) := l.contDiff.mul k.contDiff
  have g0 : ContDiff ℝ ∞ (fun _ => 0 : st_Fn L N) := contDiff_const
  have t1 := crS_T_sm l l g1
  have t2 := crS_T_sm l l g2
  have t3 := crS_T_sm l l g3
  have e : st_FC C (crS_P4 l) (crS_P2 k h) = (12 * c * c') • crS_T l l (fun _ => 1) + ((4 * c) • crS_T l l (fun φ => l φ * h φ) +
      ((4 * c') • crS_T l l (fun φ => l φ * k φ) + fun _ => 0)) := by
    funext φ; rw [crS_F42 hC l k h φ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, crS_T_ap]; ring
  have s1 := stA_sma (st_fl_smul_sm (4 * c') t3) g0
  have s2 := stA_sma (st_fl_smul_sm (4 * c) t2) s1
  rw [e]
  refine ⟨stA_sma (st_fl_smul_sm _ t1) s2, ?_, fun v w => ?_⟩
  · rw [st_flq_lin 4 _ t1 s2, st_flq_lin 4 _ t2 s1, st_flq_lin 4 _ t3 g0, crS_q_const, crS_q_T l l g1 0 1 (fun t => by simp),
      crS_q_T l l g2 2 (l 1 * h 1) (fun t => by simp only [map_smul, Complex.real_smul]; ring),
      crS_q_T l l g3 2 (l 1 * k 1) (fun t => by simp only [map_smul, Complex.real_smul]; ring)]
    norm_num; ring
  · rw [crS_B_lin _ t1 s2, crS_B_lin _ t2 s1, crS_B_lin _ t3 g0, crS_B_const, crS_B_T l l g1, crS_B_T l l g2, crS_B_T l l g3]
    simp only [map_zero]; ring
theorem crS_v22 : ContDiff ℝ ∞ (st_FC C (crS_P2 l m) (crS_P2 k h)) ∧ st_flq 4 (st_FC C (crS_P2 l m) (crS_P2 k h)) = 0 ∧
    ∀ v w, stA_B (st_FC C (crS_P2 l m) (crS_P2 k h)) v w = crS_c C l k * (m v * h w + m w * h v) + crS_c C l h * (m v * k w + m w * k v) +
      crS_c C m k * (l v * h w + l w * h v) + crS_c C m h * (l v * k w + l w * k v) := by
  have g1 : ContDiff ℝ ∞ (fun _ => 1 : st_Fn L N) := contDiff_const
  set K := crS_c C l k * crS_c C m h + crS_c C l h * crS_c C m k with hK
  have g0 : ContDiff ℝ ∞ (fun _ => K : st_Fn L N) := contDiff_const
  have t1 := crS_T_sm m h g1
  have t2 := crS_T_sm m k g1
  have t3 := crS_T_sm l h g1
  have t4 := crS_T_sm l k g1
  have e : st_FC C (crS_P2 l m) (crS_P2 k h) = crS_c C l k • crS_T m h (fun _ => 1) + (crS_c C l h • crS_T m k (fun _ => 1) +
      (crS_c C m k • crS_T l h (fun _ => 1) + (crS_c C m h • crS_T l k (fun _ => 1) + fun _ => K))) := by
    funext φ; rw [crS_F22 hC l m k h φ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, crS_T_ap]; ring
  have s1 := stA_sma (st_fl_smul_sm (crS_c C m h) t4) g0
  have s2 := stA_sma (st_fl_smul_sm (crS_c C m k) t3) s1
  have s3 := stA_sma (st_fl_smul_sm (crS_c C l h) t2) s2
  have q := fun l m : crS_Lf L N => crS_q_T l m g1 0 1 (fun t => by simp)
  rw [e]
  refine ⟨stA_sma (st_fl_smul_sm _ t1) s3, ?_, fun v w => ?_⟩
  · rw [st_flq_lin 4 _ t1 s3, st_flq_lin 4 _ t2 s2, st_flq_lin 4 _ t3 s1, st_flq_lin 4 _ t4 g0, crS_q_const, q, q, q, q]; norm_num
  · rw [crS_B_lin _ t1 s3, crS_B_lin _ t2 s2, crS_B_lin _ t3 s1, crS_B_lin _ t4 g0, crS_B_const, crS_B_T _ _ g1, crS_B_T _ _ g1, crS_B_T _ _ g1, crS_B_T _ _ g1]
    ring
end three
end Rg
