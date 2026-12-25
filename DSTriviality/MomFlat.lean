module

public import DSTriviality.MomPt

/-!
# The critical two-point function for `(l/J_c²) log^{3/2}(1 + H) → 0`, at all distances up to `H`

`flat_pt3`: the statement of `flat_pt` with `(l/J_c²)² log³(1 + H)` in place of `(l/J_c²) log²(1 + H)`.  By compactness from `pt3`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Mom

open Src _root_.FlatTriviality
open Flat hiding ph
open GS hiding bl
open Exit hiding gg
open Current (Z4 zb mem_zb nrm nrm_zero nrm_pos le_nrm)

theorem flat_pt3 {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {η : ℝ} (η0 : 0 < η) : ∃ r₀ κ0 : ℝ, 0 < r₀ ∧ 0 < κ0 ∧ ∀ {l mu H : ℝ}, 0 < l →
    (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + H)) ^ 3 ≤ κ0 →
      ∀ v : Z4, r₀ ≤ nrm v → nrm v ≤ H → |4 * Real.pi ^ 2 * (g0 l mu (Jc (nphi l mu)) v * sq2 v) - 1| ≤ η := by
  by_contra hc
  push Not at hc
  have hn := fun n : ℕ => hc ((n : ℝ) + 1) (1 / ((n : ℝ) + 1)) (by positivity) (by positivity)
  choose l mu H hl hκ v hv hvH hbad using hn
  set L : ℕ → ℕ := fun n => nrm (v n) with hLd
  have L1 : ∀ n, 1 ≤ L n := fun n => by
    have : (1 : ℝ) ≤ L n := by have := hv n; have := Nat.cast_nonneg (α := ℝ) n; simp only [hLd]; linarith
    exact_mod_cast this
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n => by
    have : (n : ℝ) ≤ L n := by have := hv n; simp only [hLd]; linarith
    exact_mod_cast this) tendsto_id
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  set e : ℕ → ℝ := fun n => l n / (Jc (nphi (l n) (mu n)) : ℝ) ^ 2 with he
  have e0 : ∀ n, 0 ≤ e n := fun n => by have := hl n; positivity
  have lg1 : ∀ n, 1 ≤ 1 + Real.log (1 + (L n : ℝ)) := fun n => by have := Real.log_nonneg (show 1 ≤ 1 + (L n : ℝ) by linarith [L0 n]); linarith
  have h0 : Tendsto (fun n => e n ^ 2 * (1 + Real.log (1 + (L n : ℝ))) ^ 3) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith [lg1 n]) 3)) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [lg1 n]) ?_ 3) (sq_nonneg _)) (hκ n)
    have := Real.log_le_log (by linarith [L0 n]) (show 1 + (L n : ℝ) ≤ 1 + H n by linarith [hvH n])
    linarith
  have e1 : Tendsto e atTop (𝓝 0) := by
    have sq : Tendsto (fun n => e n ^ 2) atTop (𝓝 0) := squeeze_zero (fun n => sq_nonneg _) (fun n => le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (lg1 n))) h0
    have := (Real.continuous_sqrt.tendsto 0).comp sq
    rw [Real.sqrt_zero] at this
    exact this.congr fun n => Real.sqrt_sq (e0 n)
  -- a limit direction
  have mem : ∀ n, (fun j => (v n j : ℝ) / L n) ∈ Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1 := fun n j _ => by
    have : |(v n j : ℝ)| ≤ L n := by have := le_nrm (v n) j; rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this
    have := abs_le.1 this
    exact ⟨by rw [le_div_iff₀ (L0 n)]; linarith, by rw [div_le_iff₀ (L0 n)]; linarith⟩
  obtain ⟨u, -, φ, φm, hφ⟩ := (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).tendsto_subseq mem
  have hu := tendsto_pi_nhds.1 hφ
  have sqL : ∀ n, 1 ≤ sq2 (v n) / (L n : ℝ) ^ 2 := fun n => by
    rw [le_div_iff₀ (by have := L0 n; positivity), one_mul]; exact sq2_low (v n)
  have sqt : Tendsto (fun n => sq2 (v (φ n)) / (L (φ n) : ℝ) ^ 2) atTop (𝓝 (∑ j, u j ^ 2)) := by
    refine (tendsto_finsetSum _ fun j _ => (hu j).pow 2).congr fun n => ?_
    unfold sq2
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by simp only [Function.comp]; rw [div_pow]
  have u1 : 1 ≤ ∑ j, u j ^ 2 := ge_of_tendsto' sqt fun n => sqL _
  have u0 : u ≠ 0 := by rintro rfl; norm_num at u1
  -- conditions that hold from some place on
  have ev : ∀ᶠ n in atTop, 2 ^ 49 * C ^ 4 * e n * (1 + Real.log 2) ≤ 1 ∧ 4 * C < (1 + Real.log (1 + L n)) * (L n : ℝ) ^ 2 := by
    have a := ((e1.const_mul (2 ^ 49 * C ^ 4)).mul_const (1 + Real.log 2)).eventually_le_const (show 2 ^ 49 * C ^ 4 * 0 * (1 + Real.log 2) < 1 by norm_num)
    have b := (tendsto_natCast_atTop_atTop.comp hL : Tendsto (fun n => (L n : ℝ)) atTop atTop).eventually_gt_atTop (4 * C)
    filter_upwards [a, b] with n h1 h2
    refine ⟨h1, lt_of_lt_of_le h2 ?_⟩
    have l1 : (1 : ℝ) ≤ L n := by exact_mod_cast L1 n
    have := lg1 n
    calc (L n : ℝ) ≤ 1 * (L n : ℝ) ^ 2 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  have ψt : Tendsto (fun n => φ (n + N)) atTop atTop := φm.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have big : ∀ n, N ≤ φ (n + N) := fun n => (Nat.le_add_left _ _).trans (φm.id_le _)
  have T := pt3 (l := fun n => l (φ (n + N))) (mu := fun n => mu (φ (n + N))) (L := fun n => L (φ (n + N))) (x := fun n => v (φ (n + N))) (fun n => hl _) (fun n => I (hl _) _) (fun n => L1 _) (hL.comp ψt)
    (fun n => (hN _ (big n)).1) (fun n => (hN _ (big n)).2) (h0.comp ψt) u0 (fun j => (hu j).comp (tendsto_add_atTop_nat N))
  have P := (T.mul (sqt.comp (tendsto_add_atTop_nat N))).const_mul (4 * Real.pi ^ 2)
  have val : 4 * Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2) * ∑ j, u j ^ 2) = 1 := by have := Real.pi_ne_zero; have : (∑ j, u j ^ 2) ≠ 0 := by linarith
                                                                                               field_simp
  rw [val] at P
  have Q := (P.sub_const 1).abs
  rw [sub_self, abs_zero] at Q
  obtain ⟨n, hn⟩ := (Q.eventually_lt_const η0).exists
  refine absurd hn (not_lt.2 ((hbad (φ (n + N))).le.trans (le_of_eq ?_)))
  have := (L0 (φ (n + N))).ne'
  congr 2
  simp only [Function.comp]
  field_simp

end DSTriviality.Mom
