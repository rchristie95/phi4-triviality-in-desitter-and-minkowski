import FixedCoupling.RgLsA5
import FixedCoupling.RgLnC3
import FixedCoupling.RgLsB13
import FixedCoupling.RgLsB18
/-!
Package S4b (second half), part 19: the wide noise covariance `lsA_Gam` satisfies `lsB_Gd` (`lsB_gd`); its diagonal; the bound of `c₁` (`lsB_c1`).
-/
open Finset MeasureTheory
open scoped NNReal
namespace Rg

structure lsB_Rg (L N J m : ℕ) (σ aD a : ℝ) : Prop where
  hL : 81 ≤ L
  hJ : 1 ≤ J
  hN : J + m + 2 ≤ N
  hσ : (L : ℝ)⁻¹ < σ
  hσ1 : σ ≤ 1
  hD : |aD| ≤ 1/2
  ha : 0 ≤ a
  ha1 : a ≤ 1

section
variable {L N J m : ℕ} [NeZero L] {σ aD a : ℝ} (H : lsB_Rg L N J m σ aD a)
include H
lemma lsB_Rg.T1 : cov_Tj L σ J = σ * (L : ℝ) ^ J / 2 ∧ (L : ℝ) ^ J / (2 * L) ≤ cov_Tj L σ J ∧ 1/2 ≤ cov_Tj L σ J := by
  have hL : (81 : ℝ) ≤ L := by exact_mod_cast H.hL
  have L0 : (0 : ℝ) < L := by linarith
  have h1 : 1 < σ * L := by have := H.hσ; rwa [inv_lt_iff_one_lt_mul₀ L0] at this
  have hr : (L : ℝ) ≤ (L : ℝ) ^ J := le_self_pow₀ (by linarith) (by have := H.hJ; omega)
  have e : cov_Tj L σ J = σ * (L : ℝ) ^ J / 2 := by rw [cov_Tj, ite_eq_right (by have := H.hJ; omega)]
  have h2 : (L : ℝ) ^ J / (2 * L) ≤ cov_Tj L σ J := by
    rw [e, div_le_iff₀ (by positivity)]
    have : (L : ℝ) ^ J * 1 ≤ (L : ℝ) ^ J * (σ * L) := by gcongr
    linarith
  refine ⟨e, h2, le_trans ?_ h2⟩
  rw [le_div_iff₀ (by positivity)]; linarith
lemma lsB_Rg.T2 : cov_Tj L σ (J + m) = σ * (L : ℝ) ^ (J + m) / 2 ∧ cov_Tj L σ (J + m) ≤ (L : ℝ) ^ (J + m) / 2 := by
  have e : cov_Tj L σ (J + m) = σ * (L : ℝ) ^ (J + m) / 2 := by rw [cov_Tj, ite_eq_right (by have := H.hJ; omega)]
  refine ⟨e, ?_⟩
  rw [e]; have := mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ (L : ℝ) ^ (J + m)) H.hσ1; linarith
lemma lsB_Rg.σ0 : 0 < σ := lt_trans (by have := H.hL; positivity) H.hσ
lemma lsB_Rg.n2 : 2 * (((4 : ℕ) : ℝ) + cov_Tj L σ (J + m)) < (L ^ N : ℕ) := by
  have hL : (81 : ℝ) ≤ L := by exact_mod_cast H.hL
  have h1 : (L : ℝ) ^ (J + m + 2) ≤ (L : ℝ) ^ N := pow_le_pow_right₀ (by linarith) H.hN
  have h2 : (L : ℝ) ≤ (L : ℝ) ^ (J + m) := le_self_pow₀ (by linarith) (by have := H.hJ; omega)
  have h3 : (L : ℝ) ^ (J + m + 2) = (L : ℝ) ^ (J + m) * (L * L) := by ring
  have h4 : (L : ℝ) ^ (J + m) * 2 ≤ (L : ℝ) ^ (J + m) * (L * L) := by gcongr; nlinarith
  have := H.T2.2
  push_cast; linarith

lemma lsB_lnW {u C1 : ℝ} (hu : 1 ≤ u) (hC1 : 1 ≤ C1) (hl : 1 + Real.log ((L : ℝ) ^ (J + m) / (L : ℝ) ^ J) ≤ C1 * u ^ 2) {e : ℕ} (he : 2 ≤ e) :
    ln_W (cov_Tj L σ J) (cov_Tj L σ (J + m)) e ≤ C1 * (2 * L) ^ e * lsB_lam u ((L : ℝ) ^ (J + m)) ((L : ℝ) ^ J) e := by
  have hL : (81 : ℝ) ≤ L := by exact_mod_cast H.hL
  have L0 : (0 : ℝ) < L := by linarith
  obtain ⟨e1, t1, t2⟩ := H.T1
  obtain ⟨e2, t3⟩ := H.T2
  have hσ := H.σ0
  set r := (L : ℝ) ^ J with hr
  set S := (L : ℝ) ^ (J + m) with hS
  have r0 : 0 < r := by positivity
  have S0 : 0 < S := by positivity
  have T20 : 0 ≤ cov_Tj L σ (J + m) := by rw [e2]; positivity
  have T2S : cov_Tj L σ (J + m) ≤ S := by linarith
  have a1 : 1 ≤ C1 * (2 * L) ^ e := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ (by linarith))
  have a2 : 1 ≤ C1 * (2 * L) ^ e * u ^ 2 := one_le_mul_of_one_le_of_one_le a1 (one_le_pow₀ hu)
  unfold ln_W lsB_lam
  rw [← mul_assoc]
  by_cases c1 : e ≤ 2
  · have : e = 2 := by omega
    subst this
    simp only [le_refl, ite_true, show (2:ℕ) ≤ 4 by norm_num]
    exact (pow_le_pow_left₀ T20 T2S 2).trans (le_mul_of_one_le_left (by positivity) a2)
  rw [ite_eq_right c1]
  by_cases c2 : e = 3
  · subst c2
    simp only [ite_true, show (3:ℕ) ≤ 4 by norm_num]
    refine T2S.trans ?_
    have := le_mul_of_one_le_left S0.le a2
    simpa using this
  rw [ite_eq_right c2]
  by_cases c3 : e = 4
  · subst c3
    simp only [le_refl, ite_true]
    have : cov_Tj L σ (J + m) / cov_Tj L σ J = S / r := by rw [e1, e2]; field_simp
    rw [this]
    refine hl.trans ?_
    have : (1:ℝ) ≤ (2 * L) ^ 4 := one_le_pow₀ (by linarith)
    have h5 : 0 ≤ C1 * u ^ 2 := by positivity
    calc C1 * u ^ 2 ≤ C1 * u ^ 2 * (2 * L) ^ 4 := le_mul_of_one_le_right h5 this
      _ = _ := by simp; ring
  rw [ite_eq_right c3, ite_eq_right (by omega)]
  have h6 : (cov_Tj L σ J ^ (e - 4))⁻¹ ≤ (2 * L) ^ (e - 4) * (r ^ (e - 4))⁻¹ := by
    calc _ ≤ ((r / (2 * L)) ^ (e - 4))⁻¹ := by gcongr
      _ = _ := by rw [div_pow, inv_div, div_eq_mul_inv]
  refine h6.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h7 : (2 * (L:ℝ)) ^ (e - 4) ≤ (2 * L) ^ e := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
  have h8 : 1 ≤ C1 * u ^ 2 := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hu)
  have h9 : (0:ℝ) ≤ (2 * L) ^ e := by positivity
  nlinarith
end

theorem lsB_gd {Nc : ℕ} (hNc : 11 ≤ 2 * Nc) (L : ℕ) [NeZero L] : ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ (N J m : ℕ) (σ aD a : ℝ), lsB_Rg L N J m σ aD a → ∀ u C1 : ℝ, 1 ≤ u → 1 ≤ C1 →
    1 + Real.log ((L : ℝ) ^ (J + m) / (L : ℝ) ^ J) ≤ C1 * u ^ 2 →
    lsB_Gd (lsA_Gam Nc L N J m σ aD a) ((L : ℝ) ^ (J + m)) (C1 * Cg) 5 (lsB_lam u ((L : ℝ) ^ (J + m)) ((L : ℝ) ^ J)) := by
  obtain ⟨C, hC1, hC⟩ := ln_int (cov_cut_f0 (N := Nc) (by omega)) (cov_f0_zero Nc) (K := 4) (by omega)
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  refine ⟨C * (1000 * (1 + 2 * (4:ℕ)) ^ 2) * (2 * L) ^ 6, ?_, fun N J m σ aD a H u C1 hu hC1' hl => ?_⟩
  · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 (by norm_num)) (one_le_pow₀ (by linarith))
  have hL : (81 : ℝ) ≤ L := by exact_mod_cast H.hL
  have L0 : (0 : ℝ) < L := by linarith
  have hT12 := lsA_Tj_le (L := L) H.σ0.le J m
  refine ⟨fun e => ?_, fun n v hv x => ?_, fun l l' hll x y h => ?_⟩
  · unfold lsB_lam; split_ifs <;> positivity
  · have h := hC (L ^ N) aD a _ _ H.hD H.ha H.ha1 H.T1.2.2 hT12 H.n2 (Fin (n + 1)) univ (fun i => (v i).1) (fun i => (v i).2) univ_nonempty (fun i _ => hv i) x
    set e := ∑ i, ((v i).1.length + (v i).2.length + 2) with he
    have e2 : 2 ≤ e := by
      have := single_le_sum (f := fun i => (v i).1.length + (v i).2.length + 2) (fun i _ => Nat.zero_le _) (mem_univ (0 : Fin (n + 1)))
      omega
    have e6 : e ≤ 6 * (n + 1) := by
      refine (sum_le_card_nsmul univ _ 6 fun i _ => by have := hv i; omega).trans ?_
      simp; omega
    have hW := lsB_lnW H hu hC1' hl e2
    have lam0 : 0 ≤ lsB_lam u ((L : ℝ) ^ (J + m)) ((L : ℝ) ^ J) e := by unfold lsB_lam; split_ifs <;> positivity
    have key : C ^ (univ : Finset (Fin (n + 1))).card * (1000 * (1 + 2 * ((4:ℕ):ℝ)) ^ 2 * ln_W (cov_Tj L σ J) (cov_Tj L σ (J + m)) e) ≤
        (C1 * (C * (1000 * (1 + 2 * ((4:ℕ):ℝ)) ^ 2) * (2 * L) ^ 6)) ^ (n + 1) * lsB_lam u ((L : ℝ) ^ (J + m)) ((L : ℝ) ^ J) e := by
      rw [card_univ, Fintype.card_fin]
      set B : ℝ := 1000 * (1 + 2 * ((4:ℕ):ℝ)) ^ 2 with hB
      have B1 : 1 ≤ B := by rw [hB]; norm_num
      calc _ ≤ C ^ (n + 1) * (B * (C1 * (2 * L) ^ e * lsB_lam u ((L : ℝ) ^ (J + m)) ((L : ℝ) ^ J) e)) := by gcongr
        _ ≤ C ^ (n + 1) * (B ^ (n + 1) * (C1 ^ (n + 1) * (2 * L) ^ (6 * (n + 1)) * lsB_lam u ((L : ℝ) ^ (J + m)) ((L : ℝ) ^ J) e)) := by
            gcongr
            · exact le_self_pow₀ B1 (by omega)
            · exact le_self_pow₀ hC1' (by omega)
            · linarith
        _ = _ := by rw [mul_pow C1, mul_pow (C * _), mul_pow C, pow_mul (2 * (L:ℝ))]; ring
    exact ⟨h.1.trans key, h.2.trans key⟩
  · by_contra hc
    push Not at hc
    refine h (ln_cov_zero (L ^ N) aD a (by linarith [H.T1.2.2]) l l' x y ?_)
    have h1 := H.T2.2
    have h2 : (1:ℝ) ≤ (L : ℝ) ^ (J + m) := one_le_pow₀ L1
    have h3 : ((l.length + l'.length : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hll
    push_cast at h3
    linarith

lemma lsB_G_symm (Nc L N J m : ℕ) (σ aD a : ℝ) (x y) : lsA_Gam Nc L N J m σ aD a y x = lsA_Gam Nc L N J m σ aD a x y := by
  unfold lsA_Gam ln_cov
  rw [← cov_Gam_neg, neg_sub]

theorem lsB_diag {Nc : ℕ} (hNc : 11 ≤ 2 * Nc) (L : ℕ) [NeZero L] : ∃ A : ℝ, 0 ≤ A ∧ ∀ (N J m : ℕ) (σ aD a : ℝ), lsB_Rg L N J m σ aD a →
    (∀ x, lsA_Gam Nc L N J m σ aD a x x = lsA_Gam Nc L N J m σ aD a 0 0) ∧ |lsA_Gam Nc L N J m σ aD a 0 0| ≤ A / (L : ℝ) ^ (2 * J) := by
  obtain ⟨C, hC0, hC⟩ := ln_cov_dec (cov_cut_f0 (N := Nc) (by omega)) (cov_f0_zero Nc) (K := 4) (by omega)
  refine ⟨C * (2 * L) ^ 2, by positivity, fun N J m σ aD a H => ⟨fun x => by simp [lsA_Gam, ln_cov], ?_⟩⟩
  have L0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h := hC (L ^ N) aD a _ _ H.hD H.ha H.ha1 H.T1.2.2 [] [] (by simp) H.n2 0 0
  simp only [List.length_nil, sub_self, zero_add, cov_len_ok.zero, Nat.cast_zero, add_zero] at h
  have t := H.T1.2.1
  have r0 : 0 < (L : ℝ) ^ J := by positivity
  refine le_trans h ?_
  calc _ ≤ C * (((L : ℝ) ^ J / (2 * L)) ^ 2)⁻¹ := by gcongr
    _ = _ := by rw [div_pow, inv_div, mul_comm 2 J, pow_mul]; ring

theorem lsB_c1 {Nc : ℕ} (hNc : 5 ≤ Nc) (L : ℕ) [NeZero L] {Cb : ℝ} (hCb : 0 < Cb) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (N J m : ℕ) (σ aD a : ℝ), lsB_Rg L N J m σ aD a → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) →
    |cov_C (L ^ N) aD a 0 0 - st_wj Nc L N (J + m) σ aD a 0 0| ≤ A / ((L : ℝ) ^ (J + m)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := lsB_rem (cov_cut_f0 (N := Nc) (by omega)) hNc (cov_f0_zero Nc)
  refine ⟨C * ((2 * L) ^ 2 + Cb), by positivity, fun N J m σ aD a H ha => ?_⟩
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have L0 : (0 : ℝ) < L := by linarith
  set S := (L : ℝ) ^ (J + m) with hS
  have S0 : 0 < S := by positivity
  have n0 : 0 < (L : ℝ) ^ (2 * N) := by positivity
  have a0 : 0 < a := by
    have h1 : 0 < a * (L : ℝ) ^ (2 * N) := lt_of_lt_of_le (inv_pos.2 hCb) ha
    exact pos_of_mul_pos_left h1 n0.le
  have e2 := H.T2.1
  have h1 : 1 < σ * L := by have := H.hσ; rwa [inv_lt_iff_one_lt_mul₀ L0] at this
  have t : S / (2 * L) ≤ cov_Tj L σ (J + m) := by
    rw [e2, div_le_iff₀ (by positivity)]
    have : S * 1 ≤ S * (σ * L) := by gcongr
    linarith
  have t2 : 1/2 ≤ cov_Tj L σ (J + m) := H.T1.2.2.trans (lsA_Tj_le H.σ0.le J m)
  rw [st_wj_eq (by omega) L N (J + m) H.σ0.le]
  refine (hC (L ^ N) aD a _ H.hD a0 H.ha1 t2 0 0).trans ?_
  have f1 : (cov_Tj L σ (J + m) ^ 2)⁻¹ ≤ (2 * L) ^ 2 * (S ^ 2)⁻¹ := by
    calc _ ≤ ((S / (2 * L)) ^ 2)⁻¹ := by gcongr
      _ = _ := by rw [div_pow, inv_div, div_eq_mul_inv]
  have f2 : ((((L ^ N : ℕ) : ℝ)) ^ 4 * a)⁻¹ ≤ Cb * (S ^ 2)⁻¹ := by
    have g1 : S ^ 2 ≤ (L : ℝ) ^ (2 * N) := by
      rw [hS, ← pow_mul]; exact pow_le_pow_right₀ L1 (by have := H.hN; omega)
    have g2 : (((L ^ N : ℕ) : ℝ)) ^ 4 * a = (L : ℝ) ^ (2 * N) * (a * (L : ℝ) ^ (2 * N)) := by push_cast; ring
    rw [g2, mul_inv, mul_comm Cb]
    refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
    exact inv_le_of_inv_le₀ hCb ha
  calc _ ≤ C * ((2 * L) ^ 2 * (S ^ 2)⁻¹ + Cb * (S ^ 2)⁻¹) := by gcongr
    _ = _ := by ring
end Rg
