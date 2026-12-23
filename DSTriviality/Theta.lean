module

public import DSTriviality.BoxLim

/-!
# The function `θ` at fixed scale

`θ(k) = 2(1 - cos k) Ŝ(k,0,0,0)`: positive (`Th_pos`), bounded by `S(0)` (`Th_bd`), and at `k = 1/M` at least a constant times `χ_r/M²` for `2r ≤ M` (`chi_Th`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace DSTriviality.Flat

open Current Hankel

variable {S : Z4 → ℝ} (h : Fld S)
include h

lemma Th_pos (s0 : 0 < S 0) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ Real.pi) : 0 < Th S a := by
  by_contra k
  have z : Th S a = 0 := le_antisymm (not_lt.1 k) (Th_nonneg h a)
  have f : ∀ k ∈ Set.Ioc 0 a, Fh S ![k, 0, 0, 0] = 0 := fun k hk => by
    have := le_antisymm ((Th_mono h hk.1.le hk.2 a1).trans_eq z) (Th_nonneg h k)
    have c : Real.cos k < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hk.2.trans a1) hk.1
      rwa [Real.cos_zero] at this
    unfold Th at this
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have c : Tendsto (fun k : ℝ => Fh S ![k, 0, 0, 0]) (𝓝[>] 0) (𝓝 (Fh S ![0, 0, 0, 0])) := by
    have : Continuous fun k : ℝ => Fh S ![k, 0, 0, 0] := (Fh_cont h).comp (by fun_prop)
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have e := tendsto_nhds_unique c (tendsto_const_nhds.congr' (by
    filter_upwards [Ioc_mem_nhdsGT a0] with k hk using (f k hk).symm))
  have : S 0 ≤ Fh S ![0, 0, 0, 0] := by
    have z : ∀ x : Z4, dt ![0, 0, 0, 0] x = 0 := fun x => by simp [dt, Fin.sum_univ_four]
    unfold Fh
    simp only [z, Real.cos_zero, mul_one]
    exact h.sum.le_tsum 0 fun x _ => h.nonneg x
  linarith

/-- A uniform bound. -/
lemma Th_bd {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ Real.pi) : Th S k ≤ 131072 * S 0 := by
  have pi0 := Real.pi_pos
  have a := Th_mono h k0 k1 le_rfl
  have b : Th S Real.pi = 4 * Fh S ![Real.pi, 0, 0, 0] := by unfold Th; rw [Real.cos_pi]; ring
  have c := Fh_eight h (a := Real.pi / 4) (by positivity) le_rfl
  rw [show 4 * (Real.pi / 4) = Real.pi by ring] at c
  set f := Fh S ![Real.pi / 4, Real.pi / 4, Real.pi / 4, Real.pi / 4] with hf
  have d : (Real.pi / 2) ^ 4 * f ≤ sI S 1 := by
    have v : volume.real (smb 1) = (Real.pi / 2) ^ 4 := by
      unfold smb
      rw [Measure.real, Real.volume_Icc_pi_toReal fun _ => by simp only; push_cast; linarith [(by positivity : 0 < Real.pi / (4 * 1))]]
      rw [prod_const, card_univ, Fintype.card_fin]; push_cast; ring
    have := setIntegral_mono_on (μ := (volume : Measure (Fin 4 → ℝ))) (f := fun _ => f) (g := Fh S) (integrableOn_const isCompact_Icc.measure_lt_top.ne) (sI_int h 1) measurableSet_Icc fun p hp => Fh_anti h _ _ fun j => by
      have e : (![Real.pi / 4, Real.pi / 4, Real.pi / 4, Real.pi / 4] : Fin 4 → ℝ) j = Real.pi / 4 := by fin_cases j <;> rfl
      rw [e]
      refine cos_abs_le ?_ (by rw [abs_of_pos (by linarith : 0 < Real.pi / 4)]; linarith)
      rw [abs_of_pos (by linarith : 0 < Real.pi / 4)]
      have := mem_sm1.1 (mem_smb.1 hp j)
      rwa [Nat.cast_one, mul_one] at this
    rw [setIntegral_const, smul_eq_mul] at this
    rw [← v]; exact this
  have e := sI_le h (M := 1) le_rfl
  have g : X2 S 1 = S 0 := by
    have : cube 4 1 = {0} := by
      ext x; simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_singleton, funext_iff, Pi.zero_apply]
      exact forall_congr' fun i => by push_cast; omega
    unfold X2; rw [this]; simp
  rw [g] at e
  have k2 : (Real.pi / 2) ^ 4 * f ≤ (Real.pi / 2) ^ 4 * (4096 * S 0) := by
    push_cast at e
    calc _ ≤ sI S 1 := d
      _ = 16 * ((1 ^ 2 / 2) ^ 4 * sI S 1) := by ring
      _ ≤ 16 * ((2 * Real.pi) ^ 4 * S 0) := by linarith
      _ = _ := by ring
  have k3 := le_of_mul_le_mul_left k2 (by positivity)
  linarith

/-- The constant in `chi_Th`. -/
theorem chi_Th (s0 : 0 < S 0) {r M : ℕ} (hM : 1 ≤ M) (hr : 2 * r ≤ M) :
    chiB S r ≤ 16 * 9 ^ 4 * (Real.pi ^ 2 / 4 * ∫ q, pb q) / (2 * Real.pi) ^ 4 * ((M : ℝ) ^ 2 * Th S (M : ℝ)⁻¹) := by
  have pi0 := Real.pi_pos
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a1 := inv_le_one_of_one_le₀ M1
  have t0 := Th_pos h s0 (inv_pos.2 M0) (by linarith [Real.pi_gt_three])
  have a := chi_X2 h hr
  have b := X2_le h hM
  have e := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Fin 4 → ℝ))) (Fh S) (smb 1) (inv_pos.2 M0)
  have sc : (M : ℝ)⁻¹ • smb 1 = smb M := by
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero M0.ne'), inv_inv, mem_smb, mem_smb]
    refine forall_congr' fun i => ?_
    rw [mem_sm1, mem_sm1, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos M0, ← le_div_iff₀' M0, div_div]
    push_cast; ring_nf
  rw [sc, Module.finrank_fin_fun, smul_eq_mul] at e
  have l : ∫ x in smb 1, Fh S ((M : ℝ)⁻¹ • x) ≤ (M : ℝ) ^ 2 * Th S (M : ℝ)⁻¹ * (Real.pi ^ 2 / 4 * ∫ q, pb q) := by
    calc _ ≤ ∫ x in smb 1, (M : ℝ) ^ 2 * Th S (M : ℝ)⁻¹ * (Real.pi ^ 2 / 4 * pb x) := by
          refine setIntegral_mono_ae_restrict (((Fh_cont h).comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc) (((pb_int.const_mul _).const_mul _).integrableOn) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae ae_ne] with q hq hn
          have q1 : ∀ j, |q j| ≤ Real.pi / 4 := fun j => by simpa using mem_sm1.1 (mem_smb.1 hq j)
          obtain ⟨b, h | ⟨j, hj⟩⟩ := ph_dom h (inv_pos.2 M0) a1 t0 q fun k => hn 0 (congrFun k 0)
          · have D := dom_le hn h.1 (F := fun _ => 1) (fun _ => zero_le_one) fun j => by
              unfold ub
              have : q j ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ((q1 j).trans (by linarith [Real.pi_le_four]))
              rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
            rw [prod_const_one, mul_one] at D
            have E := h.2.trans (mul_le_mul_of_nonneg_left D (by positivity))
            change Fh S (fun i => (M : ℝ)⁻¹ * q i) ≤ _
            rw [div_mul_eq_mul_div, div_le_iff₀ t0, inv_pow, inv_mul_le_iff₀ (by positivity)] at E
            linarith
          · exfalso
            have := mul_le_of_le_one_left (abs_nonneg (q j)) a1
            linarith [q1 j]
      _ ≤ ∫ x, (M : ℝ) ^ 2 * Th S (M : ℝ)⁻¹ * (Real.pi ^ 2 / 4 * pb x) := setIntegral_le_integral ((pb_int.const_mul _).const_mul _) (ae_of_all _ fun q => mul_nonneg (by positivity) (mul_nonneg (by positivity) (pb_nonneg q)))
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  rw [e] at l
  change (((M : ℝ)⁻¹) ^ 4)⁻¹ * sI S M ≤ _ at l
  rw [inv_pow, inv_inv] at l
  set K := Real.pi ^ 2 / 4 * ∫ q, pb q
  have m4 : (0 : ℝ) < M ^ 4 := by positivity
  have p4 : (0 : ℝ) < (2 * Real.pi) ^ 4 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ p4]
  refine le_of_mul_le_mul_left ?_ m4
  calc (M : ℝ) ^ 4 * (chiB S r * (2 * Real.pi) ^ 4) = 16 * ((2 * Real.pi) ^ 4 * (((M : ℝ) / 2) ^ 4 * chiB S r)) := by ring
    _ ≤ 16 * (9 ^ 4 * ((M : ℝ) ^ 8 * sI S M)) := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left a p4.le).trans b) (by norm_num)
    _ = 16 * 9 ^ 4 * M ^ 4 * ((M : ℝ) ^ 4 * sI S M) := by ring
    _ ≤ 16 * 9 ^ 4 * M ^ 4 * ((M : ℝ) ^ 2 * Th S (M : ℝ)⁻¹ * K) := by gcongr
    _ = _ := by ring

end DSTriviality.Flat
