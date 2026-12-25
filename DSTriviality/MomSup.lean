module

public import DSTriviality.InfraAll
public import DSTriviality.ScaleLim

/-!
# An upper bound for block sums from the infrared bound

`sup_lim`: for functions with the infrared bound, `J (BB(0) + BB(k))/M⁶` is at most its value for the free field in the limit.  The weight `1 + cos` is not negative, so an upper bound of the
Fourier transform is enough.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Hankel

/-- The bound for the integrand of one block sum. -/
lemma JJ_bd {S : Z4 → ℝ} (h : Fld S) {M : ℕ} (M1 : 1 ≤ M) (t0 : 0 < Th S (M : ℝ)⁻¹) (k : Z4) {q : Fin 4 → ℝ} (hq : ∀ j, q j ≠ 0) : |JJ S M k q| ≤ Real.pi ^ 2 / 4 * pb q := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast M1
  have a0 : 0 < (M : ℝ)⁻¹ := inv_pos.2 M0
  have a1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast M1)
  unfold JJ
  by_cases hb : q ∈ (Set.univ.pi fun _ => Set.Ioc (-(Real.pi * M)) (Real.pi * M) : Set (Fin 4 → ℝ))
  · rw [Set.indicator_of_mem hb]
    have bd : ∀ j, |q j| ≤ Real.pi * M := fun j => by have := hb j (Set.mem_univ j); exact abs_le.2 ⟨this.1.le, this.2⟩
    obtain ⟨b, h' | ⟨j, hj⟩⟩ := ph_dom h a0 a1 t0 q fun k => hq 0 (congrFun k 0)
    · have P : 0 ≤ ∏ j, (‖Eg M ((M : ℝ)⁻¹ * q j)‖ / M) ^ 2 := prod_nonneg fun _ _ => by positivity
      have f0 : 0 ≤ (M : ℝ)⁻¹ ^ 2 / Th S (M : ℝ)⁻¹ * Fh S fun i => (M : ℝ)⁻¹ * q i := mul_nonneg (by positivity) (Fh_nonneg h _)
      rw [abs_mul, abs_mul, abs_of_nonneg P, abs_of_nonneg f0]
      refine (mul_le_of_le_one_right (mul_nonneg f0 P) (Real.abs_cos_le_one _)).trans ((mul_le_mul_of_nonneg_right h'.2 P).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (dom_le hq h'.1 (fun j => by positivity) fun j => Eg_ub M1 (bd j)) (by positivity)
    · exfalso
      have := bd j
      rw [inv_mul_eq_div, lt_div_iff₀ M0] at hj
      linarith
  · rw [Set.indicator_of_notMem hb, abs_zero]; exact mul_nonneg (by positivity) (pb_nonneg q)

lemma JJ_meas {S : Z4 → ℝ} (h : Fld S) (M : ℕ) (k : Z4) : AEStronglyMeasurable (JJ S M k) := by
  have c1 := Fh_cont h
  have c2 := Eg_cont M
  refine AEStronglyMeasurable.indicator ?_ (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
  have c3 : Continuous fun q : Fin 4 → ℝ => Fh S fun i => (M : ℝ)⁻¹ * q i := c1.comp (by fun_prop)
  exact (by fun_prop : Continuous _).aestronglyMeasurable

/-- The integrand of the free field. -/
noncomputable def fqF (k : Z4) (q : Fin 4 → ℝ) : ℝ := 1 / (∑ j, q j ^ 2) * (∏ j, ‖Fe (q j)‖ ^ 2) * Real.cos (∑ j, q j * k j)

lemma fqF_meas (k : Z4) : AEStronglyMeasurable (fqF k) := by
  have : Measurable fun t => ‖Fe t‖ := by
    have m : Measurable Fe := by
      exact Fe_cont.measurable
    exact m.norm
  unfold fqF
  have m1 : Measurable fun q : Fin 4 → ℝ => ∏ j, ‖Fe (q j)‖ ^ 2 := Finset.measurable_prod _ fun j _ => (this.comp (measurable_pi_apply j)).pow_const 2
  have m2 : Measurable fun q : Fin 4 → ℝ => 1 / ∑ j, q j ^ 2 := by fun_prop
  have m3 : Measurable fun q : Fin 4 → ℝ => Real.cos (∑ j, q j * k j) := by fun_prop
  exact ((m2.mul m1).mul m3).aestronglyMeasurable

lemma fqF_bd (k : Z4) {q : Fin 4 → ℝ} (hq : ∀ j, q j ≠ 0) : |fqF k q| ≤ pb q := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |q i|) univ_nonempty
  have q0 : 0 < |q i| := abs_pos.2 (hq i)
  have s : |q i| ^ 2 ≤ ∑ j, q j ^ 2 := by rw [sq_abs]; exact single_le_sum (f := fun j => q j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have P : 0 ≤ ∏ j, ‖Fe (q j)‖ ^ 2 := prod_nonneg fun _ _ => by positivity
  unfold fqF
  rw [abs_mul, abs_mul, abs_of_nonneg P, abs_of_nonneg (by positivity : 0 ≤ 1 / ∑ j, q j ^ 2)]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
  refine le_trans ?_ (dom_le hq (b := |q i|) (fun j => hi j (mem_univ j)) (F := fun j => ‖Fe (q j)‖ ^ 2) (fun _ => by positivity) fun j => Fe_ub _)
  refine mul_le_mul_of_nonneg_right ?_ P
  have := one_div_le_one_div_of_le (by positivity) s
  linarith

/-- **An upper bound for block sums.** -/
theorem sup_lim {S : ℕ → Z4 → ℝ} (hS : ∀ n, Fld (S n)) (s0 : ∀ n, 0 < S n 0) {j : ℕ → ℝ} (j0 : ∀ n, 0 < j n) (hB : ∀ n q, j n * Th (S n) q ≤ 2 - Real.cos q) {M : ℕ → ℕ} (M1 : ∀ n, 1 ≤ M n)
    (hM : Tendsto M atTop atTop) (k : Z4) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, j n * (BB (S n) (M n) 0 + BB (S n) (M n) k) / (M n : ℝ) ^ 6 ≤ IK (fun j => ((0 : Z4) j : ℝ)) + IK (fun j => (k j : ℝ)) + ε := by
  have pi3 := Real.pi_gt_three
  have M0 : ∀ n, (0 : ℝ) < M n := fun n => by exact_mod_cast M1 n
  have a : Tendsto (fun n => ((M n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hM)
  have a0 : ∀ n, 0 < (M n : ℝ)⁻¹ := fun n => inv_pos.2 (M0 n)
  have a1 : ∀ n, (M n : ℝ)⁻¹ ≤ 1 := fun n => inv_le_one_of_one_le₀ (by exact_mod_cast M1 n)
  have t0 : ∀ n, 0 < Th (S n) (M n : ℝ)⁻¹ := fun n => Th_pos (hS n) (s0 n) (a0 n) (by linarith [a1 n])
  have jt : ∀ n, j n * Th (S n) (M n : ℝ)⁻¹ ≤ 3 := fun n => (hB n _).trans (by linarith [Real.neg_one_le_cos (M n : ℝ)⁻¹])
  have jt0 : ∀ n, 0 ≤ j n * Th (S n) (M n : ℝ)⁻¹ := fun n => (mul_pos (j0 n) (t0 n)).le
  set f : ℕ → (Fin 4 → ℝ) → ℝ := fun n q => j n * Th (S n) (M n : ℝ)⁻¹ * (JJ (S n) (M n) 0 q + JJ (S n) (M n) k q) with hf
  set F : (Fin 4 → ℝ) → ℝ := fun q => fqF 0 q + fqF k q with hF
  have ne : ∀ᵐ q : Fin 4 → ℝ, ∀ j, q j ≠ 0 := ae_ne
  have fI : ∀ n k, Integrable (JJ (S n) (M n) k) := fun n k => (pb_int.const_mul (Real.pi ^ 2 / 4)).mono' (JJ_meas (hS n) _ _) (by
    filter_upwards [ne] with q hq using JJ_bd (hS n) (M1 n) (t0 n) k hq)
  have FI : ∀ k, Integrable (fqF k) := fun k => pb_int.mono' (fqF_meas k) (by filter_upwards [ne] with q hq using fqF_bd k hq)
  have fb : ∀ n q, (∀ j, q j ≠ 0) → |f n q| ≤ 60 * pb q := fun n q hq => by
    have b1 := JJ_bd (hS n) (M1 n) (t0 n) 0 hq
    have b2 := JJ_bd (hS n) (M1 n) (t0 n) k hq
    have p : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith [Real.pi_lt_four]
    have p2 := mul_le_mul_of_nonneg_right p (pb_nonneg q)
    simp only [hf]
    rw [abs_mul, abs_of_nonneg (jt0 n)]
    calc _ ≤ 3 * (8 * pb q) := mul_le_mul (jt n) ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by have := pb_nonneg q; linarith
  -- the limit of the maximum
  have L : Tendsto (fun n => ∫ q, max (f n q) (F q)) atTop (𝓝 (∫ q, F q)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => 60 * pb q) (fun n => ?_) (pb_int.const_mul _) (fun n => ?_) ?_
    · exact ((((fI n 0).add (fI n k)).const_mul _).sup ((FI 0).add (FI k))).aestronglyMeasurable
    · filter_upwards [ne] with q hq
      rw [Real.norm_eq_abs]
      refine abs_max_le_max_abs_abs.trans (max_le (fb n q hq) ?_)
      have := fqF_bd 0 hq; have := fqF_bd k hq
      exact (abs_add_le _ _).trans (by have := pb_nonneg q; linarith)
    · filter_upwards [ne] with q hq
      -- the bound for the Fourier transform
      set s := ∑ i, q i ^ 2 with hs
      have s0' : 0 < s := (by have := hq 0; positivity : 0 < q 0 ^ 2).trans_le (single_le_sum (f := fun j => q j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0))
      have ct : ∀ i, Tendsto (fun n => (M n : ℝ) ^ 2 * (2 * (1 - Real.cos ((M n : ℝ)⁻¹ * q i)))) atTop (𝓝 (q i ^ 2)) := fun i => by
        have up : ∀ n, (M n : ℝ) ^ 2 * (2 * (1 - Real.cos ((M n : ℝ)⁻¹ * q i))) ≤ q i ^ 2 := fun n => by
          have := Real.one_sub_sq_div_two_le_cos (x := (M n : ℝ)⁻¹ * q i)
          have e : (M n : ℝ) ^ 2 * ((M n : ℝ)⁻¹ * q i) ^ 2 = q i ^ 2 := by have := (M0 n).ne'; field_simp
          have := mul_le_mul_of_nonneg_left (by linarith : 2 * (1 - Real.cos ((M n : ℝ)⁻¹ * q i)) ≤ ((M n : ℝ)⁻¹ * q i) ^ 2) (sq_nonneg (M n : ℝ))
          linarith
        have lo : ∀ᶠ n in atTop, q i ^ 2 - (M n : ℝ)⁻¹ ^ 2 * (5 / 48 * |q i| ^ 4) ≤ (M n : ℝ) ^ 2 * (2 * (1 - Real.cos ((M n : ℝ)⁻¹ * q i))) := by
          have z : Tendsto (fun n => |(M n : ℝ)⁻¹ * q i|) atTop (𝓝 0) := by have := (a.mul_const (q i)).abs; simpa using this
          filter_upwards [z.eventually_le_const one_pos] with n hn
          have := (abs_le.1 (Real.cos_bound hn)).2
          have e1 : (M n : ℝ) ^ 2 * ((M n : ℝ)⁻¹ * q i) ^ 2 = q i ^ 2 := by have := (M0 n).ne'; field_simp
          have e2 : (M n : ℝ) ^ 2 * |(M n : ℝ)⁻¹ * q i| ^ 4 = (M n : ℝ)⁻¹ ^ 2 * |q i| ^ 4 := by rw [abs_mul, abs_of_pos (a0 n)]; have := (M0 n).ne'; field_simp
          have := mul_le_mul_of_nonneg_left this (sq_nonneg (M n : ℝ))
          linarith
        have l0 : Tendsto (fun n => q i ^ 2 - (M n : ℝ)⁻¹ ^ 2 * (5 / 48 * |q i| ^ 4)) atTop (𝓝 (q i ^ 2)) := by
          have := ((a.pow 2).mul_const (5 / 48 * |q i| ^ 4)).const_sub (q i ^ 2)
          simpa using this
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l0 tendsto_const_nhds lo (Eventually.of_forall up)
      have lt : ∀ i, Tendsto (fun n => (1 - Real.cos ((M n : ℝ)⁻¹ * q i)) / (M n : ℝ)⁻¹) atTop (𝓝 0) := fun i => by
        have := ((ct i).mul a).div_const 2
        rw [mul_zero, zero_div] at this
        refine this.congr fun n => ?_
        have := (M0 n).ne'; field_simp
      set D : ℕ → ℝ := fun n => (∑ i, (M n : ℝ) ^ 2 * (2 * (1 - Real.cos ((M n : ℝ)⁻¹ * q i)))) * ∏ i, (1 - (1 - Real.cos ((M n : ℝ)⁻¹ * q i)) / (M n : ℝ)⁻¹) with hD
      have LD : Tendsto D atTop (𝓝 s) := by
        have := (tendsto_finsetSum univ fun i _ => ct i).mul (tendsto_finsetProd univ fun i _ => (lt i).const_sub 1)
        simp only [sub_zero, prod_const_one, mul_one] at this
        exact this
      have e := tendsto_finsetProd univ fun j _ => (Eg_tend hM (hq j)).pow 2
      set c := 1 + Real.cos (∑ j, q j * k j) with hc
      have c0 : 0 ≤ c := by have := Real.neg_one_le_cos (∑ j, q j * k j); linarith
      have Fe' : F q = 1 / s * (∏ j, ‖Fe (q j)‖ ^ 2) * c := by simp only [hF, fqF, hc, ← hs]; simp; ring
      have G : Tendsto (fun n => (1 + (M n : ℝ)⁻¹) / D n * (∏ j, (‖Eg (M n) ((M n : ℝ)⁻¹ * q j)‖ / M n) ^ 2) * c) atTop (𝓝 (F q)) := by
        rw [Fe']
        have := (((a.const_add 1).div LD s0'.ne').mul e).mul_const c
        rwa [add_zero] at this
      have Gm : Tendsto (fun n => max ((1 + (M n : ℝ)⁻¹) / D n * (∏ j, (‖Eg (M n) ((M n : ℝ)⁻¹ * q j)‖ / M n) ^ 2) * c) (F q)) atTop (𝓝 (F q)) := by
        have := G.max (tendsto_const_nhds (x := F q)); rwa [max_self] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Gm (Eventually.of_forall fun n => le_max_right _ _) ?_
      have ev : ∀ᶠ n in atTop, ∀ j, |q j| < Real.pi * M n := eventually_all.2 fun j =>
        ((tendsto_natCast_atTop_atTop.comp hM).const_mul_atTop Real.pi_pos).eventually_gt_atTop _
      have ev2 : ∀ᶠ n in atTop, ∀ i, (1 - Real.cos ((M n : ℝ)⁻¹ * q i)) / (M n : ℝ)⁻¹ < 1 := eventually_all.2 fun i => (lt i).eventually_lt_const one_pos
      filter_upwards [ev, ev2, LD.eventually_const_lt s0'] with n h1 h2 h3
      refine max_le_max ?_ le_rfl
      have R := ir_all (hS n) (j0 n) (a0 n) (by linarith [a1 n]) (hB n) (p := fun i => (M n : ℝ)⁻¹ * q i) fun i => by have := h2 i; rwa [div_lt_one (a0 n)] at this
      have mem : q ∈ (Set.univ.pi fun _ => Set.Ioc (-(Real.pi * M n)) (Real.pi * M n) : Set (Fin 4 → ℝ)) := fun j _ => ⟨(abs_lt.1 (h1 j)).1, (abs_lt.1 (h1 j)).2.le⟩
      have fe : f n q = (M n : ℝ)⁻¹ ^ 2 * (j n * Fh (S n) fun i => (M n : ℝ)⁻¹ * q i) * (∏ j, (‖Eg (M n) ((M n : ℝ)⁻¹ * q j)‖ / M n) ^ 2) * c := by
        simp only [hf, JJ]
        rw [Set.indicator_of_mem mem, Set.indicator_of_mem mem, hc]
        have := (t0 n).ne'
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, sum_const_zero, Real.cos_zero]
        generalize Th (S n) (M n : ℝ)⁻¹ = t at this ⊢
        field_simp
      rw [fe]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => by positivity)) c0
      rw [le_div_iff₀ h3]
      refine le_trans (le_of_eq ?_) R
      simp only [hD, ← mul_sum]
      have := (M0 n).ne'
      field_simp
  have pk : (0 : ℝ) < ((2 * Real.pi) ^ 4)⁻¹ := by positivity
  have e1 : ∫ q, F q = ∫ q, fqF 0 q + fqF k q := rfl
  rw [e1, integral_add (FI 0) (FI k)] at L
  have L' := L.const_mul ((2 * Real.pi) ^ 4)⁻¹
  rw [mul_add] at L'
  have i0 : ∀ k : Z4, IK (fun j => (k j : ℝ)) = ((2 * Real.pi) ^ 4)⁻¹ * ∫ q, fqF k q := fun k => rfl
  rw [← i0, ← i0] at L'
  filter_upwards [L'.eventually_lt_const (show _ < _ + ε from lt_add_of_pos_right _ ε0)] with n hn
  refine le_trans ?_ hn.le
  have b0 := BB_scale (hS n) (M1 n) (t0 n) 0
  have b1 := BB_scale (hS n) (M1 n) (t0 n) k
  have e2 : j n * (BB (S n) (M n) 0 + BB (S n) (M n) k) / (M n : ℝ) ^ 6 = ((2 * Real.pi) ^ 4)⁻¹ * ∫ q, f n q := by
    simp only [hf]
    rw [integral_const_mul, integral_add (fI n 0) (fI n k)]
    have : ((2 * Real.pi) ^ 4)⁻¹ * (j n * Th (S n) (M n : ℝ)⁻¹ * ((∫ q, JJ (S n) (M n) 0 q) + ∫ q, JJ (S n) (M n) k q))
        = j n * Th (S n) (M n : ℝ)⁻¹ * (((2 * Real.pi) ^ 4)⁻¹ * (∫ q, JJ (S n) (M n) 0 q) + ((2 * Real.pi) ^ 4)⁻¹ * ∫ q, JJ (S n) (M n) k q) := by ring
    rw [this, ← b0, ← b1]
    have h1 := (t0 n).ne'; have h2 := (M0 n).ne'
    generalize Th (S n) (M n : ℝ)⁻¹ = t at h1 ⊢
    field_simp
  rw [e2]
  exact mul_le_mul_of_nonneg_left (integral_mono (((fI n 0).add (fI n k)).const_mul _) ((((fI n 0).add (fI n k)).const_mul _).sup ((FI 0).add (FI k))) fun q => le_max_left _ _) pk.le

end DSTriviality.Flat
