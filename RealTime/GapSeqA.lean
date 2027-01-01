import RealTime.GapScales
import DSTriviality.CritSeq

/-!
# Critical models that change with the spacing: bounds for `ζ` and block averages

`zeta_low`, `zeta_up`: `c/(1 + log(1/a)) ≤ ζ(a) ≤ C` for `0 < a ≤ 1`, with constants that are the same for all models.
`blocks_seq`: the block averages of the critical two-point functions of a sequence of models, under the criterion.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law)
open DSTriviality.GS (LiebLaw)

lemma Mod.nice {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') : Flat.Nice ρ' := ⟨M.law, M.lieb, M.dcp, M.fin, M.bdd⟩

lemma cIR_nonneg : 0 ≤ cIR := by
  have := integral_nonneg (μ := volume) (f := pb) fun q => pb_nonneg q
  unfold cIR; positivity

/-- **`ζ` tends to zero at most like `1/log(1/a)`**, with one constant for all models. -/
theorem zeta_low : ∃ c > 0, ∀ {ρ ρ' : Measure ℝ}, Mod ρ ρ' → ∀ {a : ℝ}, 0 < a → a ≤ 1 → c / (1 + Real.log (1 / a)) ≤ zeta ρ (Jc ρ') a := by
  obtain ⟨c, c0, H⟩ := crit_theta_unif
  refine ⟨c / 3, by positivity, fun {ρ ρ'} M {a} a0 a1 => ?_⟩
  obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
  obtain ⟨U, Tc, hU, hT, -, lo, -⟩ := H M.nice
  have pi3 := Real.pi_gt_three
  have i0 : ∀ j : ℕ, 0 < ((2 : ℝ) ^ j)⁻¹ := fun j => by positivity
  have i1 : ∀ j : ℕ, ((2 : ℝ) ^ j)⁻¹ < Real.pi := fun j => (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans_lt (by linarith)
  have eT : ∀ j, Tc j = zc (critHat ρ (Jc ρ')) ((2 : ℝ) ^ j)⁻¹ := fun j => tendsto_nhds_unique (hT j) ((Th_lim gl (i0 j) (i1 j)).mono_left hU)
  have o1 : 1 ≤ 1 / a := by rwa [le_div_iff₀ a0, one_mul]
  have l0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg o1
  have l2 := Real.log_two_gt_d9
  set j := ⌈Real.log (1 / a) / Real.log 2⌉₊ with hj
  have j1 : Real.log (1 / a) / Real.log 2 ≤ j := Nat.le_ceil _
  have j2 : (j : ℝ) < Real.log (1 / a) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ja : ((2 : ℝ) ^ j)⁻¹ ≤ a := by
    rw [inv_le_comm₀ (by positivity) a0, ← one_div, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    rwa [div_le_iff₀ (by linarith)] at j1
  have b : 1 + (j : ℝ) ≤ 3 * (1 + Real.log (1 / a)) := by
    have : Real.log (1 / a) / Real.log 2 ≤ 2 * Real.log (1 / a) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  rw [zeta_eq]
  calc c / 3 / (1 + Real.log (1 / a)) = c / (3 * (1 + Real.log (1 / a))) := by rw [div_div]
    _ ≤ c / (1 + j) := div_le_div_of_nonneg_left c0.le (by positivity) b
    _ ≤ Jc ρ' * Tc j := lo j
    _ ≤ _ := by rw [eT]; exact mul_le_mul_of_nonneg_left (zc_mono M.law M.lieb M.fin M.bdd gl (i0 j) ja (by linarith)) M.Jpos.le

theorem zeta_up {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) : zeta ρ (Jc ρ') a ≤ 131072 * cIR := by
  rw [zeta_eq]
  have h := mul_le_mul_of_nonneg_left (zc_bd M.law M.lieb M.fin M.bdd M.hat.1 a0 (by linarith [Real.pi_gt_three])) M.Jpos.le
  have := M.nice.S0
  linarith

lemma log_small {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) : Tendsto (fun n => a n ^ 2 * (1 + Real.log (1 / a n))) atTop (𝓝 0) := by
  have up : Tendsto (fun n => a n ^ 2 + a n) atTop (𝓝 0) := by simpa using (a0.pow 2).add a0
  refine squeeze_zero' ?_ ?_ up
  · filter_upwards [a0.eventually_le_const one_pos] with n h
    have := ap n
    have := Real.log_nonneg (show 1 ≤ 1 / a n by rwa [le_div_iff₀ this, one_mul])
    positivity
  · filter_upwards with n
    have an := ap n
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / a n by positivity)
    have := mul_le_mul_of_nonneg_left h (sq_nonneg (a n))
    have e : a n ^ 2 * (1 / a n - 1) = a n - a n ^ 2 := by field_simp
    rw [e] at this
    nlinarith

/-- **Block averages under the criterion**, for models that change with the scale. -/
theorem blocks_seq {ρ ρ' : ℕ → Measure ℝ} (M : ∀ n, Mod (ρ n) (ρ' n)) {L : ℕ → ℕ} (L1 : ∀ n, 1 ≤ L n) (hLt : Tendsto L atTop atTop)
    (cr : ∀ k : ℝ, 0 < k → Tendsto (fun n => zc (critHat (ρ n) (Jc (ρ' n))) ((L n : ℝ)⁻¹ * k) / zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹) atTop (𝓝 1))
    {m : ℕ} (hm : 1 ≤ m) (k : Z4) : Tendsto (fun n => BB (GJ (ρ' n) (Jc (ρ' n))) (L n / m) k / (zc (critHat (ρ n) (Jc (ρ' n))) (L n : ℝ)⁻¹ * L n ^ 6)) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * Flat.IK fun j => k j)) := by
  classical
  have hρ : ∀ n, Law (ρ' n) := fun n => (M n).law
  have hL : ∀ n, LiebLaw (ρ' n) := fun n => (M n).lieb
  have fin := fun n => (M n).fin
  have bd := fun n => (M n).bdd
  have gl := fun n => (M n).hat.1
  have hg := fun n => (M n).hat.2.2.2.2
  have nbn := fun n => nb (hρ n) (hL n) (fin n) (bd n) (gl n)
  have ev := fun n => ev_fld (hρ n) (hL n) (fin n) (bd n) (gl n)
  have pi3 := Real.pi_gt_three
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  set a : ℕ → ℝ := fun n => (L n : ℝ)⁻¹ with ha
  have ap : ∀ n, 0 < a n := fun n => inv_pos.2 (L0 n)
  have a1 : ∀ n, a n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by exact_mod_cast L1 n)
  have a0 : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hLt)
  have zp : ∀ n, 0 < zc (critHat (ρ n) (Jc (ρ' n))) (a n) := fun n => zc_pos (hρ n) (hL n) (fin n) (bd n) (gl n) (hg n) (ap n) (by linarith [a1 n])
  -- couplings that are close enough to the critical one
  have ex : ∀ n, ∃ J : ℝ≥0, Fld (GJ (ρ' n) J) ∧ 0 < GJ (ρ' n) J 0 ∧ J < Jc (ρ' n) ∧ |Th (GJ (ρ' n) J) (a n) / zc (critHat (ρ n) (Jc (ρ' n))) (a n) - 1| < 1 / (n + 2) ∧
      (∀ i ≤ n, ∀ q ∈ (Encodable.decode i : Option ℚ), 0 < q → a n * q < Real.pi → |Th (GJ (ρ' n) J) (a n * q) / Th (GJ (ρ' n) J) (a n) - zc (critHat (ρ n) (Jc (ρ' n))) (a n * q) / zc (critHat (ρ n) (Jc (ρ' n))) (a n)| < 1 / (n + 2)) ∧
      ∀ x ∈ zb (n * L n), |GJ (ρ' n) (Jc (ρ' n)) x - GJ (ρ' n) J x| ≤ GJ (ρ' n) J x / (n + 1) := fun n => by
    have nn : (0 : ℝ) < 1 / (n + 2) := by positivity
    have := nbn n
    have t1 := Th_lim (gl n) (ap n) (by linarith [a1 n])
    have e1 : ∀ᶠ J in 𝓝[<] (Jc (ρ' n)), |Th (GJ (ρ' n) J) (a n) / zc (critHat (ρ n) (Jc (ρ' n))) (a n) - 1| < 1 / (n + 2) := by
      have t := ((t1.div_const (zc (critHat (ρ n) (Jc (ρ' n))) (a n))).sub_const 1).abs
      rw [div_self (zp n).ne', sub_self, abs_zero] at t
      exact t.eventually_lt_const nn
    have e2 : ∀ᶠ J in 𝓝[<] (Jc (ρ' n)), ∀ i ∈ Finset.range (n + 1), ∀ q ∈ (Encodable.decode i : Option ℚ), 0 < q → a n * q < Real.pi →
        |Th (GJ (ρ' n) J) (a n * q) / Th (GJ (ρ' n) J) (a n) - zc (critHat (ρ n) (Jc (ρ' n))) (a n * q) / zc (critHat (ρ n) (Jc (ρ' n))) (a n)| < 1 / (n + 2) := by
      refine (eventually_all_finset _).2 fun i _ => ?_
      rcases hd : (Encodable.decode i : Option ℚ) with _ | q
      · exact Eventually.of_forall fun J q hq => by simp at hq
      · by_cases k : 0 < q ∧ a n * q < Real.pi
        · have q0 : (0 : ℝ) < q := by exact_mod_cast k.1
          have t := (((Th_lim (gl n) (mul_pos (ap n) q0) k.2).div t1 (zp n).ne').sub_const (zc (critHat (ρ n) (Jc (ρ' n))) (a n * q) / zc (critHat (ρ n) (Jc (ρ' n))) (a n))).abs
          rw [sub_self, abs_zero] at t
          filter_upwards [t.eventually_lt_const nn] with J hJ q' hq' _ _
          obtain rfl : q = q' := by simpa using hq'
          exact hJ
        · refine Eventually.of_forall fun J q' hq' h1 h2 => ?_
          obtain rfl : q = q' := by simpa using hq'
          exact absurd ⟨h1, h2⟩ k
    have e3 : ∀ᶠ J in 𝓝[<] (Jc (ρ' n)), ∀ x ∈ zb (n * L n), |GJ (ρ' n) (Jc (ρ' n)) x - GJ (ρ' n) J x| ≤ GJ (ρ' n) J x / (n + 1) := (eventually_all_finset _).2 fun x _ => by
      have l := SS_left (hρ n) (hL n) (fin n) (bd n) x
      have l1 := (l.const_sub (GJ (ρ' n) (Jc (ρ' n)) x)).abs
      rw [sub_self, abs_zero] at l1
      exact (l1.eventually_lt (l.div_const _) (div_pos (GJ_pos (hρ n) (hL n) (fin n) (bd n) x) (by positivity))).mono fun J h => h.le
    have e0 : ∀ᶠ J in 𝓝[<] (Jc (ρ' n)), J < Jc (ρ' n) := self_mem_nhdsWithin
    obtain ⟨J, h1, h2, h3, h4, h5⟩ := ((ev n).and (e0.and (e1.and (e2.and e3)))).exists
    exact ⟨J, h1.1, h1.2, h2, h3, fun i hi => h4 i (Finset.mem_range.2 (by omega)), h5⟩
  choose J F s0 Jlt c1 c2 c3 using ex
  set S : ℕ → Z4 → ℝ := fun n => GJ (ρ' n) (J n) with hS
  have inv2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have tp : ∀ n, 0 < Th (S n) (a n) := fun n => Th_pos (F n) (s0 n) (ap n) (by linarith [a1 n])
  have r1 : Tendsto (fun n => Th (S n) (a n) / zc (critHat (ρ n) (Jc (ρ' n))) (a n)) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => (c1 n).le) inv2)
  have sm : ∀ k : ℝ, ∀ᶠ n in atTop, a n * k < Real.pi := fun k => (ev_small a0 k 1 one_pos).mono fun n h => by linarith
  have tq : ∀ q : ℚ, 0 < q → Tendsto (fun n => Th (S n) (a n * q) / Th (S n) (a n)) atTop (𝓝 1) := fun q q0 => by
    refine (cr q (by exact_mod_cast q0)).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ inv2)
    filter_upwards [eventually_ge_atTop (Encodable.encode q), sm q] with n h1 h2
    rw [dist_comm]
    exact (c2 n _ h1 q (Encodable.encodek q) q0 h2).le
  have tk : ∀ k : ℝ, 0 < k → Tendsto (fun n => Th (S n) ((L n : ℝ)⁻¹ * k) / Th (S n) (L n : ℝ)⁻¹) atTop (𝓝 1) := fun k k0 => by
    obtain ⟨q1, h1, h2⟩ := exists_rat_btwn k0
    obtain ⟨q2, h3, h4⟩ := exists_rat_btwn (lt_add_one k)
    have q1p : 0 < q1 := by exact_mod_cast h1
    have q2p : 0 < q2 := by exact_mod_cast (k0.trans h3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tq q1 q1p) (tq q2 q2p) ?_ ?_
    · filter_upwards [sm k] with n hn
      exact div_le_div_of_nonneg_right (Th_mono (F n) (mul_pos (ap n) h1).le (mul_le_mul_of_nonneg_left h2.le (ap n).le) hn.le) (tp n).le
    · filter_upwards [sm q2] with n hn
      exact div_le_div_of_nonneg_right (Th_mono (F n) (mul_pos (ap n) k0).le (mul_le_mul_of_nonneg_left h3.le (ap n).le) hn.le) (tp n).le
  -- the lattice term
  have te : Tendsto (fun n => (L n : ℝ)⁻¹ ^ 2 / Th (S n) (L n : ℝ)⁻¹ * Fh (S n) ![Real.pi / 2, 0, 0, 0]) atTop (𝓝 0) := by
    obtain ⟨c, c0, low⟩ := zeta_low
    have cI : 0 ≤ cIR := cIR_nonneg
    have u : Tendsto (fun n => 65536 * cIR / c * (a n ^ 2 * (1 + Real.log (1 / a n))) * (Th (S n) (a n) / zc (critHat (ρ n) (Jc (ρ' n))) (a n))⁻¹) atTop (𝓝 0) := by
      have := ((log_small ap a0).const_mul (65536 * cIR / c)).mul (r1.inv₀ one_ne_zero)
      simpa using this
    refine squeeze_zero (fun n => mul_nonneg (div_nonneg (sq_nonneg _) (tp n).le) (Fh_nonneg (F n) _)) (fun n => ?_) u
    have Jp := (M n).Jpos
    have b1 : Fh (S n) ![Real.pi / 2, 0, 0, 0] ≤ 65536 * GJ (ρ' n) (Jc (ρ' n)) 0 := by
      have := TJ_bd (hρ n) (hL n) (fin n) (bd n) (Jlt n) (k := Real.pi / 2) (by positivity) (by linarith)
      unfold Th at this
      rw [Real.cos_pi_div_two] at this
      linarith
    have b2 : Jc (ρ' n) * GJ (ρ' n) (Jc (ρ' n)) 0 ≤ cIR := (M n).nice.S0
    have z1 := low (M n) (ap n) (a1 n)
    have l0 : 0 ≤ Real.log (1 / a n) := Real.log_nonneg (by rw [le_div_iff₀ (ap n), one_mul]; exact a1 n)
    rw [zeta_eq, div_le_iff₀ (by linarith)] at z1
    have t0 := tp n
    have z0 := zp n
    have an := ap n
    change a n ^ 2 / Th (S n) (a n) * _ ≤ _
    set z := zc (critHat (ρ n) (Jc (ρ' n))) (a n)
    set ℓ := Real.log (1 / a n)
    have key : GJ (ρ' n) (Jc (ρ' n)) 0 / z ≤ cIR / c * (1 + ℓ) := by
      rw [div_le_iff₀ z0, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ c0]
      refine le_of_mul_le_mul_left ?_ Jp
      calc Jc (ρ' n) * (GJ (ρ' n) (Jc (ρ' n)) 0 * c) = Jc (ρ' n) * GJ (ρ' n) (Jc (ρ' n)) 0 * c := by ring
        _ ≤ cIR * (Jc (ρ' n) * z * (1 + ℓ)) := mul_le_mul b2 z1 c0.le cI
        _ = _ := by ring
    calc a n ^ 2 / Th (S n) (a n) * Fh (S n) ![Real.pi / 2, 0, 0, 0] ≤ a n ^ 2 / Th (S n) (a n) * (65536 * GJ (ρ' n) (Jc (ρ' n)) 0) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = 65536 * a n ^ 2 * (Th (S n) (a n) / z)⁻¹ * (GJ (ρ' n) (Jc (ρ' n)) 0 / z) := by field_simp
      _ ≤ 65536 * a n ^ 2 * (Th (S n) (a n) / z)⁻¹ * (cIR / c * (1 + ℓ)) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring
  have B := scale_lim F s0 L1 hLt tk te hm k
  have N0 : ∀ n, 0 < nrmL (S n) (L n) := fun n => mul_pos (tp n) (by have := L0 n; positivity)
  have err : Tendsto (fun n => BB (S n) (L n / m) k / nrmL (S n) (L n) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := B.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [mul_zero] at this
  have d : Tendsto (fun n => BB (GJ (ρ' n) (Jc (ρ' n))) (L n / m) k / nrmL (S n) (L n) - BB (S n) (L n / m) k / nrmL (S n) (L n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ err
    filter_upwards [eventually_ge_atTop (nrm k + 1)] with n hn
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (N0 n), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (N0 n).le
    unfold BB
    rw [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
    rw [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    rw [mul_one_div]
    refine c3 n _ (mem_zb.2 (nrm_le.2 fun i => ?_))
    have p := mem_Ico.1 (Fintype.mem_piFinset.1 hy i)
    have q := mem_Ico.1 (Fintype.mem_piFinset.1 hz i)
    have ki := le_nrm k i
    have ML : L n / m ≤ L n := Nat.div_le_self _ _
    set M := L n / m
    change (y i - z i + (M : ℤ) * k i).natAbs ≤ _
    have t1 : (y i - z i).natAbs ≤ M := by omega
    have t2 : ((M : ℤ) * k i).natAbs ≤ M * nrm k := by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ ki
    calc _ ≤ M + M * nrm k := (Int.natAbs_add_le _ _).trans (add_le_add t1 t2)
      _ = (nrm k + 1) * M := by ring
      _ ≤ n * L n := Nat.mul_le_mul hn ML
  have := (B.add d).mul r1
  rw [add_zero, mul_one] at this
  have gen : ∀ A B t z l : ℝ, t ≠ 0 → z ≠ 0 → l ≠ 0 → (B / (t * l) + (A / (t * l) - B / (t * l))) * (t / z) = A / (z * l) := fun A B t z l h1 h2 h3 => by field_simp; ring
  exact this.congr fun n => gen _ _ _ _ _ (tp n).ne' (zp n).ne' (pow_ne_zero 6 (L0 n).ne')

end RealTime.Gap
