import DSTriviality.SmallFlat
import DSTriviality.InfraAll

/-!
# The critical two-point function has a limit profile at all scales

`theta_lim`: the numbers `θ(2^{-j})` of the critical model (the function `ζ` of the paper at the momenta `2^{-j}`) decrease to a limit `Z ≥ 0` with `J_c Z ≤ 1`.
`blocks_seq`, `blocks_T`: if `Z > 0`, then the block averages of the critical two-point function converge to `Z` times those of the massless propagator along **every** sequence of scales.
`decay_of_blocks`: then `G_c(x) 4π²|x|² → Z` as `|x| → ∞`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Scale

open DSTriviality DSTriviality.Flat DSTriviality.Hankel
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm nrm_zero chiB)
open DSTriviality.Spin (Law gV)
open DSTriviality.GS (LiebLaw)
open FlatTriviality (sq2)

variable {ρ : Measure ℝ}

/-- **Block averages at every scale** for a sequence of critical laws, if the numbers `θ` tend to `T > 0` at small momenta, uniformly in the law. -/
theorem blocks_seq {ρ : ℕ → Measure ℝ} (hρ : ∀ n, Law (ρ n)) (hL : ∀ n, LiebLaw (ρ n)) (fin : ∀ n J x, SS (ρ n) J x ≠ ∞) (bd : ∀ n, BddAbove (Sub (ρ n)))
    {U : ℕ → Ultrafilter ℝ≥0} {Tc : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {T B : ℝ} (hU : ∀ n, (U n : Filter ℝ≥0) ≤ 𝓝[<] (Jc (ρ n))) (hT : ∀ n j, Tendsto (fun J => TJ (ρ n) J j) (U n) (𝓝 (Tc n j)))
    (c0 : ∀ n, 0 < c n) (lo : ∀ n (j : ℕ), c n / (1 + j) ≤ Tc n j) (T0 : 0 < T) (hl : ∀ i : ℕ → ℕ, Tendsto i atTop atTop → Tendsto (fun n => Tc n (i n)) atTop (𝓝 T))
    (hB : ∀ n, GJ (ρ n) (Jc (ρ n)) 0 ≤ B) {L : ℕ → ℕ} (hLt : Tendsto L atTop atTop) {m : ℕ} (hm : 1 ≤ m) (k : Z4) :
    Tendsto (fun n => BB (GJ (ρ n) (Jc (ρ n))) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (T * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))) := by
  have Tp : ∀ n j, 0 < Tc n j := fun n j => (by have := c0 n; positivity : 0 < c n / (1 + (j : ℝ))).trans_le (lo n j)
  have pi3 := Real.pi_gt_three
  choose J J1 J2 J3 using fun n => pick (hρ n) (hL n) (fin n) (bd n) (hU n) (hT n) (c0 n) (lo n) n (L n)
  set S : ℕ → Z4 → ℝ := fun n => GJ (ρ n) (J n) with hS
  have FS : ∀ n, Fld (S n) := fun n => fld_J (hρ n) (hL n) (fin n) (bd n) (J1 n)
  have s0 : ∀ n, 0 < S n 0 := fun n => by
    have a := J3 n 0 (mem_zb.2 (by rw [nrm_zero]; omega))
    by_contra h
    have z : GJ (ρ n) (J n) 0 = 0 := le_antisymm (not_lt.1 h) ENNReal.toReal_nonneg
    rw [z, sub_zero, zero_div] at a
    exact absurd (abs_nonpos_iff.1 a) (GJ_pos (hρ n) (hL n) (fin n) (bd n) 0).ne'
  set j : ℕ → ℕ := fun n => Nat.log 2 (L n) with hj
  have jt : Tendsto j atTop atTop := tendsto_atTop_atTop.2 fun b => by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 hLt (2 ^ b)
    exact ⟨N, fun n hn => Nat.le_log_of_pow_le one_lt_two (hN n hn)⟩
  -- the approximation of `θ`
  have ap : ∀ i : ℕ → ℕ, Tendsto i atTop atTop → (∀ᶠ n in atTop, i n ≤ 2 * j n + n) → Tendsto (fun n => TJ (ρ n) (J n) (i n)) atTop (𝓝 T) := fun i it hi => by
    have a : Tendsto (fun n => TJ (ρ n) (J n) (i n) / Tc n (i n)) atTop (𝓝 1) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (hi.mono fun n h => J2 n _ h) ?_)
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have := a.mul (hl i it)
    rw [one_mul] at this
    exact this.congr fun n => div_mul_cancel₀ _ (Tp n _).ne'
  have th : ∀ q : ℝ, 0 < q → Tendsto (fun n => Th (S n) ((L n : ℝ)⁻¹ * q)) atTop (𝓝 T) := fun q q0 => by
    obtain ⟨r1, h1⟩ := pow_unbounded_of_one_lt q (one_lt_two (α := ℝ))
    obtain ⟨r2, h2⟩ := pow_unbounded_of_one_lt (2 / q) (one_lt_two (α := ℝ))
    set r := r1 + r2 + 1 with hr
    have h1 : q ≤ 2 ^ r := h1.le.trans (pow_le_pow_right₀ one_le_two (by omega))
    have h2 : 2 / q ≤ 2 ^ r := h2.le.trans (pow_le_pow_right₀ one_le_two (by omega))
    rw [div_le_iff₀ q0] at h2
    have u := ap (fun n => j n + r) (tendsto_atTop_mono (fun n => Nat.le_add_right _ _) jt) (by filter_upwards [jt.eventually_ge_atTop r] with n hn; omega)
    have v := ap (fun n => j n - r) ((tendsto_sub_atTop_nat r).comp jt) (Eventually.of_forall fun n => by omega)
    have B : ∀ᶠ n in atTop, TJ (ρ n) (J n) (j n + r) ≤ Th (S n) ((L n : ℝ)⁻¹ * q) ∧ Th (S n) ((L n : ℝ)⁻¹ * q) ≤ TJ (ρ n) (J n) (j n - r) := by
      filter_upwards [jt.eventually_ge_atTop r, hLt.eventually_ge_atTop 1] with n hn L1
      have L0 : (0 : ℝ) < L n := by exact_mod_cast L1
      have a1 : ((2 : ℝ) ^ (j n + 1))⁻¹ ≤ (L n : ℝ)⁻¹ := inv_anti₀ L0 (by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (L n)).le)
      have a2 : (L n : ℝ)⁻¹ ≤ ((2 : ℝ) ^ j n)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
      have p1 : ((2 : ℝ) ^ (j n + r))⁻¹ ≤ (L n : ℝ)⁻¹ * q := by
        have e2 : ((2 : ℝ) ^ (j n + r))⁻¹ = ((2 : ℝ) ^ (j n + 1))⁻¹ * (2 / 2 ^ r) := by
          rw [pow_add, pow_succ, mul_inv, mul_inv]
          generalize ((2 : ℝ) ^ r) = u
          ring
        rw [e2]
        exact mul_le_mul a1 (by rw [div_le_iff₀ (by positivity)]; linarith) (by positivity) (inv_pos.2 L0).le
      have p2 : (L n : ℝ)⁻¹ * q ≤ ((2 : ℝ) ^ (j n - r))⁻¹ := by
        calc _ ≤ ((2 : ℝ) ^ j n)⁻¹ * 2 ^ r := mul_le_mul a2 h1 q0.le (by positivity)
          _ = _ := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
            rw [hm, Nat.add_sub_cancel, pow_add]; field_simp
      exact ⟨Th_mono (FS n) (two_inv _).1.le p1 (p2.trans (two_inv _).2), Th_mono (FS n) ((two_inv _).1.le.trans p1) p2 (two_inv _).2⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' u v (B.mono fun _ h => h.1) (B.mono fun _ h => h.2)
  have Bl := blocks_Z T0 FS s0 (B := 131072 * B)
    (fun n => mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono (fin n _ _) (SS_le (hρ n) (J1 n).le 0)).trans (hB n)) (by norm_num)) hLt th hm k
  have err : Tendsto (fun n => BB (S n) (L n / m) k / (L n : ℝ) ^ 6 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := Bl.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [mul_zero] at this
  have d : Tendsto (fun n => BB (GJ (ρ n) (Jc (ρ n))) (L n / m) k / (L n : ℝ) ^ 6 - BB (S n) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ err
    filter_upwards [eventually_ge_atTop (nrm k + 1)] with n hn
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (L n : ℝ) ^ 6), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold BB
    rw [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
    rw [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    rw [mul_one_div]
    refine J3 n _ (mem_zb.2 (nrm_le.2 fun i => ?_))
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
  have := Bl.add d
  rw [add_zero] at this
  exact this.congr fun n => by ring

section crit
variable (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
include hρ hL fin bd

/-- The infrared bound for `θ` at the critical coupling. -/
lemma theta_up {U : Ultrafilter ℝ≥0} {Tc : ℕ → ℝ} (hU : (U : Filter ℝ≥0) ≤ 𝓝[<] (Jc ρ)) (hT : ∀ j, Tendsto (fun J => TJ ρ J j) U (𝓝 (Tc j))) (j : ℕ) :
    Jc ρ * Tc j ≤ 2 - Real.cos ((2 : ℝ) ^ j)⁻¹ := by
  have J0 := Jc_pos hρ hL fin bd
  have l : Tendsto (fun J : ℝ≥0 => (J : ℝ) * TJ ρ J j) U (𝓝 (Jc ρ * Tc j)) :=
    ((NNReal.continuous_coe.tendsto _).mono_left (hU.trans nhdsWithin_le_nhds)).mul (hT j)
  refine le_of_tendsto l ?_
  have e1 : ∀ᶠ J in (U : Filter ℝ≥0), J < Jc ρ := hU self_mem_nhdsWithin
  have e2 : ∀ᶠ J in (U : Filter ℝ≥0), 0 < J := hU (nhdsWithin_le_nhds (lt_mem_nhds J0))
  filter_upwards [e1, e2] with J h1 h2
  exact ir_axis hρ h2 (lt_Jc hρ hL fin bd h1) _

omit hρ hL fin bd in
lemma cos_lim : Tendsto (fun j : ℕ => 2 - Real.cos ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 1) := by
  have l2 : Tendsto (fun j : ℕ => 2 - Real.cos ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 (2 - Real.cos 0)) :=
    ((Real.continuous_cos.tendsto 0).comp (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))))).const_sub 2
  rwa [Real.cos_zero, show (2 : ℝ) - 1 = 1 by norm_num] at l2

/-- The limit of `θ` at the critical coupling, and the infrared bound for it. -/
lemma theta_lim {U : Ultrafilter ℝ≥0} {Tc : ℕ → ℝ} (hU : (U : Filter ℝ≥0) ≤ 𝓝[<] (Jc ρ)) (hT : ∀ j, Tendsto (fun J => TJ ρ J j) U (𝓝 (Tc j)))
    (anti : Antitone Tc) (Tn : ∀ j, 0 ≤ Tc j) : ∃ T : ℝ, 0 ≤ T ∧ Jc ρ * T ≤ 1 ∧ Tendsto Tc atTop (𝓝 T) := by
  have h : Tendsto Tc atTop (𝓝 (⨅ j, Tc j)) := tendsto_atTop_ciInf anti ⟨0, by rintro _ ⟨j, rfl⟩; exact Tn j⟩
  exact ⟨⨅ j, Tc j, ge_of_tendsto' h Tn, le_of_tendsto_of_tendsto' (h.const_mul (Jc ρ : ℝ)) cos_lim (theta_up hρ hL fin bd hU hT), h⟩

/-- **Block averages at every scale**, if the limit `T` of `θ` is positive. -/
theorem blocks_T {U : Ultrafilter ℝ≥0} {Tc : ℕ → ℝ} {c T : ℝ} (hU : (U : Filter ℝ≥0) ≤ 𝓝[<] (Jc ρ)) (hT : ∀ j, Tendsto (fun J => TJ ρ J j) U (𝓝 (Tc j)))
    (c0 : 0 < c) (lo : ∀ j : ℕ, c / (1 + j) ≤ Tc j) (T0 : 0 < T) (hl : Tendsto Tc atTop (𝓝 T)) {L : ℕ → ℕ} (hLt : Tendsto L atTop atTop) {m : ℕ} (hm : 1 ≤ m) (k : Z4) :
    Tendsto (fun n => BB (GJ ρ (Jc ρ)) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (T * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))) :=
  blocks_seq (ρ := fun _ => ρ) (fun _ => hρ) (fun _ => hL) (fun _ => fin) (fun _ => bd) (U := fun _ => U) (Tc := fun _ => Tc) (c := fun _ => c) (fun _ => hU) (fun _ => hT) (fun _ => c0) (fun _ => lo) T0
    (fun _ it => hl.comp it) (fun _ => le_rfl) hLt hm k

end crit

/-- **Pointwise limits from block averages**, for a sequence of two-point functions. -/
lemma decay_seq {G : ℕ → Z4 → ℝ} (M : ∀ n, Mon (G n)) {T : ℝ} (T0 : 0 < T)
    (hb : ∀ ns L : ℕ → ℕ, Tendsto ns atTop atTop → Tendsto L atTop atTop → ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (G (ns n)) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (T * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))))
    {x₀ : ℕ → Z4} (hx₀ : Tendsto x₀ atTop cofinite) : Tendsto (fun n => G n (x₀ n) * (4 * Real.pi ^ 2 * sq2 (x₀ n))) atTop (𝓝 T) := by
  have pi0 := Real.pi_pos
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  set x : ℕ → Z4 := fun n => x₀ (ns n) with hxd
  have hx : Tendsto x atTop cofinite := hx₀.comp hns
  -- the sup norms tend to infinity
  have hn : Tendsto (fun n => nrm (x n)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have f : ((zb b : Finset Z4) : Set Z4)ᶜ ∈ (cofinite : Filter Z4) := (zb b).finite_toSet.compl_mem_cofinite
    filter_upwards [hx f] with n h
    by_contra k
    exact h (mem_coe.2 (mem_zb.2 (by omega)))
  -- the directions converge along a subsequence
  set v : ℕ → Fin 4 → ℝ := fun n j => (x n j : ℝ) / nrm (x n) with hv
  have vb : ∀ n, v n ∈ Set.Icc (fun _ => -1 : Fin 4 → ℝ) fun _ => 1 := fun n => by
    have : ∀ j, |v n j| ≤ 1 := fun j => by
      have h : |(x n j : ℝ)| ≤ nrm (x n) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast le_nrm (x n) j
      rw [hv]; dsimp only
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact div_le_one_of_le₀ h (Nat.cast_nonneg _)
    exact ⟨fun j => (abs_le.1 (this j)).1, fun j => (abs_le.1 (this j)).2⟩
  obtain ⟨u, -, s, hs, lu⟩ := isCompact_Icc.tendsto_subseq vb
  refine ⟨s, ?_⟩
  set L : ℕ → ℕ := fun n => nrm (x (s n)) with hLd
  have Lt : Tendsto L atTop atTop := hn.comp hs.tendsto_atTop
  have lj : ∀ j, Tendsto (fun n => (x (s n) j : ℝ) / L n) atTop (𝓝 (u j)) := fun j => (tendsto_pi_nhds.1 lu) j
  have sl : Tendsto (fun n => ∑ j, ((x (s n) j : ℝ) / L n) ^ 2) atTop (𝓝 (∑ j, u j ^ 2)) := tendsto_finsetSum _ fun j _ => (lj j).pow 2
  have s1 : 1 ≤ ∑ j, u j ^ 2 := by
    refine ge_of_tendsto sl ?_
    filter_upwards [Lt.eventually_ge_atTop 1] with n h1
    have L0 : (0 : ℝ) < L n := by exact_mod_cast h1
    have hL : L n = nrm (x (s n)) := rfl
    obtain ⟨i, hi⟩ : ∃ i, (x (s n) i).natAbs = L n := by
      by_contra! k
      have : nrm (x (s n)) ≤ L n - 1 := nrm_le.2 fun i => by have := k i; have := le_nrm (x (s n)) i; omega
      omega
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j => ((x (s n) j : ℝ) / L n) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
    have e : ((x (s n) i : ℝ)) ^ 2 = (L n : ℝ) ^ 2 := by
      rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, hi]; norm_cast
    rw [div_pow, e, div_self (by positivity)]
  have u0 : u ≠ 0 := by rintro rfl; norm_num at s1
  -- the limit at a point
  set N : ℕ → ℝ := fun n => T * ((max 1 (L n) : ℕ) : ℝ) ^ 6 with hN
  have N0 : ∀ n, 0 < N n := fun n => by
    have : (0 : ℝ) < ((max 1 (L n) : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
    simp only [hN]; positivity
  have LN : ∀ᶠ n in atTop, N n = T * (L n : ℝ) ^ 6 := (Lt.eventually_ge_atTop 1).mono fun n h => by simp only [hN]; rw [max_eq_right h]
  have p := point_limS (S := fun n => G (ns (s n))) (fun n => M _) Lt N0 (fun m hm k => by
    have := (hb (fun n => ns (s n)) L (hns.comp hs.tendsto_atTop) Lt m hm k).const_mul T⁻¹
    rw [inv_mul_cancel_left₀ T0.ne'] at this
    refine this.congr' (LN.mono fun n h => ?_)
    dsimp only
    rw [h, inv_mul_eq_div, div_div, mul_comm T]) u0 lj
  have q := (p.mul sl).const_mul (4 * Real.pi ^ 2 * T)
  have e : 4 * Real.pi ^ 2 * T * (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2) * ∑ j, u j ^ 2) = T := by
    have : 0 < ∑ j, u j ^ 2 := by linarith
    field_simp
  rw [e] at q
  refine q.congr' ?_
  filter_upwards [LN, Lt.eventually_ge_atTop 1] with n h h1
  have L0 : (0 : ℝ) < L n := by exact_mod_cast h1
  have e2 : ∑ j, ((x (s n) j : ℝ) / L n) ^ 2 = sq2 (x (s n)) / (L n : ℝ) ^ 2 := by unfold sq2; rw [sum_div]; exact sum_congr rfl fun j _ => div_pow _ _ _
  rw [h, e2]
  change _ = G (ns (s n)) (x (s n)) * (4 * Real.pi ^ 2 * sq2 (x (s n)))
  field_simp

/-- **Pointwise limits from block averages.** -/
lemma decay_of_blocks {G : Z4 → ℝ} (M : Mon G) {T : ℝ} (T0 : 0 < T)
    (hb : ∀ L : ℕ → ℕ, Tendsto L atTop atTop → ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB G (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (T * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)))) :
    Tendsto (fun x => G x * (4 * Real.pi ^ 2 * sq2 x)) cofinite (𝓝 T) := by
  have : IsCountablyGenerated (cofinite : Filter Z4) := by
    rw [← (Encodable.encode_injective (α := Z4)).comap_cofinite_eq, Nat.cofinite_eq_atTop]; infer_instance
  exact tendsto_of_seq_tendsto fun _ hx => decay_seq (G := fun _ => G) (fun _ => M) T0 (fun _ L _ hL => hb L hL) hx

end RealTime.Scale
