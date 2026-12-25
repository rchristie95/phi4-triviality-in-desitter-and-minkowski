module

public import DSTriviality.ScaleLim
public import DSTriviality.BadScale
public import DSTriviality.CovFree
public import DSTriviality.DCPLow

/-!
# The critical two-point function at most scales

`crit_free`: there is a set `E ⊂ ℕ` of density zero such that at the critical coupling the covariances of the smeared fields at scales `L_n → ∞` with
`⌊log₂ L_n⌋ ∉ E` converge to the covariance of the massless free field.  Below the critical coupling the two-point function is summable and has a Fourier
transform; `θ` at the critical coupling is a limit of the functions `θ` below it.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Hankel FlatTriviality
open Spin (Law gInf gV)
open GS (LiebLaw)

variable {ρ : Measure ℝ}

section crit
variable (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
include hρ hL fin bd

/-- Continuity from below at the critical coupling. -/
lemma SS_left (x : Z4) : Tendsto (fun J => GJ ρ J x) (𝓝[<] (Jc ρ)) (𝓝 (GJ ρ (Jc ρ) x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have l := gV_lim (J := Jc ρ) hρ (fin _) (V := zb) (fun _ => subset_rfl) x 0
    rw [sub_zero] at l
    obtain ⟨m, hm⟩ := (l.eventually_const_lt ha).exists
    have c := ((gV_cont hρ (zb m) x 0).tendsto (Jc ρ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (Jc ρ)))
    filter_upwards [c.eventually_const_lt hm] with J hJ
    have := gV_le_lim hρ (fin J) (zb m) x 0
    rw [sub_zero] at this
    exact hJ.trans_le this
  · filter_upwards [self_mem_nhdsWithin] with J hJ
    exact (ENNReal.toReal_mono (fin _ _) (SS_le hρ (le_of_lt hJ) x)).trans_lt ha

lemma GJ_pos (x : Z4) : 0 < GJ ρ (Jc ρ) x := by
  have k := low_crit hρ hL fin bd (r := 4 * nrm x) (v := x) le_rfl
  by_contra h
  have z : GJ ρ (Jc ρ) x = 0 := le_antisymm (not_lt.1 h) ENNReal.toReal_nonneg
  unfold GJ at z
  rw [z, mul_zero, mul_zero] at k
  linarith

/-- `θ` at the scale `2^j`. -/
noncomputable def TJ (ρ : Measure ℝ) (J : ℝ≥0) (j : ℕ) : ℝ := Th (GJ ρ J) ((2 : ℝ) ^ j)⁻¹

omit hρ hL fin bd in
lemma two_inv (j : ℕ) : 0 < ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ Real.pi :=
  ⟨by positivity, (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans (by linarith [Real.pi_gt_three])⟩

lemma fld_J {J : ℝ≥0} (hJ : J < Jc ρ) : Fld (GJ ρ J) := fld_of hρ (lt_Jc hρ hL fin bd hJ)

lemma TJ_anti {J : ℝ≥0} (hJ : J < Jc ρ) : Antitone (TJ ρ J) := fun i j h =>
  Th_mono (fld_J hρ hL fin bd hJ) (two_inv j).1.le (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)) (two_inv i).2

lemma TJ_bd {J : ℝ≥0} (hJ : J < Jc ρ) {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ Real.pi) : Th (GJ ρ J) k ≤ 131072 * GJ ρ (Jc ρ) 0 :=
  (Th_bd (fld_J hρ hL fin bd hJ) k0 k1).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (fin _ _) (SS_le hρ hJ.le 0)) (by norm_num))

/-- `θ` at the critical coupling. -/
theorem crit_theta (hD : DCPLaw ρ) : ∃ (U : Ultrafilter ℝ≥0) (Tc : ℕ → ℝ) (c : ℝ), (U : Filter ℝ≥0) ≤ 𝓝[<] (Jc ρ) ∧ (∀ j, Tendsto (fun J => TJ ρ J j) U (𝓝 (Tc j))) ∧
    Antitone Tc ∧ 0 < c ∧ ∀ j : ℕ, c / (1 + j) ≤ Tc j := by
  have nb : (𝓝[<] (Jc ρ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Jc_pos hρ hL fin bd⟩
  set U := Ultrafilter.of (𝓝[<] (Jc ρ)) with hU
  have hU : (U : Filter ℝ≥0) ≤ 𝓝[<] (Jc ρ) := Ultrafilter.of_le _
  have lt : ∀ᶠ J in (U : Filter ℝ≥0), J < Jc ρ := hU self_mem_nhdsWithin
  have ex : ∀ j, ∃ t, Tendsto (fun J => TJ ρ J j) U (𝓝 t) := fun j => by
    have : ((U.map fun J => TJ ρ J j : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 (131072 * GJ ρ (Jc ρ) 0)) := le_principal_iff.2 (by
      change ∀ᶠ J in (U : Filter ℝ≥0), _
      filter_upwards [lt] with J hJ
      exact ⟨Th_nonneg (fld_J hρ hL fin bd hJ) _, TJ_bd hρ hL fin bd hJ (two_inv j).1.le (two_inv j).2⟩)
    obtain ⟨z, _, h⟩ := isCompact_Icc.ultrafilter_le_nhds _ this
    exact ⟨z, h⟩
  choose Tc hT using ex
  have anti : Antitone Tc := fun i j h => le_of_tendsto_of_tendsto (hT j) (hT i) (lt.mono fun J hJ => TJ_anti hρ hL fin bd hJ h)
  have Tn : ∀ j, 0 ≤ Tc j := fun j => ge_of_tendsto (hT j) (lt.mono fun J hJ => Th_nonneg (fld_J hρ hL fin bd hJ) _)
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, C1p, -, -, -, F⟩ := facts_crit hρ hL fin bd
  obtain ⟨c, c0, low⟩ := low_log hρ hL hD fin bd C1p.le F.C1
  set K := 16 * 9 ^ 4 * (Real.pi ^ 2 / 4 * ∫ q, pb q) / (2 * Real.pi) ^ 4 with hK
  have K0 : 0 ≤ K := by
    have : 0 ≤ ∫ q, pb q := integral_nonneg pb_nonneg
    positivity
  have p2 : ∀ᶠ J in (U : Filter ℝ≥0), 0 < GJ ρ J 0 := ((SS_left hρ hL fin bd 0).mono_left hU).eventually_const_lt (GJ_pos hρ hL fin bd 0)
  have key : ∀ i : ℕ, chiB (GJ ρ (Jc ρ)) (4 * 2 ^ i) ≤ K * ((2 ^ (i + 3) : ℝ) ^ 2 * Tc (i + 3)) := fun i => by
    have l : Tendsto (fun J => chiB (GJ ρ J) (4 * 2 ^ i)) U (𝓝 (chiB (GJ ρ (Jc ρ)) (4 * 2 ^ i))) :=
      tendsto_finsetSum _ fun v _ => (SS_left hρ hL fin bd v).mono_left hU
    refine le_of_tendsto_of_tendsto l (((hT (i + 3)).const_mul _).const_mul K) ?_
    filter_upwards [lt, p2] with J hJ h0
    have := chi_Th (fld_J hρ hL fin bd hJ) h0 (r := 4 * 2 ^ i) (M := 2 ^ (i + 3)) Nat.one_le_two_pow (by rw [pow_add]; omega)
    push_cast at this
    exact this
  obtain ⟨R0, hR⟩ := eventually_atTop.1 low
  set D := Jc ρ * K * 64 + 1 with hDd
  have D0 : 0 < D := by have : (0 : ℝ) ≤ Jc ρ := NNReal.coe_nonneg _; positivity
  have lo : ∀ i, R0 ≤ i → c / (D * (1 + i)) ≤ Tc (i + 3) := fun i hi => by
    have a := hR (2 ^ i) (hi.trans Nat.lt_two_pow_self.le)
    have b := mul_le_mul_of_nonneg_left (key i) (NNReal.coe_nonneg (Jc ρ))
    have e := a.trans b
    push_cast at e
    rw [Real.log_pow] at e
    have x0 : (0 : ℝ) < (2 ^ i) ^ 2 := by positivity
    have l2 : (i : ℝ) * Real.log 2 ≤ i := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])
    have l1 : 0 ≤ (i : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
    have e2 : c / (1 + i) ≤ (D - 1) * Tc (i + 3) := by
      refine le_of_mul_le_mul_left ?_ x0
      calc (2 ^ i : ℝ) ^ 2 * (c / (1 + i)) = c * (2 ^ i) ^ 2 / (1 + i) := by ring
        _ ≤ c * (2 ^ i) ^ 2 / (1 + i * Real.log 2) := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
        _ ≤ _ := e
        _ = _ := by rw [hDd, pow_add]; ring
    rw [mul_comm D, ← div_div, div_le_iff₀ D0]
    linarith [Tn (i + 3)]
  refine ⟨U, Tc, c / (D * (4 + R0)), hU, hT, anti, by positivity, fun j => ?_⟩
  rw [div_div]
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have R1 : (0 : ℝ) ≤ R0 := Nat.cast_nonneg _
  by_cases h : R0 + 3 ≤ j
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ j)
    refine le_trans (div_le_div_of_nonneg_left c0.le (by positivity) ?_) (lo i (by omega))
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg R1 i0]) D0.le
  · refine le_trans (div_le_div_of_nonneg_left c0.le (by positivity) ?_) ((lo R0 le_rfl).trans (anti (by omega)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg R1 j0]) D0.le

/-- A coupling below the critical one that is good enough at scale `L`. -/
lemma pick {U : Ultrafilter ℝ≥0} {Tc : ℕ → ℝ} {c : ℝ} (hU : (U : Filter ℝ≥0) ≤ 𝓝[<] (Jc ρ)) (hT : ∀ j, Tendsto (fun J => TJ ρ J j) U (𝓝 (Tc j)))
    (c0 : 0 < c) (lo : ∀ j : ℕ, c / (1 + j) ≤ Tc j) (n L : ℕ) :
    ∃ J, J < Jc ρ ∧ (∀ i ≤ 2 * Nat.log 2 L + n, |TJ ρ J i / Tc i - 1| ≤ 1 / (n + 2)) ∧ ∀ x ∈ zb (n * L), |GJ ρ (Jc ρ) x - GJ ρ J x| ≤ GJ ρ J x / (n + 1) := by
  have Tp : ∀ j, 0 < Tc j := fun j => (by positivity : 0 < c / (1 + (j : ℝ))).trans_le (lo j)
  have a : ∀ᶠ J in (U : Filter ℝ≥0), J < Jc ρ := hU self_mem_nhdsWithin
  have b : ∀ᶠ J in (U : Filter ℝ≥0), ∀ i ∈ range (2 * Nat.log 2 L + n + 1), |TJ ρ J i / Tc i - 1| ≤ 1 / (n + 2) := (eventually_all_finset _).2 fun i _ => by
    have l := (((hT i).div_const (Tc i)).sub_const 1).abs
    rw [div_self (Tp i).ne', sub_self, abs_zero] at l
    exact (l.eventually_lt_const (by positivity : (0 : ℝ) < 1 / (n + 2))).mono fun J h => h.le
  have d : ∀ᶠ J in (U : Filter ℝ≥0), ∀ x ∈ zb (n * L), |GJ ρ (Jc ρ) x - GJ ρ J x| ≤ GJ ρ J x / (n + 1) := (eventually_all_finset _).2 fun x _ => by
    have l := (SS_left hρ hL fin bd x).mono_left hU
    have l1 := (l.const_sub (GJ ρ (Jc ρ) x)).abs
    rw [sub_self, abs_zero] at l1
    have p : 0 < GJ ρ (Jc ρ) x / (n + 1) := div_pos (GJ_pos hρ hL fin bd x) (by positivity)
    exact (l1.eventually_lt (l.div_const _) p).mono fun J h => h.le
  obtain ⟨J, h1, h2, h3⟩ := (a.and (b.and d)).exists
  exact ⟨J, h1, fun i hi => h2 i (mem_range.2 (by omega)), h3⟩

/-- The susceptibility in a box at the critical coupling. -/
lemma chi_Tc {U : Ultrafilter ℝ≥0} {Tc : ℕ → ℝ} (hU : (U : Filter ℝ≥0) ≤ 𝓝[<] (Jc ρ)) (hT : ∀ j, Tendsto (fun J => TJ ρ J j) U (𝓝 (Tc j))) (i : ℕ) :
    chiB (GJ ρ (Jc ρ)) (4 * 2 ^ i) ≤ 16 * 9 ^ 4 * (Real.pi ^ 2 / 4 * ∫ q, pb q) / (2 * Real.pi) ^ 4 * ((2 ^ (i + 3) : ℝ) ^ 2 * Tc (i + 3)) := by
  have lt : ∀ᶠ J in (U : Filter ℝ≥0), J < Jc ρ := hU self_mem_nhdsWithin
  have p2 : ∀ᶠ J in (U : Filter ℝ≥0), 0 < GJ ρ J 0 := ((SS_left hρ hL fin bd 0).mono_left hU).eventually_const_lt (GJ_pos hρ hL fin bd 0)
  have l : Tendsto (fun J => chiB (GJ ρ J) (4 * 2 ^ i)) U (𝓝 (chiB (GJ ρ (Jc ρ)) (4 * 2 ^ i))) :=
    tendsto_finsetSum _ fun v _ => (SS_left hρ hL fin bd v).mono_left hU
  refine le_of_tendsto_of_tendsto l (((hT (i + 3)).const_mul _).const_mul _) ?_
  filter_upwards [lt, p2] with J hJ h0
  have := chi_Th (fld_J hρ hL fin bd hJ) h0 (r := 4 * 2 ^ i) (M := 2 ^ (i + 3)) Nat.one_le_two_pow (by rw [pow_add]; omega)
  push_cast at this
  exact this

/-- **Block averages at the scales where `θ` varies slowly.** -/
theorem blocks_of {U : Ultrafilter ℝ≥0} {Tc : ℕ → ℝ} {c : ℝ} (hU : (U : Filter ℝ≥0) ≤ 𝓝[<] (Jc ρ)) (hT : ∀ j, Tendsto (fun J => TJ ρ J j) U (𝓝 (Tc j)))
    (c0 : 0 < c) (lo : ∀ j : ℕ, c / (1 + j) ≤ Tc j) {L' : ℕ → ℕ} (hL' : Tendsto L' atTop atTop)
    (sl' : ∀ r, Tendsto (fun n => -Real.log (Tc (Nat.log 2 (L' n) + r)) - -Real.log (Tc (Nat.log 2 (L' n) - r))) atTop (𝓝 0)) :
    ∃ N : ℕ → ℝ, (∀ n, 0 < N n) ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (GJ ρ (Jc ρ)) (L' n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)) := by
  have Tp : ∀ j, 0 < Tc j := fun j => (by positivity : 0 < c / (1 + (j : ℝ))).trans_le (lo j)
  -- scales at least one
  set L : ℕ → ℕ := fun n => max 1 (L' n) with hLd
  have LL : ∀ᶠ n in atTop, L n = L' n := (hL'.eventually_ge_atTop 1).mono fun n h => max_eq_right h
  have L1 : ∀ n, 1 ≤ L n := fun n => le_max_left _ _
  have hLt : Tendsto L atTop atTop := hL'.congr' (LL.mono fun n h => h.symm)
  have sl : ∀ r, Tendsto (fun n => -Real.log (Tc (Nat.log 2 (L n) + r)) - -Real.log (Tc (Nat.log 2 (L n) - r))) atTop (𝓝 0) := fun r =>
    (sl' r).congr' (LL.mono fun n h => by simp only [h])
  suffices H : ∃ N : ℕ → ℝ, (∀ n, 0 < N n) ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (GJ ρ (Jc ρ)) (L n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)) by
    obtain ⟨N, N0, h⟩ := H
    exact ⟨N, N0, fun m hm k => (h m hm k).congr' (LL.mono fun n h => by rw [h])⟩
  clear_value L
  clear hLd LL sl' hL'
  have pi3 := Real.pi_gt_three
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  choose J J1 J2 J3 using fun n => pick hρ hL fin bd hU hT c0 lo n (L n)
  set S : ℕ → Z4 → ℝ := fun n => GJ ρ (J n) with hS
  have FS : ∀ n, Fld (S n) := fun n => fld_J hρ hL fin bd (J1 n)
  have s0 : ∀ n, 0 < S n 0 := fun n => by
    have a := J3 n 0 (mem_zb.2 (by rw [nrm_zero]; omega))
    by_contra h
    have z : GJ ρ (J n) 0 = 0 := le_antisymm (not_lt.1 h) ENNReal.toReal_nonneg
    rw [z, sub_zero, zero_div] at a
    exact absurd (abs_nonpos_iff.1 a) (GJ_pos hρ hL fin bd 0).ne'
  set j : ℕ → ℕ := fun n => Nat.log 2 (L n) with hj
  replace sl : ∀ r, Tendsto (fun n => -Real.log (Tc (j n + r)) - -Real.log (Tc (j n - r))) atTop (𝓝 0) := sl
  have jt : Tendsto j atTop atTop := tendsto_atTop_atTop.2 fun b => by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 hLt (2 ^ b)
    exact ⟨N, fun n hn => Nat.le_log_of_pow_le one_lt_two (hN n hn)⟩
  have a1 : ∀ n, ((2 : ℝ) ^ (j n + 1))⁻¹ ≤ (L n : ℝ)⁻¹ := fun n => inv_anti₀ (L0 n) (by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (L n)).le)
  have a2 : ∀ n, (L n : ℝ)⁻¹ ≤ ((2 : ℝ) ^ j n)⁻¹ := fun n => inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by have := L1 n; omega))
  have Tpp : ∀ n i, 0 < TJ ρ (J n) i := fun n i => Th_pos (FS n) (s0 n) (two_inv i).1 (two_inv i).2
  have tL : ∀ n, 0 < Th (S n) (L n : ℝ)⁻¹ := fun n => Th_pos (FS n) (s0 n) (inv_pos.2 (L0 n)) ((a2 n).trans (two_inv _).2)
  -- the approximation of `θ`
  have ap : ∀ i : ℕ → ℕ, (∀ᶠ n in atTop, i n ≤ 2 * j n + n) → Tendsto (fun n => TJ ρ (J n) (i n) / Tc (i n)) atTop (𝓝 1) := fun i hi => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (hi.mono fun n h => J2 n _ h) ?_)
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have rr : ∀ r, Tendsto (fun n => TJ ρ (J n) (j n + r) / TJ ρ (J n) (j n - r)) atTop (𝓝 1) := fun r => by
    have u := ap (fun n => j n + r) (by filter_upwards [jt.eventually_ge_atTop r] with n hn; omega)
    have v := ap (fun n => j n - r) (Eventually.of_forall fun n => by omega)
    have w := (Real.continuous_exp.tendsto _).comp (sl r).neg
    rw [neg_zero, Real.exp_zero] at w
    have := (u.mul w).div v one_ne_zero
    rw [mul_one, div_one] at this
    refine this.congr fun n => ?_
    have e : Real.exp (-(-Real.log (Tc (j n + r)) - -Real.log (Tc (j n - r)))) = Tc (j n + r) / Tc (j n - r) := by
      rw [show -(-Real.log (Tc (j n + r)) - -Real.log (Tc (j n - r))) = Real.log (Tc (j n + r)) - Real.log (Tc (j n - r)) by ring, Real.exp_sub, Real.exp_log (Tp _), Real.exp_log (Tp _)]
    simp only [Pi.div_apply, Function.comp_apply, e]
    have := (Tp (j n + r)).ne'
    have := (Tp (j n - r)).ne'
    have := (Tpp n (j n - r)).ne'
    field_simp
  -- `θ` varies slowly
  have tk : ∀ k : ℝ, 0 < k → Tendsto (fun n => Th (S n) ((L n : ℝ)⁻¹ * k) / Th (S n) (L n : ℝ)⁻¹) atTop (𝓝 1) := fun k k0 => by
    obtain ⟨r1, h1⟩ := pow_unbounded_of_one_lt k (one_lt_two (α := ℝ))
    obtain ⟨r2, h2⟩ := pow_unbounded_of_one_lt (2 / k) (one_lt_two (α := ℝ))
    set r := r1 + r2 + 1 with hr
    have h1 : k ≤ 2 ^ r := h1.le.trans (pow_le_pow_right₀ one_le_two (by omega))
    have h2 : 2 / k ≤ 2 ^ r := h2.le.trans (pow_le_pow_right₀ one_le_two (by omega))
    rw [div_le_iff₀ k0] at h2
    have bd1 : ∀ᶠ n in atTop, ∀ x : ℝ, (x = (L n : ℝ)⁻¹ * k ∨ x = (L n : ℝ)⁻¹) → TJ ρ (J n) (j n + r) ≤ Th (S n) x ∧ Th (S n) x ≤ TJ ρ (J n) (j n - r) := by
      filter_upwards [jt.eventually_ge_atTop r] with n hn x hx
      have p1 : ((2 : ℝ) ^ (j n + r))⁻¹ ≤ x := by
        rcases hx with rfl | rfl
        · have e2 : ((2 : ℝ) ^ (j n + r))⁻¹ = ((2 : ℝ) ^ (j n + 1))⁻¹ * (2 / 2 ^ r) := by
            rw [pow_add, pow_succ, mul_inv, mul_inv]
            generalize ((2 : ℝ) ^ r) = u
            ring
          rw [e2]
          exact mul_le_mul (a1 n) (by rw [div_le_iff₀ (by positivity)]; linarith) (by positivity) (inv_pos.2 (L0 n)).le
        · exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))).trans (a1 n)
      have p2 : x ≤ ((2 : ℝ) ^ (j n - r))⁻¹ := by
        rcases hx with rfl | rfl
        · calc _ ≤ ((2 : ℝ) ^ j n)⁻¹ * 2 ^ r := mul_le_mul (a2 n) h1 k0.le (by positivity)
            _ = _ := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
              rw [hm, Nat.add_sub_cancel, pow_add]; field_simp
        · exact (a2 n).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))
      exact ⟨Th_mono (FS n) (two_inv _).1.le p1 (p2.trans (two_inv _).2), Th_mono (FS n) ((two_inv _).1.le.trans p1) p2 (two_inv _).2⟩
    have R := rr r
    have R' := R.inv₀ one_ne_zero
    rw [inv_one] at R'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' R R' ?_ ?_
    · filter_upwards [bd1] with n hn
      exact div_le_div₀ ((Tpp n _).le.trans (hn _ (Or.inl rfl)).1) (hn _ (Or.inl rfl)).1 (tL n) (hn _ (Or.inr rfl)).2
    · filter_upwards [bd1] with n hn
      rw [inv_div]
      exact div_le_div₀ (Tpp n _).le (hn _ (Or.inl rfl)).2 (Tpp n _) (hn _ (Or.inr rfl)).1
  -- the lattice term
  have te : Tendsto (fun n => (L n : ℝ)⁻¹ ^ 2 / Th (S n) (L n : ℝ)⁻¹ * Fh (S n) ![Real.pi / 2, 0, 0, 0]) atTop (𝓝 0) := by
    set B := 131072 * GJ ρ (Jc ρ) 0 with hB
    have B0 : 0 < B := mul_pos (by norm_num) (GJ_pos hρ hL fin bd 0)
    have g : Tendsto (fun n => B / c * (((j n : ℝ) ^ 1 / 4 ^ j n) + 2 * (1 / 4) ^ j n)) atTop (𝓝 (B / c * (0 + 2 * 0))) :=
      ((((tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)).comp jt)).add
        (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).comp jt).const_mul 2)).const_mul _
    rw [mul_zero, add_zero, mul_zero] at g
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by have := tL n; positivity) (Fh_nonneg (FS n) _)) ?_ g
    filter_upwards [jt.eventually_ge_atTop 1] with n hn
    have b1 : Fh (S n) ![Real.pi / 2, 0, 0, 0] ≤ B / 2 := by
      have := TJ_bd hρ hL fin bd (J1 n) (k := Real.pi / 2) (by positivity) (by linarith)
      unfold Th at this
      rw [Real.cos_pi_div_two] at this
      linarith
    have b2 : c / (2 * (j n + 2)) ≤ Th (S n) (L n : ℝ)⁻¹ := by
      have x := J2 n (j n + 1) (show j n + 1 ≤ 2 * j n + n by omega)
      have y : (1 : ℝ) / (n + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have z := (abs_le.1 (x.trans y)).1
      have z2 : 1 / 2 ≤ TJ ρ (J n) (j n + 1) / Tc (j n + 1) := by linarith
      rw [le_div_iff₀ (Tp _)] at z2
      have l := lo (j n + 1)
      push_cast at l
      calc c / (2 * (j n + 2)) = 1 / 2 * (c / (1 + (j n + 1))) := by rw [show (1 : ℝ) + (j n + 1) = j n + 2 by ring]; field_simp
        _ ≤ 1 / 2 * Tc (j n + 1) := by linarith
        _ ≤ TJ ρ (J n) (j n + 1) := z2
        _ ≤ _ := Th_mono (FS n) (two_inv _).1.le (a1 n) ((a2 n).trans (two_inv _).2)
    have j2 : (0 : ℝ) < j n + 2 := by positivity
    calc _ ≤ ((2 : ℝ) ^ j n)⁻¹ ^ 2 / (c / (2 * (j n + 2))) * (B / 2) :=
          mul_le_mul (div_le_div₀ (by positivity) (pow_le_pow_left₀ (inv_pos.2 (L0 n)).le (a2 n) 2) (by positivity) b2) b1 (Fh_nonneg (FS n) _) (by positivity)
      _ = _ := by
        have : (4 : ℝ) ^ j n = (2 ^ j n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [one_div_pow, this]
        generalize (2 : ℝ) ^ j n = x
        by_cases hx : x = 0
        · simp [hx]
        · field_simp
  have N0 : ∀ n, 0 < nrmL (S n) (L n) := fun n => mul_pos (tL n) (by have := L0 n; positivity)
  refine ⟨fun n => nrmL (S n) (L n), N0, fun m hm k => ?_⟩
  have B := scale_lim FS s0 L1 hLt tk te hm k
  have err : Tendsto (fun n => BB (S n) (L n / m) k / nrmL (S n) (L n) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := B.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [mul_zero] at this
  have d : Tendsto (fun n => BB (GJ ρ (Jc ρ)) (L n / m) k / nrmL (S n) (L n) - BB (S n) (L n / m) k / nrmL (S n) (L n)) atTop (𝓝 0) := by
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
  have := B.add d
  rw [add_zero] at this
  exact this.congr fun n => by ring

/-- **Block averages of the critical two-point function at most scales.** -/
theorem crit_blocks (hD : DCPLaw ρ) : ∃ E : Set ℕ, Thin E ∧ ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) →
    ∃ N : ℕ → ℝ, (∀ n, 0 < N n) ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (GJ ρ (Jc ρ)) (L n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)) := by
  obtain ⟨U, Tc, c, hU, hT, anti, c0, lo⟩ := crit_theta hρ hL fin bd hD
  have Tp : ∀ j, 0 < Tc j := fun j => (by positivity : 0 < c / (1 + (j : ℝ))).trans_le (lo j)
  obtain ⟨E, thin, sl⟩ := slow (w := fun j => -Real.log (Tc j)) (fun i j h => neg_le_neg (Real.log_le_log (Tp j) (anti h))) (C := -Real.log c) fun j => by
    have := Real.log_le_log (by positivity) (lo j)
    rw [Real.log_div c0.ne' (by positivity)] at this
    linarith
  refine ⟨E, thin, fun L hL' hE => blocks_of hρ hL fin bd hU hT c0 lo hL' fun r => sl _ ?_ hE r⟩
  exact tendsto_atTop_atTop.2 fun b => by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 hL' (2 ^ b)
    exact ⟨N, fun n hn => Nat.le_log_of_pow_le one_lt_two (hN n hn)⟩

/-- **The critical two-point function at most scales.** -/
theorem crit_free (hD : DCPLaw ρ) : ∃ E : Set ℕ, Thin E ∧ ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) →
    ∀ f g : Test, Tendsto (fun n => cov (GJ ρ (Jc ρ)) (L n) f g) atTop (𝓝 (free f g)) := by
  obtain ⟨E, thin, H⟩ := crit_blocks hρ hL fin bd hD
  refine ⟨E, thin, fun L hL' hE f g => ?_⟩
  obtain ⟨N, N0, h⟩ := H L hL' hE
  exact cov_free (S := fun _ => GJ ρ (Jc ρ)) (fun _ _ => ENNReal.toReal_nonneg) hL' N0 h f g

end crit

end DSTriviality.Flat
