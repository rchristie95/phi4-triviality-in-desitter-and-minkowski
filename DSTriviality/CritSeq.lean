module

public import DSTriviality.PointLim
public import DSTriviality.BadUnif
public import DSTriviality.UnifFacts

/-!
# The critical two-point function at most scales, for laws that change with the scale

`crit_theta_unif`: the logarithmic lower bound for `θ` at the critical coupling with one constant for all laws.
`crit_blocks_seq`: each law has a set of exceptional scales with at most `K (1 + log N)³` elements below `N`, where `K` is the same for all laws.  For a sequence of laws and scales outside their sets the block averages of the
critical two-point functions converge to those of `1/(4π²|x - y|²)`.  `crit_free_seq`: the covariances of the smeared fields.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Hankel FlatTriviality
open Spin (Law gInf gV)
open GS (LiebLaw)

/-- What is used of a single-site law. -/
structure Nice (ρ : Measure ℝ) : Prop where
  law : Law ρ
  lieb : LiebLaw ρ
  dcp : DCPLaw ρ
  fin : ∀ J x, SS ρ J x ≠ ∞
  bd : BddAbove (Sub ρ)

lemma Nice.Jp {ρ : Measure ℝ} (h : Nice ρ) : (0 : ℝ) < Jc ρ := by exact_mod_cast Jc_pos h.law h.lieb h.fin h.bd

lemma Nice.S0 {ρ : Measure ℝ} (h : Nice ρ) : Jc ρ * GJ ρ (Jc ρ) 0 ≤ cIR := Jc_S0 h.law h.lieb h.fin h.bd

/-- `θ` at the critical coupling, with constants common to all laws. -/
theorem crit_theta_unif : ∃ c > 0, ∀ {ρ : Measure ℝ}, Nice ρ → ∃ (U : Ultrafilter ℝ≥0) (Tc : ℕ → ℝ), (U : Filter ℝ≥0) ≤ 𝓝[<] (Jc ρ) ∧ (∀ j, Tendsto (fun J => TJ ρ J j) U (𝓝 (Tc j))) ∧
    Antitone Tc ∧ (∀ j : ℕ, c / (1 + j) ≤ Jc ρ * Tc j) ∧ Jc ρ * Tc 0 ≤ 131072 * cIR := by
  obtain ⟨C₁, _, _, _, _, _, _, C1p, -, -, -, FF⟩ := facts_unif
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (32 * (4 + 64 * C₁))
  set c : ℝ := 1 / (768 * (4 + 64 * C₁)) with hc
  have c0 : 0 < c := by positivity
  set K := 16 * 9 ^ 4 * (Real.pi ^ 2 / 4 * ∫ q, pb q) / (2 * Real.pi) ^ 4 with hK
  have K0 : 0 ≤ K := by
    have : 0 ≤ ∫ q, pb q := integral_nonneg pb_nonneg
    positivity
  set D := K * 64 + 1 with hDd
  have D0 : 0 < D := by positivity
  set R0 := N₀ + 1 with hR0
  refine ⟨c / (D * (4 + R0)), by positivity, fun {ρ} G => ?_⟩
  obtain ⟨hρ, hL, hD, fin, bd⟩ := G
  have Jp : (0 : ℝ) < Jc ρ := by exact_mod_cast Jc_pos hρ hL fin bd
  obtain ⟨U, Tc, _, hU, hT, anti, -, -⟩ := crit_theta hρ hL fin bd hD
  have lt : ∀ᶠ J in (U : Filter ℝ≥0), J < Jc ρ := hU self_mem_nhdsWithin
  have Tn : ∀ j, 0 ≤ Tc j := fun j => ge_of_tendsto (hT j) (lt.mono fun J hJ => Th_nonneg (fld_J hρ hL fin bd hJ) _)
  have low : ∀ R, R0 ≤ R → c * (R : ℝ) ^ 2 / (1 + Real.log R) ≤ Jc ρ * chiB (GJ ρ (Jc ρ)) (4 * R) := fun R hR => low_log' hρ hL hD fin bd C1p.le (FF hρ hL fin bd).C1 hN₀ hR
  have p2 : ∀ᶠ J in (U : Filter ℝ≥0), 0 < GJ ρ J 0 := ((SS_left hρ hL fin bd 0).mono_left hU).eventually_const_lt (GJ_pos hρ hL fin bd 0)
  have key : ∀ i : ℕ, chiB (GJ ρ (Jc ρ)) (4 * 2 ^ i) ≤ K * ((2 ^ (i + 3) : ℝ) ^ 2 * Tc (i + 3)) := fun i => by
    have l : Tendsto (fun J => chiB (GJ ρ J) (4 * 2 ^ i)) U (𝓝 (chiB (GJ ρ (Jc ρ)) (4 * 2 ^ i))) :=
      tendsto_finsetSum _ fun v _ => (SS_left hρ hL fin bd v).mono_left hU
    refine le_of_tendsto_of_tendsto l (((hT (i + 3)).const_mul _).const_mul K) ?_
    filter_upwards [lt, p2] with J hJ h0
    have := chi_Th (fld_J hρ hL fin bd hJ) h0 (r := 4 * 2 ^ i) (M := 2 ^ (i + 3)) Nat.one_le_two_pow (by rw [pow_add]; omega)
    push_cast at this
    exact this
  have lo : ∀ i, R0 ≤ i → c / (D * (1 + i)) ≤ Jc ρ * Tc (i + 3) := fun i hi => by
    have a := low (2 ^ i) (hi.trans Nat.lt_two_pow_self.le)
    have b := mul_le_mul_of_nonneg_left (key i) Jp.le
    have e := a.trans b
    push_cast at e
    rw [Real.log_pow] at e
    have x0 : (0 : ℝ) < (2 ^ i) ^ 2 := by positivity
    have l2 : (i : ℝ) * Real.log 2 ≤ i := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])
    have l1 : 0 ≤ (i : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
    have e2 : c / (1 + i) ≤ (D - 1) * (Jc ρ * Tc (i + 3)) := by
      refine le_of_mul_le_mul_left ?_ x0
      calc (2 ^ i : ℝ) ^ 2 * (c / (1 + i)) = c * (2 ^ i) ^ 2 / (1 + i) := by ring
        _ ≤ c * (2 ^ i) ^ 2 / (1 + i * Real.log 2) := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
        _ ≤ _ := e
        _ = _ := by rw [hDd, pow_add]; ring
    rw [mul_comm D, ← div_div, div_le_iff₀ D0]
    linarith [mul_nonneg Jp.le (Tn (i + 3))]
  refine ⟨U, Tc, hU, hT, anti, fun j => ?_, ?_⟩
  · rw [div_div]
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have R1 : (0 : ℝ) ≤ R0 := Nat.cast_nonneg _
    by_cases h : R0 + 3 ≤ j
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ j)
      refine le_trans (div_le_div_of_nonneg_left c0.le (by positivity) ?_) (lo i (by omega))
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg R1 i0]) D0.le
    · refine le_trans (div_le_div_of_nonneg_left c0.le (by positivity) ?_) ((lo R0 le_rfl).trans (mul_le_mul_of_nonneg_left (anti (by omega)) Jp.le))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg R1 j0]) D0.le
  · have a : Tc 0 ≤ 131072 * GJ ρ (Jc ρ) 0 := le_of_tendsto (hT 0) (lt.mono fun J hJ => TJ_bd hρ hL fin bd hJ (two_inv 0).1.le (two_inv 0).2)
    have b := mul_le_mul_of_nonneg_left a Jp.le
    have d : Jc ρ * GJ ρ (Jc ρ) 0 ≤ cIR := Jc_S0 hρ hL fin bd
    linarith

/-- **Block averages of the critical two-point functions of a sequence of laws, at most scales.** -/
theorem crit_blocks_seq : ∃ (K : ℝ) (E : Measure ℝ → Set ℕ), 0 ≤ K ∧ (∀ ρ, Nice ρ → ∀ N : ℕ, 1 ≤ N → ((E ρ ∩ Set.Iio N).ncard : ℝ) ≤ K * (1 + Real.log N) ^ 3) ∧
    ∀ ρ : ℕ → Measure ℝ, (∀ n, Nice (ρ n)) → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E (ρ n)) →
    ∃ N : ℕ → ℝ, (∀ n, 0 < N n) ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (GJ (ρ n) (Jc (ρ n))) (L n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)) := by
  classical
  obtain ⟨c, c0, TH⟩ := crit_theta_unif
  choose! U₀ T₀ hU₀ hT₀ anti₀ lo₀ up₀ using fun (ρ : Measure ℝ) (h : Nice ρ) => TH h
  replace hU₀ := fun {ρ} => hU₀ ρ
  replace hT₀ := fun {ρ} => hT₀ ρ
  replace anti₀ := fun {ρ} => anti₀ ρ
  replace lo₀ := fun {ρ} => lo₀ ρ
  replace up₀ := fun {ρ} => up₀ ρ
  have cI : 0 ≤ cIR := by
    have := integral_nonneg (μ := volume) (f := pb) fun q => pb_nonneg q
    unfold cIR; positivity
  have Tp₀ : ∀ {ρ}, Nice ρ → ∀ j, 0 < T₀ ρ j := fun {ρ} h j => pos_of_mul_pos_right ((by positivity : 0 < c / (1 + (j : ℝ))).trans_le (lo₀ h j)) h.Jp.le
  have wm : ∀ {ρ}, Nice ρ → Monotone fun j => -Real.log (T₀ ρ j) := fun {ρ} h i j ij => neg_le_neg (Real.log_le_log (Tp₀ h j) (anti₀ h ij))
  set C := |Real.log (131072 * cIR)| + |Real.log c| with hC
  refine ⟨32 * (C + 4), fun ρ => bad fun j => -Real.log (T₀ ρ j), by positivity, fun ρ h N hN => bad_card (wm h) (by positivity) (fun j => ?_) hN, fun ρ G L' hL' hE => ?_⟩
  · have a := Real.log_le_log (by positivity) (lo₀ h j)
    have b := Real.log_le_log (mul_pos h.Jp (Tp₀ h 0)) (up₀ h)
    rw [Real.log_div c0.ne' (by positivity), Real.log_mul h.Jp.ne' (Tp₀ h j).ne'] at a
    rw [Real.log_mul h.Jp.ne' (Tp₀ h 0).ne'] at b
    have := le_abs_self (Real.log (131072 * cIR))
    have := neg_abs_le (Real.log c)
    linarith
  have hρ : ∀ n, Law (ρ n) := fun n => (G n).law
  have hL : ∀ n, LiebLaw (ρ n) := fun n => (G n).lieb
  have fin := fun n => (G n).fin
  have bd := fun n => (G n).bd
  have Tp : ∀ n j, 0 < T₀ (ρ n) j := fun n j => Tp₀ (G n) j
  have Jp := fun n => (G n).Jp
  have lo : ∀ n (j : ℕ), c / Jc (ρ n) / (1 + j) ≤ T₀ (ρ n) j := fun n j => by
    rw [div_right_comm, div_le_iff₀' (Jp n)]; exact lo₀ (G n) j
  have cn : ∀ n, 0 < c / (Jc (ρ n) : ℝ) := fun n => div_pos c0 (Jp n)
  -- scales at least one
  set L : ℕ → ℕ := fun n => max 1 (L' n) with hLd
  have LL : ∀ᶠ n in atTop, L n = L' n := (hL'.eventually_ge_atTop 1).mono fun n h => max_eq_right h
  have L1 : ∀ n, 1 ≤ L n := fun n => le_max_left _ _
  have hLt : Tendsto L atTop atTop := hL'.congr' (LL.mono fun n h => h.symm)
  have hE' : ∀ n, Nat.log 2 (L n) ∉ bad (fun j => -Real.log (T₀ (ρ n) j)) := fun n => by
    by_cases h : 1 ≤ L' n
    · rw [show L n = L' n from max_eq_right h]; exact hE n
    · have := hE n
      rw [show L' n = 0 by omega] at this
      rw [show L n = 1 from max_eq_left (by omega)]; simpa using this
  suffices H : ∃ N : ℕ → ℝ, (∀ n, 0 < N n) ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (GJ (ρ n) (Jc (ρ n))) (L n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)) by
    obtain ⟨N, N0, h⟩ := H
    exact ⟨N, N0, fun m hm k => (h m hm k).congr' (LL.mono fun n h => by rw [h])⟩
  clear_value L
  clear hLd LL hE hL'
  have pi3 := Real.pi_gt_three
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  choose J J1 J2 J3 using fun n => pick (hρ n) (hL n) (fin n) (bd n) (hU₀ (G n)) (hT₀ (G n)) (cn n) (lo n) n (L n)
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
  have a1 : ∀ n, ((2 : ℝ) ^ (j n + 1))⁻¹ ≤ (L n : ℝ)⁻¹ := fun n => inv_anti₀ (L0 n) (by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (L n)).le)
  have a2 : ∀ n, (L n : ℝ)⁻¹ ≤ ((2 : ℝ) ^ j n)⁻¹ := fun n => inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by have := L1 n; omega))
  have Tpp : ∀ n i, 0 < TJ (ρ n) (J n) i := fun n i => Th_pos (FS n) (s0 n) (two_inv i).1 (two_inv i).2
  have tL : ∀ n, 0 < Th (S n) (L n : ℝ)⁻¹ := fun n => Th_pos (FS n) (s0 n) (inv_pos.2 (L0 n)) ((a2 n).trans (two_inv _).2)
  -- the approximation of `θ`
  have ap : ∀ i : ℕ → ℕ, (∀ᶠ n in atTop, i n ≤ 2 * j n + n) → Tendsto (fun n => TJ (ρ n) (J n) (i n) / T₀ (ρ n) (i n)) atTop (𝓝 1) := fun i hi => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (hi.mono fun n h => J2 n _ h) ?_)
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have rr : ∀ r, Tendsto (fun n => TJ (ρ n) (J n) (j n + r) / TJ (ρ n) (J n) (j n - r)) atTop (𝓝 1) := fun r => by
    have u := ap (fun n => j n + r) (by filter_upwards [jt.eventually_ge_atTop r] with n hn; omega)
    have v := ap (fun n => j n - r) (Eventually.of_forall fun n => by omega)
    have w := (Real.continuous_exp.tendsto _).comp (bad_slow (fun n => wm (G n)) jt hE' r).neg
    rw [neg_zero, Real.exp_zero] at w
    have := (u.mul w).div v one_ne_zero
    rw [mul_one, div_one] at this
    refine this.congr fun n => ?_
    have e : Real.exp (-(-Real.log (T₀ (ρ n) (j n + r)) - -Real.log (T₀ (ρ n) (j n - r)))) = T₀ (ρ n) (j n + r) / T₀ (ρ n) (j n - r) := by
      rw [show -(-Real.log (T₀ (ρ n) (j n + r)) - -Real.log (T₀ (ρ n) (j n - r))) = Real.log (T₀ (ρ n) (j n + r)) - Real.log (T₀ (ρ n) (j n - r)) by ring, Real.exp_sub, Real.exp_log (Tp n _), Real.exp_log (Tp n _)]
    simp only [Pi.div_apply, Function.comp_apply, e]
    have := (Tp n (j n + r)).ne'
    have := (Tp n (j n - r)).ne'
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
    have bd1 : ∀ᶠ n in atTop, ∀ x : ℝ, (x = (L n : ℝ)⁻¹ * k ∨ x = (L n : ℝ)⁻¹) → TJ (ρ n) (J n) (j n + r) ≤ Th (S n) x ∧ Th (S n) x ≤ TJ (ρ n) (J n) (j n - r) := by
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
    set B := 131072 * cIR with hB
    have B0 : 0 ≤ B := by positivity
    have g : Tendsto (fun n => B / c * (((j n : ℝ) ^ 1 / 4 ^ j n) + 2 * (1 / 4) ^ j n)) atTop (𝓝 (B / c * (0 + 2 * 0))) :=
      ((((tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)).comp jt)).add
        (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).comp jt).const_mul 2)).const_mul _
    rw [mul_zero, add_zero, mul_zero] at g
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by have := tL n; positivity) (Fh_nonneg (FS n) _)) ?_ g
    filter_upwards [jt.eventually_ge_atTop 1] with n hn
    have b1 : Fh (S n) ![Real.pi / 2, 0, 0, 0] ≤ B / Jc (ρ n) / 2 := by
      have q : 131072 * GJ (ρ n) (Jc (ρ n)) 0 ≤ B / Jc (ρ n) := by rw [le_div_iff₀' (Jp n)]; linarith [(G n).S0]
      have := TJ_bd (hρ n) (hL n) (fin n) (bd n) (J1 n) (k := Real.pi / 2) (by positivity) (by linarith)
      unfold Th at this
      rw [Real.cos_pi_div_two] at this
      linarith
    have b2 : c / Jc (ρ n) / (2 * (j n + 2)) ≤ Th (S n) (L n : ℝ)⁻¹ := by
      have x := J2 n (j n + 1) (show j n + 1 ≤ 2 * j n + n by omega)
      have y : (1 : ℝ) / (n + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have z := (abs_le.1 (x.trans y)).1
      have z2 : 1 / 2 ≤ TJ (ρ n) (J n) (j n + 1) / T₀ (ρ n) (j n + 1) := by linarith
      rw [le_div_iff₀ (Tp n _)] at z2
      have l := lo n (j n + 1)
      push_cast at l
      calc c / Jc (ρ n) / (2 * (j n + 2)) = 1 / 2 * (c / Jc (ρ n) / (1 + (j n + 1))) := by rw [show (1 : ℝ) + (j n + 1) = j n + 2 by ring]; field_simp
        _ ≤ 1 / 2 * T₀ (ρ n) (j n + 1) := by linarith
        _ ≤ TJ (ρ n) (J n) (j n + 1) := z2
        _ ≤ _ := Th_mono (FS n) (two_inv _).1.le (a1 n) ((a2 n).trans (two_inv _).2)
    have j2 : (0 : ℝ) < j n + 2 := by positivity
    calc _ ≤ ((2 : ℝ) ^ j n)⁻¹ ^ 2 / (c / Jc (ρ n) / (2 * (j n + 2))) * (B / Jc (ρ n) / 2) :=
          mul_le_mul (div_le_div₀ (by positivity) (pow_le_pow_left₀ (inv_pos.2 (L0 n)).le (a2 n) 2) (by have := cn n; positivity) b2) b1 (Fh_nonneg (FS n) _) (by have := cn n; positivity)
      _ = _ := by
        have : (4 : ℝ) ^ j n = (2 ^ j n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [one_div_pow, this]
        have := (Jp n).ne'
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
  have d : Tendsto (fun n => BB (GJ (ρ n) (Jc (ρ n))) (L n / m) k / nrmL (S n) (L n) - BB (S n) (L n / m) k / nrmL (S n) (L n)) atTop (𝓝 0) := by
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

/-- **The critical two-point functions of a sequence of laws, at most scales**: the covariances of the smeared fields, and the values at single points. -/
theorem crit_free_seq : ∃ (K : ℝ) (E : Measure ℝ → Set ℕ), 0 ≤ K ∧ (∀ ρ, Nice ρ → ∀ N : ℕ, 1 ≤ N → ((E ρ ∩ Set.Iio N).ncard : ℝ) ≤ K * (1 + Real.log N) ^ 3) ∧
    ∀ ρ : ℕ → Measure ℝ, (∀ n, Nice (ρ n)) → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E (ρ n)) →
    (∀ f g : Test, Tendsto (fun n => cov (GJ (ρ n) (Jc (ρ n))) (L n) f g) atTop (𝓝 (free f g))) ∧
    ∃ N : ℕ → ℝ, (∀ n, 0 < N n) ∧ ∀ (x : ℕ → Z4) (u : Fin 4 → ℝ), u ≠ 0 → (∀ j, Tendsto (fun n => (x n j : ℝ) / L n) atTop (𝓝 (u j))) →
      Tendsto (fun n => GJ (ρ n) (Jc (ρ n)) (x n) * (L n : ℝ) ^ 8 / N n) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2))) := by
  obtain ⟨K, E, K0, card, H⟩ := crit_blocks_seq
  refine ⟨K, E, K0, card, fun ρ G L hL' hE => ?_⟩
  obtain ⟨N, N0, h⟩ := H ρ G L hL' hE
  exact ⟨fun f g => cov_free (S := fun n => GJ (ρ n) (Jc (ρ n))) (fun _ _ => ENNReal.toReal_nonneg) hL' N0 h f g, N, N0, fun x u u0 hx => point_limS (S := fun n => GJ (ρ n) (Jc (ρ n))) (fun n => mon_of (G n).law ((G n).fin _)) hL' N0 h u0 hx⟩

end DSTriviality.Flat
