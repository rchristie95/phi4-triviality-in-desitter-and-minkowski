import DSTriviality.CritPoint
import DSTriviality.FlatPhi

/-!
# The critical coupling is finite

For Ising spins the sliding-scale infrared bound excludes that the two-point function is summable if `J` is large (`bdd_ising`).  A law without atom at zero
dominates Ising spins `±T` for small `T` (`small_ising`, comparison of Wells), and so the critical coupling of `φ⁴` is finite too (`bdd_phi`).
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Spin

open Real

/-- **The moment condition of Wells** for a general law, if the odd moments of `s² - T²` are nonnegative. -/
theorem wells_law {ρ : Measure ℝ} (L : Law ρ) {T : ℝ} (T0 : 0 ≤ T) (odd : ∀ n, Odd n → 0 ≤ ∫ s : ℝ, (s ^ 2 - T ^ 2) ^ n ∂ρ) (m n : ℕ) :
    0 ≤ ∫ e : ℝ × ℝ, (e.1 + e.2) ^ m * (e.1 - e.2) ^ n ∂ρ.prod (ising T) := by
  have L' := ising_law T
  have := L.fin
  have := L'.fin
  -- integrate over the Ising spin
  set g : ℝ → ℝ := fun s => (s + T) ^ m * (s - T) ^ n + (s - T) ^ m * (s + T) ^ n with hg
  have e : ∫ e : ℝ × ℝ, (e.1 + e.2) ^ m * (e.1 - e.2) ^ n ∂ρ.prod (ising T) = ∫ s, g s ∂ρ := by
    rw [integral_prod]
    · refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [ising_int, hg, sub_neg_eq_add, ← sub_eq_add_neg]
    · have hN : ∀ e : ℝ × ℝ, 0 ≤ e.1 ^ 2 + e.2 ^ 2 := fun e => by positivity
      have t1 : Tm (fun e : ℝ × ℝ => e.1 ^ 2 + e.2 ^ 2) fun e => e.1 :=
        .of_sq measurable_fst fun e => by linarith [sq_nonneg e.2]
      have t2 : Tm (fun e : ℝ × ℝ => e.1 ^ 2 + e.2 ^ 2) fun e => e.2 :=
        .of_sq measurable_snd fun e => by linarith [sq_nonneg e.1]
      have t3 := Tm.add hN t1 ((Tm.const (-1)).mul t2)
      simp only [neg_one_mul, ← sub_eq_add_neg] at t3
      refine Tm.int (fun c => ?_) (((Tm.add hN t1 t2).pow m).mul (t3.pow n))
      exact ((L.gauss c).mul_prod (L'.gauss c)).congr (ae_of_all _ fun e => by simp only [mul_add, exp_add])
  rw [e]
  -- the case of two odd powers
  have main : ∀ {n k : ℕ}, Odd n → Even k → 0 ≤ ∫ s, (s ^ 2 - T ^ 2) ^ n * PP T k s ∂ρ := fun {n k} hn hk => by
    have hN : ∀ s : ℝ, 0 ≤ s ^ 2 := sq_nonneg
    have t : Tm (fun s : ℝ => s ^ 2) fun s => s := .of_sq measurable_id fun _ => le_rfl
    have t1 : Tm (fun s : ℝ => s ^ 2) fun s => (s ^ 2 + -T ^ 2) ^ n := (Tm.add hN (t.pow 2) (Tm.const _)).pow n
    have t2 : Tm (fun s : ℝ => s ^ 2) fun s => (s + T) ^ k + (s + -T) ^ k :=
      Tm.add hN ((Tm.add hN t (Tm.const _)).pow k) ((Tm.add hN t (Tm.const _)).pow k)
    simp only [← sub_eq_add_neg] at t1 t2
    have i1 := Tm.int L.gauss (t1.mul (Tm.const (PP T k T)))
    have i2 := Tm.int L.gauss (t1.mul t2)
    refine le_trans ?_ (integral_mono i1 i2 fun s => PP_sign T0 hk hn s)
    rw [integral_mul_const]
    exact mul_nonneg (odd _ hn) (pw_mono T0 T0 le_rfl k).1.1
  have odd0 : (∀ s, g (-s) = -g s) → ∫ s, g s ∂ρ = 0 := fun h => by
    have := L.even.integral_comp' (f := MeasurableEquiv.neg ℝ) g
    change ∫ s : ℝ, g (-s) ∂ρ = _ at this
    simp only [h, integral_neg] at this
    linarith
  have n1 : ∀ s : ℝ, -s + T = -(s - T) := fun s => by ring
  have n2 : ∀ s : ℝ, -s - T = -(s + T) := fun s => by ring
  rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn
  · exact integral_nonneg fun s => add_nonneg (mul_nonneg (hm.pow_nonneg _) (hn.pow_nonneg _))
      (mul_nonneg (hm.pow_nonneg _) (hn.pow_nonneg _))
  · refine (odd0 fun s => ?_).ge
    simp only [hg, n1, n2, hm.neg_pow, hn.neg_pow]; ring
  · refine (odd0 fun s => ?_).ge
    simp only [hg, n1, n2, hm.neg_pow, hn.neg_pow]; ring
  · have sq : ∀ s : ℝ, s ^ 2 - T ^ 2 = (s + T) * (s - T) := fun s => by ring
    rcases le_total n m with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have hk : Even k := by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · exact absurd (hn.add_odd h) (Nat.not_even_iff_odd.2 hm)
      refine (main hn hk).trans_eq (integral_congr_ae (ae_of_all _ fun s => ?_))
      simp only [hg, PP, sq, mul_pow, pow_add]; ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have hk : Even k := by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · exact absurd (hm.add_odd h) (Nat.not_even_iff_odd.2 hn)
      refine (main hm hk).trans_eq (integral_congr_ae (ae_of_all _ fun s => ?_))
      simp only [hg, PP, sq, mul_pow, pow_add]; ring

/-- A law without atom at zero dominates Ising spins `±T` for some `T > 0`. -/
lemma small_ising {ρ : Measure ℝ} (L : Law ρ) (h0 : ρ {0} = 0) : ∃ T : ℝ, 0 < T ∧ ∀ m n : ℕ, 0 ≤ ∫ e : ℝ × ℝ, (e.1 + e.2) ^ m * (e.1 - e.2) ^ n ∂ρ.prod (ising T) := by
  have := L.fin
  have U0 : ρ Set.univ ≠ 0 := fun h => L.ne (Measure.measure_univ_eq_zero.1 h)
  have U1 : ρ Set.univ ≠ ∞ := measure_ne_top _ _
  -- the mass near zero is small
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ρ (Metric.ball 0 (1 / (n + 1 : ℝ))) < ρ Set.univ / 2 := by
    have anti : Antitone fun n : ℕ => Metric.ball (0 : ℝ) (1 / (n + 1 : ℝ)) := fun a b h => Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h))
    have t := tendsto_measure_iInter_atTop (μ := ρ) (fun n : ℕ => (Metric.isOpen_ball (x := (0 : ℝ)) (ε := 1 / (n + 1 : ℝ))).measurableSet.nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
    have e : ⋂ n : ℕ, Metric.ball (0 : ℝ) (1 / (n + 1 : ℝ)) = {0} := by
      ext x
      simp only [Set.mem_iInter, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra k
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 k)
        exact absurd (h n) (not_lt.2 hn.le)
      · rintro rfl n; rw [abs_zero]; positivity
    rw [e, h0] at t
    exact (t.eventually_lt_const (ENNReal.div_pos U0 (by norm_num))).exists
  set R : ℝ := 1 / (n + 1) with hR
  have R0 : 0 < R := by positivity
  refine ⟨R / 2, by positivity, wells_law L (by positivity) fun k hk => ?_⟩
  set T := R / 2 with hT
  have T0 : 0 < T := by positivity
  set B := Metric.ball (0 : ℝ) R with hB
  have mB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have big : ρ.real B ≤ ρ.real Bᶜ := by
    have h1 : ρ B + ρ Bᶜ = ρ Set.univ := measure_add_measure_compl mB
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    by_contra h
    have h2 : ρ B + ρ Bᶜ < ρ Set.univ := by
      calc _ < ρ Set.univ / 2 + ρ Set.univ / 2 := ENNReal.add_lt_add hn ((not_le.1 h).trans hn)
        _ = _ := ENNReal.add_halves _
    exact absurd h1 h2.ne
  have hN : ∀ s : ℝ, 0 ≤ s ^ 2 := sq_nonneg
  have t : Tm (fun s : ℝ => s ^ 2) fun s => s := .of_sq measurable_id fun _ => le_rfl
  have t1 : Tm (fun s : ℝ => s ^ 2) fun s => (s ^ 2 + -T ^ 2) ^ k := (Tm.add hN (t.pow 2) (Tm.const _)).pow k
  simp only [← sub_eq_add_neg] at t1
  have i1 := Tm.int L.gauss t1
  have p : ∀ s : ℝ, Bᶜ.indicator (fun _ => T ^ (2 * k)) s - B.indicator (fun _ => T ^ (2 * k)) s ≤ (s ^ 2 - T ^ 2) ^ k := fun s => by
    by_cases h : s ∈ B
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem h, zero_sub, pow_mul, ← hk.neg_pow]
      exact hk.strictMono_pow.monotone (by nlinarith [sq_nonneg s])
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem h, sub_zero, pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have : R ≤ |s| := by
        rw [hB, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h; exact not_lt.1 h
      have : R ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ R0.le this 2
      rw [hT] at *; nlinarith
  have q := integral_mono ((integrable_const _).indicator mB.compl |>.sub ((integrable_const _).indicator mB)) i1 p
  refine le_trans ?_ q
  rw [integral_sub' ((integrable_const _).indicator mB.compl) ((integrable_const _).indicator mB), integral_indicator_const _ mB.compl, integral_indicator_const _ mB, smul_eq_mul, smul_eq_mul, ← sub_mul]
  exact mul_nonneg (by linarith) (by positivity)

/-- Two Ising spins. -/
lemma two_ising {J : ℝ} (hJ : 0 < J) : 1 - 1 / J ≤ G (ising 1) (fun x y : Fin 2 => if x = y then 0 else J) 0 1 := by
  have L := ising_law 1
  have := L.fin
  have int : ∀ f : (Fin 2 → ℝ) → ℝ, ∫ φ, f φ ∂free (Fin 2) (ising 1) = f ![1, 1] + f ![1, -1] + (f ![-1, 1] + f ![-1, -1]) := fun f => by
    rw [← (measurePreserving_finTwoArrow (ising 1)).symm.integral_comp']
    have e : (ising 1).prod (ising 1) = Measure.dirac ((1 : ℝ), (1 : ℝ)) + Measure.dirac ((1 : ℝ), (-1 : ℝ)) + (Measure.dirac ((-1 : ℝ), (1 : ℝ)) + Measure.dirac ((-1 : ℝ), (-1 : ℝ))) := by
      unfold ising
      rw [Measure.add_prod, Measure.prod_add, Measure.prod_add, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]
    have i : ∀ p : ℝ × ℝ, Integrable (fun x => f ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm x)) (Measure.dirac p) := fun p => integrable_dirac (by simp)
    rw [e, integral_add_measure ((i _).add_measure (i _)) ((i _).add_measure (i _)), integral_add_measure (i _) (i _), integral_add_measure (i _) (i _)]
    simp only [integral_dirac]
    rfl
  have p : ∀ a b : ℝ, PhiFour.pair (fun x y : Fin 2 => if x = y then 0 else J) ![a, b] = J * a * b := fun a b => by
    simp [PhiFour.pair, Fin.sum_univ_two]; ring
  unfold G ev
  rw [int, int]
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e1 := exp_pos J
  have e2 := exp_pos (-J)
  have e3 : exp (2 * J) * exp (-J) = exp J := by rw [← exp_add]; congr 1; ring
  have e4 := add_one_le_exp (2 * J)
  have e5 : (2 * J) * exp (-J) ≤ exp J := by rw [← e3]; exact mul_le_mul_of_nonneg_right (by linarith) e2.le
  rw [show J * 1 * 1 = J by ring, show J * 1 * -1 = -J by ring, show J * -1 * 1 = -J by ring, show J * -1 * -1 = J by ring, le_div_iff₀ (by positivity)]
  have : (1 - 1 / J) * (exp J + exp (-J) + (exp (-J) + exp J)) = 2 * exp J + 2 * exp (-J) - (2 * exp J + 2 * exp (-J)) / J := by field_simp; ring
  rw [this]
  have : 4 * exp (-J) ≤ (2 * exp J + 2 * exp (-J)) / J := by rw [le_div_iff₀ hJ]; linarith
  linarith

end DSTriviality.Spin

namespace DSTriviality.Flat

open Current Hankel
open Spin (Law gInf gV ising ising_law)
open GS (nphi nphi_law lieb_ising lieb_phi)

variable {ρ : Measure ℝ} {J : ℝ≥0}

lemma fin_ising (J : ℝ≥0) (x : Z4) : SS (ising 1) J x ≠ ∞ := by
  rw [← isG_SS]; exact ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one le_rfl _ _)

lemma fin_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) (x : Z4) : SS (nphi l mu) J x ≠ ∞ := by
  rw [← phG_SS]; exact Phi4.phG_top hl le_rfl _ _

/-- The two-point function at distance one is at least that of two spins. -/
lemma one_ge (J : ℝ≥0) (hJ : 0 < J) : 1 - 1 / (J : ℝ) ≤ (SS (ising 1) J (Fin.cons (1 : ℤ) 0)).toReal := by
  classical
  set e₁ : Z4 := Fin.cons (1 : ℤ) 0 with he
  have ne : e₁ ≠ 0 := fun h => by have := congrFun h 0; simp [he] at this
  have n1 : Spin.nn e₁ 0 := ⟨0, by simp [he], fun l hl => by obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hl; simp [he]⟩
  set V : Finset Z4 := {e₁, 0} with hV
  have m1 : e₁ ∈ V := by simp [hV]
  have m0 : (0 : Z4) ∈ V := by simp [hV]
  set f : Fin 2 ↪ V := ⟨![⟨e₁, m1⟩, ⟨0, m0⟩], fun a b h => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (congrArg Subtype.val h) ne
    · exact absurd (congrArg Subtype.val h) ne.symm
    · rfl⟩ with hf
  have g := Spin.G_embed (ising_law 1) f (K := fun a b : V => fl J a b) (fun _ _ => fl_nonneg _ _) 0 1
  have k : (fun x y : Fin 2 => fl J (f x) (f y)) = fun x y => if x = y then 0 else (J : ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b
    · exact ite_eq_right Spin.nn_ne
    · exact ite_eq_left n1
    · exact ite_eq_left (Spin.nn_symm.1 n1)
    · exact ite_eq_right Spin.nn_ne
  rw [k] at g
  refine (Spin.two_ising (by exact_mod_cast hJ)).trans (g.trans ?_)
  refine (ENNReal.ofReal_le_iff_le_toReal (fin_ising J _)).1 ?_
  refine le_trans (le_of_eq ?_) (le_iSup (fun V => ENNReal.ofReal (gV (ising 1) (fl J) V e₁ 0)) V)
  congr 1

/-- **The critical coupling of the Ising model is finite.** -/
theorem bdd_ising : BddAbove (Sub (ising 1)) := by
  have L := ising_law 1
  obtain ⟨N, hN⟩ := exists_nat_gt (81 * cSl)
  have cp := cSl_pos
  have N1 : (1 : ℝ) ≤ N := by
    have : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h] at hN; push_cast at hN; linarith
      · exact h
    exact_mod_cast this
  refine ⟨(2 * (4 * N + 1) : ℕ), fun J hJ => ?_⟩
  by_contra big
  have J1 : (2 * (4 * N + 1) : ℝ) < J := by exact_mod_cast not_le.1 big
  have J0 : (0 : ℝ) < J := by linarith
  set G : Z4 → ℝ := fun x => (SS (ising 1) J x).toReal with hG
  have M := mon_of L (fin_ising J)
  have g1 : ∀ x, G x ≤ 1 := fun x => by
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one, ← isG_SS]; exact isG_le_one le_rfl _ _
  -- the values on the axis
  set u : ℕ → ℝ := fun n => G (Fin.cons (n : ℤ) 0) with hu
  have u1 : 1 - 1 / (J : ℝ) ≤ u 1 := by have := one_ge J (by exact_mod_cast J0); simpa only [hu, hG, Nat.cast_one] using this
  have u01 : u 1 ≤ u 0 := M.mono _ _ fun i => Fin.cases (by simp) (fun l => by simp) i
  have cv : ∀ n, u (n + 1) - u (n + 2) ≤ u n - u (n + 1) := fun n => by
    have := M.conv 0 n
    simp only [hu]; push_cast; simp only [hG] at this ⊢; linarith
  have inc : ∀ n, u n - u (n + 1) ≤ 1 / J := fun n => by
    induction n with
    | zero => have g : u 0 ≤ 1 := g1 _; change u 0 - u 1 ≤ _; linarith
    | succ n ih => exact (cv n).trans ih
  have un : ∀ n : ℕ, 1 - (n + 1) * (1 / (J : ℝ)) ≤ u n := fun n => by
    induction n with
    | zero => push_cast; linarith
    | succ n ih => have := inc n; push_cast; linarith
  have half : ∀ v ∈ zb N, 1 / 2 ≤ G v := fun v hv => by
    have a : G (Fin.cons ((4 * N : ℕ) : ℤ) 0) ≤ G v := by
      refine ENNReal.toReal_mono (fin_ising J _) (S_four L ((Nat.mul_le_mul_left 4 (mem_zb.1 hv)).trans ?_))
      exact (le_of_eq (by rw [Fin.cons_zero, Int.natAbs_natCast])).trans (le_nrm (Fin.cons ((4 * N : ℕ) : ℤ) 0 : Z4) 0)
    refine le_trans ?_ ((un (4 * N)).trans a)
    have : (((4 * N : ℕ) : ℝ) + 1) * (1 / J) ≤ 1 / 2 := by
      push_cast
      rw [mul_one_div, div_le_iff₀ J0]; linarith
    linarith
  have low := card_nsmul_le_sum (zb N) G (1 / 2) half
  rw [zb_card, nsmul_eq_mul] at low
  have s := slide_of L hJ 1 N le_rfl (by exact_mod_cast N1)
  rw [div_le_iff₀ (by positivity), Nat.cast_one, one_pow, div_one] at s
  have one : chiB G 1 ≤ 81 := by
    refine (sum_le_card_nsmul _ _ 1 fun v _ => g1 v).trans_eq ?_
    rw [zb_card, nsmul_eq_mul]; norm_num
  have up : chiB G N ≤ 81 * cSl * (N : ℝ) ^ 2 := by
    refine s.trans ?_
    have := mul_le_mul_of_nonneg_left one cp.le
    have N2 : (0 : ℝ) ≤ N ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) N2
  have low' : (N : ℝ) ^ 4 ≤ chiB G N := by
    refine le_trans ?_ low
    push_cast
    have : (2 * (N : ℝ)) ^ 4 ≤ (2 * N + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have p4 : (0 : ℝ) ≤ N ^ 4 := by positivity
    linarith [mul_pow (2 : ℝ) N 4]
  have : (N : ℝ) ^ 2 * N ^ 2 ≤ N ^ 2 * (81 * cSl) := by linarith [low'.trans up, (by ring : (N : ℝ) ^ 2 * N ^ 2 = N ^ 4)]
  have := le_of_mul_le_mul_left this (by positivity)
  nlinarith

/-- The `φ⁴` two-point function dominates that of Ising spins `±T` for some `T > 0`. -/
theorem phi_cmp {l : ℝ} (hl : 0 < l) (mu : ℝ) : ∃ (T : ℝ) (c : ℝ≥0), 0 < T ∧ 0 < c ∧ ∀ (J : ℝ≥0) x,
    ENNReal.ofReal (T ^ 2) * SS (ising 1) (c * J) x ≤ SS (nphi l mu) J x := by
  have L := nphi_law (mu := mu) hl
  obtain ⟨T, T0, hT⟩ := Spin.small_ising L (by unfold nphi; exact withDensity_absolutelyContinuous _ _ Real.volume_singleton)
  set c : ℝ≥0 := ⟨T ^ 2, sq_nonneg T⟩ with hc
  have c0 : 0 < c := by rw [← NNReal.coe_pos]; exact pow_pos T0 2
  refine ⟨T, c, T0, c0, fun J x => ?_⟩
  unfold SS gInf
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun V => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold gV
  split_ifs with h
  · have := (ising_law 1).fin
    have k := Spin.compare L (ising_law T) hT (J := fun a b : V => fl J a b) (J' := fun a b : V => fl J a b) (fun _ _ => fl_nonneg _ _) (fun _ _ => le_rfl) ⟨x, h.1⟩ ⟨0, h.2⟩
    rw [Spin.ising_scale] at k
    refine (le_of_eq ?_).trans k
    refine Eq.trans ?_ (Spin.G_scale (ising 1) T (fun a b : V => fl J a b) ⟨x, h.1⟩ ⟨0, h.2⟩).symm
    congr 2
    ext a b
    unfold fl; split_ifs
    · rw [NNReal.coe_mul]; rfl
    · simp
  · rw [mul_zero]

/-- **The critical coupling of the `φ⁴` models is finite.** -/
theorem bdd_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : BddAbove (Sub (nphi l mu)) := by
  obtain ⟨T, c, T0, c0, cmp⟩ := phi_cmp hl mu
  obtain ⟨B, hB⟩ := bdd_ising
  refine ⟨B / c, fun J hJ => ?_⟩
  rw [le_div_iff₀ c0, mul_comm]
  refine hB (?_ : ∑' x, SS (ising 1) (c * J) x ≠ ∞)
  have t0 : ENNReal.ofReal (T ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos T0 2)).ne'
  have : ENNReal.ofReal (T ^ 2) * ∑' x, SS (ising 1) (c * J) x ≠ ∞ := by
    rw [← ENNReal.tsum_mul_left]
    exact ne_top_of_le_ne_top hJ (ENNReal.tsum_le_tsum (cmp J))
  exact fun h => this (by rw [h, ENNReal.mul_top t0])

/-! ### (C1) to (C6) for the two models, without hypotheses -/

/-- **(C1) to (C6) for the critical Ising model on `ℤ⁴`.** -/
theorem facts_ising : ∃ C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < c₄ ∧ 0 ≤ c₆ ∧ Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc (ising 1)) (isG0 (Jc (ising 1))) := by
  have h := facts_crit (ising_law 1) lieb_ising fin_ising bdd_ising
  have e : isG0 (Jc (ising 1)) = fun x => (SS (ising 1) (Jc (ising 1)) x).toReal := by ext x; unfold isG0; rw [isG_SS]
  rwa [e]

/-- **(C1) to (C6) for the critical `φ⁴` models on `ℤ⁴`.** -/
theorem facts_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : ∃ C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < c₄ ∧ 0 ≤ c₆ ∧
    Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc (nphi l mu)) (Phi4.phG0 l mu (Jc (nphi l mu))) := by
  have h := facts_crit (nphi_law (mu := mu) hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have e : Phi4.phG0 l mu (Jc (nphi l mu)) = fun x => (SS (nphi l mu) (Jc (nphi l mu)) x).toReal := by ext x; unfold Phi4.phG0; rw [phG_SS]
  rwa [e]

end DSTriviality.Flat
