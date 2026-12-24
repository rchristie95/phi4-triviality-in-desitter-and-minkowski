module

public import DSTriviality.TorBox
public import DSTriviality.SuscPower

/-!
# The susceptibility near the critical point

`Fam`: a family of single-site laws `ρ s` and couplings `j s`, `0 < s ≤ S`, with the infrared bound, a finite susceptibility `X(s)`, and
`(s - s') X_n(s) ≤ C₁ + C₂ ∑ G_n(s')²` on every torus for `s' < s`.  `susc`: then `s^50 X(s)^49 ≤ A`, with `A` that depends only on the constants.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Src GS
open Spin (G gV ising ising_law Law gInf)

variable {ρ : Measure ℝ} {J : ℝ≥0}

lemma gV_SS (fin : ∀ x, SS ρ J x ≠ ∞) (V : Finset Z4) (x : Z4) : gV ρ (fl J) V 0 x ≤ (SS ρ J x).toReal := by
  rw [gV_symm]
  exact (ENNReal.ofReal_le_iff_le_toReal (fin x)).1 (le_iSup (fun V => ENNReal.ofReal (gV ρ (fl J) V x 0)) V)

lemma SS_summable (hs : ∑' x, SS ρ J x ≠ ∞) : Summable fun x => (SS ρ J x).toReal := ENNReal.summable_toReal hs

lemma sum_biUnion_ge {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset β) (t : β → Finset α) {f : α → ℝ} (f0 : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg fun x _ => f0 x
    linarith

/-- `Y_r → 0` if the two-point function is summable. -/
theorem Y_zero (hρ : Law ρ) (hs : ∑' x, SS ρ J x ≠ ∞) {ε : ℝ} (ε0 : 0 < ε) : ∃ r, Yf ρ J r ≤ ε := by
  classical
  have fin : ∀ x, SS ρ J x ≠ ∞ := fun x => ne_top_of_le_ne_top hs (ENNReal.le_tsum x)
  set f : Z4 → ℝ := fun x => (SS ρ J x).toReal with hf
  have f0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have e0 : 0 < ε / (8 * (J + 1)) := by positivity
  obtain ⟨F, hF⟩ := summable_iff_vanishing.1 (SS_summable hs) (Metric.ball 0 (ε / (8 * (J + 1)))) (Metric.ball_mem_nhds _ e0)
  set r := F.sup nrm + 1 with hr
  have far : ∀ T : Finset Z4, (∀ v ∈ T, nrm v = r) → ∑ v ∈ T, f v ≤ ε / (8 * (J + 1)) := fun T hT => by
    have := hF T (Finset.disjoint_left.2 fun v hv hF => by
      have a := hT v hv
      have b : nrm v ≤ F.sup nrm := le_sup hF
      omega)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this.le
  refine ⟨r, ?_⟩
  have h : ∑ q ∈ edges r, gV ρ (fl J) (zb r) 0 q.1 ≤ 8 * (ε / (8 * (J + 1))) := by
    refine (sum_le_sum fun q _ => gV_SS fin _ q.1).trans ?_
    unfold edges
    refine (sum_biUnion_ge _ _ (f := fun q : Z4 × Z4 => f q.1) fun q => f0 q.1).trans ?_
    refine (sum_le_card_nsmul _ _ (ε / (8 * (J + 1))) fun q _ => ?_).trans_eq (by simp)
    rw [sum_image fun a _ b _ h => (Prod.ext_iff.1 h).1]
    refine far _ fun v hv => ?_
    rw [Fintype.mem_piFinset] at hv
    refine le_antisymm (nrm_le.2 fun i => ?_) ?_
    · have := hv i
      split_ifs at this
      · rw [mem_singleton] at this; omega
      · rw [mem_singleton] at this; omega
      · rw [mem_Icc] at this; omega
    · have := hv q.1
      have l := le_nrm v q.1
      simp only [ite_true] at this
      split_ifs at this <;> rw [mem_singleton] at this <;> omega
  unfold Yf
  have J1 : (J : ℝ) ≤ J + 1 := by linarith
  refine (mul_le_mul J1 h (sum_nonneg fun q _ => Spin.gV_nonneg hρ fl_nonneg _ _ _) (by positivity)).trans_eq ?_
  field_simp

/-- The susceptibility. -/
noncomputable def Xi (ρ : Measure ℝ) (J : ℝ≥0) : ℝ := (∑' x, SS ρ J x).toReal

lemma Xi_sum (hs : ∑' x, SS ρ J x ≠ ∞) (F : Finset Z4) : ∑ x ∈ F, (SS ρ J x).toReal ≤ Xi ρ J := by
  have fin : ∀ x, SS ρ J x ≠ ∞ := fun x => ne_top_of_le_ne_top hs (ENNReal.le_tsum x)
  unfold Xi
  rw [ENNReal.tsum_toReal_eq fin]
  exact (SS_summable hs).sum_le_tsum F fun x _ => ENNReal.toReal_nonneg

/-- The susceptibility is the supremum over boxes. -/
lemma Xi_box (hρ : Law ρ) {X : ℝ} (X0 : 0 ≤ X) (h : ∀ r, ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x ≤ X) : ∑' x, SS ρ J x ≠ ∞ ∧ Xi ρ J ≤ X := by
  have k : ∑' x, SS ρ J x ≤ ENNReal.ofReal X := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    unfold SS gInf
    have dir : ∀ x ∈ F, Monotone fun V : Finset Z4 => ENNReal.ofReal (gV ρ (fl J) V x 0) := fun x _ V W h => ENNReal.ofReal_le_ofReal (Spin.gV_mono hρ fl_nonneg h _ _)
    have e := ENNReal.finsetSum_iSup_of_monotone (s := F) (f := fun (x : Z4) (V : Finset Z4) => ENNReal.ofReal (gV ρ (fl J) V x 0)) fun x V W h => ENNReal.ofReal_le_ofReal (Spin.gV_mono hρ fl_nonneg h _ _)
    rw [e]
    refine iSup_le fun V => ?_
    set r := (V ∪ F).sup nrm with hr
    have sub : ∀ x ∈ V ∪ F, x ∈ zb r := fun x hx => mem_zb.2 (le_sup hx)
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => Spin.gV_nonneg hρ fl_nonneg _ _ _]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h r))
    refine (sum_le_sum fun x _ => Spin.gV_mono hρ fl_nonneg (fun a ha => sub a (mem_union_left _ ha)) _ _).trans ?_
    simp only [gV_symm (zb r) (fl J) _ 0]
    exact sum_le_sum_of_subset_of_nonneg (fun a ha => sub a (mem_union_right _ ha)) fun x _ _ => Spin.gV_nonneg hρ fl_nonneg _ _ _
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top k, ?_⟩
  unfold Xi
  exact ENNReal.toReal_le_of_le_ofReal X0 k

/-- The hypotheses on the family. -/
structure Fam0 (ρ : ℝ → Measure ℝ) (j : ℝ → ℝ≥0) (S K : ℝ) : Prop where
  law : ∀ s ∈ Set.Ioc 0 S, Law (ρ s)
  add : ∀ s ∈ Set.Ioc 0 S, AddLaw (ρ s)
  lieb : ∀ s ∈ Set.Ioc 0 S, LiebLaw (ρ s)
  sum : ∀ s ∈ Set.Ioc 0 S, ∑' x, SS (ρ s) (j s) x ≠ ∞
  up0 : ∀ s ∈ Set.Ioc 0 S, (SS (ρ s) (j s) 0).toReal ≤ K
  up : ∀ s ∈ Set.Ioc 0 S, ∀ v, v ≠ 0 → (SS (ρ s) (j s) v).toReal ≤ K / (nrm v : ℝ) ^ 2

/-- The same with the growth on tori. -/
structure Fam (ρ : ℝ → Measure ℝ) (j : ℝ → ℝ≥0) (S K c₀ C₁ C₂ : ℝ) : Prop extends Fam0 ρ j S K where
  low : ∀ s ∈ Set.Ioc 0 S, c₀ ≤ (SS (ρ s) (j s) 0).toReal
  grow : ∀ s ∈ Set.Ioc 0 S, ∀ s' ∈ Set.Ioc 0 S, s' < s → ∀ n : ℕ, 1 < n → ∀ [NeZero n], (s - s') * ∑ y, gT (ρ s) (j s) n 0 y ≤ C₁ + C₂ * ∑ y, gT (ρ s') (j s') n 0 y ^ 2

set_option maxRecDepth 8000 in
/-- **The susceptibility near the critical point.** -/
theorem susc {S K c₀ C₁ C₂ : ℝ} (S0 : 0 < S) (K0 : 0 < K) (c0 : 0 < c₀) (h1 : 0 < C₁) (h2 : 0 ≤ C₂) :
    ∃ A > 0, ∀ (ρ : ℝ → Measure ℝ) (j : ℝ → ℝ≥0), Fam ρ j S K c₀ C₁ C₂ → ∀ s ∈ Set.Ioc 0 S, s ^ 50 * Xi (ρ s) (j s) ^ 49 ≤ A := by
  obtain ⟨C, C0, hC⟩ := bub_pow K0.le
  set D : ℝ := 2 ^ 100 * (C₁ ^ 100 / c₀ + (4 * C₂) ^ 100 * C) with hD
  obtain ⟨A, A0, hA⟩ := trick (S := S) (C := D) S0
    (mul_pos (pow_pos zero_lt_two _) (add_pos_of_pos_of_nonneg (div_pos (pow_pos h1 _) c0) (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) h2) _) C0.le)))
  refine ⟨A, A0, fun ρ j F => ?_⟩
  have fin : ∀ s ∈ Set.Ioc 0 S, ∀ x, SS (ρ s) (j s) x ≠ ∞ := fun s hs x => ne_top_of_le_ne_top (F.sum s hs) (ENNReal.le_tsum x)
  refine hA (fun s => Xi (ρ s) (j s)) (fun s _ => ENNReal.toReal_nonneg) fun s' s s'0 hs hS => ?_
  have m : s ∈ Set.Ioc 0 S := ⟨s'0.trans hs, hS⟩
  have m' : s' ∈ Set.Ioc 0 S := ⟨s'0, hs.le.trans hS⟩
  obtain ⟨r, hr⟩ := Y_zero (F.law s' m') (F.sum s' m') (ε := 1 / 2) (by norm_num)
  set B := ∑ x ∈ zb r, (SS (ρ s') (j s') x).toReal ^ 2 with hB
  have B0 : 0 ≤ B := sum_nonneg fun x _ => sq_nonneg _
  have d : 0 < s - s' := sub_pos.2 hs
  have b1 : (s - s') * Xi (ρ s) (j s) ≤ C₁ + 4 * C₂ * B := by
    rw [mul_comm, ← le_div_iff₀ d]
    refine (Xi_box (F.law s m) (div_nonneg (by positivity) d.le) fun R => ?_).2
    rw [le_div_iff₀ d, mul_comm]
    set n := 2 * max r R + 2 with hn
    have : NeZero n := ⟨by omega⟩
    have g := F.grow s m s' m' hs n (by omega)
    have g1 : ∑ x ∈ zb R, gV (ρ s) (fl (j s)) (zb R) 0 x ≤ ∑ y, gT (ρ s) (j s) n 0 y := by
      have hn' : 2 * R + 1 < n := by omega
      have z : (0 : Z4) ∈ zb R := mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)
      refine (sum_le_sum fun x hx => box_torus (F.law s m) (j s) hn' z hx).trans ?_
      rw [pr_zero, ← sum_image (f := fun y => gT (ρ s) (j s) n 0 y) fun x hx y hy h => pr_inj hn' ((mem_zb.1 hx).trans (Nat.le_succ _)) (mem_zb.1 hy) h]
      exact sum_le_univ_sum_of_nonneg fun y => gT_nonneg (F.law s m) _ _ _
    have g2 := sq_torus (F.law s' m') (j s') (F.add s' m') (F.lieb s' m') (n := n) (r := r) (by omega) hr
    have g3 : ∑ x ∈ zb r, gV (ρ s') (fl (j s')) (zb r) 0 x ^ 2 ≤ B :=
      sum_le_sum fun x _ => pow_le_pow_left₀ (Spin.gV_nonneg (F.law s' m') fl_nonneg _ _ _) (gV_SS (fin s' m') _ x) 2
    calc _ ≤ (s - s') * ∑ y, gT (ρ s) (j s) n 0 y := mul_le_mul_of_nonneg_left g1 d.le
      _ ≤ _ := g
      _ ≤ C₁ + C₂ * (4 * B) := by gcongr; exact g2.trans (by linarith)
      _ = _ := by ring
  have b2 := hC (fun x => (SS (ρ s') (j s') x).toReal) (fun x => ENNReal.toReal_nonneg) (F.up0 s' m') (F.up s' m') (zb r)
  have b3 := b2.trans (mul_le_mul_of_nonneg_left (Xi_sum (F.sum s' m') (zb r)) C0.le)
  have b4 : c₀ ≤ Xi (ρ s') (j s') := (F.low s' m').trans (by simpa using Xi_sum (F.sum s' m') {0})
  have X0 : 0 ≤ Xi (ρ s) (j s) := ENNReal.toReal_nonneg
  have p : (C₁ + 4 * C₂ * B) ^ 100 ≤ 2 ^ 100 * (C₁ ^ 100 + (4 * C₂ * B) ^ 100) := by
    have t0 : 0 ≤ 4 * C₂ * B := by positivity
    have h := add_pow_le h1.le t0 100
    have e : (2 : ℝ) ^ (100 - 1) ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h.trans (mul_le_mul_of_nonneg_right e (add_nonneg (pow_nonneg h1.le _) (pow_nonneg t0 _)))
  calc _ ≤ (C₁ + 4 * C₂ * B) ^ 100 := pow_le_pow_left₀ (mul_nonneg d.le X0) b1 100
    _ ≤ _ := p
    _ ≤ 2 ^ 100 * (C₁ ^ 100 / c₀ * Xi (ρ s') (j s') + (4 * C₂) ^ 100 * (C * Xi (ρ s') (j s'))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (pow_nonneg (by norm_num) _)
        · rw [div_mul_eq_mul_div, le_div_iff₀ c0]
          exact mul_le_mul_of_nonneg_left b4 (pow_nonneg h1.le _)
        · rw [mul_pow (4 * C₂) B]
          exact mul_le_mul_of_nonneg_left b3 (pow_nonneg (by positivity) _)
    _ = _ := by rw [hD]; ring

end DSTriviality.Flat
