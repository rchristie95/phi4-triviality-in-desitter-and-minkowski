import RealTime.GapLen4

/-!
# Decay in Euclidean time of reflection-positive forms

`dbl`: the doubling argument.  `cov_dec`: for a lattice two-point function that decays with the rate `m`, the form `⟨θf, τ_k f⟩` decays as `e^{-mk}` without an additional constant.
`lim_dec`: so the limits decay as `e^{-Mt}` if `m_n L_n → M`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current FlatTriviality DSTriviality.OS

/-- **The doubling argument.** -/
lemma dbl {q r C : ℝ} {b : ℕ → ℝ} (q0 : 0 ≤ q) (r0 : 0 < r) (h : ∀ j, b j ^ 2 ≤ q * b (j + 1)) (hC : ∀ j, b j ≤ C * r ^ 2 ^ j) : b 0 ≤ q * r := by
  by_contra k
  push Not at k
  rcases q0.eq_or_lt with e | e
  · have := h 0
    rw [← e, zero_mul] at this k
    nlinarith
  have qr : 0 < q * r := mul_pos e r0
  have b0 : 0 < b 0 := qr.trans k
  set β := b 0 / (q * r) with hβ
  have β1 : 1 < β := (one_lt_div qr).2 k
  have low : ∀ j, q * (β * r) ^ 2 ^ j ≤ b j := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_one, hβ]; refine le_of_eq ?_; field_simp
    | succ j ih =>
      have a0 : 0 ≤ q * (β * r) ^ 2 ^ j := by positivity
      have := (pow_le_pow_left₀ a0 ih 2).trans (h j)
      rw [mul_pow, ← pow_mul, ← pow_succ, sq q, mul_assoc] at this
      exact le_of_mul_le_mul_left this e
  have up : ∀ j : ℕ, β ^ 2 ^ j ≤ C / q := fun j => by
    have := (low j).trans (hC j)
    rw [mul_pow, ← mul_assoc] at this
    rw [le_div_iff₀ e, mul_comm]
    exact le_of_mul_le_mul_right this (pow_pos r0 _)
  have t : Tendsto (fun j : ℕ => β ^ 2 ^ j) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt β1).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨j, hj⟩ := (t.eventually_gt_atTop (C / q)).exists
  exact absurd (up j) (not_le.2 hj)

/-- The inequality of Cauchy and Schwarz from a quadratic form. -/
lemma quad {A B D : ℝ} (h : ∀ s t : ℝ, 0 ≤ s ^ 2 * A + 2 * (s * t) * B + t ^ 2 * D) : B ^ 2 ≤ A * D := by
  have A0 : 0 ≤ A := by simpa using h 1 0
  have D0 : 0 ≤ D := by simpa using h 0 1
  rcases D0.eq_or_lt with e | e
  · rw [← e, mul_zero]
    by_contra k
    have B0 : B ≠ 0 := fun h => k (by rw [h]; simp)
    have := h (-1) ((A + 1) / B)
    rw [← e, mul_zero, add_zero] at this
    have e2 : 2 * (-1 * ((A + 1) / B)) * B = -2 * (A + 1) := by field_simp
    rw [e2] at this; linarith
  · have h1 := h D (-B)
    have h2 : 0 ≤ D * (A * D - B ^ 2) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right h2 e]

section
variable {S : Z4 → ℝ} {L : ℕ}

lemma ptax (L k : ℕ) : pt L (onAxis k) = timeVec ((k : ℝ) / L) := by
  ext i
  unfold Flat.pt onAxis timeVec
  by_cases h : i = 0
  · subst h; simp
  · simp [h]

/-- A translation of the second function. -/
lemma cov_shift (m : Z4) (f g : Test) : cov S L f (shift (pt L m) g) = (∑' x : Z4, ∑' y : Z4, f (pt L x) * g (pt L y) * S (x - y - m)) / sg S L := by
  unfold cov
  congr 1
  refine tsum_congr fun x => ?_
  rw [← (Equiv.addRight m).tsum_eq fun y => f (pt L x) * shift (pt L m) g (pt L y) * S (x - y)]
  refine tsum_congr fun y => ?_
  rw [Equiv.coe_addRight, shift_apply, show pt L (y + m) - pt L m = pt L y by ext i; simp only [Flat.pt, Pi.sub_apply, Pi.add_apply]; push_cast; ring, sub_add_eq_sub_sub]

variable (T : Two S) (hL : 1 ≤ L)
include T hL

/-- The decay with a constant that depends on everything. -/
lemma cov_shift_dec {A m : ℝ} (m0 : 0 ≤ m) (dec : ∀ x, S x ≤ A * Real.exp (-(m * nrm x))) (f g : Test) : ∃ C : ℝ, ∀ k : ℕ, cov S L f (shift (pt L (onAxis k)) g) ≤ C * Real.exp (-(m * k)) := by
  classical
  obtain ⟨V, hV⟩ := supp hL f
  obtain ⟨W, hW⟩ := supp hL g
  have s0 := sg_pos (L := L) T
  have A0 : 0 ≤ A := by
    have := (T.pos 0).le.trans (dec 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine ⟨(∑ x ∈ V, ∑ y ∈ W, |f (pt L x) * g (pt L y)| * (A * Real.exp (m * nrm (x - y)))) / sg S L, fun k => ?_⟩
  rw [cov_shift, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ s0.le
  rw [tsum_eq_sum (s := V) fun x hx => by simp [hV x hx], sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [tsum_eq_sum (s := W) fun y hy => by simp [hW y hy], sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [mul_assoc |f (Flat.pt L x) * g (Flat.pt L y)|]
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) (T.pos _).le).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine (dec _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) A0
  have t := le_nrm_sub (onAxis k) (x - y)
  rw [nrm_onAxis, nrm_sub_comm] at t
  have t' : (k : ℝ) ≤ nrm (x - y - onAxis k) + nrm (x - y) := by exact_mod_cast t
  have := mul_le_mul_of_nonneg_left t' m0
  linarith

lemma cov_radd (f g k : Test) : cov S L k (f + g) = cov S L k f + cov S L k g := by
  rw [cov_symm T _ _ hL, cov_add _ _ _ hL, cov_symm T f _ hL, cov_symm T g _ hL]

lemma cov_rsmul (r : ℝ) (f k : Test) : cov S L k (r • f) = r * cov S L k f := by rw [cov_symm T _ _ hL, cov_smul, cov_symm T f _ hL]

lemma cov_rsymm (f g : Test) : cov S L (timeRefl f) g = cov S L (timeRefl g) f := by
  rw [cov_symm T _ _ hL]
  have := cov_cube T (L := L) 1 (Function.update 1 0 (-1)) g (timeRefl f)
  change cov S L (timeRefl g) (timeRefl (timeRefl f)) = _ at this
  rw [refl_refl] at this
  exact this.symm

/-- Cauchy–Schwarz for the reflected form. -/
lemma cov_cs {f g : Test} (hf : PosTime f) (hg : PosTime g) : cov S L (timeRefl f) g ^ 2 ≤ cov S L (timeRefl f) f * cov S L (timeRefl g) g := by
  refine quad fun s t => ?_
  have := cov_rp T hL (pos_add (pos_smul s hf) (pos_smul t hg))
  rw [refl_add, refl_smul, refl_smul, cov_add _ _ _ hL, cov_radd T hL, cov_radd T hL, cov_rsmul T hL, cov_rsmul T hL, cov_rsmul T hL, cov_rsmul T hL, cov_smul, cov_smul, cov_smul, cov_smul, cov_rsymm T hL g f] at this
  linarith

/-- The two translations may be collected. -/
lemma cov_two (k : ℕ) (f : Test) : cov S L (timeRefl (shift (pt L (onAxis k)) f)) (shift (pt L (onAxis k)) f) = cov S L (timeRefl f) (shift (pt L (onAxis (2 * k))) f) := by
  have L0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [← cov_transl T (onAxis k), ptax, ptax, refl_shift_time, shift_shift, shift_shift]
  congr 2
  · rw [show timeVec ((k : ℝ) / L) + timeVec (-((k : ℝ) / L)) = 0 by unfold timeVec; rw [← Pi.single_add]; simp, shift_zero]
  · unfold timeVec; rw [← Pi.single_add]; congr 1; push_cast; ring

/-- **The decay of the reflected form on the lattice.** -/
theorem cov_dec {A m : ℝ} (m0 : 0 ≤ m) (dec : ∀ x, S x ≤ A * Real.exp (-(m * nrm x))) {f : Test} (hf : PosTime f) (k : ℕ) :
    cov S L (timeRefl f) (shift (pt L (onAxis k)) f) ≤ cov S L (timeRefl f) f * Real.exp (-(m * k)) := by
  obtain ⟨C, hC⟩ := cov_shift_dec T hL m0 dec (timeRefl f) f
  have := dbl (q := cov S L (timeRefl f) f) (r := Real.exp (-(m * k))) (C := C) (b := fun j => cov S L (timeRefl f) (shift (pt L (onAxis (2 ^ j * k))) f)) (cov_rp T hL hf) (Real.exp_pos _) (fun j => ?_) fun j => ?_
  · simpa using this
  · have h := cov_cs T hL hf (pos_shift (a := pt L (onAxis (2 ^ j * k))) (by rw [ptax]; simp only [timeVec, Pi.single_eq_same]; positivity) hf)
    rw [cov_two T hL] at h
    rw [show 2 ^ (j + 1) * k = 2 * (2 ^ j * k) by ring]
    exact h
  · refine (hC _).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 2; push_cast; ring

end

/-- **The decay of the limits.** -/
theorem lim_dec {S : ℕ → Z4 → ℝ} (T : ∀ n, Two (S n)) {L : ℕ → ℕ} (hL : ∀ n, 2 ≤ L n) (Li : Tendsto L atTop atTop) {A m : ℕ → ℝ} (m0 : ∀ n, 0 ≤ m n)
    (dec : ∀ n x, S n x ≤ A n * Real.exp (-(m n * nrm x))) {C : Test → Test → ℝ} (lim : ∀ f g, Tendsto (fun n => cov (S n) (L n) f g) atTop (𝓝 (C f g)))
    {M : ℝ} (hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M - ε ≤ m n * L n) {f : Test} (hf : PosTime f) {t : ℝ} (t0 : 0 ≤ t) :
    C (timeRefl f) (shift (timeVec t) f) ≤ C (timeRefl f) f * Real.exp (-(M * t)) := by
  have P : ∀ n, Pre Bd (cov (S n) (L n)) := fun n => cov_pre (T n) (hL n)
  set k : ℕ → ℕ := fun n => ⌊t * L n⌋₊ with hk
  set an : ℕ → Fin 4 → ℝ := fun n => pt (L n) (onAxis (k n)) with han
  have ha : Tendsto an atTop (𝓝 (timeVec t)) := by
    refine (near_pt (timeVec t) Li).congr fun n => ?_
    simp only [han]; congr 1; ext i
    unfold timeVec onAxis
    by_cases h : i = 0
    · subst h; simp only [Pi.single_eq_same, ite_true, hk]; rw [Int.natCast_floor_eq_floor (by positivity)]
    · simp [h]
  have tk : Tendsto (fun n => (k n : ℝ) / L n) atTop (𝓝 t) := by
    have := (tendsto_pi_nhds.1 ha) 0
    simp only [han, ptax] at this
    simpa [timeVec] using this
  -- the translated functions are close
  have cl : Tendsto (fun n => cov (S n) (L n) (timeRefl f) (shift (an n) f)) atTop (𝓝 (C (timeRefl f) (shift (timeVec t) f))) := by
    have d : Tendsto (fun n => cov (S n) (L n) (timeRefl f) (shift (an n) f) - cov (S n) (L n) (timeRefl f) (shift (timeVec t) f)) atTop (𝓝 0) := by
      obtain ⟨r1, r10, h1⟩ := supp_ball (timeRefl f)
      obtain ⟨r2, r20, h2⟩ := supp_ball f
      obtain ⟨K, K0, hK⟩ := bdd_abs (timeRefl f)
      obtain ⟨N, N0, hN⟩ := bdd_abs (shift (timeVec t) f)
      set r := max r1 (r2 + ‖timeVec t‖ + 1) with hr
      have sp : ∀ b, ‖b - timeVec t‖ ≤ 1 → ∀ y, shift b f y ≠ 0 → ‖y‖ ≤ r := fun b hb y hy => by
        have q1 : ‖y‖ ≤ ‖y - b‖ + ‖b‖ := norm_le_norm_sub_add y b
        have q2 : ‖b‖ ≤ ‖b - timeVec t‖ + ‖timeVec t‖ := norm_le_norm_sub_add b _
        have q3 : ‖y - b‖ ≤ r2 := h2 _ hy
        exact le_trans (by linarith) (le_max_right _ _)
      have sr : ∀ y, timeRefl f y ≠ 0 → ‖y‖ ≤ r := fun y hy => (h1 y hy).trans (le_max_left _ _)
      have uf := Metric.uniformContinuous_iff.1 (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous)
      rw [Metric.tendsto_atTop]
      intro ε hε
      have B0 : 0 ≤ Bd r * (K + (N + 1)) := mul_nonneg (Bd_nonneg _) (by linarith)
      obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, δ ≤ 1 ∧ Bd r * (K + (N + 1)) * δ ≤ ε / 2 := by
        refine ⟨min 1 (ε / 2 / (Bd r * (K + (N + 1)) + 1)), by positivity, min_le_left _ _, ?_⟩
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) B0).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      obtain ⟨η, η0, u⟩ := uf δ δ0
      obtain ⟨n1, hn1⟩ := Metric.tendsto_atTop.1 ha (min 1 η) (by positivity)
      refine ⟨n1, fun n hn => ?_⟩
      have d1 := hn1 n hn
      have c1 : ‖an n - timeVec t‖ ≤ 1 := by rw [← dist_eq_norm]; exact d1.le.trans (min_le_left _ _)
      have df : ∀ y, |shift (an n) f y - shift (timeVec t) f y| ≤ δ := fun y => (u (a := y - an n) (b := y - timeVec t) (by rw [dist_sub_left]; exact d1.trans_le (min_le_right _ _))).le
      have key := (P n).diff sr (sp _ c1) sr (sp (timeVec t) (by simp)) (M := K) (N := N + 1) (δ := δ) hK (fun y => by
        have := abs_sub_abs_le_abs_sub (shift (an n) f y) (shift (timeVec t) f y)
        linarith [df y, hN y]) (fun y => by simpa using δ0.le) df
      rw [Real.dist_eq, sub_zero]
      linarith
    have := d.add (lim (timeRefl f) (shift (timeVec t) f))
    rw [zero_add] at this
    exact this.congr fun n => by ring
  have q0 : 0 ≤ C (timeRefl f) f := ge_of_tendsto' (lim _ _) fun n => cov_rp (T n) (by have := hL n; omega) hf
  -- with `M - ε` in place of `M`
  have main : ∀ ε : ℝ, 0 < ε → C (timeRefl f) (shift (timeVec t) f) ≤ C (timeRefl f) f * Real.exp (-((M - ε) * t)) := fun ε hε => by
    have r : Tendsto (fun n => cov (S n) (L n) (timeRefl f) f * Real.exp (-((M - ε) * ((k n : ℝ) / L n)))) atTop (𝓝 (C (timeRefl f) f * Real.exp (-((M - ε) * t)))) :=
      (lim _ _).mul ((Real.continuous_exp.tendsto _).comp (tk.const_mul _).neg)
    refine le_of_tendsto_of_tendsto cl r ?_
    filter_upwards [hM ε hε] with n hn
    have L1 : 1 ≤ L n := by have := hL n; omega
    have L0 : (0 : ℝ) < L n := by exact_mod_cast L1
    refine (cov_dec (T n) L1 (m0 n) (dec n) hf (k n)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (cov_rp (T n) L1 hf))
    have := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ (k n : ℝ) / L n)
    refine this.trans_eq ?_
    field_simp
  have c : Tendsto (fun ε : ℝ => C (timeRefl f) f * Real.exp (-((M - ε) * t))) (𝓝[>] 0) (𝓝 (C (timeRefl f) f * Real.exp (-(M * t)))) := by
    have : Continuous fun ε : ℝ => C (timeRefl f) f * Real.exp (-((M - ε) * t)) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [sub_zero] at this
  exact ge_of_tendsto c (by filter_upwards [self_mem_nhdsWithin] with ε hε using main ε hε)

end RealTime.Gap
