module

public import DSTriviality.LightTay

/-!
# Integrals over `s ∈ [-1, 1]` with the weight `(1 - s²)^α`, `α > -1`

`avs α g` is the integral.  `avs_ibp`: integration by parts for powers of `Q = S - 2 w s`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace Light

/-- The integral with the weight. -/
noncomputable def avs (α : ℝ) (g : ℝ → ℝ) : ℝ := ∫ s in (-1:ℝ)..1, (1 - s ^ 2) ^ α * g s

lemma wt_int {α : ℝ} (hα : -1 < α) : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ α) volume (-1) 1 := by
  have key : ∀ s : ℝ, s ∈ Set.Ioo (-1:ℝ) 1 → (1 - s ^ 2) ^ α ≤ (1 - s) ^ α * (2 ^ α + 1) + (1 + s) ^ α * (2 ^ α + 1) := fun s ⟨h1, h2⟩ => by
    have a : 0 < 1 - s := by linarith
    have b : 0 < 1 + s := by linarith
    have e : (1 - s ^ 2) ^ α = (1 - s) ^ α * (1 + s) ^ α := by rw [← Real.mul_rpow a.le b.le]; congr 1; ring
    have pa := Real.rpow_pos_of_pos a α
    have pb := Real.rpow_pos_of_pos b α
    have up : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → x ^ α ≤ 2 ^ α + 1 := fun x x1 x2 => by
      have := Real.rpow_pos_of_pos two_pos α
      rcases le_total 0 α with h | h
      · linarith [Real.rpow_le_rpow (by linarith) x2 h]
      · linarith [Real.rpow_le_one_of_one_le_of_nonpos x1 h]
    have u2 := (Real.rpow_pos_of_pos two_pos α)
    rw [e]
    rcases le_total 0 s with h | h
    · nlinarith [mul_le_mul_of_nonneg_left (up (1 + s) (by linarith) (by linarith)) pa.le, mul_pos pb u2]
    · nlinarith [mul_le_mul_of_nonneg_left (up (1 - s) (by linarith) (by linarith)) pb.le, mul_pos pa u2]
  have i1 : IntervalIntegrable (fun s : ℝ => (1 + s) ^ α) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2) hα).comp_add_left 1
    norm_num at this; exact this
  have i2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ α) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 2) (b := 0) hα).comp_sub_left 1
    norm_num at this; exact this
  have i3 := (i2.mul_const (2 ^ α + 1)).add (i1.mul_const (2 ^ α + 1))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at i3 ⊢
  refine i3.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_)
  have : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos this _)]
  exact key s hs

lemma avs_int {α : ℝ} (hα : -1 < α) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1) 1)) : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ α * g s) volume (-1) 1 :=
  (wt_int hα).mul_continuousOn (by rwa [Set.uIcc_of_le (by norm_num)])

variable {α : ℝ}

lemma avs_add (hα : -1 < α) {g h : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1) 1)) (hh : ContinuousOn h (Set.Icc (-1) 1)) : avs α (fun s => g s + h s) = avs α g + avs α h := by
  unfold avs; rw [← intervalIntegral.integral_add (avs_int hα hg) (avs_int hα hh)]; simp only [mul_add]

lemma avs_mul (c : ℝ) (g : ℝ → ℝ) : avs α (fun s => c * g s) = c * avs α g := by
  unfold avs; rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring

lemma avs_congr {g h : ℝ → ℝ} (H : ∀ s ∈ Set.Icc (-1:ℝ) 1, g s = h s) : avs α g = avs α h := by
  unfold avs; refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hs; simp only [H s hs]

lemma avs_mono (hα : -1 < α) {g h : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1) 1)) (hh : ContinuousOn h (Set.Icc (-1) 1)) (H : ∀ s ∈ Set.Icc (-1:ℝ) 1, g s ≤ h s) : avs α g ≤ avs α h := by
  unfold avs
  refine intervalIntegral.integral_mono_on (by norm_num) (avs_int hα hg) (avs_int hα hh) fun s hs => ?_
  exact mul_le_mul_of_nonneg_left (H s hs) (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)

lemma avs_abs (hα : -1 < α) {g h : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1) 1)) (hh : ContinuousOn h (Set.Icc (-1) 1)) (H : ∀ s ∈ Set.Icc (-1:ℝ) 1, |g s| ≤ h s) : |avs α g| ≤ avs α h := by
  refine abs_le.2 ⟨?_, avs_mono hα hg hh fun s hs => (le_abs_self _).trans (H s hs)⟩
  have := avs_mono hα (g := fun s => (-1) * h s) (h := g) (continuousOn_const.mul hh) hg fun s hs => by linarith [neg_abs_le (g s), H s hs]
  rw [avs_mul] at this; linarith

/-- The total weight. -/
noncomputable def tw (α : ℝ) : ℝ := avs α fun _ => 1

lemma tw_pos (hα : -1 < α) : 0 < tw α := by
  unfold tw avs
  simp only [mul_one]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (wt_int hα) (fun s hs => Real.rpow_pos_of_pos (by nlinarith [hs.1, hs.2]) _) (by norm_num)

lemma avs_const (c : ℝ) : avs α (fun _ => c) = c * tw α := by unfold tw; rw [← avs_mul]; simp only [mul_one]

/-- The power `(S - 2 w s)^(-q)`. -/
noncomputable def qp (S w q s : ℝ) : ℝ := (S - 2 * w * s) ^ (-q)

lemma qp_cont {S w : ℝ} (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < S - 2 * w * s) (q : ℝ) : ContinuousOn (qp S w q) (Set.Icc (-1) 1) :=
  ContinuousOn.rpow_const (by fun_prop) fun s hs => Or.inl (h s hs).ne'

/-- **Integration by parts.** -/
lemma avs_ibp (hα : -1 < α) {S w : ℝ} (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, 0 < S - 2 * w * s) (q : ℝ) (k : ℕ) :
    avs α (fun s => s * (1 - s ^ 2) ^ k * qp S w q s) = w * q / (α + 1 + k) * avs α (fun s => (1 - s ^ 2) ^ (k + 1) * qp S w (q + 1) s) := by
  have a0 : 0 < α + 1 + k := by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have c1 : ContinuousOn (fun s : ℝ => s * (1 - s ^ 2) ^ k * qp S w q s) (Set.Icc (-1) 1) := (by fun_prop : ContinuousOn (fun s : ℝ => s * (1 - s ^ 2) ^ k) _).mul (qp_cont h q)
  have c2 : ContinuousOn (fun s : ℝ => (1 - s ^ 2) ^ (k + 1) * qp S w (q + 1) s) (Set.Icc (-1) 1) := (by fun_prop : ContinuousOn (fun s : ℝ => (1 - s ^ 2) ^ (k + 1)) _).mul (qp_cont h (q + 1))
  set G : ℝ → ℝ := fun s => (1 - s ^ 2) ^ (α + 1 + k) * qp S w q s
  have gc : ContinuousOn G (Set.Icc (-1) 1) := (ContinuousOn.rpow_const (by fun_prop) fun s _ => Or.inr a0.le).mul (qp_cont h q)
  have split : ∀ s ∈ Set.Ioo (-1:ℝ) 1, ∀ j : ℕ, (1 - s ^ 2) ^ (α + j) = (1 - s ^ 2) ^ α * (1 - s ^ 2) ^ j := fun s hs j => by
    rw [Real.rpow_add (by nlinarith [hs.1, hs.2]), Real.rpow_natCast]
  have der : ∀ s ∈ Set.Ioo (-1:ℝ) 1, HasDerivAt G (-(2 * (α + 1 + k)) * ((1 - s ^ 2) ^ α * (s * (1 - s ^ 2) ^ k * qp S w q s)) + 2 * w * q * ((1 - s ^ 2) ^ α * ((1 - s ^ 2) ^ (k + 1) * qp S w (q + 1) s))) s := fun s hs => by
    have p : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have p' := h s ⟨hs.1.le, hs.2.le⟩
    have e1 := (((hasDerivAt_id' s).pow 2).const_sub 1).rpow_const (p := α + 1 + k) (Or.inl p.ne')
    have e2 := (((hasDerivAt_id' s).const_mul (2 * w)).const_sub S).rpow_const (p := -q) (Or.inl p'.ne')
    refine (e1.mul e2).congr_deriv ?_
    simp only [Pi.pow_apply]
    have s1 := split s hs k
    have s2 := split s hs (k + 1)
    rw [show α + 1 + (k:ℝ) - 1 = α + k by ring, s1, show α + 1 + (k:ℝ) = α + ((k + 1 : ℕ) : ℝ) by push_cast; ring, s2]
    unfold qp
    rw [show -(q + 1) = -q - 1 by ring]
    push_cast; ring
  have int := ((avs_int hα c1).const_mul (-(2 * (α + 1 + k)))).add ((avs_int hα c2).const_mul (2 * w * q))
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) gc der int
  have z1 : G 1 = 0 := by simp only [G]; norm_num; left; exact Real.zero_rpow a0.ne'
  have z2 : G (-1) = 0 := by simp only [G]; norm_num; left; exact Real.zero_rpow a0.ne'
  rw [z1, z2, intervalIntegral.integral_add ((avs_int hα c1).const_mul _) ((avs_int hα c2).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at F
  unfold avs
  rw [div_mul_eq_mul_div, eq_div_iff a0.ne']
  linarith

end Light
