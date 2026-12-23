import DSTriviality.IsingCur
import DSTriviality.LeeYangPhi

/-!
# Newman's inequalities for Ising spins

Ising spins are the limit `B → ∞` of the single-site density `exp(-B (s²-1)²)` (`well_lim`), so the inequalities that `LeeYangPhi.lean` proves for
`φ⁴` hold for them too (`ising_newman`): for `S = ∑ c_x σ_x` with `c_x ≥ 0`,
`½ ⟨S²⟩ z² - (3⟨S²⟩² - ⟨S⁴⟩) z⁴/24 ≤ log ⟨exp(z S)⟩ ≤ ½ ⟨S²⟩ z²`.
-/

open MeasureTheory Filter Topology Finset

namespace DSTriviality.LeeYang

open PhiFour Current

/-- The total mass of `exp(-B (s²-1)²)`. -/
noncomputable def mB (B : ℝ) : ℝ := ∫ s : ℝ, Real.exp (-(B * (s ^ 2 - 1) ^ 2))

/-- The normalised density. -/
noncomputable def rB (B s : ℝ) : ℝ := Real.exp (-(B * (s ^ 2 - 1) ^ 2)) / mB B

lemma gauss_dom {B : ℝ} (hB : 0 < B) (s : ℝ) :
    Real.exp (-(B * (s ^ 2 - 1) ^ 2)) ≤ Real.exp (-B * (s - 1) ^ 2) + Real.exp (-B * (s + 1) ^ 2) := by
  rcases le_total 0 s with h | h
  · have : Real.exp (-(B * (s ^ 2 - 1) ^ 2)) ≤ Real.exp (-B * (s - 1) ^ 2) := Real.exp_le_exp.2 (by
      have : (s - 1) ^ 2 ≤ (s ^ 2 - 1) ^ 2 := by
        rw [show (s ^ 2 - 1) ^ 2 = (s - 1) ^ 2 * (s + 1) ^ 2 by ring]
        exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
      nlinarith)
    linarith [Real.exp_pos (-B * (s + 1) ^ 2)]
  · have : Real.exp (-(B * (s ^ 2 - 1) ^ 2)) ≤ Real.exp (-B * (s + 1) ^ 2) := Real.exp_le_exp.2 (by
      have : (s + 1) ^ 2 ≤ (s ^ 2 - 1) ^ 2 := by
        rw [show (s ^ 2 - 1) ^ 2 = (s + 1) ^ 2 * (s - 1) ^ 2 by ring]
        exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
      nlinarith)
    linarith [Real.exp_pos (-B * (s - 1) ^ 2)]

lemma gauss_two {B : ℝ} (hB : 0 < B) : Integrable (fun s : ℝ => Real.exp (-B * (s - 1) ^ 2) + Real.exp (-B * (s + 1) ^ 2)) ∧
    ∫ s : ℝ, (Real.exp (-B * (s - 1) ^ 2) + Real.exp (-B * (s + 1) ^ 2)) = 2 * √(Real.pi / B) := by
  have g := integrable_exp_neg_mul_sq hB
  have i1 : Integrable fun s : ℝ => Real.exp (-B * (s - 1) ^ 2) := g.comp_sub_right 1
  have i2 : Integrable fun s : ℝ => Real.exp (-B * (s + 1) ^ 2) := g.comp_add_right 1
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_sub_right_eq_self (fun s : ℝ => Real.exp (-B * s ^ 2)) 1,
    integral_add_right_eq_self (fun s : ℝ => Real.exp (-B * s ^ 2)) 1, integral_gaussian]
  ring

lemma well_i {B : ℝ} (hB : 0 < B) : Integrable fun s : ℝ => Real.exp (-(B * (s ^ 2 - 1) ^ 2)) :=
  (gauss_two hB).1.mono' (by fun_prop) (ae_of_all _ fun s => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact gauss_dom hB s)

lemma mB_up {B : ℝ} (hB : 0 < B) : mB B ≤ 2 * √(Real.pi / B) :=
  (integral_mono (well_i hB) (gauss_two hB).1 (gauss_dom hB)).trans_eq (gauss_two hB).2

lemma mB_low {B : ℝ} (hB : 1 ≤ B) : Real.exp (-9) / √B ≤ mB B := by
  have B0 : 0 < B := by linarith
  have sB : 1 ≤ √B := Real.one_le_sqrt.2 hB
  have e : ∀ s ∈ Set.Icc (1 : ℝ) (1 + 1 / √B), Real.exp (-9) ≤ Real.exp (-(B * (s ^ 2 - 1) ^ 2)) := fun s hs => Real.exp_le_exp.2 (by
    have h1 : 0 ≤ √B * (s - 1) := by have := hs.1; exact mul_nonneg (by positivity) (by linarith)
    have h2 : √B * (s - 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hs.2) (by positivity : 0 ≤ √B)
      rwa [mul_one_div_cancel (by positivity)] at this
    have h3 : (√B * (s - 1)) ^ 2 ≤ 1 := pow_le_one₀ h1 h2
    rw [mul_pow, Real.sq_sqrt B0.le] at h3
    have h4' : 1 / √B ≤ 1 := (div_le_one (by positivity)).2 sB
    have h4 : s ≤ 2 := by linarith [hs.2]
    have h5 : (s + 1) ^ 2 ≤ 9 := by nlinarith [hs.1]
    have : B * (s ^ 2 - 1) ^ 2 = (B * (s - 1) ^ 2) * (s + 1) ^ 2 := by ring
    rw [this]
    have := mul_le_mul h3 h5 (sq_nonneg _) zero_le_one
    linarith)
  have h := setIntegral_mono_on (μ := volume) (s := Set.Icc (1 : ℝ) (1 + 1 / √B)) (f := fun _ => Real.exp (-9)) (by simp) (well_i B0).integrableOn measurableSet_Icc e
  have w : 0 ≤ 1 + 1 / √B - 1 := by simp
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal w] at h
  have h2 := setIntegral_le_integral (s := Set.Icc (1 : ℝ) (1 + 1 / √B)) (well_i B0) (ae_of_all _ fun s => (Real.exp_pos _).le)
  calc _ = (1 + 1 / √B - 1) * Real.exp (-9) := by ring
    _ ≤ _ := h.trans h2

lemma mB_pos {B : ℝ} (hB : 1 ≤ B) : 0 < mB B := lt_of_lt_of_le (by positivity) (mB_low hB)

lemma rB_nonneg {B : ℝ} (hB : 1 ≤ B) (s : ℝ) : 0 ≤ rB B s := div_nonneg (Real.exp_pos _).le (mB_pos hB).le

/-- One-site bounds, uniformly in `B ≥ 1`. -/
lemma one_site (c : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ B : ℝ, 1 ≤ B →
    (Integrable (fun s => Real.exp (c * s ^ 2) * rB B s) ∧ ∫ s, Real.exp (c * s ^ 2) * rB B s ≤ A) ∧
    (Integrable (fun s => (s ^ 2 - 1) ^ 2 * Real.exp (c * s ^ 2) * rB B s) ∧ ∫ s, (s ^ 2 - 1) ^ 2 * Real.exp (c * s ^ 2) * rB B s ≤ A * (1 / B)) := by
  set A := 4 * Real.exp (c + c ^ 2) * (2 * √(2 * Real.pi) * Real.exp 9) with hA
  refine ⟨A, by positivity, fun B hB => ?_⟩
  have B0 : 0 < B := by linarith
  have mp := mB_pos hB
  have ratio : mB (B / 2) / mB B ≤ 2 * √(2 * Real.pi) * Real.exp 9 := by
    rw [div_le_iff₀ mp]
    have l := mul_le_mul_of_nonneg_left (mB_low hB) (by positivity : 0 ≤ 2 * √(2 * Real.pi) * Real.exp 9)
    refine (mB_up (by positivity)).trans (le_trans (le_of_eq ?_) l)
    have : Real.pi / (B / 2) = 2 * Real.pi / B := by field_simp
    rw [this, Real.sqrt_div (by positivity)]
    have e : Real.exp 9 * Real.exp (-9) = 1 := by rw [← Real.exp_add]; simp
    calc 2 * (√(2 * Real.pi) / √B) = 2 * √(2 * Real.pi) / √B * 1 := by ring
      _ = _ := by rw [← e]; ring
  -- pointwise
  have p1 : ∀ s : ℝ, Real.exp (c * s ^ 2) * rB B s ≤ Real.exp (c + c ^ 2) * (Real.exp (-(B / 2 * (s ^ 2 - 1) ^ 2)) / mB B) := fun s => by
    unfold rB
    rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) mp.le
    nlinarith [sq_nonneg (c - (s ^ 2 - 1) / 2), sq_nonneg (s ^ 2 - 1)]
  have p2 : ∀ s : ℝ, (s ^ 2 - 1) ^ 2 * Real.exp (c * s ^ 2) * rB B s ≤ 4 / B * Real.exp (c + c ^ 2) * (Real.exp (-(B / 2 * (s ^ 2 - 1) ^ 2)) / mB B) := fun s => by
    have q : (s ^ 2 - 1) ^ 2 ≤ 4 / B * Real.exp (B / 4 * (s ^ 2 - 1) ^ 2) := by
      have := Real.add_one_le_exp (B / 4 * (s ^ 2 - 1) ^ 2)
      rw [div_mul_eq_mul_div, le_div_iff₀ B0]
      nlinarith
    have w : Real.exp (B / 4 * (s ^ 2 - 1) ^ 2) * (Real.exp (c * s ^ 2) * rB B s) ≤ Real.exp (c + c ^ 2) * (Real.exp (-(B / 2 * (s ^ 2 - 1) ^ 2)) / mB B) := by
      unfold rB
      rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) mp.le
      nlinarith [sq_nonneg (c - (s ^ 2 - 1) / 2), sq_nonneg (s ^ 2 - 1)]
    calc _ = (s ^ 2 - 1) ^ 2 * (Real.exp (c * s ^ 2) * rB B s) := by ring
      _ ≤ 4 / B * Real.exp (B / 4 * (s ^ 2 - 1) ^ 2) * (Real.exp (c * s ^ 2) * rB B s) :=
          mul_le_mul_of_nonneg_right q (mul_nonneg (Real.exp_pos _).le (rB_nonneg hB s))
      _ = 4 / B * (Real.exp (B / 4 * (s ^ 2 - 1) ^ 2) * (Real.exp (c * s ^ 2) * rB B s)) := by ring
      _ ≤ 4 / B * (Real.exp (c + c ^ 2) * (Real.exp (-(B / 2 * (s ^ 2 - 1) ^ 2)) / mB B)) := mul_le_mul_of_nonneg_left w (by positivity)
      _ = _ := by ring
  have i0 : ∀ k : ℝ, Integrable fun s : ℝ => k * (Real.exp (-(B / 2 * (s ^ 2 - 1) ^ 2)) / mB B) := fun k => ((well_i (by positivity)).div_const _).const_mul k
  have e0 : ∀ k : ℝ, ∫ s : ℝ, k * (Real.exp (-(B / 2 * (s ^ 2 - 1) ^ 2)) / mB B) = k * (mB (B / 2) / mB B) := fun k => by
    rw [integral_const_mul, integral_div]; rfl
  have m : Measurable (rB B) := by unfold rB; fun_prop
  have j1 : Integrable (fun s => Real.exp (c * s ^ 2) * rB B s) := (i0 _).mono' (by fun_prop) (ae_of_all _ fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (rB_nonneg hB s))]; exact p1 s)
  have j2 : Integrable (fun s => (s ^ 2 - 1) ^ 2 * Real.exp (c * s ^ 2) * rB B s) := (i0 _).mono' (by fun_prop) (ae_of_all _ fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (rB_nonneg hB s))]; exact p2 s)
  refine ⟨⟨j1, ?_⟩, j2, ?_⟩
  · refine (integral_mono j1 (i0 _) p1).trans ?_
    rw [e0]
    refine (mul_le_mul_of_nonneg_left ratio (by positivity)).trans ?_
    rw [hA]
    have : 0 ≤ Real.exp (c + c ^ 2) * (2 * √(2 * Real.pi) * Real.exp 9) := by positivity
    linarith
  · refine (integral_mono j2 (i0 _) p2).trans ?_
    rw [e0]
    refine (mul_le_mul_of_nonneg_left ratio (by positivity)).trans_eq ?_
    rw [hA]; ring

/-- The sign as an element of `ZMod 2`. -/
noncomputable def sn (s : ℝ) : ZMod 2 := if 0 ≤ s then 0 else 1

lemma half_mass {B : ℝ} (hB : 1 ≤ B) (a : ZMod 2) : Integrable (fun s => (if sn s = a then 1 else 0) * rB B s) ∧ ∫ s, (if sn s = a then 1 else 0) * rB B s = 1 / 2 := by
  have B0 : 0 < B := by linarith
  have mp := mB_pos hB
  have ir : Integrable (rB B) := (well_i B0).div_const _
  have tot : ∫ s, rB B s = 1 := by
    unfold rB; rw [integral_div]; exact div_self mp.ne'
  have ms : MeasurableSet {s : ℝ | 0 ≤ s} := measurableSet_Ici
  have i : ∀ a : ZMod 2, Integrable (fun s => (if sn s = a then (1 : ℝ) else 0) * rB B s) := fun a => by
    refine ir.mono' ?_ (ae_of_all _ fun s => ?_)
    · have : Measurable fun s : ℝ => if sn s = a then (1 : ℝ) else 0 := by
        have h : (fun s : ℝ => if sn s = a then (1 : ℝ) else 0) = fun s => if 0 ≤ s then (if (0 : ZMod 2) = a then 1 else 0) else if (1 : ZMod 2) = a then 1 else 0 := by
          ext s; unfold sn; split_ifs <;> simp_all
        rw [h]; exact Measurable.ite ms measurable_const measurable_const
      exact (this.mul (by unfold rB; fun_prop)).aestronglyMeasurable
    · have := rB_nonneg hB s
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> simp [this])]
      split_ifs <;> simp [this]
  have sw : ∫ s, (if sn s = 0 then (1 : ℝ) else 0) * rB B s = ∫ s, (if sn s = 1 then (1 : ℝ) else 0) * rB B s := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae ?_
    have n0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    filter_upwards [n0] with s hs
    have e : rB B (-s) = rB B s := by unfold rB; rw [neg_sq]
    rw [e]
    congr 1
    unfold sn
    rcases lt_or_gt_of_ne hs with h | h
    · have h1 : ¬ 0 ≤ s := by linarith
      have h2 : 0 ≤ -s := by linarith
      simp [h1, h2]
    · have h1 : 0 ≤ s := by linarith
      have h2 : ¬ 0 ≤ -s := by linarith
      simp [h1, h2]
  have su : (∫ s, (if sn s = 0 then (1 : ℝ) else 0) * rB B s) + ∫ s, (if sn s = 1 then (1 : ℝ) else 0) * rB B s = 1 := by
    rw [← integral_add (i 0) (i 1), ← tot]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    unfold sn
    split_ifs <;> simp_all
  refine ⟨i a, ?_⟩
  have : a = 0 ∨ a = 1 := by revert a; decide
  rcases this with rfl | rfl <;> linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The limit of deep wells.** -/
theorem well_lim {g : (ι → ℝ) → ℝ} (gc : Continuous g) {C c : ℝ} (C0 : 0 ≤ C) (c0 : 0 ≤ c) (hg : ∀ φ, |g φ| ≤ C * Real.exp (c * nsq φ)) :
    Tendsto (fun B => ∫ φ : ι → ℝ, g φ * ∏ i, rB B (φ i)) atTop (𝓝 ((1 / 2) ^ Fintype.card ι * ∑ s : ι → ZMod 2, g fun i => sg (s i))) := by
  obtain ⟨A, A0, hA⟩ := one_site c
  set n := Fintype.card ι with hn
  have R0 : ∀ B : ℝ, 1 ≤ B → ∀ φ : ι → ℝ, 0 ≤ ∏ i, rB B (φ i) := fun B hB φ => prod_nonneg fun i _ => rB_nonneg hB _
  have mr : ∀ B, Measurable fun φ : ι → ℝ => ∏ i, rB B (φ i) := fun B => by unfold rB; fun_prop
  -- growth
  have ex_prod : ∀ φ : ι → ℝ, Real.exp (c * nsq φ) = ∏ i, Real.exp (c * φ i ^ 2) := fun φ => by rw [← Real.exp_sum, nsq, mul_sum]
  have I1 : ∀ B : ℝ, 1 ≤ B → Integrable fun φ : ι → ℝ => Real.exp (c * nsq φ) * ∏ i, rB B (φ i) := fun B hB => by
    simp only [ex_prod, ← prod_mul_distrib]
    exact Integrable.fintype_prod (f := fun _ s => Real.exp (c * s ^ 2) * rB B s) fun _ => (hA B hB).1.1
  -- the deviation
  set d : (ι → ℝ) → ℝ := fun φ => ∑ i, (φ i ^ 2 - 1) ^ 2 with hd
  have d0 : ∀ φ, 0 ≤ d φ := fun φ => sum_nonneg fun _ _ => sq_nonneg _
  have dt : ∀ B : ℝ, 1 ≤ B → Integrable (fun φ : ι → ℝ => d φ * Real.exp (c * nsq φ) * ∏ i, rB B (φ i))
      ∧ ∫ φ : ι → ℝ, d φ * Real.exp (c * nsq φ) * ∏ i, rB B (φ i) ≤ n * (A ^ n * (1 / B)) := fun B hB => by
    have e : ∀ φ : ι → ℝ, d φ * Real.exp (c * nsq φ) * ∏ i, rB B (φ i)
        = ∑ j, ∏ i, (if i = j then (φ i ^ 2 - 1) ^ 2 * Real.exp (c * φ i ^ 2) * rB B (φ i) else Real.exp (c * φ i ^ 2) * rB B (φ i)) := fun φ => by
      rw [hd, ex_prod, mul_assoc, ← prod_mul_distrib, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i => if i = j then _ else _) (mem_univ j), ite_eq_left rfl, ← mul_assoc, ← mul_assoc]
      congr 1
      exact prod_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]
    have one : ∀ j : ι, ∀ i : ι, Integrable (fun s : ℝ => if i = j then (s ^ 2 - 1) ^ 2 * Real.exp (c * s ^ 2) * rB B s else Real.exp (c * s ^ 2) * rB B s) := fun j i => by
      split_ifs
      · exact (hA B hB).2.1
      · exact (hA B hB).1.1
    have it : ∀ j : ι, Integrable fun φ : ι → ℝ => ∏ i, (if i = j then (φ i ^ 2 - 1) ^ 2 * Real.exp (c * φ i ^ 2) * rB B (φ i) else Real.exp (c * φ i ^ 2) * rB B (φ i)) :=
      fun j => Integrable.fintype_prod (f := fun i s => if i = j then (s ^ 2 - 1) ^ 2 * Real.exp (c * s ^ 2) * rB B s else Real.exp (c * s ^ 2) * rB B s) fun i => one j i
    simp only [e]
    refine ⟨integrable_finsetSum _ fun j _ => it j, ?_⟩
    rw [integral_finsetSum _ fun j _ => it j]
    refine (sum_le_card_nsmul _ _ (A ^ n * (1 / B)) fun j _ => ?_).trans_eq (by rw [nsmul_eq_mul, card_univ])
    rw [integral_fintype_prod_volume_eq_prod (f := fun i s => if i = j then (s ^ 2 - 1) ^ 2 * Real.exp (c * s ^ 2) * rB B s else Real.exp (c * s ^ 2) * rB B s)]
    refine (prod_le_prod₀ (g := fun i => A * if i = j then 1 / B else 1) (fun i _ => integral_nonneg fun s => ?_) fun i _ => ?_).trans_eq ?_
    · have := rB_nonneg hB s
      dsimp only [Pi.zero_apply]
      split_ifs <;> positivity
    · by_cases k : i = j
      · simp only [k, ite_true]; exact (hA B hB).2.2
      · simp only [k, ite_false, mul_one]; exact (hA B hB).1.2
    · rw [prod_mul_distrib, prod_const, card_univ, prod_ite_eq' univ j, ite_eq_left (mem_univ j)]
  -- the value at the signs
  set h : (ι → ℝ) → ℝ := fun φ => g fun i => sg (sn (φ i)) with hh
  have h_sum : ∀ φ : ι → ℝ, h φ = ∑ s : ι → ZMod 2, g (fun i => sg (s i)) * ∏ i, (if sn (φ i) = s i then (1 : ℝ) else 0) := fun φ => by
    rw [sum_eq_single fun i => sn (φ i)]
    · simp [hh]
    · intro s _ hs
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
      rw [prod_eq_zero (mem_univ i) (ite_eq_right (Ne.symm hi)), mul_zero]
    · exact fun k => absurd (mem_univ _) k
  have ih : ∀ B : ℝ, 1 ≤ B → Integrable (fun φ : ι → ℝ => h φ * ∏ i, rB B (φ i)) ∧ ∫ φ : ι → ℝ, h φ * ∏ i, rB B (φ i) = (1 / 2) ^ n * ∑ s : ι → ZMod 2, g fun i => sg (s i) := fun B hB => by
    have e : ∀ φ : ι → ℝ, h φ * ∏ i, rB B (φ i) = ∑ s : ι → ZMod 2, g (fun i => sg (s i)) * ∏ i, ((if sn (φ i) = s i then (1 : ℝ) else 0) * rB B (φ i)) := fun φ => by
      rw [h_sum, sum_mul]; exact sum_congr rfl fun s _ => by rw [mul_assoc, prod_mul_distrib]
    have it : ∀ s : ι → ZMod 2, Integrable fun φ : ι → ℝ => g (fun i => sg (s i)) * ∏ i, ((if sn (φ i) = s i then (1 : ℝ) else 0) * rB B (φ i)) := fun s =>
      (Integrable.fintype_prod (f := fun i x => (if sn x = s i then (1 : ℝ) else 0) * rB B x) fun i => (half_mass hB (s i)).1).const_mul _
    simp only [e]
    refine ⟨integrable_finsetSum _ fun s _ => it s, ?_⟩
    rw [integral_finsetSum _ fun s _ => it s, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (f := fun i x => (if sn x = s i then (1 : ℝ) else 0) * rB B x), mul_comm]
    congr 1
    rw [prod_congr rfl fun i _ => (half_mass hB (s i)).2, prod_const, card_univ]
  have r1 : ∀ B : ℝ, 1 ≤ B → Integrable (fun φ : ι → ℝ => ∏ i, rB B (φ i)) ∧ ∫ φ : ι → ℝ, ∏ i, rB B (φ i) = 1 := fun B hB => by
    refine ⟨Integrable.fintype_prod (f := fun _ s => rB B s) fun _ => (well_i (by linarith)).div_const _, ?_⟩
    rw [integral_fintype_prod_volume_eq_prod (f := fun _ s => rB B s)]
    refine prod_eq_one fun i _ => ?_
    unfold rB; rw [integral_div]; exact div_self (mB_pos hB).ne'
  -- the estimate
  rw [Metric.tendsto_atTop]
  intro ε hε
  have uc : UniformContinuousOn g (Metric.closedBall 0 2) := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous gc.continuousOn
  obtain ⟨δ₀, δp, hδ⟩ := Metric.uniformContinuousOn_iff.1 uc (ε / 2) (by positivity)
  set δ := min δ₀ 1 with hδ'
  have δ0 : 0 < δ := lt_min δp one_pos
  set C' := 2 * C * Real.exp (c * n) with hC'
  have C'0 : 0 ≤ C' := by positivity
  have sg1 : ∀ a : ZMod 2, |sg a| = 1 := fun a => by unfold sg; split_ifs <;> simp
  have pt : ∀ φ : ι → ℝ, |g φ - h φ| ≤ ε / 2 + C' / δ ^ 2 * (d φ * Real.exp (c * nsq φ)) := fun φ => by
    by_cases k : d φ < δ ^ 2
    · have each : ∀ i, |φ i ^ 2 - 1| < δ := fun i => by
        have : (φ i ^ 2 - 1) ^ 2 ≤ d φ := single_le_sum (f := fun i => (φ i ^ 2 - 1) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
        exact abs_lt_of_sq_lt_sq (this.trans_lt k) δ0.le
      have near : ∀ i, |φ i - sg (sn (φ i))| < δ := fun i => by
        refine lt_of_le_of_lt ?_ (each i)
        unfold sn sg
        rcases le_or_gt 0 (φ i) with h | h
        · simp only [h, ite_true]
          rw [show φ i ^ 2 - 1 = (φ i - 1) * (φ i + 1) by ring, abs_mul]
          exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)
        · simp only [not_le.2 h, ite_false, one_ne_zero, sub_neg_eq_add]
          rw [show φ i ^ 2 - 1 = (φ i + 1) * (φ i - 1) by ring, abs_mul]
          exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonpos (by linarith)]; linarith)
      have m1 : φ ∈ Metric.closedBall (0 : ι → ℝ) 2 := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        have := abs_sub_abs_le_abs_sub (φ i) (sg (sn (φ i)))
        rw [sg1] at this
        rw [Real.norm_eq_abs]; linarith [near i, min_le_right δ₀ 1]
      have m2 : (fun i => sg (sn (φ i))) ∈ Metric.closedBall (0 : ι → ℝ) 2 := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        rw [Real.norm_eq_abs, sg1]; norm_num
      have := hδ φ m1 _ m2 ((dist_pi_lt_iff δp).2 fun i => (near i).trans_le (min_le_left _ _))
      rw [Real.dist_eq] at this
      have q : 0 ≤ C' / δ ^ 2 * (d φ * Real.exp (c * nsq φ)) := mul_nonneg (by positivity) (mul_nonneg (d0 φ) (Real.exp_pos _).le)
      linarith
    · rw [not_lt] at k
      have a1 := hg φ
      have a2 : |h φ| ≤ C * Real.exp (c * n) := by
        have := hg fun i => sg (sn (φ i))
        have e : nsq (fun i => sg (sn (φ i))) = n := by
          unfold nsq
          rw [sum_congr rfl fun i _ => by rw [← sq_abs, sg1, one_pow], sum_const, card_univ, nsmul_eq_mul, mul_one]
        rwa [e] at this
      have n0 := nsq_nonneg φ
      have e1 : 1 ≤ Real.exp (c * nsq φ) := Real.one_le_exp (by positivity)
      have e2 : 1 ≤ Real.exp (c * n) := Real.one_le_exp (by positivity)
      have b : |g φ - h φ| ≤ C' * Real.exp (c * nsq φ) := by
        refine (abs_sub _ _).trans ?_
        have u1 : C * Real.exp (c * nsq φ) ≤ C * Real.exp (c * n) * Real.exp (c * nsq φ) := by
          rw [mul_right_comm]; exact le_mul_of_one_le_right (by positivity) e2
        have u2 : C * Real.exp (c * n) ≤ C * Real.exp (c * n) * Real.exp (c * nsq φ) := le_mul_of_one_le_right (by positivity) e1
        rw [hC']; linarith
      have q : C' * Real.exp (c * nsq φ) ≤ C' / δ ^ 2 * (d φ * Real.exp (c * nsq φ)) := by
        have : 1 ≤ d φ / δ ^ 2 := (one_le_div (by positivity)).2 k
        calc _ ≤ d φ / δ ^ 2 * (C' * Real.exp (c * nsq φ)) := le_mul_of_one_le_left (by positivity) this
          _ = _ := by ring
      linarith
  set M := C' / δ ^ 2 * (n * A ^ n) with hM
  have M0 : 0 ≤ M := by positivity
  refine ⟨max 1 (2 * M / ε + 1), fun B hB => ?_⟩
  have B1 : 1 ≤ B := (le_max_left _ _).trans hB
  have B0 : 0 < B := by linarith
  have B2 : 2 * M / ε < B := by have := (le_max_right 1 (2 * M / ε + 1)).trans hB; linarith
  have ig : Integrable fun φ : ι → ℝ => g φ * ∏ i, rB B (φ i) := ((I1 B B1).const_mul C).mono' ((gc.measurable.mul (mr B)).aestronglyMeasurable) (ae_of_all _ fun φ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (R0 B B1 φ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg φ) (R0 B B1 φ))
  rw [Real.dist_eq, ← (ih B B1).2, ← integral_sub ig (ih B B1).1]
  have j := ((r1 B B1).1.const_mul (ε / 2)).add ((dt B B1).1.const_mul (C' / δ ^ 2))
  have bd := norm_integral_le_of_norm_le j (f := fun φ : ι → ℝ => g φ * ∏ i, rB B (φ i) - h φ * ∏ i, rB B (φ i)) (ae_of_all _ fun φ => by
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (R0 B B1 φ)]
    refine (mul_le_mul_of_nonneg_right (pt φ) (R0 B B1 φ)).trans_eq ?_
    simp only [Pi.add_apply]; ring)
  rw [Real.norm_eq_abs] at bd
  refine bd.trans_lt ?_
  have s1 : ∫ φ : ι → ℝ, ((fun φ : ι → ℝ => ε / 2 * ∏ i, rB B (φ i)) + fun φ : ι → ℝ => C' / δ ^ 2 * (d φ * Real.exp (c * nsq φ) * ∏ i, rB B (φ i))) φ
      ≤ ε / 2 + C' / δ ^ 2 * (n * (A ^ n * (1 / B))) := by
    rw [integral_add' ((r1 B B1).1.const_mul _) ((dt B B1).1.const_mul _), integral_const_mul, integral_const_mul, (r1 B B1).2, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (dt B B1).2 (by positivity))
  refine s1.trans_lt ?_
  have s2 : C' / δ ^ 2 * (n * (A ^ n * (1 / B))) = M / B := by rw [hM]; ring
  have s3 : M / B < ε / 2 := by
    rw [div_lt_iff₀ B0]; rw [div_lt_iff₀ hε] at B2; linarith
  linarith

/-- Ising averages as finite sums. -/
lemma ev_sum (K : ι → ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Measurable f) :
    Spin.ev (Spin.ising 1) K f = (∑ s : ι → ZMod 2, f (fun i => sg (s i)) * Real.exp (pair K fun i => sg (s i)))
      / ∑ s : ι → ZMod 2, Real.exp (pair K fun i => sg (s i)) := by
  unfold Spin.ev
  exact congrArg₂ (· / ·) (free_ising (f := fun φ => f φ * Real.exp (pair K φ)) (hf.mul (measurable_pair _).exp))
    (free_ising (f := fun φ => Real.exp (pair K φ)) (measurable_pair _).exp)

lemma part_ising_pos (K : ι → ι → ℝ) : 0 < ∑ s : ι → ZMod 2, Real.exp (pair K fun i => sg (s i)) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨0, mem_univ _⟩

/-- `φ⁴` averages with deep wells converge to Ising averages. -/
theorem avg_lim (K : ι → ι → ℝ) {f : (ι → ℝ) → ℝ} (fc : Continuous f) (hf : Tame f) :
    Tendsto (fun B : ℝ => avg (fun _ => 4 * B) (fun _ => -4 * B) K f) atTop (𝓝 (Spin.ev (Spin.ising 1) K f)) := by
  have pc : Continuous (pair K) := by unfold pair; fun_prop
  -- one numerator
  have one : ∀ {g : (ι → ℝ) → ℝ}, Continuous g → Tame g → Tendsto (fun B => ∫ φ : ι → ℝ, g φ * Real.exp (pair K φ) * ∏ i, rB B (φ i)) atTop
      (𝓝 ((1 / 2) ^ Fintype.card ι * ∑ s : ι → ZMod 2, g (fun i => sg (s i)) * Real.exp (pair K fun i => sg (s i)))) := fun {g} gc hg => by
    obtain ⟨-, C, c, C0, hC⟩ := hg
    have T0 : 0 ≤ ∑ i, ∑ j, |K i j| := by positivity
    refine well_lim (g := fun φ => g φ * Real.exp (pair K φ)) (gc.mul pc.rexp) C0 (c := |c| + ∑ i, ∑ j, |K i j|) (by positivity) fun φ => ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _), add_mul, Real.exp_add, ← mul_assoc]
    have n := nsq_nonneg φ
    refine mul_le_mul ((hC φ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) n)) C0))
      (Real.exp_le_exp.2 ((le_abs_self _).trans (pair_bound K φ))) (Real.exp_pos _).le (by positivity)
  have l1 := one fc hf
  have l2 := one (g := fun _ => 1) continuous_const (Tame.const 1)
  simp only [one_mul] at l2
  have hp := part_ising_pos K
  have q := l1.div l2 (by positivity)
  have e : (1 / 2 : ℝ) ^ Fintype.card ι * (∑ s : ι → ZMod 2, f (fun i => sg (s i)) * Real.exp (pair K fun i => sg (s i)))
      / ((1 / 2 : ℝ) ^ Fintype.card ι * ∑ s : ι → ZMod 2, Real.exp (pair K fun i => sg (s i))) = Spin.ev (Spin.ising 1) K f := by
    rw [ev_sum K fc.measurable, mul_div_mul_left _ _ (by positivity)]
  rw [e] at q
  refine q.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
  have mp := mB_pos hB
  have w : ∀ φ : ι → ℝ, weight (fun _ => 4 * B) (fun _ => -4 * B) K φ
      = Real.exp (B * Fintype.card ι) * mB B ^ Fintype.card ι * (Real.exp (pair K φ) * ∏ i, rB B (φ i)) := fun φ => by
    have h1 : ∏ i, rB B (φ i) = Real.exp (∑ i, -(B * (φ i ^ 2 - 1) ^ 2)) / mB B ^ Fintype.card ι := by
      unfold rB; rw [prod_div_distrib, Real.exp_sum, prod_const, card_univ]
    have h2 : -site (fun _ => 4 * B) (fun _ => -4 * B) φ = B * Fintype.card ι + ∑ i, -(B * (φ i ^ 2 - 1) ^ 2) := by
      unfold site
      have : B * (Fintype.card ι : ℝ) = ∑ _i : ι, B := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      rw [this, ← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    unfold weight
    rw [h1, h2, Real.exp_add, Real.exp_add]
    field_simp
  have hc : 0 < Real.exp (B * Fintype.card ι) * mB B ^ Fintype.card ι := by positivity
  unfold avg
  simp only [w]
  have e1 : ∀ φ : ι → ℝ, f φ * (Real.exp (B * Fintype.card ι) * mB B ^ Fintype.card ι * (Real.exp (pair K φ) * ∏ i, rB B (φ i)))
      = Real.exp (B * Fintype.card ι) * mB B ^ Fintype.card ι * (f φ * Real.exp (pair K φ) * ∏ i, rB B (φ i)) := fun φ => by ring
  simp only [e1]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hc.ne']
  rfl

/-- **Newman's inequalities for Ising spins.** -/
theorem ising_newman {K : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (z : ℝ) :
    Spin.ev (Spin.ising 1) K (fun φ => (∑ i, c i * φ i) ^ 2) / 2 * z ^ 2
        - (3 * Spin.ev (Spin.ising 1) K (fun φ => (∑ i, c i * φ i) ^ 2) ^ 2 - Spin.ev (Spin.ising 1) K fun φ => (∑ i, c i * φ i) ^ 4) / 24 * z ^ 4
      ≤ Real.log (Spin.ev (Spin.ising 1) K fun φ => Real.exp (z * ∑ i, c i * φ i))
    ∧ Real.log (Spin.ev (Spin.ising 1) K fun φ => Real.exp (z * ∑ i, c i * φ i)) ≤ Spin.ev (Spin.ising 1) K (fun φ => (∑ i, c i * φ i) ^ 2) / 2 * z ^ 2 := by
  have hp := part_ising_pos K
  -- positive weights
  have pos : ∀ {c : ι → ℝ}, (∀ i, 0 < c i) →
      Spin.ev (Spin.ising 1) K (fun φ => (∑ i, c i * φ i) ^ 2) / 2 * z ^ 2
        - (3 * Spin.ev (Spin.ising 1) K (fun φ => (∑ i, c i * φ i) ^ 2) ^ 2 - Spin.ev (Spin.ising 1) K fun φ => (∑ i, c i * φ i) ^ 4) / 24 * z ^ 4
      ≤ Real.log (Spin.ev (Spin.ising 1) K fun φ => Real.exp (z * ∑ i, c i * φ i))
    ∧ Real.log (Spin.ev (Spin.ising 1) K fun φ => Real.exp (z * ∑ i, c i * φ i)) ≤ Spin.ev (Spin.ising 1) K (fun φ => (∑ i, c i * φ i) ^ 2) / 2 * z ^ 2 := fun {c} hc => by
    have tS : Tame fun φ : ι → ℝ => ∑ i, c i * φ i := tame_lin (lam := fun _ => 1) (fun _ => one_pos) c
    have tE : Tame fun φ : ι → ℝ => Real.exp (z * ∑ i, c i * φ i) := by
      refine ⟨by fun_prop, Real.exp (∑ i, (z * c i) ^ 2), 1, (Real.exp_pos _).le, fun φ => ?_⟩
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      simp only [nsq, one_mul]
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (z * c i - φ i), sq_nonneg (z * c i), sq_nonneg (φ i)]
    have t2 := fun n => tame_npow (lam := fun _ => 1) (fun _ => one_pos) tS n
    have l2 := avg_lim K (f := fun φ => (∑ i, c i * φ i) ^ 2) (by fun_prop) (t2 2)
    have l4 := avg_lim K (f := fun φ => (∑ i, c i * φ i) ^ 4) (by fun_prop) (t2 4)
    have le := avg_lim K (f := fun φ => Real.exp (z * ∑ i, c i * φ i)) (by fun_prop) tE
    have ep : 0 < Spin.ev (Spin.ising 1) K fun φ => Real.exp (z * ∑ i, c i * φ i) := by
      rw [ev_sum K (by fun_prop)]
      exact div_pos (sum_pos (fun _ _ => by positivity) ⟨0, mem_univ _⟩) hp
    have ll := le.log ep.ne'
    have N := fun (B : ℝ) (hB : 0 < B) => (newman (lam := fun _ : ι => 4 * B) (b := fun _ => -4 * B) (fun _ => by positivity) (J := K) h0
      (Matrix.IsSymm.ext fun i j => hs j i) hc rfl rfl rfl).2 z
    constructor
    · refine le_of_tendsto_of_tendsto (((l2.div_const 2).mul_const (z ^ 2)).sub ((((l2.pow 2).const_mul 3).sub l4).div_const 24 |>.mul_const (z ^ 4))) ll ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB using (N B hB).1
    · refine le_of_tendsto_of_tendsto ll ((l2.div_const 2).mul_const (z ^ 2)) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB using (N B hB).2.2
  -- weights `c + ε`
  have cont : ∀ (F : ℝ → ℝ), Continuous F → Tendsto (fun ε : ℝ => Spin.ev (Spin.ising 1) K fun φ => F (∑ i, (c i + ε) * φ i)) (𝓝[>] 0)
      (𝓝 (Spin.ev (Spin.ising 1) K fun φ => F (∑ i, c i * φ i))) := fun F hF => by
    have e : ∀ ε : ℝ, Spin.ev (Spin.ising 1) K (fun φ => F (∑ i, (c i + ε) * φ i))
        = (∑ s : ι → ZMod 2, F (∑ i, (c i + ε) * sg (s i)) * Real.exp (pair K fun i => sg (s i))) / ∑ s : ι → ZMod 2, Real.exp (pair K fun i => sg (s i)) :=
      fun ε => ev_sum K (hF.measurable.comp (by fun_prop))
    have k : Continuous fun ε : ℝ => Spin.ev (Spin.ising 1) K fun φ => F (∑ i, (c i + ε) * φ i) := by
      simp only [e]; fun_prop
    have := (k.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [add_zero] using this
  have l2 := cont (fun x => x ^ 2) (by fun_prop)
  have l4 := cont (fun x => x ^ 4) (by fun_prop)
  have le := cont (fun x => Real.exp (z * x)) (by fun_prop)
  have ep : 0 < Spin.ev (Spin.ising 1) K fun φ => Real.exp (z * ∑ i, c i * φ i) := by
    rw [ev_sum K (by fun_prop)]
    exact div_pos (sum_pos (fun _ _ => by positivity) ⟨0, mem_univ _⟩) hp
  have ll := le.log ep.ne'
  have P : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, 0 < c i + ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε i
    have : 0 < ε := hε
    linarith [hc i]
  constructor
  · refine le_of_tendsto_of_tendsto (((l2.div_const 2).mul_const (z ^ 2)).sub ((((l2.pow 2).const_mul 3).sub l4).div_const 24 |>.mul_const (z ^ 4))) ll ?_
    filter_upwards [P] with ε hε using (pos hε).1
  · refine le_of_tendsto_of_tendsto ll ((l2.div_const 2).mul_const (z ^ 2)) ?_
    filter_upwards [P] with ε hε using (pos hε).2

end DSTriviality.LeeYang
