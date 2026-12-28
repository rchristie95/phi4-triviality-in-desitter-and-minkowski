import FixedCoupling.RgLsA6
import Mathlib.MeasureTheory.Integral.MeanInequalities
/-!
Package S4b (first half), part 14: moments of the stability bound (Lemma 5, second half), abstractly: `D_b(ζ) ≥ 0` random numbers with
`E exp(τ ∑_{b ∈ X} D_b²) ≤ e^{|X|}`. `lsA_M` is the majorant of the right side of `lsA_stab` at `χ + ζ`; `lsA_M_mom`: `‖M_B‖_p ≤ exp(c a |B|)`.
-/
open Finset MeasureTheory
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section mink
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- `‖f‖_p`. -/
noncomputable def lsA_N (μ : Measure Ω) (p : ℝ) (f : Ω → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ x, f x ^ p ∂μ) ^ (1 / p)

lemma lsA_N_mono {p : ℝ} (hp : 0 ≤ p) {f f' : Ω → ℝ≥0∞} (h : ∀ x, f x ≤ f' x) : lsA_N μ p f ≤ lsA_N μ p f' :=
  ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h x) hp) (by positivity)
lemma lsA_N_add {p : ℝ} (hp : 1 ≤ p) {f f' : Ω → ℝ≥0∞} (hf : Measurable f) (hf' : Measurable f') : lsA_N μ p (fun x => f x + f' x) ≤ lsA_N μ p f + lsA_N μ p f' :=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hf'.aemeasurable hp
lemma lsA_N_zero {p : ℝ} (hp : 0 < p) : lsA_N μ p (fun _ => 0) = 0 := by simp [lsA_N, hp, ENNReal.zero_rpow_of_pos]
lemma lsA_N_sum {p : ℝ} (hp : 1 ≤ p) {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    lsA_N μ p (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, lsA_N μ p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lsA_N_zero (by linarith : 0 < p)]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (lsA_N_add hp (hf a) (Finset.measurable_fun_sum s fun i _ => hf i)).trans (add_le_add le_rfl ih)
lemma lsA_N_const_mul {p : ℝ} (hp : 0 < p) {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : Ω → ℝ≥0∞) : lsA_N μ p (fun x => c * f x) = c * lsA_N μ p f := by
  unfold lsA_N
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc), ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
/-- Hölder with exponents `2, 2`. -/
lemma lsA_N_mul {p : ℝ} (hp : 0 < p) {f f' : Ω → ℝ≥0∞} (hf : Measurable f) (hf' : Measurable f') :
    lsA_N μ p (fun x => f x * f' x) ≤ lsA_N μ (2 * p) f * lsA_N μ (2 * p) f' := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (f := fun x => f x ^ p) (g := fun x => f' x ^ p) (hf.pow_const _).aemeasurable (hf'.pow_const _).aemeasurable
  have h2 := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / p)
  unfold lsA_N
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  simp only [← ENNReal.rpow_mul]
  rw [show p * 2 = 2 * p by ring, show (1:ℝ) / 2 * (1 / p) = 1 / (2 * p) by field_simp]
lemma lsA_N_pow_le [IsProbabilityMeasure μ] {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : Ω → ℝ≥0∞} (hf : Measurable f) : lsA_N μ p f ≤ lsA_N μ q f := by
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le hp hpq μ hf.aestronglyMeasurable
  simpa [eLpNorm', lsA_N] using h
lemma lsA_N_pow {p : ℝ} (hp : 0 < p) (n : ℕ) (hn : 0 < n) (f : Ω → ℝ≥0∞) : lsA_N μ p (fun x => f x ^ n) = lsA_N μ (n * p) f ^ n := by
  unfold lsA_N
  have : (0:ℝ) < n := by exact_mod_cast hn
  simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1; field_simp
end mink

variable {β : Type*} [DecidableEq β] {g : SimpleGraph β}
/-- The weights. -/
noncomputable def lsA_M (g : SimpleGraph β) (a d : ℝ) (α : Finset β → ℝ) (B : Finset β) (D : β → ℝ) : ℝ :=
  (1 + a) ^ B.card * ∑ Z ∈ B.powerset, ∑ X ∈ B.powerset, (a ^ Z.card * Real.exp (8 * d ^ 2 * Z.card)) * ext g (fun Y => a * α Y * Real.exp (8 * d ^ 2 * Y.card)) X *
    Real.exp (16 * ∑ b ∈ Z ∪ X, D b ^ 2)

lemma lsA_ext_exp (y : Finset β → ℝ) (f : β → ℝ) (X : Finset β) : ext g (fun Y => y Y * Real.exp (∑ b ∈ Y, f b)) X = ext g y X * Real.exp (∑ b ∈ X, f b) := by
  have q1 : ∑ Y ∈ comps g X, ∑ b ∈ Y, f b = ∑ b ∈ X, f b := by
    conv_rhs => rw [← alg_sup_comps (G := g) X, sup_eq_biUnion]
    exact (sum_biUnion (t := id) fun Y hY Y' hY' h => (alg_comps_far hY hY' h).disjoint).symm
  rw [ext, prod_mul_distrib, ← Real.exp_sum, q1, ext]

/-- The right side of `lsA_stab` at `χ + ζ`. -/
theorem lsA_M_dom {a d : ℝ} (ha : 0 ≤ a) {α : Finset β → ℝ} (hα : ∀ Y, 0 ≤ α Y) (B : Finset β) {D D' : β → ℝ} (hD : ∀ b, D' b ^ 2 ≤ 2 * d ^ 2 + 2 * D b ^ 2) :
    (1 + a) ^ B.card * ((∏ b ∈ B, (1 + a * Real.exp (4 * D' b ^ 2))) * ∑ X ∈ B.powerset, ext g (fun Y => a * α Y * Real.exp (∑ b ∈ Y, 4 * D' b ^ 2)) X) ≤ lsA_M g a d α B D := by
  unfold lsA_M
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e1 : ∏ b ∈ B, (1 + a * Real.exp (4 * D' b ^ 2)) = ∑ Z ∈ B.powerset, a ^ Z.card * Real.exp (∑ b ∈ Z, 4 * D' b ^ 2) := by
    simp only [add_comm (1:ℝ)]
    rw [prod_add_one]
    exact sum_congr rfl fun Z _ => by rw [prod_mul_distrib, prod_const, ← Real.exp_sum]
  rw [e1, sum_mul_sum]
  refine sum_le_sum fun Z _ => sum_le_sum fun X _ => ?_
  have e2 : ext g (fun Y => a * α Y * Real.exp (8 * d ^ 2 * Y.card)) X = ext g (fun Y => a * α Y) X * Real.exp (8 * d ^ 2 * X.card) := by
    have := lsA_ext_exp (g := g) (fun Y => a * α Y) (fun _ => 8 * d ^ 2) X
    simp only [sum_const, nsmul_eq_mul] at this
    simpa only [mul_comm (8 * d ^ 2)] using this
  have h0 : 0 ≤ ext g (fun Y => a * α Y) X := prod_nonneg fun Y _ => mul_nonneg ha (hα Y)
  rw [lsA_ext_exp, e2]
  have h1 : ∀ U : Finset β, U ⊆ Z ∪ X → ∑ b ∈ U, 4 * D' b ^ 2 ≤ 8 * d ^ 2 * U.card + 8 * ∑ b ∈ Z ∪ X, D b ^ 2 := fun U hU => by
    calc ∑ b ∈ U, 4 * D' b ^ 2 ≤ ∑ b ∈ U, (8 * d ^ 2 + 8 * D b ^ 2) := sum_le_sum fun b _ => by linarith [hD b]
      _ = 8 * d ^ 2 * U.card + 8 * ∑ b ∈ U, D b ^ 2 := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]; ring
      _ ≤ _ := by gcongr
  have h2 := h1 Z subset_union_left
  have h3 := h1 X subset_union_right
  calc _ = a ^ Z.card * ext g (fun Y => a * α Y) X * Real.exp (∑ b ∈ Z, 4 * D' b ^ 2 + ∑ b ∈ X, 4 * D' b ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ a ^ Z.card * ext g (fun Y => a * α Y) X * Real.exp (8 * d ^ 2 * Z.card + 8 * d ^ 2 * X.card + 16 * ∑ b ∈ Z ∪ X, D b ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

lemma lsA_M_nonneg {a d : ℝ} (ha : 0 ≤ a) {α : Finset β → ℝ} (hα : ∀ Y, 0 ≤ α Y) (B : Finset β) (D : β → ℝ) : 0 ≤ lsA_M g a d α B D := by
  unfold lsA_M
  refine mul_nonneg (by positivity) (sum_nonneg fun Z _ => sum_nonneg fun X _ => mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun Y _ => ?_)) (Real.exp_pos _).le)
  have := hα Y; positivity

/-- The dependence on `d`. -/
lemma lsA_M_d {a d : ℝ} (ha : 0 ≤ a) {α : Finset β → ℝ} (hα : ∀ Y, 0 ≤ α Y) (B : Finset β) (D : β → ℝ) :
    lsA_M g a d α B D ≤ Real.exp (16 * d ^ 2 * B.card) * lsA_M g a 0 α B D := by
  have e2 : ∀ d X, ext g (fun Y => a * α Y * Real.exp (8 * d ^ 2 * Y.card)) X = ext g (fun Y => a * α Y) X * Real.exp (8 * d ^ 2 * X.card) := fun d X => by
    have := lsA_ext_exp (g := g) (fun Y => a * α Y) (fun _ => 8 * d ^ 2) X
    simp only [sum_const, nsmul_eq_mul] at this
    simpa only [mul_comm (8 * d ^ 2)] using this
  unfold lsA_M
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun Z hZ => ?_
  rw [mul_sum]
  refine sum_le_sum fun X hX => ?_
  rw [e2, e2]
  have h0 : 0 ≤ ext g (fun Y => a * α Y) X := prod_nonneg fun Y _ => mul_nonneg ha (hα Y)
  have c1 : (Z.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card (mem_powerset.1 hZ)
  have c2 : (X.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card (mem_powerset.1 hX)
  have h1 : Real.exp (8 * d ^ 2 * Z.card) * Real.exp (8 * d ^ 2 * X.card) ≤ Real.exp (16 * d ^ 2 * B.card) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 8 * d ^ 2)
    have := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 8 * d ^ 2)
    linarith
  have h2 : 0 ≤ a ^ Z.card * ext g (fun Y => a * α Y) X * Real.exp (16 * ∑ b ∈ Z ∪ X, D b ^ 2) := by positivity
  calc _ = (Real.exp (8 * d ^ 2 * Z.card) * Real.exp (8 * d ^ 2 * X.card)) * (a ^ Z.card * ext g (fun Y => a * α Y) X * Real.exp (16 * ∑ b ∈ Z ∪ X, D b ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- **Moments.** `A₁` bounds `∑_{Y ∋ b} α_Y e^{9|Y|}`. -/
theorem lsA_M_mom {a A₁ p : ℝ} (ha : 0 ≤ a) {α : Finset β → ℝ} (hα : ∀ Y, 0 ≤ α Y) {B : Finset β} {D : β → Ω → ℝ} (hDm : ∀ b, Measurable (D b)) (hp : 1 ≤ p)
    (hA : ∀ b ∈ B, ∑ Y ∈ (open Classical in B.powerset.filter fun Y => Conn g Y ∧ b ∈ Y), α Y * Real.exp (9 * Y.card) ≤ A₁)
    (hE : ∀ X ⊆ B, ∫⁻ ζ, ENNReal.ofReal (Real.exp (16 * p * ∑ b ∈ X, D b ζ ^ 2)) ∂μ ≤ ENNReal.ofReal (Real.exp X.card)) :
    lsA_N μ p (fun ζ => ENNReal.ofReal (lsA_M g a 1 α B fun b => D b ζ)) ≤ ENNReal.ofReal (Real.exp ((1 + Real.exp 9 + A₁) * a * B.card)) := by
  classical
  have p0 : 0 < p := by linarith
  have w0 : ∀ X, 0 ≤ ext g (fun Y => a * α Y * Real.exp (8 * 1 ^ 2 * Y.card)) X := fun X => prod_nonneg fun Y _ => by have := hα Y; positivity
  -- one exponential
  have h1 : ∀ Z ∈ B.powerset, ∀ X ∈ B.powerset, lsA_N μ p (fun ζ => ENNReal.ofReal (Real.exp (16 * ∑ b ∈ Z ∪ X, D b ζ ^ 2))) ≤ ENNReal.ofReal (Real.exp (Z.card + X.card)) := by
    intro Z hZ X hX
    unfold lsA_N
    have e : ∀ ζ, ENNReal.ofReal (Real.exp (16 * ∑ b ∈ Z ∪ X, D b ζ ^ 2)) ^ p = ENNReal.ofReal (Real.exp (16 * p * ∑ b ∈ Z ∪ X, D b ζ ^ 2)) := fun ζ => by
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
    simp only [e]
    refine (ENNReal.rpow_le_rpow (hE _ (union_subset (mem_powerset.1 hZ) (mem_powerset.1 hX))) (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have c : ((Z ∪ X).card : ℝ) ≤ Z.card + X.card := by exact_mod_cast card_union_le Z X
    have : 1 / p ≤ 1 := by rw [div_le_one p0]; exact hp
    calc ((Z ∪ X).card : ℝ) * (1 / p) ≤ (Z ∪ X).card * 1 := by gcongr
      _ ≤ _ := by linarith
  have e : ∀ ζ, ENNReal.ofReal (lsA_M g a 1 α B fun b => D b ζ) = ENNReal.ofReal ((1 + a) ^ B.card) * ∑ Z ∈ B.powerset, ∑ X ∈ B.powerset,
      ENNReal.ofReal ((a ^ Z.card * Real.exp (8 * 1 ^ 2 * Z.card)) * ext g (fun Y => a * α Y * Real.exp (8 * 1 ^ 2 * Y.card)) X) * ENNReal.ofReal (Real.exp (16 * ∑ b ∈ Z ∪ X, D b ζ ^ 2)) := fun ζ => by
    unfold lsA_M
    have t : ∀ Z X : Finset β, 0 ≤ (a ^ Z.card * Real.exp (8 * 1 ^ 2 * Z.card)) * ext g (fun Y => a * α Y * Real.exp (8 * 1 ^ 2 * Y.card)) X := fun Z X => mul_nonneg (by positivity) (w0 X)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun Z _ => sum_nonneg fun X _ => mul_nonneg (t Z X) (Real.exp_pos _).le]
    congr 1; refine sum_congr rfl fun Z _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun X _ => mul_nonneg (t Z X) (Real.exp_pos _).le]
    exact sum_congr rfl fun X _ => ENNReal.ofReal_mul (t Z X)
  simp only [e]
  rw [lsA_N_const_mul p0 ENNReal.ofReal_ne_top]
  have m1 : ∀ Z X : Finset β, Measurable fun ζ => ENNReal.ofReal (Real.exp (16 * ∑ b ∈ Z ∪ X, D b ζ ^ 2)) := fun Z X => by fun_prop
  have step : lsA_N μ p (fun ζ => ∑ Z ∈ B.powerset, ∑ X ∈ B.powerset,
      ENNReal.ofReal ((a ^ Z.card * Real.exp (8 * 1 ^ 2 * Z.card)) * ext g (fun Y => a * α Y * Real.exp (8 * 1 ^ 2 * Y.card)) X) * ENNReal.ofReal (Real.exp (16 * ∑ b ∈ Z ∪ X, D b ζ ^ 2))) ≤
      ∑ Z ∈ B.powerset, ∑ X ∈ B.powerset,
      ENNReal.ofReal ((a ^ Z.card * Real.exp (8 * 1 ^ 2 * Z.card)) * ext g (fun Y => a * α Y * Real.exp (8 * 1 ^ 2 * Y.card)) X * Real.exp (Z.card + X.card)) := by
    refine (lsA_N_sum hp _ fun Z => Finset.measurable_fun_sum _ fun X _ => (m1 Z X).const_mul _).trans (sum_le_sum fun Z hZ => ?_)
    refine (lsA_N_sum hp _ fun X => (m1 Z X).const_mul _).trans (sum_le_sum fun X hX => ?_)
    rw [lsA_N_const_mul p0 ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (mul_nonneg (by positivity) (w0 X))]
    exact mul_le_mul_right (h1 Z hZ X hX) _
  refine (mul_le_mul_right step _).trans ?_
  have e3 : ∀ Z X : Finset β, (a ^ Z.card * Real.exp (8 * 1 ^ 2 * Z.card)) * ext g (fun Y => a * α Y * Real.exp (8 * 1 ^ 2 * Y.card)) X * Real.exp (Z.card + X.card) =
      (a * Real.exp 9) ^ Z.card * ext g (fun Y => a * α Y * Real.exp (9 * Y.card)) X := fun Z X => by
    have q1 := lsA_ext_exp (g := g) (fun Y => a * α Y * Real.exp (8 * 1 ^ 2 * Y.card)) (fun _ => 1) X
    simp only [sum_const, nsmul_eq_mul, mul_one] at q1
    have q2 : (fun Y : Finset β => a * α Y * Real.exp (9 * Y.card)) = fun Y => a * α Y * Real.exp (8 * 1 ^ 2 * Y.card) * Real.exp Y.card := by
      funext Y; rw [mul_assoc (a * α Y), ← Real.exp_add]; congr 2; ring
    rw [q2, q1, mul_pow, ← Real.exp_nat_mul, Real.exp_add, show ((Z.card : ℕ) : ℝ) * 9 = 8 * 1 ^ 2 * Z.card + Z.card by ring, Real.exp_add]
    ring
  simp only [e3]
  have y0 : ∀ Y, 0 ≤ a * α Y * Real.exp (9 * Y.card) := fun Y => by have := hα Y; positivity
  have x0 : ∀ X, 0 ≤ ext g (fun Y => a * α Y * Real.exp (9 * Y.card)) X := fun X => prod_nonneg fun Y _ => y0 Y
  have t : ∀ Z X : Finset β, 0 ≤ (a * Real.exp 9) ^ Z.card * ext g (fun Y => a * α Y * Real.exp (9 * Y.card)) X := fun Z X => mul_nonneg (by positivity) (x0 X)
  rw [sum_congr rfl fun Z _ => (ENNReal.ofReal_sum_of_nonneg fun X _ => t Z X).symm, ← ENNReal.ofReal_sum_of_nonneg fun Z _ => sum_nonneg fun X _ => t Z X, ← ENNReal.ofReal_mul (by positivity), ← sum_mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have f1 : (1 + a) ^ B.card ≤ Real.exp (a * B.card) := by
    rw [mul_comm a, Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp a]) _
  have f2 : ∑ Z ∈ B.powerset, (a * Real.exp 9) ^ Z.card ≤ Real.exp (a * Real.exp 9 * B.card) := by
    have : ∑ Z ∈ B.powerset, (a * Real.exp 9) ^ Z.card = (a * Real.exp 9 + 1) ^ B.card := by
      have := prod_add_one (f := fun _ : β => a * Real.exp 9) B
      simp only [prod_const] at this; exact this.symm
    rw [this, mul_comm (a * Real.exp 9), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have f3 : ∑ X ∈ B.powerset, ext g (fun Y => a * α Y * Real.exp (9 * Y.card)) X ≤ Real.exp (A₁ * a * B.card) := by
    refine (lsA_sum_ext_le y0 B).trans (Real.exp_le_exp.2 ?_)
    calc ∑ Y ∈ B.powerset.filter (Conn g), a * α Y * Real.exp (9 * Y.card) ≤ ∑ Y ∈ B.powerset.filter (Conn g), ∑ b ∈ B, if b ∈ Y then a * α Y * Real.exp (9 * Y.card) else 0 := by
          refine sum_le_sum fun Y hY => ?_
          obtain ⟨hY1, hY2⟩ := mem_filter.1 hY
          obtain ⟨b, hb⟩ := ((alg_conn_iff Y).1 hY2).1
          refine le_trans (by rw [if_pos hb]) (single_le_sum (f := fun b => if b ∈ Y then a * α Y * Real.exp (9 * Y.card) else 0) (fun b _ => by split_ifs; exacts [y0 Y, le_rfl]) (mem_powerset.1 hY1 hb))
      _ = ∑ b ∈ B, a * ∑ Y ∈ B.powerset.filter (fun Y => Conn g Y ∧ b ∈ Y), α Y * Real.exp (9 * Y.card) := by
          rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, filter_filter, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ b ∈ B, a * A₁ := sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hA b hb) ha
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  calc _ ≤ Real.exp (a * B.card) * (Real.exp (a * Real.exp 9 * B.card) * Real.exp (A₁ * a * B.card)) := by
        have z0 := sum_nonneg (s := B.powerset) fun X _ => x0 X
        gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
end Rg
