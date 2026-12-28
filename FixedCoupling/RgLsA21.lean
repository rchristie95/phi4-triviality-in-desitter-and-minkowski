import FixedCoupling.RgLsA18
import FixedCoupling.RgLsA20
/-!
Package S4b (first half), part 21: the polynomial part of the cluster functions, abstractly.
-/
open Finset MeasureTheory Filter Topology
open scoped ContDiff Nat
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section diag
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {α : Type*} {I : Finset (ℕ × ℕ)} {c : ℕ × ℕ → Finset α → E → ℂ}
/-- One parameter: `[t^n]` on the diagonal. -/
noncomputable def lsA_dc (I : Finset (ℕ × ℕ)) (c : ℕ × ℕ → Finset α → E → ℂ) (x : ℕ × ℕ) (Y : Finset α) (χ : E) : ℂ := ∑ y ∈ I.filter (fun y => (y.1 + y.2, 0) = x), c y Y χ
/-- The index set. -/
def lsA_dI (I : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := I.image fun y => (y.1 + y.2, 0)
lemma lsA_dc_mt (t t' : ℂ) (Y : Finset α) (χ : E) : ln_mt (lsA_dI I) (lsA_dc I c) t t' Y χ = ln_mt I c t t Y χ := by
  unfold ln_mt lsA_dc
  rw [← sum_fiberwise_of_maps_to (s := I) (t := lsA_dI I) (g := fun y => (y.1 + y.2, 0)) fun y hy => mem_image_of_mem _ hy]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← (mem_filter.1 hy).2]; simp [pow_add]
lemma lsA_dc_T (p : Seminorm ℝ E) (hc : ∀ x Y, ContDiff ℝ ∞ (c x Y)) {ρ σ : ℝ} (Y : Finset α) (χ : E) :
    ∑ x ∈ lsA_dI I, ENNReal.ofReal (ρ ^ x.1 * σ ^ x.2) * norm_T p (lsA_dc I c x Y) χ ≤ ∑ x ∈ I, ENNReal.ofReal (ρ ^ x.1 * ρ ^ x.2) * norm_T p (c x Y) χ := by
  rw [← sum_fiberwise_of_maps_to (s := I) (t := lsA_dI I) (g := fun y => (y.1 + y.2, 0)) fun y hy => mem_image_of_mem _ hy]
  refine sum_le_sum fun x _ => ?_
  refine (mul_le_mul_right (lsA_T_sum p _ (fun y _ => hc y Y) χ).2 _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [← (mem_filter.1 hy).2]; simp [pow_add]
end diag

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p p2 : Seminorm ℝ E}
variable {α : Type*} [LinearOrder α] [Fintype α] {G : SimpleGraph α}

omit [LinearOrder α] [Fintype α] in
lemma lsA_coeff_tame [DecidableEq α] (V : Finset α) {X : α → E → Ω → ℂ} (h : ∀ a, lsA_Tame p μ (X a)) : ∀ n, lsA_Tame p μ fun χ o => (∏ a ∈ V, lsA_te (X a χ o)).coeff n := by
  induction V using Finset.induction_on with
  | empty => intro n; simp only [prod_empty]; exact lsA_Tame.const _
  | insert a s ha ih =>
    intro n
    simp only [prod_insert ha, Polynomial.coeff_mul]
    refine lsA_Tame.sum _ fun x _ => lsA_Tame.mul ?_ (ih _)
    simp only [lsA_te, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, div_eq_mul_inv]
    exact lsA_Tame.sum _ fun k _ => (((h a).pow k).mul (lsA_Tame.const _)).mul (lsA_Tame.const _)

/-- The moments of `∑_{a ∈ V} (A_a + v_a)`. -/
noncomputable def lsA_mo (μ : Measure Ω) (X : α → E → Ω → ℂ) (χ : E) (V : Finset α) (n : ℕ) : ℝ := ∫ o, (∑ a ∈ V, (X a χ o).re) ^ n ∂μ

variable {A v : α → E → Ω → ℂ}
/-- The hypotheses on `A`, `v`. -/
structure lsA_Hyp (G : SimpleGraph α) (p : Seminorm ℝ E) (μ : Measure Ω) (A v : α → E → Ω → ℂ) : Prop where
  hG : lsA_Geo G
  hdeg : ∀ b, ∃ s : Finset α, s.card ≤ 80 ∧ ∀ c, G.Adj b c → c ∈ s
  hp : Continuous p
  hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x
  hA : ∀ a, lsA_Tame p μ (A a)
  hv : ∀ a, lsA_Tame p μ (v a)
  iA : ∀ a χ o, (A a χ o).im = 0
  iv : ∀ a χ o, (v a χ o).im = 0
  mean : ∀ a χ, ∫ o, (A a χ o).re ∂μ = 0
  hmul : ∀ (t t' : ℂ) (χ : E) (B B' : Finset α), alg_Far G B B' → ∫ o, ∏ a ∈ B ∪ B', lsA_P (t * A a χ o) (t' * v a χ o) ∂μ =
      (∫ o, ∏ a ∈ B, lsA_P (t * A a χ o) (t' * v a χ o) ∂μ) * ∫ o, ∏ a ∈ B', lsA_P (t * A a χ o) (t' * v a χ o) ∂μ

variable (H : lsA_Hyp G p μ A v)
include H
lemma lsA_Hyp.Xi (V : Finset α) (t t' : ℂ) (χ : E) : ln_Xi G (fun Y => ln_mt (lsA_I α) (lsA_c μ A v) t t' Y χ) V = ∫ o, ∏ a ∈ V, (1 + lsA_P (t * A a χ o) (t' * v a χ o)) ∂μ :=
  lsA_c_Xi H.hA H.hv H.hp H.hC H.hmul V t t' χ
lemma lsA_Hyp.Xi0 (V : Finset α) (χ : E) : ln_Xi G (fun Y => ln_mt (lsA_I α) (lsA_c μ A v) 0 0 Y χ) V = 1 := by
  have h0 : lsA_P 0 0 = 0 := by
    refine sum_eq_zero fun κ hκ => ?_
    have h := lsA_mem_J.1 hκ
    rcases Nat.eq_zero_or_pos κ.1 with h1 | h1
    · have : κ.2 ≠ 0 := by omega
      simp [lsA_mon, this]
    · simp [lsA_mon, h1.ne']
  rw [H.Xi]; simp [h0]
lemma lsA_Hyp.mg (V : Finset α) (χ : E) {n : ℕ} (hn : n ≤ 11) :
    iteratedDeriv n (fun t => ln_Xi G (fun Y => ln_mt (lsA_I α) (lsA_c μ A v) t t Y χ) V) 0 = lsA_mo μ (fun a χ o => A a χ o + v a χ o) χ V n ∧
    iteratedDeriv n (fun t => ln_Xi G (fun Y => ln_mt (lsA_I α) (lsA_c μ A v) t 0 Y χ) V) 0 = lsA_mo μ A χ V n ∧
    iteratedDeriv n (fun t => ln_Xi G (fun Y => ln_mt (lsA_I α) (lsA_c μ A v) 0 t Y χ) V) 0 = lsA_mo μ v χ V n := by
  have gen : ∀ B w : α → E → Ω → ℂ, (∀ a, lsA_Tame p μ (B a)) → (∀ a, lsA_Tame p μ (w a)) → (∀ a χ o, (B a χ o).im = 0) → (∀ a χ o, (w a χ o).im = 0) →
      iteratedDeriv n (fun t => ∫ o, ∏ a ∈ V, (1 + lsA_P (t * B a χ o) (t * w a χ o)) ∂μ) 0 = lsA_mo μ (fun a χ o => B a χ o + w a χ o) χ V n := fun B w hB hw iB iw => by
    rw [lsA_mg V (A := fun a o => B a χ o) (v := fun a o => w a χ o) (fun n => ((lsA_coeff_tame V (fun a => (hB a).add (hw a)) n).ex H.hp H.hC).1 χ) hn, lsA_mo, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun o => ?_)
    push_cast
    congr 1
    exact sum_congr rfl fun a _ => Complex.ext (by simp) (by simp [iB, iw])
  have z : ∀ _ : α, lsA_Tame p μ fun (_ : E) (_ : Ω) => (0 : ℂ) := fun _ => lsA_Tame.const 0
  refine ⟨?_, ?_, ?_⟩
  · simp only [H.Xi]; exact gen A v H.hA H.hv H.iA H.iv
  · simp only [H.Xi]
    have h := gen A (fun _ _ _ => 0) H.hA z H.iA (fun _ _ _ => rfl)
    simpa only [mul_zero, zero_mul, add_zero] using h
  · simp only [H.Xi]
    have h := gen (fun _ _ _ => 0) v z H.hv (fun _ _ _ => rfl) H.iv
    simpa only [mul_zero, zero_mul, zero_add] using h

lemma lsA_Hyp.cs (x : ℕ × ℕ) (Y : Finset α) : ContDiff ℝ ∞ (lsA_c μ A v x Y) := lsA_c_smooth H.hA H.hv H.hp H.hC x Y

variable {U : Set E} {ρ σ : ℝ}
/-- **Coefficients as cumulants**, two parameters. -/
theorem lsA_Hyp.cum2 (L : ln_Act2 G 80 p2 U (1/2) 400000 ρ σ (lsA_I α) (lsA_c μ A v)) (Y : Finset α) {χ : E} (hχ : χ ∈ U) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 11) :
    ln_c2 G (lsA_I α) (lsA_c μ A v) Y n 0 χ = lsA_mb (lsA_mo μ A χ) Y n ∧ ln_c2 G (lsA_I α) (lsA_c μ A v) Y 0 1 χ = lsA_mb (lsA_mo μ v χ) Y 1 := by
  have hs0 : ‖(0:ℂ)‖ ≤ σ := by simpa using L.hσ.le
  have hr0 : ‖(0:ℂ)‖ ≤ ρ := by simpa using L.hρ.le
  constructor
  · have h := lsA_cumF (G := G) (w := fun t Z => ln_mt (lsA_I α) (lsA_c μ A v) t 0 Z χ) (m := lsA_mo μ A χ) (Y := Y)
      (fun V _ => by filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) L.hρ] with t ht; exact ln_app_exp L hχ (by simpa using ht) hs0 V)
      (fun Z _ => lsA_an1 L Z hχ hs0) (fun V _ => H.Xi0 V χ) (fun V _ k hk => (H.mg V χ hk).2.1) hn hn'
    rw [ln_c2, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, ln_c1]
    exact h
  · have h := lsA_cumF (G := G) (w := fun t Z => ln_mt (lsA_I α) (lsA_c μ A v) 0 t Z χ) (m := lsA_mo μ v χ) (Y := Y)
      (fun V _ => by filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) L.hσ] with t ht; exact ln_app_exp L hχ hr0 (by simpa using ht) V)
      (fun Z _ => lsA_an2 L Z hχ) (fun V _ => H.Xi0 V χ) (fun V _ k hk => (H.mg V χ hk).2.2) le_rfl (by norm_num : 1 ≤ 11)
    rw [ln_c2, ← h]
    congr 1
    refine Filter.EventuallyEq.iteratedDeriv_eq 1 (Eventually.of_forall fun t => ?_)
    simp only [ln_c1, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]; rfl

/-- **Coefficients as cumulants**, on the diagonal. -/
theorem lsA_Hyp.cum1 (L : ln_Act2 G 80 p2 U (1/2) 400000 ρ σ (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v))) (Y : Finset α) {χ : E} (hχ : χ ∈ U) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 11) :
    (n ! : ℂ)⁻¹ * iteratedDeriv n (fun t => ln_Ft G (lsA_I α) (lsA_c μ A v) Y t t χ) 0 = lsA_mb (lsA_mo μ (fun a χ o => A a χ o + v a χ o) χ) Y n := by
  have hs0 : ‖(0:ℂ)‖ ≤ σ := by simpa using L.hσ.le
  have e : ∀ t Z, ln_Ft G (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v)) Z t 0 χ = ln_Ft G (lsA_I α) (lsA_c μ A v) Z t t χ := fun t Z => by
    unfold ln_Ft; simp only [lsA_dc_mt]
  refine lsA_cumF (G := G) (w := fun t Z => ln_mt (lsA_I α) (lsA_c μ A v) t t Z χ) (Y := Y) (fun V _ => ?_) (fun Z _ => ?_) (fun V _ => H.Xi0 V χ) (fun V _ k hk => (H.mg V χ hk).1) hn hn'
  · filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) L.hρ] with t ht
    have := ln_app_exp L hχ (by simpa using ht) hs0 V
    simp only [lsA_dc_mt, e] at this; exact this
  · have := lsA_an1 L Z hχ hs0
    simp only [e] at this; exact this
end Rg
