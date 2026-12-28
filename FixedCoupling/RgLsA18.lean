import FixedCoupling.RgLsA17
import FixedCoupling.RgLnG1
/-!
Package S4b (first half), part 18: the coefficients `[t^i t'^j]` of `E ∏_{a ∈ Y} P(t A_a, t' v_a)`: definition, smoothness, bound, generating function, and
the partition function `Ξ_V(t,t') = E ∏_{a ∈ V} (1 + P(t A_a, t' v_a))`.
-/
open Finset MeasureTheory
open scoped ContDiff Nat
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Seminorm ℝ E}
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The choices of one monomial for every block of `Y`. -/
def lsA_fs (Y : Finset α) : Finset (α → ℕ × ℕ) := Fintype.piFinset fun a => if a ∈ Y then lsA_J else {(0, 0)}
lemma lsA_fs_J {Y : Finset α} {f : α → ℕ × ℕ} (hf : f ∈ lsA_fs Y) {a : α} (ha : a ∈ Y) : f a ∈ lsA_J := by
  have := Fintype.mem_piFinset.1 hf a; simpa [ha] using this
lemma lsA_prod_sum {R : Type*} [CommSemiring R] (Y : Finset α) (F : α → ℕ × ℕ → R) : ∏ a ∈ Y, ∑ κ ∈ lsA_J, F a κ = ∑ f ∈ lsA_fs Y, ∏ a ∈ Y, F a (f a) := by
  have h := prod_univ_sum (fun a => if a ∈ Y then lsA_J else {(0, 0)}) fun a κ => if a ∈ Y then F a κ else 1
  have e1 : ∀ g : α → R, ∏ a ∈ Y, g a = ∏ a, if a ∈ Y then g a else 1 := fun g => by rw [prod_ite_mem, univ_inter]
  rw [e1, lsA_fs]
  simp only [e1]
  refine Eq.trans (prod_congr rfl fun a _ => ?_) h
  by_cases ha : a ∈ Y <;> simp [ha]

/-- The bidegree. -/
def lsA_dg (Y : Finset α) (f : α → ℕ × ℕ) : ℕ × ℕ := (∑ a ∈ Y, (f a).1, ∑ a ∈ Y, (f a).2)
/-- The set of all bidegrees. -/
def lsA_I (α : Type*) [Fintype α] : Finset (ℕ × ℕ) := range (12 * Fintype.card α + 1) ×ˢ range (12 * Fintype.card α + 1)
lemma lsA_dg_mem {Y : Finset α} {f : α → ℕ × ℕ} (hf : f ∈ lsA_fs Y) : lsA_dg Y f ∈ lsA_I α := by
  have h1 : ∀ a ∈ Y, (f a).1 ≤ 12 ∧ (f a).2 ≤ 12 := fun a ha => by have := lsA_mem_J.1 (lsA_fs_J hf ha); omega
  have h2 : Y.card ≤ Fintype.card α := card_le_univ Y
  have a1 := sum_le_card_nsmul Y (fun a => (f a).1) 12 fun a ha => (h1 a ha).1
  have a2 := sum_le_card_nsmul Y (fun a => (f a).2) 12 fun a ha => (h1 a ha).2
  simp only [smul_eq_mul] at a1 a2
  simp only [lsA_I, lsA_dg, mem_product, mem_range]; constructor <;> nlinarith

variable {A v : α → E → Ω → ℂ}
/-- The coefficients. -/
noncomputable def lsA_c (μ : Measure Ω) (A v : α → E → Ω → ℂ) (x : ℕ × ℕ) (Y : Finset α) (χ : E) : ℂ :=
  ∑ f ∈ (lsA_fs Y).filter (lsA_dg Y · = x), ∫ o, ∏ a ∈ Y, lsA_mon (f a) (A a χ o) (v a χ o) ∂μ

lemma lsA_mon_scale (κ : ℕ × ℕ) (t t' A v : ℂ) : lsA_mon κ (t * A) (t' * v) = t ^ κ.1 * t' ^ κ.2 * lsA_mon κ A v := by
  simp only [lsA_mon, mul_pow]; ring

variable (hA : ∀ a, lsA_Tame p μ (A a)) (hv : ∀ a, lsA_Tame p μ (v a))
include hA hv
lemma lsA_mon_tame (Y : Finset α) (f : α → ℕ × ℕ) : lsA_Tame p μ fun χ o => ∏ a ∈ Y, lsA_mon (f a) (A a χ o) (v a χ o) :=
  lsA_Tame.prod Y fun a _ => (hA a).mon (hv a) (f a)
lemma lsA_P_tame (t t' : ℂ) (a : α) : lsA_Tame p μ fun χ o => lsA_P (t * A a χ o) (t' * v a χ o) := by
  unfold lsA_P; exact lsA_Tame.sum _ fun κ _ => ((hA a).cmul t).mon ((hv a).cmul t') κ

variable (hp : Continuous p) (hC : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p x)
include hp hC
lemma lsA_c_smooth (x : ℕ × ℕ) (Y : Finset α) : ContDiff ℝ ∞ (lsA_c μ A v x Y) := ContDiff.sum fun f _ => ((lsA_mon_tame hA hv Y f).ex hp hC).2.1

theorem lsA_c_bound (Y : Finset α) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (χ : E) :
    ∑ x ∈ lsA_I α, ENNReal.ofReal (ρ ^ x.1 * σ ^ x.2) * norm_T p (lsA_c μ A v x Y) χ ≤
      ∫⁻ o, ∏ a ∈ Y, ∑ κ ∈ lsA_J, ENNReal.ofReal (ρ ^ κ.1 * σ ^ κ.2) * norm_T p (fun χ => lsA_mon κ (A a χ o) (v a χ o)) χ ∂μ := by
  have hT := fun f => lsA_mon_tame hA hv Y f
  have m : ∀ f : α → ℕ × ℕ, AEMeasurable (fun o => norm_T p (fun χ => ∏ a ∈ Y, lsA_mon (f a) (A a χ o) (v a χ o)) χ) μ := fun f => lsA_T_aem (hT f).meas (hT f).sm χ
  calc _ ≤ ∑ x ∈ lsA_I α, ∑ f ∈ (lsA_fs Y).filter (lsA_dg Y · = x), ENNReal.ofReal (ρ ^ (lsA_dg Y f).1 * σ ^ (lsA_dg Y f).2) *
        ∫⁻ o, norm_T p (fun χ => ∏ a ∈ Y, lsA_mon (f a) (A a χ o) (v a χ o)) χ ∂μ := by
        refine sum_le_sum fun x _ => ?_
        refine (mul_le_mul_right ((lsA_T_sum p _ (fun f _ => ((hT f).ex hp hC).2.1) χ).2.trans (sum_le_sum fun f _ => ((hT f).ex hp hC).2.2 χ)) _).trans ?_
        rw [mul_sum]
        exact sum_le_sum fun f hf => by rw [(mem_filter.1 hf).2]
    _ = ∑ f ∈ lsA_fs Y, ENNReal.ofReal (ρ ^ (lsA_dg Y f).1 * σ ^ (lsA_dg Y f).2) * ∫⁻ o, norm_T p (fun χ => ∏ a ∈ Y, lsA_mon (f a) (A a χ o) (v a χ o)) χ ∂μ :=
        sum_fiberwise_of_maps_to (fun f hf => lsA_dg_mem hf) _
    _ = ∫⁻ o, ∑ f ∈ lsA_fs Y, ENNReal.ofReal (ρ ^ (lsA_dg Y f).1 * σ ^ (lsA_dg Y f).2) * norm_T p (fun χ => ∏ a ∈ Y, lsA_mon (f a) (A a χ o) (v a χ o)) χ ∂μ := by
        rw [lintegral_finsetSum' _ fun f _ => (m f).const_mul _]
        exact sum_congr rfl fun f _ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
        refine lintegral_mono fun o => ?_
        rw [lsA_prod_sum]
        refine sum_le_sum fun f _ => ?_
        rw [prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun a _ => by positivity]
        refine mul_le_mul' (le_of_eq ?_) (norm_T_prod_le p Y (fun a _ => ((hA a).mon (hv a) (f a)).sm o) χ)
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]; rfl

theorem lsA_c_gen (Y : Finset α) (t t' : ℂ) (χ : E) : ∑ x ∈ lsA_I α, t ^ x.1 * t' ^ x.2 * lsA_c μ A v x Y χ = ∫ o, ∏ a ∈ Y, lsA_P (t * A a χ o) (t' * v a χ o) ∂μ := by
  have hT := fun f => (lsA_mon_tame hA hv Y f).ex hp hC
  calc _ = ∑ x ∈ lsA_I α, ∑ f ∈ (lsA_fs Y).filter (lsA_dg Y · = x), t ^ (lsA_dg Y f).1 * t' ^ (lsA_dg Y f).2 * ∫ o, ∏ a ∈ Y, lsA_mon (f a) (A a χ o) (v a χ o) ∂μ := by
        refine sum_congr rfl fun x _ => ?_
        rw [lsA_c, mul_sum]
        exact sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2]
    _ = ∑ f ∈ lsA_fs Y, t ^ (lsA_dg Y f).1 * t' ^ (lsA_dg Y f).2 * ∫ o, ∏ a ∈ Y, lsA_mon (f a) (A a χ o) (v a χ o) ∂μ :=
        sum_fiberwise_of_maps_to (fun f hf => lsA_dg_mem hf) _
    _ = ∫ o, ∑ f ∈ lsA_fs Y, t ^ (lsA_dg Y f).1 * t' ^ (lsA_dg Y f).2 * ∏ a ∈ Y, lsA_mon (f a) (A a χ o) (v a χ o) ∂μ := by
        rw [integral_finsetSum _ fun f _ => ((hT f).1 χ).const_mul _]
        exact sum_congr rfl fun f _ => (integral_const_mul _ _).symm
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun o => ?_)
        simp only [lsA_P]
        rw [lsA_prod_sum]
        refine sum_congr rfl fun f _ => ?_
        simp only [lsA_mon_scale]
        rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]; rfl

variable {G : SimpleGraph α}
theorem lsA_c_Xi (hmul : ∀ (t t' : ℂ) (χ : E) (B B' : Finset α), alg_Far G B B' → ∫ o, ∏ a ∈ B ∪ B', lsA_P (t * A a χ o) (t' * v a χ o) ∂μ =
      (∫ o, ∏ a ∈ B, lsA_P (t * A a χ o) (t' * v a χ o) ∂μ) * ∫ o, ∏ a ∈ B', lsA_P (t * A a χ o) (t' * v a χ o) ∂μ) (V : Finset α) (t t' : ℂ) (χ : E) :
    ln_Xi G (fun Y => ∑ x ∈ lsA_I α, t ^ x.1 * t' ^ x.2 * lsA_c μ A v x Y χ) V = ∫ o, ∏ a ∈ V, (1 + lsA_P (t * A a χ o) (t' * v a χ o)) ∂μ := by
  simp only [lsA_c_gen hA hv hp hC]
  rw [ln_Xi_eq]
  simp only [prod_one_add]
  rw [integral_finsetSum _ fun Y _ => ((lsA_Tame.prod Y fun a _ => lsA_P_tame hA hv t t' a).ex hp hC).1 χ]
  refine sum_congr rfl fun Y hY => ?_
  exact (alg_eq_ext_of_mul (G := G) (F := fun Y => ∫ o, ∏ a ∈ Y, lsA_P (t * A a χ o) (t' * v a χ o) ∂μ) (by simp) (fun B B' _ h => hmul t t' χ B B' h) (mem_powerset.1 hY)).symm
end Rg
