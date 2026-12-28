import FixedCoupling.RgPoly
import FixedCoupling.RgNorm4
import FixedCoupling.RgStGauss
/-!
Package S4b (first half), part 4: independence and the **colour argument** of Lemma 7.
* `lsA_int_mul`: `E F₁F₂ = E F₁ E F₂` for functions of the field on uncorrelated sets;
* `lsA_colour`: a graph with at most 80 neighbours has a proper colouring with 81 colours;
* `lsA_col`: `E ∏_{a ∈ s} f_a ≤ ∏_{a ∈ s} (E f_a^81)^{1/81}` if `f_a`, `f_b` are uncorrelated for `a`, `b` not equal and not touching.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section
variable {d M : ℕ} [NeZero M]

open Classical in
/-- Extension by zero. -/
noncomputable def lsA_ext0 (Y : Set (norm_Site d M)) (w : Y → ℝ) : norm_Site d M → ℝ := fun x => if h : x ∈ Y then w ⟨x, h⟩ else 0
omit [NeZero M] in
lemma lsA_ext0_meas (Y : Set (norm_Site d M)) : Measurable (lsA_ext0 Y) := by
  refine measurable_pi_iff.2 fun x => ?_
  unfold lsA_ext0
  by_cases h : x ∈ Y
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const
omit [NeZero M] in
lemma lsA_dep {A : Type*} {F : (norm_Site d M → ℝ) → A} {Y : Set (norm_Site d M)} (h : norm_Dep F Y) (w : norm_Site d M → ℝ) :
    F w = F (lsA_ext0 Y fun x => w x) := h _ _ fun x hx => by simp [lsA_ext0, hx]

variable {S : Matrix (norm_Site d M) (norm_Site d M) ℝ}
theorem lsA_int_mul (hS : S.PosSemidef) {Y₁ Y₂ : Set (norm_Site d M)} (h : ∀ x ∈ Y₁, ∀ y ∈ Y₂, S x y = 0) {F₁ F₂ : (norm_Site d M → ℝ) → ℂ}
    (m1 : Measurable F₁) (m2 : Measurable F₂) (h1 : norm_Dep F₁ Y₁) (h2 : norm_Dep F₂ Y₂) :
    ∫ w, F₁ (WithLp.ofLp w) * F₂ (WithLp.ofLp w) ∂(multivariateGaussian 0 S) =
      (∫ w, F₁ (WithLp.ofLp w) ∂(multivariateGaussian 0 S)) * ∫ w, F₂ (WithLp.ofLp w) ∂(multivariateGaussian 0 S) := by
  have hsym : ∀ x y, S x y = S y x := fun x y => by simpa using (congrFun (congrFun hS.1 x) y).symm
  have H := st_gauss_prod (κ := Bool) hS (fun i => if i then Y₁ else Y₂) (fun i j hij x hx y hy => by
      cases i <;> cases j <;> simp at hij hx hy
      · rw [hsym]; exact h y hy x hx
      · exact h x hx y hy)
    (fun i w => if i then F₁ (lsA_ext0 _ w) else F₂ (lsA_ext0 _ w)) (fun i => by
      cases i
      · exact m2.comp (lsA_ext0_meas _)
      · exact m1.comp (lsA_ext0_meas _))
  simp only [Fintype.prod_bool, ite_true] at H
  have e1 : ∀ w : EuclideanSpace ℝ (norm_Site d M), F₁ (WithLp.ofLp w) = F₁ (lsA_ext0 Y₁ fun x => w x) := fun w => lsA_dep h1 _
  have e2 : ∀ w : EuclideanSpace ℝ (norm_Site d M), F₂ (WithLp.ofLp w) = F₂ (lsA_ext0 Y₂ fun x => w x) := fun w => lsA_dep h2 _
  have H1 := integral_congr_ae (μ := multivariateGaussian 0 S) (.of_forall fun w => congrArg₂ (· * ·) (e1 w) (e2 w))
  exact H1.trans (H.trans (congrArg₂ (· * ·) (integral_congr_ae (.of_forall e1)).symm (integral_congr_ae (.of_forall e2)).symm))

theorem lsA_lint_prod {κ : Type*} (hS : S.PosSemidef) (s : Finset κ) (Y : κ → Set (norm_Site d M))
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ Y i, ∀ y ∈ Y j, S x y = 0) {f : κ → (norm_Site d M → ℝ) → ℝ≥0∞}
    (hm : ∀ i, Measurable (f i)) (hd : ∀ i, norm_Dep (f i) (Y i)) :
    ∫⁻ w, ∏ i ∈ s, f i (WithLp.ofLp w) ∂(multivariateGaussian 0 S) = ∏ i ∈ s, ∫⁻ w, f i (WithLp.ofLp w) ∂(multivariateGaussian 0 S) := by
  have h1 := (st_gauss_iindep hS (fun i : s => Y i) fun i j hij => h i i.2 j j.2 fun e => hij (Subtype.ext e)).comp
    (fun i w => f i (lsA_ext0 (Y i) w)) fun i => (hm i).comp (lsA_ext0_meas _)
  have e : ∀ (i : κ) (w : EuclideanSpace ℝ (norm_Site d M)), f i (WithLp.ofLp w) = f i (lsA_ext0 (Y i) fun x => w x) := fun i w => lsA_dep (hd i) _
  have h1' : iIndepFun (fun (i : s) (w : EuclideanSpace ℝ (norm_Site d M)) => f i (WithLp.ofLp w)) (multivariateGaussian 0 S) := by
    refine h1.congr fun i => .of_forall fun w => (e i w).symm
  have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := multivariateGaussian 0 S) (univ : Finset s) _ h1' fun i => (hm i).comp (by fun_prop)
  rw [← prod_coe_sort s fun i => ∫⁻ w, f i (WithLp.ofLp w) ∂(multivariateGaussian 0 S), ← h2]
  exact lintegral_congr fun w => (prod_coe_sort s fun i => f i (WithLp.ofLp w)).symm
end

section
variable {α : Type*} [DecidableEq α]
theorem lsA_colour (G : SimpleGraph α) (nb : α → Finset α) (hnb : ∀ a b, G.Adj a b → b ∈ nb a) (hc : ∀ a, (nb a).card ≤ 80) (s : Finset α) :
    ∃ c : α → Fin 81, ∀ a ∈ s, ∀ b ∈ s, G.Adj a b → c a ≠ c b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, h⟩ := ih
    have h1 : ((nb a).image c).card < (univ : Finset (Fin 81)).card := by
      rw [card_univ, Fintype.card_fin]; exact (card_image_le.trans (hc a)).trans_lt (by norm_num)
    obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card h1
    refine ⟨Function.update c a k, fun x hx y hy hxy => ?_⟩
    have hk' : ∀ y, G.Adj a y → k ≠ c y := fun y hy e => hk (e ▸ mem_image_of_mem c (hnb _ _ hy))
    rcases mem_insert.1 hx with e | hx <;> rcases mem_insert.1 hy with e' | hy
    · exact absurd hxy (by rw [e, e']; exact G.irrefl)
    · rw [e, Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hy ha)]; exact hk' _ (e ▸ hxy)
    · rw [e', Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hx ha)]; exact (hk' _ (e' ▸ hxy.symm)).symm
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hy ha), Function.update_of_ne (ne_of_mem_of_not_mem hx ha)]; exact h x hx y hy hxy

variable {d M : ℕ} [NeZero M] {S : Matrix (norm_Site d M) (norm_Site d M) ℝ}
theorem lsA_col (hS : S.PosSemidef) (G : SimpleGraph α) (nb : α → Finset α) (hnb : ∀ a b, G.Adj a b → b ∈ nb a) (hc : ∀ a, (nb a).card ≤ 80)
    (Y : α → Set (norm_Site d M)) (h : ∀ a b, a ≠ b → ¬ G.Adj a b → ∀ x ∈ Y a, ∀ y ∈ Y b, S x y = 0) (s : Finset α)
    {f : α → (norm_Site d M → ℝ) → ℝ≥0∞} (hm : ∀ i, Measurable (f i)) (hd : ∀ i, norm_Dep (f i) (Y i)) :
    ∫⁻ w, ∏ i ∈ s, f i (WithLp.ofLp w) ∂(multivariateGaussian 0 S) ≤
      ∏ i ∈ s, (∫⁻ w, f i (WithLp.ofLp w) ^ (81 : ℝ) ∂(multivariateGaussian 0 S)) ^ (1 / 81 : ℝ) := by
  obtain ⟨c, hc'⟩ := lsA_colour G nb hnb hc s
  have e : ∀ x : ℝ≥0∞, (x ^ (81 : ℝ)) ^ (1 / 81 : ℝ) = x := fun x => by rw [← ENNReal.rpow_mul]; norm_num
  have h1 : ∀ w : EuclideanSpace ℝ (norm_Site d M), ∏ i ∈ s, f i (WithLp.ofLp w) =
      ∏ k ∈ (univ : Finset (Fin 81)), (∏ i ∈ s with c i = k, f i (WithLp.ofLp w) ^ (81 : ℝ)) ^ (1 / 81 : ℝ) := fun w => by
    rw [← prod_fiberwise_of_maps_to (g := c) (t := univ) fun _ _ => mem_univ _]
    refine prod_congr rfl fun k _ => ?_
    rw [← ENNReal.prod_rpow_of_nonneg (by norm_num)]
    exact prod_congr rfl fun i _ => (e _).symm
  rw [lintegral_congr h1]
  refine (ENNReal.lintegral_prod_norm_pow_le univ (fun k _ => ?_) (by simp) fun _ _ => by norm_num).trans (le_of_eq ?_)
  · refine (Finset.measurable_prod _ fun i _ => ?_).aemeasurable
    exact ((hm i).comp (by fun_prop)).pow_const _
  · rw [← prod_fiberwise_of_maps_to (s := s) (g := c) (t := univ) fun _ _ => mem_univ _]
    refine prod_congr rfl fun k _ => ?_
    rw [lsA_lint_prod (f := fun i w => f i w ^ (81 : ℝ)) hS _ Y (fun i hi j hj hij => ?_) (fun i => (hm i).pow_const _) fun i φ ψ hφ => congrArg (· ^ (81 : ℝ)) (hd i φ ψ hφ),
      ENNReal.prod_rpow_of_nonneg (by norm_num)]
    obtain ⟨a1, a2⟩ := mem_filter.1 hi
    obtain ⟨b1, b2⟩ := mem_filter.1 hj
    exact h i j hij fun q => hc' i a1 j b1 q (a2.trans b2.symm)
end
end Rg
