import FixedCoupling.RgLsA4
import FixedCoupling.RgLsA14
import FixedCoupling.RgMom8
/-!
Package S4b (first half), part 15: the expectation of the remainder of one polymer `T` (Lemma 7), abstractly. `X_a`, `δ_a` belong to single big blocks (independent
if the blocks do not touch), `k_V` to the terms with small polymers that meet the blocks of `V`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {d M : ℕ} [NeZero M] {S : Matrix (norm_Site d M) (norm_Site d M) ℝ} {α : Type*} [DecidableEq α]

lemma lsA_ga_lint (S : Matrix (norm_Site d M) (norm_Site d M) ℝ) {f : (norm_Site d M → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂(mom_ga S) = ∫⁻ w, f (WithLp.ofLp w) ∂(multivariateGaussian 0 S) := by
  rw [mom_ga_eq, lintegral_map hf (by fun_prop)]

/-- The colour argument with `‖·‖₈₁`. -/
theorem lsA_col_N (hS : S.PosSemidef) (G : SimpleGraph α) (nb : α → Finset α) (hnb : ∀ a b, G.Adj a b → b ∈ nb a) (hc : ∀ a, (nb a).card ≤ 80)
    (Y : α → Set (norm_Site d M)) (h : ∀ a b, a ≠ b → ¬ G.Adj a b → ∀ x ∈ Y a, ∀ y ∈ Y b, S x y = 0) (s : Finset α)
    {f : α → (norm_Site d M → ℝ) → ℝ≥0∞} (hm : ∀ i, Measurable (f i)) (hd : ∀ i, norm_Dep (f i) (Y i)) :
    ∫⁻ w, ∏ i ∈ s, f i w ∂(mom_ga S) ≤ ∏ i ∈ s, lsA_N (mom_ga S) 81 (f i) := by
  rw [lsA_ga_lint S (Finset.measurable_fun_prod s fun i _ => hm i)]
  refine (lsA_col hS G nb hnb hc Y h s hm hd).trans (le_of_eq (prod_congr rfl fun i _ => ?_))
  rw [lsA_N, lsA_ga_lint S ((hm i).pow_const _)]

theorem lsA_poly (hS : S.PosSemidef) (G : SimpleGraph α) (nb : α → Finset α) (hnb : ∀ a b, G.Adj a b → b ∈ nb a) (hc : ∀ a, (nb a).card ≤ 80)
    (Y : α → Set (norm_Site d M)) (h : ∀ a b, a ≠ b → ¬ G.Adj a b → ∀ x ∈ Y a, ∀ y ∈ Y b, S x y = 0) (T : Finset α)
    {X δ : α → (norm_Site d M → ℝ) → ℝ≥0∞} {k : Finset α → (norm_Site d M → ℝ) → ℝ≥0∞} (mX : ∀ i, Measurable (X i)) (mδ : ∀ i, Measurable (δ i)) (mk : ∀ V, Measurable (k V))
    (dX : ∀ i, norm_Dep (X i) (Y i)) (dδ : ∀ i, norm_Dep (δ i) (Y i)) {κ θ : ℝ≥0∞}
    (bX : ∀ i ∈ T, lsA_N (mom_ga S) 162 (X i) ≤ θ) (bδ : ∀ i ∈ T, lsA_N (mom_ga S) 81 (δ i) ≤ θ) (bδ' : ∀ i ∈ T, lsA_N (mom_ga S) 81 (δ i) ≤ κ * θ)
    (bk : ∀ V ⊆ T, V.Nonempty → lsA_N (mom_ga S) 2 (k V) ≤ κ * θ ^ V.card) :
    ∫⁻ ζ, ∑ V ∈ T.powerset.erase ∅, (∏ a ∈ T \ V, X a ζ) * (∏ a ∈ V, δ a ζ + k V ζ) ∂(mom_ga S) ≤ 2 * κ * (2 * θ) ^ T.card := by
  have : IsProbabilityMeasure (mom_ga S) := inferInstance
  have mP : ∀ V, Measurable fun ζ => ∏ a ∈ V, X a ζ := fun V => Finset.measurable_fun_prod _ fun i _ => mX i
  have mD : ∀ V, Measurable fun ζ => ∏ a ∈ V, δ a ζ := fun V => Finset.measurable_fun_prod _ fun i _ => mδ i
  have m0 : ∀ V ∈ T.powerset.erase ∅, Measurable fun ζ => (∏ a ∈ T \ V, X a ζ) * (∏ a ∈ V, δ a ζ + k V ζ) := fun V _ => (mP _).mul ((mD V).add (mk V))
  rw [lintegral_finsetSum _ m0]
  have key : ∀ V ∈ T.powerset.erase ∅, ∫⁻ ζ, (∏ a ∈ T \ V, X a ζ) * (∏ a ∈ V, δ a ζ + k V ζ) ∂(mom_ga S) ≤ 2 * κ * θ ^ T.card := by
    intro V hV
    obtain ⟨h1, h2⟩ := mem_erase.1 hV
    rw [mem_powerset] at h2
    have hne := nonempty_iff_ne_empty.2 h1
    have hcard : (T \ V).card + V.card = T.card := by rw [card_sdiff_of_subset h2]; have := card_le_card h2; omega
    simp only [mul_add]
    have m1 : Measurable fun ζ => (∏ a ∈ T \ V, X a ζ) * ∏ a ∈ V, δ a ζ := (mP _).mul (mD V)
    rw [lintegral_add_left m1, show 2 * κ * θ ^ T.card = κ * θ ^ T.card + κ * θ ^ T.card by ring]
    refine add_le_add ?_ ?_
    · set f : α → (norm_Site d M → ℝ) → ℝ≥0∞ := fun a => if a ∈ V then δ a else X a with hf
      have e : ∀ ζ, (∏ a ∈ T \ V, X a ζ) * ∏ a ∈ V, δ a ζ = ∏ a ∈ T, f a ζ := fun ζ => by
        rw [← prod_sdiff h2]
        congr 1
        · exact prod_congr rfl fun a ha => by simp [hf, (mem_sdiff.1 ha).2]
        · exact prod_congr rfl fun a ha => by simp [hf, ha]
      simp only [e]
      refine (lsA_col_N hS G nb hnb hc Y h T (f := f) (fun i => by simp only [hf]; split_ifs; exacts [mδ i, mX i]) (fun i => by simp only [hf]; split_ifs; exacts [dδ i, dX i])).trans ?_
      obtain ⟨v, hv⟩ := hne
      have hvT := h2 hv
      rw [← mul_prod_erase T _ hvT, ← card_erase_add_one hvT, pow_succ, mul_comm (θ ^ _), ← mul_assoc]
      refine mul_le_mul' (by simp only [hf, hv, if_true]; exact bδ' v hvT) ?_
      refine (prod_le_prod fun i hi => ?_).trans (by rw [prod_const])
      have hi := (mem_erase.1 hi).2
      simp only [hf]; split_ifs
      · exact bδ i hi
      · exact (lsA_N_pow_le (by norm_num) (by norm_num) (mX i)).trans (bX i hi)
    · have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (mom_ga S) Real.HolderConjugate.two_two (mP (T \ V)).aemeasurable (mk V).aemeasurable
      refine hH.trans ?_
      have hX : (∫⁻ ζ, (∏ a ∈ T \ V, X a ζ) ^ (2:ℝ) ∂(mom_ga S)) ^ (1 / 2 : ℝ) ≤ θ ^ (T \ V).card := by
        have e : ∀ ζ, (∏ a ∈ T \ V, X a ζ) ^ (2:ℝ) = ∏ a ∈ T \ V, X a ζ ^ 2 := fun ζ => by rw [prod_pow]; exact ENNReal.rpow_natCast _ 2
        simp only [e]
        have h3 := lsA_col_N hS G nb hnb hc Y h (T \ V) (f := fun a ζ => X a ζ ^ 2) (fun i => (mX i).pow_const _) (fun i φ ψ hφ => congrArg (· ^ 2) (dX i φ ψ hφ))
        have h4 : ∀ i ∈ T \ V, lsA_N (mom_ga S) 81 (fun ζ => X i ζ ^ 2) ≤ θ ^ 2 := fun i hi => by
          rw [lsA_N_pow (by norm_num) 2 (by norm_num)]
          have := bX i (mem_sdiff.1 hi).1
          norm_num at this ⊢; gcongr
        have h5 := h3.trans ((prod_le_prod h4).trans (by rw [prod_const]))
        refine (ENNReal.rpow_le_rpow h5 (by norm_num)).trans (le_of_eq ?_)
        rw [← pow_mul, mul_comm, pow_mul, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]; norm_num
      calc _ ≤ θ ^ (T \ V).card * (κ * θ ^ V.card) := mul_le_mul' hX (bk V h2 hne)
        _ = _ := by rw [← hcard, pow_add]; ring
  refine (sum_le_sum key).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_pow]
  have : ((T.powerset.erase ∅).card : ℝ≥0∞) ≤ 2 ^ T.card := by
    have h1 := card_erase_le (s := T.powerset) (a := ∅)
    rw [card_powerset] at h1; exact_mod_cast h1
  calc _ ≤ 2 ^ T.card * (2 * κ * θ ^ T.card) := by gcongr
    _ = _ := by ring
end Rg
