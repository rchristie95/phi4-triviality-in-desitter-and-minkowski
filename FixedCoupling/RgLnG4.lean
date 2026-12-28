import FixedCoupling.RgLnG3
import FixedCoupling.RgLnG1
/-!
Package S4a, **Lemma 8** of `laststep.md` for activities with values in `C(K, ℂ)` (`K` compact, the parameters `z, s, t`).
-/
open Finset Filter Topology
open scoped ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg

section log
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Multiplication by `e^g`. -/
noncomputable def ln_eq (g : C(K, ℂ)) : C(K, ℂ) ≃L[ℝ] C(K, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (NormedSpace.exp g • (1 : C(K, ℂ) →L[ℝ] C(K, ℂ))) (NormedSpace.exp (-g) • (1 : C(K, ℂ) →L[ℝ] C(K, ℂ)))
    (fun x => by
      change NormedSpace.exp (-g) * (NormedSpace.exp g * x) = x
      ext k; simp only [ContinuousMap.mul_apply, ln_exp_apply, ContinuousMap.neg_apply]
      rw [← mul_assoc, ← Complex.exp_add]; simp)
    (fun x => by
      change NormedSpace.exp g * (NormedSpace.exp (-g) * x) = x
      ext k; simp only [ContinuousMap.mul_apply, ln_exp_apply, ContinuousMap.neg_apply]
      rw [← mul_assoc, ← Complex.exp_add]; simp)

lemma ln_exp_smooth (g : C(K, ℂ)) : ContDiffAt ℝ ∞ (NormedSpace.exp : C(K, ℂ) → C(K, ℂ)) g :=
  (NormedSpace.analyticAt_exp_of_mem_ball (𝕂 := ℝ) g ((NormedSpace.expSeries_radius_eq_top ℝ C(K, ℂ)).symm ▸ edist_lt_top _ _)).contDiffAt

/-- `Log` is smooth on the ball of radius `1/2` around `1`. -/
theorem ln_lg_smooth {f : C(K, ℂ)} (h : ‖f - 1‖ ≤ 1/2) : ContDiffAt ℝ ∞ (ln_lg : C(K, ℂ) → C(K, ℂ)) f := by
  have h1 : ‖f - 1‖ < 1 := by linarith
  set g := ln_lg f with hg
  have hfg : NormedSpace.exp g = f := ln_exp_lg h1
  have hgn : ‖g‖ < 2 := by
    have := ln_lg_norm (κ := 1/2) (by norm_num) h
    have h2 : ‖f - 1‖ / (1 - 1/2) ≤ 1 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have hd : HasFDerivAt (NormedSpace.exp : C(K, ℂ) → C(K, ℂ)) (ln_eq g : C(K, ℂ) →L[ℝ] C(K, ℂ)) g := hasFDerivAt_exp
  have h3 := (ln_exp_smooth g).to_localInverse hd (by simp)
  have hst := (ln_exp_smooth g).hasStrictFDerivAt hd (by simp)
  have h4 := hst.eventually_right_inverse
  have h5 : Tendsto (hst.localInverse NormedSpace.exp (ln_eq g) g) (𝓝 (NormedSpace.exp g)) (𝓝 g) := by
    have := h3.continuousAt.tendsto
    rwa [(ln_exp_smooth g).localInverse_apply_image hd (by simp)] at this
  rw [hfg] at h3 h4 h5
  refine h3.congr_of_eventuallyEq ?_
  have h6 : ∀ᶠ y in 𝓝 g, ‖y‖ < 2 := continuous_norm.tendsto g |>.eventually (gt_mem_nhds hgn)
  have h7 : ∀ᶠ y in 𝓝 f, ‖y - 1‖ < 1 := ((continuous_id.sub continuous_const).norm.tendsto f).eventually (gt_mem_nhds h1)
  filter_upwards [h4, h5.eventually h6, h7] with y a b c
  have := ln_lg_exp (g := hst.localInverse NormedSpace.exp (ln_eq g) g y) (by rw [a]; exact c) b
  rw [a] at this
  exact this

variable {U : Set E} (hU : IsOpen U)
include hU

/-- The logarithm of a function with `‖a - 1‖ ≤ 1/2`. -/
theorem ln_log_comp {a c : E → C(K, ℂ)} (ha : ContDiffOn ℝ ∞ a U) (hac : ∀ ψ ∈ U, a ψ * c ψ = 1) (h : ∀ ψ ∈ U, ‖a ψ - 1‖ ≤ 1/2) :
    ContDiffOn ℝ ∞ (fun x => ln_lg (a x)) U ∧ ∀ ψ ∈ U, ∀ v, fderiv ℝ (fun x => ln_lg (a x)) ψ v = c ψ * fderiv ℝ a ψ v := by
  have h1 : ContDiffOn ℝ ∞ (fun x => ln_lg (a x)) U := fun x hx => ((ln_lg_smooth (h x hx)).comp x (ha.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  refine ⟨h1, fun ψ hψ v => ?_⟩
  have h2 : HasFDerivAt (fun x => ln_lg (a x)) (fderiv ℝ (fun x => ln_lg (a x)) ψ) ψ :=
    ((h1.contDiffAt (hU.mem_nhds hψ)).differentiableAt (by simp)).hasFDerivAt
  have h3 := (hasFDerivAt_exp (𝕂 := ℝ) (x := ln_lg (a ψ))).comp ψ h2
  have h4 : (NormedSpace.exp ∘ fun x => ln_lg (a x)) =ᶠ[𝓝 ψ] a := by
    filter_upwards [hU.mem_nhds hψ] with y hy
    exact ln_exp_lg ((h y hy).trans_lt (by norm_num))
  have h5 := (h3.congr_of_eventuallyEq h4.symm).fderiv
  rw [h5]
  change _ = c ψ * (NormedSpace.exp (ln_lg (a ψ)) * fderiv ℝ (fun x => ln_lg (a x)) ψ v)
  rw [ln_exp_lg ((h ψ hψ).trans_lt (by norm_num)), ← mul_assoc, mul_comm (c ψ), hac ψ hψ, one_mul]
end log

section gas
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

/-- The activities of Lemma 8: smooth on `U`, `∑_{Y ∋ b} 2^{(D+1)|Y|} ‖m(Y)‖_{T(χ)} ≤ κ` for `χ ∈ U`; every block has at most `D` neighbours. -/
structure ln_Act (G : SimpleGraph α) (D : ℕ) (p : Seminorm ℝ E) (U : Set E) (κ : ℝ) (m : Finset α → E → C(K, ℂ)) : Prop where
  op : IsOpen U
  deg : ∀ a, ∃ s : Finset α, s.card ≤ D ∧ ∀ b, G.Adj a b → b ∈ s
  sm : ∀ Y, ContDiffOn ℝ ∞ (m Y) U
  k0 : 0 ≤ κ
  k1 : κ ≤ 1/2
  sum : ∀ χ ∈ U, ∀ (V : Finset α) (b : α), ∑ Y ∈ ln_thr G b V, 2 ^ ((D + 1) * Y.card) * norm_T p (m Y) χ ≤ ENNReal.ofReal κ

/-- `Ξ_V` as a function of the field. -/
noncomputable def ln_XiE (G : SimpleGraph α) (m : Finset α → E → C(K, ℂ)) (V : Finset α) (χ : E) : C(K, ℂ) := ln_Xi G (fun Y => m Y χ) V

/-- The ratio `Ξ_V/Ξ_{V ∖ b}` and its inverse. -/
def ln_Rat (G : SimpleGraph α) (p : Seminorm ℝ E) (U : Set E) (κ : ℝ) (m : Finset α → E → C(K, ℂ)) (V : Finset α) (b : α) (a c : E → C(K, ℂ)) : Prop :=
  ContDiffOn ℝ ∞ a U ∧ ContDiffOn ℝ ∞ c U ∧ ∀ χ ∈ U, ln_XiE G m V χ = a χ * ln_XiE G m (V.erase b) χ ∧ a χ * c χ = 1 ∧
    norm_T p (fun x => a x - 1) χ ≤ ENNReal.ofReal κ ∧ norm_T p c χ ≤ 2

variable {D : ℕ} {p : Seminorm ℝ E} {U : Set E} {κ : ℝ} {m : Finset α → E → C(K, ℂ)}

omit [Nonempty K] [FiniteDimensional ℝ E] in
lemma ln_far_card (H : ln_Act G D p U κ m) {Y V : Finset α} : (V \ ln_far G Y V).card ≤ (D + 1) * Y.card := by
  choose s hs1 hs2 using H.deg
  have h1 : V \ ln_far G Y V ⊆ Y.biUnion fun y => insert y (s y) := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    rw [ln_mem_far] at h2
    by_cases hvY : v ∈ Y
    · exact mem_biUnion.2 ⟨v, hvY, mem_insert_self _ _⟩
    · push_neg at h2
      obtain ⟨y, hy, hyv⟩ := h2 h1 hvY
      exact mem_biUnion.2 ⟨y, hy, mem_insert_of_mem (hs2 y v hyv)⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ (D + 1) fun y _ => (card_insert_le _ _).trans (by have := hs1 y; omega)).trans ?_
  rw [smul_eq_mul, mul_comm]

/-- Blocks are removed one after the other. -/
lemma ln_peel (H : ln_Act G D p U κ m) : ∀ (n : ℕ) {V W : Finset α}, W ⊆ V → (V \ W).card = n →
    (∀ V' ⊆ V, ∀ b ∈ V', ∃ a c, ln_Rat G p U κ m V' b a c) →
    ∃ c : E → C(K, ℂ), ContDiffOn ℝ ∞ c U ∧ ∀ χ ∈ U, ln_XiE G m W χ = c χ * ln_XiE G m V χ ∧ norm_T p c χ ≤ 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro V W hW hn _
    have : V = W := Subset.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)) hW
    subst this
    exact ⟨fun _ => 1, contDiffOn_const, fun χ _ => ⟨by rw [one_mul], by rw [norm_T_const]; simp⟩⟩
  | succ n ih =>
    intro V W hW hn hR
    obtain ⟨b, hb⟩ : (V \ W).Nonempty := card_pos.1 (by omega)
    obtain ⟨hbV, hbW⟩ := mem_sdiff.1 hb
    have h1 : W ⊆ V.erase b := subset_erase.2 ⟨hW, hbW⟩
    have h2 : (V.erase b \ W).card = n := by
      rw [erase_sdiff_comm, card_erase_of_mem hb, hn]; rfl
    obtain ⟨c', c1, c2⟩ := ih h1 h2 fun V' hV' => hR V' (hV'.trans (erase_subset _ _))
    obtain ⟨a, c, -, c3, h3⟩ := hR V Subset.rfl b hbV
    refine ⟨fun x => c' x * c x, c1.mul c3, fun χ hχ => ⟨?_, ?_⟩⟩
    · obtain ⟨e1, e2, -, -⟩ := h3 χ hχ
      rw [(c2 χ hχ).1, e1]
      linear_combination -(c' χ * ln_XiE G m (V.erase b) χ) * e2
    · refine (ln_T_mul H.op p hχ c1 c3).trans ?_
      rw [pow_succ]
      exact mul_le_mul' (c2 χ hχ).2 (h3 χ hχ).2.2.2

/-- **Lemma 8**, ratios. -/
theorem ln_ratio (H : ln_Act G D p U κ m) : ∀ (n : ℕ) (V : Finset α), V.card = n → ∀ b ∈ V, ∃ a c, ln_Rat G p U κ m V b a c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V hV b hb
    have hκ1 : κ < 1 := by have := H.k1; linarith
    have hsub : ∀ V' ⊆ V.erase b, ∀ b' ∈ V', ∃ a c, ln_Rat G p U κ m V' b' a c := fun V' hV' b' hb' =>
      ih V'.card (by have := card_le_card hV'; have := card_erase_lt_of_mem hb; omega) V' rfl b' hb'
    have h1 : ∀ Y ∈ ln_thr G b V, ∃ c : E → C(K, ℂ), ContDiffOn ℝ ∞ c U ∧ ∀ χ ∈ U, ln_XiE G m (ln_far G Y V) χ = c χ * ln_XiE G m (V.erase b) χ ∧
        norm_T p c χ ≤ 2 ^ ((D + 1) * Y.card) := by
      intro Y hY
      have hbY := (ln_mem_thr.1 hY).2.1
      have h2 : ln_far G Y V ⊆ V.erase b := fun v hv => by
        have hv := ln_mem_far.1 hv
        exact mem_erase.2 ⟨fun e => hv.2.1 (e ▸ hbY), hv.1⟩
      obtain ⟨c, c1, c2⟩ := ln_peel H _ h2 rfl hsub
      refine ⟨c, c1, fun χ hχ => ⟨(c2 χ hχ).1, (c2 χ hχ).2.trans ?_⟩⟩
      exact pow_le_pow_right₀ (by norm_num) ((card_le_card (sdiff_subset_sdiff (erase_subset _ _) Subset.rfl)).trans (ln_far_card H))
    choose! c c1 c2 using h1
    set f : E → C(K, ℂ) := fun x => ∑ Y ∈ ln_thr G b V, m Y x * c Y x with hf
    have hfs : ContDiffOn ℝ ∞ f U := ContDiffOn.sum fun Y hY => (H.sm Y).mul (c1 Y hY)
    have hfT : ∀ χ ∈ U, norm_T p f χ ≤ ENNReal.ofReal κ := fun χ hχ => by
      refine (ln_T_sum H.op p hχ _ fun Y hY => (H.sm Y).mul (c1 Y hY)).trans (le_trans (sum_le_sum fun Y hY => ?_) (H.sum χ hχ V b))
      refine (ln_T_mul H.op p hχ (H.sm Y) (c1 Y hY)).trans ?_
      rw [mul_comm]
      exact mul_le_mul_left (c2 Y hY χ hχ).2 _
    set a : E → C(K, ℂ) := fun x => 1 + f x with ha
    have has : ContDiffOn ℝ ∞ a U := contDiffOn_const.add hfs
    have haf : (fun x => a x - 1) = f := by funext x; simp [ha]
    have haT : ∀ χ ∈ U, norm_T p (fun x => a x - 1) χ ≤ ENNReal.ofReal κ := fun χ hχ => by rw [haf]; exact hfT χ hχ
    have hun : ∀ χ ∈ U, IsUnit (a χ) := fun χ hχ => by
      have h3 := (norm_enorm_le_T p f χ).trans (hfT χ hχ)
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff H.k0] at h3
      have : a χ = 1 - -f χ := by simp [ha]
      rw [this]
      exact isUnit_one_sub_of_norm_lt_one (by rw [norm_neg]; linarith)
    have hinv : ContDiffOn ℝ ∞ (fun x => Ring.inverse (a x)) U := fun x hx => by
      obtain ⟨u, hu⟩ := hun x hx
      have h4 : ContDiffAt ℝ ∞ Ring.inverse (a x) := hu ▸ contDiffAt_ringInverse ℝ u
      exact (h4.comp x (has.contDiffAt (H.op.mem_nhds hx))).contDiffWithinAt
    have hmul : ∀ χ ∈ U, a χ * Ring.inverse (a χ) = 1 := fun χ hχ => Ring.mul_inverse_cancel _ (hun χ hχ)
    refine ⟨a, fun x => Ring.inverse (a x), has, hinv, fun χ hχ => ⟨?_, hmul χ hχ, haT χ hχ, ?_⟩⟩
    · rw [ln_XiE, ln_Xi_rec _ hb, ha]
      simp only [hf]
      rw [add_mul, one_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun Y hY => ?_
      have := (c2 Y hY χ hχ).1
      rw [ln_XiE] at this
      rw [this, mul_assoc]
    · refine (ln_T_inv H.op p hχ has hinv hmul hκ1 H.k0 (haT χ hχ)).trans ?_
      have h5 : 1 / (1 - κ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; have := H.k1; linarith
      exact (ENNReal.ofReal_le_ofReal h5).trans (by simp)
end gas
end Rg
