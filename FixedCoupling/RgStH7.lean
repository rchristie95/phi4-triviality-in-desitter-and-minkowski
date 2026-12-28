import FixedCoupling.RgStH1b
import FixedCoupling.RgStH6
/-!
# Package 8, file 7: families of inputs of the step; tools for the top-level specifications
* `stH_nK_add`, `stH_nK_smul`, `stH_nK_anti`: the norm of activities. * `stH_lvl2_e`: change of the constant by a function that sees `e`.
* `stH_kp_fam`: `K₊` along analytic families of inputs is an activity, and analytic. * `stH_iter_re`: change of the index type.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section
variable {L N j : ℕ} [NeZero L] {q : st_Prm}
theorem stH_adm_add {K K' : st_Act L N j} (h : st_Adm K) (h' : st_Adm K') : st_Adm (K + K') :=
  ⟨fun X hX => (h.smooth X hX).add (h'.smooth X hX), fun X hX φ => by simp [h.even X hX φ, h'.even X hX φ],
    fun X hX φ ψ e => by simp [h.dep X hX φ ψ e, h'.dep X hX φ ψ e]⟩
theorem stH_adm_smul (c : ℂ) {K : st_Act L N j} (h : st_Adm K) : st_Adm (c • K) :=
  ⟨fun X hX => contDiff_const.mul (h.smooth X hX), fun X hX φ => by simp [h.even X hX φ], fun X hX φ ψ e => by simp [h.dep X hX φ ψ e]⟩
theorem stH_adm_zero : st_Adm (0 : st_Act L N j) := ⟨fun _ _ => contDiff_const, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
theorem stH_nK_add (hρ : 0 < q.ρ) {a g : ℝ} {K K' : st_Act L N j} (h : st_Adm K) (h' : st_Adm K') : st_nK q a g (K + K') ≤ st_nK q a g K + st_nK q a g K' := by
  have h1 : st_nl q a (K + K') ≤ st_nl q a K + st_nl q a K' := stH_nl_le hρ a _ _ fun X hX φ => by
    rw [add_mul]
    exact (norm_T_add_le _ (h.smooth X hX) (h'.smooth X hX) φ).trans (add_le_add (stH_nl_T hρ a K hX φ) (stH_nl_T hρ a K' hX φ))
  have h2 : st_nh q a g (K + K') ≤ st_nh q a g K + st_nh q a g K' := stH_nh_le hρ a g _ _ fun X hX φ => by
    rw [add_mul]
    exact (norm_T_add_le _ (h.smooth X hX) (h'.smooth X hX) φ).trans (add_le_add (stH_nh_T hρ a g K hX φ) (stH_nh_T hρ a g K' hX φ))
  unfold st_nK
  refine (add_le_add h1 (mul_le_mul_right h2 _)).trans (le_of_eq ?_)
  rw [mul_add]; abel
theorem stH_nK_smul (hρ : 0 < q.ρ) {a g : ℝ} (c : ℂ) {K : st_Act L N j} (h : st_Adm K) : st_nK q a g (c • K) ≤ ‖c‖ₑ * st_nK q a g K := by
  have e : ∀ (p : Seminorm ℝ (st_Fld L N)) X, Conn (st_G L N j) X → ∀ φ, norm_T p ((c • K) X) φ ≤ ‖c‖ₑ * norm_T p (K X) φ := fun p X hX φ => by
    have := norm_T_mul_le p (F₁ := fun _ => c) contDiff_const (h.smooth X hX) φ
    rwa [norm_T_const] at this
  unfold st_nK
  rw [mul_add]
  refine add_le_add (stH_nl_le hρ a _ _ fun X hX φ => ?_) ?_
  · rw [mul_assoc]; exact (e _ X hX φ).trans (mul_le_mul_right (stH_nl_T hρ a K hX φ) _)
  · rw [mul_left_comm]
    refine mul_le_mul_right (stH_nh_le hρ a g _ _ fun X hX φ => ?_) _
    rw [mul_assoc]; exact (e _ X hX φ).trans (mul_le_mul_right (stH_nh_T hρ a g K hX φ) _)
theorem stH_nK_sum (hρ : 0 < q.ρ) {a g : ℝ} {ι : Type*} (s : Finset ι) {K : ι → st_Act L N j} (h : ∀ i ∈ s, st_Adm (K i)) :
    st_Adm (∑ i ∈ s, K i) ∧ st_nK q a g (∑ i ∈ s, K i) ≤ ∑ i ∈ s, st_nK q a g (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨stH_adm_zero, by
      have h0 : ∀ (p : Seminorm ℝ (st_Fld L N)) φ, norm_T p (0 : st_Fn L N) φ = 0 := fun p φ => (norm_T_const p (0 : ℂ) φ).trans (by simp)
      simp [st_nK, st_nl, st_nh, h0]⟩
  | insert i s hi ih =>
    obtain ⟨u, v⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    have hi' := h i (mem_insert_self _ _)
    rw [sum_insert hi, sum_insert hi]
    exact ⟨stH_adm_add hi' u, (stH_nK_add hρ hi' u).trans (add_le_add_right v _)⟩
theorem stH_nK_anti (hρ : 0 < q.ρ) (hρ1 : q.ρ ≤ 1) {a a' g : ℝ} (haa : a ≤ a') (K : st_Act L N j) : st_nK q a g K ≤ st_nK q a' g K := by
  have hA : ∀ X : Finset (st_Blk L N j), st_A q a' X ≤ st_A q a X := fun X => by
    unfold st_A
    refine Real.rpow_le_rpow_of_exponent_ge ?_ ?_ haa
    · unfold wt; positivity
    · unfold wt; exact prod_le_one₀ (fun _ _ => by positivity) fun _ _ => pow_le_one₀ hρ.le hρ1
  refine add_le_add (stH_nl_le hρ a _ _ fun X hX φ => (stH_nl_T hρ a' K hX φ).trans ?_)
    (mul_le_mul_right (stH_nh_le hρ a g _ _ fun X hX φ => (stH_nh_T hρ a' g K hX φ).trans ?_) _)
  · have := stH_RG_pos (q := q) X φ
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hA X) this.le)) _
  · have := stH_RcG_pos (q := q) g 1 X φ
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hA X) this.le)) _
end
section levels
variable {Φ Ψ : st_Env → ℝ → Prop}
/-- At level 2 the new constant may depend on `e`; and `g` is small depending on everything. -/
theorem stH_lvl2_e (f : ℝ → ℝ → ℝ) (hf : ∀ e C, 1 ≤ C → 1 ≤ f e C) (δ : ℝ → ℝ → ℝ → ℝ → ℝ) (hδ : ∀ C e r B, 0 < δ C e r B)
    (H : ∀ E : st_Env, E.Ok → ∀ C, 1 ≤ C → E.g ≤ δ C E.e E.r E.B → Φ E C → Ψ E (f E.e C)) (h : st_lvl2 Φ) : st_lvl2 Ψ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he => ?_⟩
  obtain ⟨C, hC, h⟩ := h e he
  refine ⟨f e C, hf e C hC, fun r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h r B
  refine ⟨min gs (δ C e r B), lt_min h4 (hδ _ _ _ _), fun E hE => ?_⟩
  have h5 := H E hE.1 C hC
  have h6 := h E (st_Is_g (min_le_left _ _) hE)
  obtain ⟨-, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hE
  rw [a7, a8, a9] at h5
  exact h5 (a10.trans (min_le_right _ _)) h6
end levels
/-- `K₊` along an analytic family of inputs. `c` is the constant of 4a. -/
theorem stH_kp_fam (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h4b : Spec4b) (h6e : Spec6e) (h6g : Spec6g) (h7a : Spec7a) (h7b : Spec7b) (h7p : Spec7p) :
    st_lvl3 fun E _ => ∀ (n : ℕ) (O : Set (Fin n → ℂ)) (l : ℝ) (γ : ℂ) (V : (Fin n → ℂ) → E.Pot) (K : (Fin n → ℂ) → E.Act), IsOpen O → ‖γ‖ ≤ E.c * E.g ^ 2 →
      (∀ z ∈ O, E.In l (V z) (K z)) → (∀ x S, AnalyticOnNhd ℂ (fun z => V z x S) O) →
      (∀ m x, Conn E.G x → ∀ φ (f : Fin m → E.Fld), AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ m (K z x) φ f) O) →
      (∀ z ∈ O, st_Adm (st_Kp E.w E.Γ γ (V z) (K z))) ∧
      ∀ X, Conn E.Gp X → ∀ φ, AnalyticOnNhd ℂ (fun z => st_Kp E.w E.Γ γ (V z) (K z) X φ) O := by
  refine st_lvl3_imp ?_ (st_lvl13_chain (st_lvl1_and h4b h7a) (st_lvl3_and h7b (st_8b h1a h1g h2a h2e h7b h7p)))
  rintro E hE C hC ⟨C₁, c1, ⟨⟨D₁, d1, d1', F1⟩, D₂, d2, d2', F2⟩, ⟨_, _, _, F3⟩, _, _, _, F4⟩ n O l γ V K hO hγ hI hV hK
  have hv : ∀ z ∈ O, ({ E with c := C₁ } : st_Env).Vok C₁ γ (st_Vh E.w (V z) (K z)) ∧ ({ E with c := C₁ } : st_Env).K2ok l (st_K2 E.w (V z) (K z)) := fun z hz =>
    ⟨(st_Vok_c _).2 (st_Vok_mono hE d1' (F1 l _ _ (hI z hz) γ hγ).1), st_K2ok_mono hE d2' (F2 l _ _ (hI z hz))⟩
  obtain ⟨-, u, v⟩ := stH_8a h1g h2a h2e E hE hO (fun z hz => (hI z hz).adm.smooth) hV hK
  refine ⟨fun z hz => ?_, fun X hX φ => (F4 n O l γ _ _ hO hv u (fun X _ => v X) X hX φ).2⟩
  exact (h6g E hE γ _ _ (h6e E hE (V z) (K z) (hI z hz).adm).1 fun X Y W _ hY hW => F3 l γ _ _ (hv z hz).1 (hv z hz).2 X Y W hY hW).2.2.2.2
/-- Change of the index type of the parameters. -/
theorem stH_iter_re {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (e : Fin k ≃ ι) (G : (ι → ℂ) → ℂ) :
    iteratedFDeriv ℂ k G 0 (fun i => Pi.single (e i) 1) = iteratedFDeriv ℂ k (fun z : Fin k → ℂ => G fun i => z (e.symm i)) 0 fun i => Pi.single i 1 := by
  let T : (Fin k → ℂ) ≃L[ℂ] (ι → ℂ) := ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : ι => ℂ) e
  have hT : ∀ z i, T z i = z (e.symm i) := fun z i => by
    obtain ⟨a, rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply]; exact Equiv.piCongrLeft_apply_apply (fun _ : ι => ℂ) e z a
  have h := T.iteratedFDerivWithin_comp_right (𝕜 := ℂ) G (s := Set.univ) uniqueDiffOn_univ (x := 0) (Set.mem_univ _) k
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  have e1 : (G ∘ T) = fun z : Fin k → ℂ => G fun i => z (e.symm i) := funext fun z => congrArg G (funext (hT z))
  rw [e1] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  congr 1; funext i; funext a
  change _ = T (Pi.single i 1) a
  rw [hT, Pi.single_apply, Pi.single_apply]; simp [Equiv.symm_apply_eq]
end Rg
