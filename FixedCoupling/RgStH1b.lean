import FixedCoupling.RgStH1
/-!
# Package 8, file 1b: the norm of activities as a family of bounds; Cauchy for activities (8m); integration along a segment (8k)
* `stH_nK_le`, `stH_nK_ge`: `‖K‖ ≤ M` against the bounds at `ℓ` and `𝔥` for each polymer and field.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
set_option linter.unusedSectionVars false
section
variable {L N j : ℕ} [NeZero L] {q : st_Prm}
theorem stH_A_pos (hρ : 0 < q.ρ) (a : ℝ) (X : Finset (st_Blk L N j)) : 0 < st_A q a X := by
  unfold st_A wt; positivity
theorem stH_RG_pos (X : Finset (st_Blk L N j)) (φ) : 0 < st_RG q X φ := by unfold st_RG norm_G; positivity
theorem stH_RcG_pos (g γ : ℝ) (X : Finset (st_Blk L N j)) (φ) : 0 < st_RcG q g γ X φ := by
  unfold st_RcG norm_cG norm_H norm_Gt; positivity
theorem stH_semi_cont (p : Seminorm ℝ (st_Fld L N)) : Continuous p := (p.convexOn.locallyLipschitz).continuous
theorem stH_RG_cont (X : Finset (st_Blk L N j)) : Continuous (st_RG q X) := by
  unfold st_RG norm_G
  exact Real.continuous_exp.comp (continuous_finsetSum _ fun b _ => (stH_semi_cont _).pow 2)
theorem stH_RcG_cont (g γ : ℝ) (X : Finset (st_Blk L N j)) : Continuous (st_RcG q g γ X) := by
  unfold st_RcG norm_cG norm_H norm_Gt norm_avg
  refine Continuous.mul (Continuous.rpow_const (by fun_prop) fun φ => Or.inl (Real.exp_pos _).ne')
    (Continuous.rpow_const ?_ fun φ => Or.inl (Real.exp_pos _).ne')
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun b _ => (stH_semi_cont _).pow 2))

theorem stH_nl_T (hρ : 0 < q.ρ) (a : ℝ) (K : st_Act L N j) {X} (hX : Conn (st_G L N j) X) (φ) :
    norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) φ ≤ st_nl q a K * ENNReal.ofReal (st_A q a X * st_RG q X φ) := by
  have h0 : ENNReal.ofReal (st_A q a X * st_RG q X φ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos (stH_A_pos hρ a X) (stH_RG_pos X φ))).ne'
  rw [← ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top]
  exact le_iSup_of_le X (le_iSup_of_le hX (le_iSup_of_le φ le_rfl))
theorem stH_nh_T (hρ : 0 < q.ρ) (a g : ℝ) (K : st_Act L N j) {X} (hX : Conn (st_G L N j) X) (φ) :
    norm_T (st_Ph q N j (st_h q.k₀ L j g)) (K X) φ ≤ st_nh q a g K * ENNReal.ofReal (st_A q a X * st_RcG q g 1 X φ) := by
  have h0 : ENNReal.ofReal (st_A q a X * st_RcG q g 1 X φ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos (stH_A_pos hρ a X) (stH_RcG_pos g 1 X φ))).ne'
  rw [← ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top]
  exact le_iSup_of_le X (le_iSup_of_le hX (le_iSup_of_le φ le_rfl))
theorem stH_nl_le (hρ : 0 < q.ρ) (a : ℝ) (K : st_Act L N j) (M : ℝ≥0∞)
    (h : ∀ X, Conn (st_G L N j) X → ∀ φ, norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) φ ≤ M * ENNReal.ofReal (st_A q a X * st_RG q X φ)) :
    st_nl q a K ≤ M := iSup_le fun X => iSup_le fun hX => iSup_le fun φ => by
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (mul_pos (stH_A_pos hρ a X) (stH_RG_pos X φ))).ne' ENNReal.ofReal_ne_top]
  exact h X hX φ
theorem stH_nh_le (hρ : 0 < q.ρ) (a g : ℝ) (K : st_Act L N j) (M : ℝ≥0∞)
    (h : ∀ X, Conn (st_G L N j) X → ∀ φ, norm_T (st_Ph q N j (st_h q.k₀ L j g)) (K X) φ ≤ M * ENNReal.ofReal (st_A q a X * st_RcG q g 1 X φ)) :
    st_nh q a g K ≤ M := iSup_le fun X => iSup_le fun hX => iSup_le fun φ => by
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (mul_pos (stH_A_pos hρ a X) (stH_RcG_pos g 1 X φ))).ne' ENNReal.ofReal_ne_top]
  exact h X hX φ
/-- From bounds to the norm. -/
theorem stH_nK_le (hρ : 0 < q.ρ) {a g : ℝ} (hg : 0 < g) {K : st_Act L N j} {M₁ M₂ : ℝ} (h₁ : 0 ≤ M₁) (h₂ : 0 ≤ M₂)
    (hl : ∀ X, Conn (st_G L N j) X → ∀ φ, norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) φ ≤ ENNReal.ofReal (M₁ * (st_A q a X * st_RG q X φ)))
    (hh : ∀ X, Conn (st_G L N j) X → ∀ φ, norm_T (st_Ph q N j (st_h q.k₀ L j g)) (K X) φ ≤
      ENNReal.ofReal (g ^ (-(9 / 4) : ℝ) * M₂ * (st_A q a X * st_RcG q g 1 X φ))) : st_nK q a g K ≤ ENNReal.ofReal (M₁ + M₂) := by
  rw [ENNReal.ofReal_add h₁ h₂]
  refine add_le_add (stH_nl_le hρ a K _ fun X hX φ => ?_) ?_
  · rw [← ENNReal.ofReal_mul h₁]; exact hl X hX φ
  · refine (mul_le_mul_right (stH_nh_le hρ a g K (ENNReal.ofReal (g ^ (-(9 / 4) : ℝ) * M₂)) fun X hX φ => ?_) _).trans ?_
    · rw [← ENNReal.ofReal_mul (by positivity)]; exact hh X hX φ
    · rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_add hg]; norm_num
/-- From the norm to bounds. -/
theorem stH_nK_ge (hρ : 0 < q.ρ) {a g : ℝ} (hg : 0 < g) {K : st_Act L N j} {M : ℝ} (h₁ : 0 ≤ M) (h : st_nK q a g K ≤ ENNReal.ofReal M)
    {X} (hX : Conn (st_G L N j) X) (φ) :
    norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) φ ≤ ENNReal.ofReal (M * (st_A q a X * st_RG q X φ)) ∧
    norm_T (st_Ph q N j (st_h q.k₀ L j g)) (K X) φ ≤ ENNReal.ofReal (g ^ (-(9 / 4) : ℝ) * M * (st_A q a X * st_RcG q g 1 X φ)) := by
  constructor
  · rw [ENNReal.ofReal_mul h₁]
    exact (stH_nl_T hρ a K hX φ).trans (mul_le_mul_left (le_self_add.trans h) _)
  · rw [ENNReal.ofReal_mul (by positivity)]
    refine (stH_nh_T hρ a g K hX φ).trans (mul_le_mul_left ?_ _)
    have h1 : ENNReal.ofReal (g ^ (9 / 4 : ℝ)) * st_nh q a g K ≤ ENNReal.ofReal M := le_add_self.trans h
    have h2 : ENNReal.ofReal (g ^ (-(9 / 4) : ℝ)) * ENNReal.ofReal (g ^ (9 / 4 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hg]; norm_num
    calc st_nh q a g K = ENNReal.ofReal (g ^ (-(9 / 4) : ℝ)) * (ENNReal.ofReal (g ^ (9 / 4 : ℝ)) * st_nh q a g K) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ _ := by rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul_right h1 _
end

theorem stH_gp {E : st_Env} (hE : E.Ok) : 0 < E.gp := by have := hE.gp0; have := hE.g0; linarith

/-- Activities under mixed derivatives. -/
theorem stH_der_adm {L N j : ℕ} [NeZero L] {n : ℕ} {U : Set (Fin n → ℂ)} (hU : U ∈ 𝓝 0) {F : (Fin n → ℂ) → st_Act L N j} (h : ∀ z ∈ U, st_Adm (F z))
    (hs : ∀ X, Conn (st_G L N j) X → ContDiff ℝ ∞ (fun φ => iteratedFDeriv ℂ n (fun z => F z X φ) 0 fun i => Pi.single i 1)) :
    st_Adm (fun X φ => iteratedFDeriv ℂ n (fun z => F z X φ) 0 fun i => Pi.single i 1) := by
  refine ⟨hs, fun X hX φ => ?_, fun X hX φ ψ hY => ?_⟩
  · have : (fun z => F z X (-φ)) =ᶠ[𝓝 0] fun z => F z X φ := Filter.eventually_of_mem hU fun z hz => (h z hz).even X hX φ
    simp only [(this.iteratedFDeriv ℂ n).eq_of_nhds]
  · have : (fun z => F z X φ) =ᶠ[𝓝 0] fun z => F z X ψ := Filter.eventually_of_mem hU fun z hz => (h z hz).dep X hX φ ψ hY
    simp only [(this.iteratedFDeriv ℂ n).eq_of_nhds]

theorem stH_poly_nhds {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) : {z : Fin n → ℂ | ∀ i, ‖z i‖ < r i} ∈ 𝓝 0 := by
  refine IsOpen.mem_nhds ?_ fun i => by simpa using hr i
  rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- 8m. -/
theorem st_8m : Spec8m := by
  intro E hE n r F M hM hr h ha
  have hρ := hE.ρ0
  have hgp := stH_gp hE
  have hP : 0 ≤ ∏ i, (r i)⁻¹ := prod_nonneg fun i _ => (inv_pos.2 (hr i)).le
  have c1 : ∀ X, Conn E.Gp X → _ := fun X hX => stH_cauchy (st_Ph E.q E.N (E.j + 1) (mom_l E.q.l₀ E.L (E.j + 1))) n r (fun z => F z X)
    (fun φ => M * (st_A E.q 1 X * st_RG E.q X φ)) hr (continuous_const.mul (continuous_const.mul (stH_RG_cont X)))
    (fun z hz => ⟨(h z hz).1.smooth X hX, fun φ => (stH_nK_ge hρ hgp hM (h z hz).2 hX φ).1⟩) (ha X hX)
  have c2 : ∀ X, Conn E.Gp X → _ := fun X hX => stH_cauchy (st_Ph E.q E.N (E.j + 1) (st_h E.q.k₀ E.L (E.j + 1) E.gp)) n r (fun z => F z X)
    (fun φ => E.gp ^ (-(9 / 4) : ℝ) * M * (st_A E.q 1 X * st_RcG E.q E.gp 1 X φ)) hr (continuous_const.mul (continuous_const.mul (stH_RcG_cont _ _ X)))
    (fun z hz => ⟨(h z hz).1.smooth X hX, fun φ => (stH_nK_ge hρ hgp hM (h z hz).2 hX φ).2⟩) (ha X hX)
  refine ⟨stH_der_adm (stH_poly_nhds hr) (fun z hz => (h z hz).1) fun X hX => (c1 X hX).1, ?_⟩
  refine (stH_nK_le hρ hgp (mul_nonneg hM hP) (mul_nonneg hM hP) (fun X hX φ => ((c1 X hX).2 φ).trans_eq (congrArg _ (by ring)))
    fun X hX φ => ((c2 X hX).2 φ).trans_eq (congrArg _ (by ring))).trans_eq (congrArg _ (by ring))

/-- The Taylor norm of an increment. -/
theorem stH_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : Seminorm ℝ E) {F F' : ℝ → E → ℂ} {R : E → ℝ}
    (hR : Continuous R) (hd : ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => F t φ) (F' t φ) t)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ ∞ (F' t)) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ, norm_T p (F' t) φ ≤ ENNReal.ofReal (R φ)) (φ : E) :
    norm_T p (F 1 - F 0) φ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, norm_T p (F' t) φ := by
  classical
  let H : E → ℝ → ℂ := fun x t => if t ∈ Set.Icc (0 : ℝ) 1 then F' t x else 0
  have eH : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun x => H x t) = F' t := fun t ht => funext fun x => ite_eq_left ht
  have hH : ∀ x, H x = (Set.Icc (0 : ℝ) 1).indicator (deriv fun t => F t x) := fun x => funext fun t => by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp only [H, ht, ite_true, Set.indicator_of_mem]; exact (hd x t ht).deriv.symm
    · simp only [H, ht, ite_false, Set.indicator_of_notMem, not_false_eq_true]
  have hm : ∀ x, StronglyMeasurable (H x) := fun x => by
    rw [hH]; exact (stronglyMeasurable_deriv _).indicator measurableSet_Icc
  have hbd : ∀ t x, norm_T p (fun x => H x t) x ≤ ENNReal.ofReal (R x) := fun t x => by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [eH t ht]; exact hb t ht x
    · simp only [H, ht, ite_false, norm_T_const]; simp
  have hS : ∀ t, ContDiff ℝ ∞ fun x => H x t := fun t => by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [eH t ht]; exact hs t ht
    · simp only [H, ht, ite_false]; exact contDiff_const
  have e : F 1 - F 0 = fun x => ∫ t in Set.Ioc (0 : ℝ) 1, H x t := by
    funext x
    have hi : IntervalIntegrable (fun t => H x t) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const (max (R x) 0)).mono' (hm x).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      have := (norm_enorm_le_T p (fun x => H x t) x).trans (hbd t x)
      rw [← ofReal_norm] at this
      exact ((ENNReal.ofReal_le_ofReal_iff').1 this).elim (fun h => h.trans (le_max_left _ _)) fun h => h.trans (le_max_right _ _)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F t x) (f' := fun t => H x t) (a := 0) (b := 1) (fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h1 : H x t = F' t x := ite_eq_left ht
      rw [h1]; exact hd x t ht) hi
    rw [Pi.sub_apply, ← this, intervalIntegral.integral_of_le zero_le_one]
  rw [e]
  refine ((stH_int (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) p (fun x => (hm x).aestronglyMeasurable) hS hR hbd).2 φ).trans_eq ?_
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  change norm_T p (fun x => H x t) φ = _
  rw [eH t ⟨ht.1.le, ht.2⟩]

/-- 8k, for any scale. -/
theorem stH_seg_nK {L N j : ℕ} [NeZero L] {q : st_Prm} (hρ : 0 < q.ρ) {a g : ℝ} (hg : 0 < g) {F F' : ℝ → st_Act L N j} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ X, Conn (st_G L N j) X → ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => F t X φ) (F' t X φ) t)
    (hs : ∀ X, Conn (st_G L N j) X → ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ ∞ (F' t X))
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, st_nK q a g (F' t) ≤ ENNReal.ofReal M) : st_nK q a g (F 1 - F 0) ≤ ENNReal.ofReal M := by
  have h1 : st_nl q a (F 1 - F 0) ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, st_nl q a (F' t) := by
    refine stH_nl_le hρ a _ _ fun X hX φ => ?_
    refine (stH_seg _ (F := fun t => F t X) (F' := fun t => F' t X) (continuous_const.mul (continuous_const.mul (stH_RG_cont X))) (hd X hX) (hs X hX)
      (fun t ht φ => (stH_nK_ge hρ hg hM (hb t ht) hX φ).1) φ).trans ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun t => stH_nl_T hρ a _ hX φ
  have h2 : st_nh q a g (F 1 - F 0) ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, st_nh q a g (F' t) := by
    refine stH_nh_le hρ a g _ _ fun X hX φ => ?_
    refine (stH_seg _ (F := fun t => F t X) (F' := fun t => F' t X) (continuous_const.mul (continuous_const.mul (stH_RcG_cont _ _ X))) (hd X hX) (hs X hX)
      (fun t ht φ => (stH_nK_ge hρ hg hM (hb t ht) hX φ).2) φ).trans ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun t => stH_nh_T hρ a g _ hX φ
  calc st_nK q a g (F 1 - F 0) ≤ (∫⁻ t in Set.Ioc (0 : ℝ) 1, st_nl q a (F' t)) + ENNReal.ofReal (g ^ (9 / 4 : ℝ)) * ∫⁻ t in Set.Ioc (0 : ℝ) 1, st_nh q a g (F' t) :=
        add_le_add h1 (mul_le_mul_right h2 _)
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, st_nK q a g (F' t) := (add_le_add_right (lintegral_const_mul_le _ _) _).trans (le_lintegral_add _ _)
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal M := setLIntegral_mono measurable_const fun t ht => hb t ⟨ht.1.le, ht.2⟩
    _ = _ := by simp
/-- 8k. -/
theorem st_8k : Spec8k := fun _ hE _ _ _ hM hd hs hb => stH_seg_nK hE.ρ0 (stH_gp hE) hM hd hs fun t ht => (hb t ht).2
end Rg
