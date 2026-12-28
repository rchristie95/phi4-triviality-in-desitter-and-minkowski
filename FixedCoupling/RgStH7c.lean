import FixedCoupling.RgStH7b
/-!
# Package 8, file 7c: `SpecT_contr`, `SpecT_bdK`, `SpecT_dfK` from 8j, 7j and `SpecT_bdD`
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section calc1
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
theorem stH_ln {L : M → ℂ} {x : M} (h : DifferentiableAt ℂ L x) (v : M) : HasDerivAt (fun w : ℂ => L (x + w • v)) (fderiv ℂ L x v) 0 := by
  have h2 : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
theorem stH_lnR {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {L : M → A} (h : DifferentiableAt ℂ L 0) (v : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => L (((s - t : ℝ) : ℂ) • v)) (fderiv ℂ L 0 v) t := by
  have h2 : HasDerivAt (fun s : ℝ => ((s - t : ℝ) : ℂ) • v) v t := by
    have := (((hasDerivAt_id t).sub_const t).ofReal_comp).smul_const v
    simpa using this
  exact (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq t h2 (by simp)
theorem stH_ln2 {L : M → ℂ} (h : AnalyticAt ℂ L 0) (u v : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => deriv (fun w : ℂ => L (((s - t : ℝ) : ℂ) • u + w • v)) 0) (fderiv ℂ (fderiv ℂ L) 0 u v) t := by
  have h1 := stH_lnR h.fderiv.differentiableAt u t
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℂ L (((s - t : ℝ) : ℂ) • u) v) (fderiv ℂ (fderiv ℂ L) 0 u v) t :=
    ((ContinuousLinearMap.apply ℂ ℂ v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_of_eventuallyEq ?_
  have c : Filter.Tendsto (fun s : ℝ => ((s - t : ℝ) : ℂ) • u) (𝓝 t) (𝓝 0) := by
    have : Continuous fun s : ℝ => ((s - t : ℝ) : ℂ) • u := by fun_prop
    simpa using this.tendsto t
  filter_upwards [c.eventually h.eventually_analyticAt] with s hs
  exact (stH_ln hs.differentiableAt v).deriv
end calc1
section line
variable {L N j : ℕ} [NeZero L] {F : st_Pot L N → st_Act L N j → ℂ} {V : st_Pot L N} {K : st_Act L N j}
theorem stH_der01 {dV : Fin 0 → st_Pot L N} {dK : Fin 1 → st_Act L N j} (h : AnalyticAt ℂ (st_line F V K dV dK) 0) :
    st_der F V K dV dK = deriv (fun w : ℂ => F V (K + w • dK 0)) 0 := by
  have h1 : st_der F V K dV dK = fderiv ℂ (st_line F V K dV dK) 0 (Pi.single (.inr 0) 1) := iteratedFDeriv_one_apply _
  rw [h1, ← (stH_ln h.differentiableAt _).deriv]
  congr 1; funext w
  simp [st_line, zero_add]
theorem stH_der10 {dV : Fin 1 → st_Pot L N} {dK : Fin 0 → st_Act L N j} (h : AnalyticAt ℂ (st_line F V K dV dK) 0) :
    st_der F V K dV dK = deriv (fun w : ℂ => F (V + w • dV 0) K) 0 := by
  have h1 : st_der F V K dV dK = fderiv ℂ (st_line F V K dV dK) 0 (Pi.single (.inl 0) 1) := iteratedFDeriv_one_apply _
  rw [h1, ← (stH_ln h.differentiableAt _).deriv]
  congr 1; funext w
  simp [st_line, zero_add]
theorem stH_der00 {dV : Fin 0 → st_Pot L N} {dK : Fin 0 → st_Act L N j} : st_der F V K dV dK = F V K := by
  have h1 : st_der F V K dV dK = st_line F V K dV dK 0 := iteratedFDeriv_zero_apply _
  rw [h1]; simp [st_line]
theorem stH_der02 {dV : Fin 0 → st_Pot L N} {dK : Fin 2 → st_Act L N j} (h : AnalyticAt ℂ (st_line F V K dV dK) 0) (c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => deriv (fun w : ℂ => F V (K + ((s - t : ℝ) : ℂ) • ((c : ℂ) • dK 0) + w • dK 1)) 0) (c * st_der F V K dV dK) t := by
  have h1 : st_der F V K dV dK = fderiv ℂ (fderiv ℂ (st_line F V K dV dK)) 0 (Pi.single (.inr 0) 1) (Pi.single (.inr 1) 1) := iteratedFDeriv_two_apply _ _ _
  have h2 := stH_ln2 h ((c : ℂ) • Pi.single (.inr 0) 1) (Pi.single (.inr 1) 1) t
  rw [map_smul, smul_apply, ← h1] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  congr 1; funext w
  simp [-Complex.coe_smul, st_line, Fin.sum_univ_two, smul_smul, add_assoc]
/-- Along a joint segment. -/
theorem stH_der11 {dV : Fin 1 → st_Pot L N} {dK : Fin 1 → st_Act L N j} (h : AnalyticAt ℂ (st_line F V K dV dK) 0) (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => F (V + ((s - t : ℝ) : ℂ) • ((a : ℂ) • dV 0)) (K + ((s - t : ℝ) : ℂ) • ((b : ℂ) • dK 0)))
      (a * deriv (fun w : ℂ => F (V + w • dV 0) K) 0 + b * deriv (fun w : ℂ => F V (K + w • dK 0)) 0) t := by
  have h2 := stH_lnR h.differentiableAt ((a : ℂ) • Pi.single (.inl 0) 1 + (b : ℂ) • Pi.single (.inr 0) 1) t
  have e1 := (stH_ln h.differentiableAt (Pi.single (.inl 0) 1)).deriv
  have e2 := (stH_ln h.differentiableAt (Pi.single (.inr 0) 1)).deriv
  have f1 : (fun w : ℂ => st_line F V K dV dK (0 + w • Pi.single (.inl 0) 1)) = fun w : ℂ => F (V + w • dV 0) K := by funext w; simp [st_line, zero_add]
  have f2 : (fun w : ℂ => st_line F V K dV dK (0 + w • Pi.single (.inr 0) 1)) = fun w : ℂ => F V (K + w • dK 0) := by funext w; simp [st_line, zero_add]
  rw [f1] at e1; rw [f2] at e2
  rw [map_add, map_smul, map_smul, ← e1, ← e2] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp [-Complex.coe_smul, st_line, smul_smul]
end line
variable {E : st_Env}
theorem stH_DB_mono {B B' : ℝ} (hE : E.Ok) (h : B ≤ B') {V : E.Pot} (H : st_DB E.j E.g B E.Cp V) : st_DB E.j E.g B' E.Cp V := by
  have := hE.Cp1; have := hE.g0
  exact ⟨H.real, H.u, H.g_lo, H.g_hi, fun x => (H.ν x).trans (by gcongr), H.grad⟩
theorem stH_DB_conv {V V' : E.Pot} (H : st_DB E.j E.g E.B E.Cp V) (H' : st_DB E.j E.g E.B E.Cp V') {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    st_DB E.j E.g E.B E.Cp (V + (t : ℂ) • (V' - V)) := by
  have e : ∀ x S, (V + (t : ℂ) • (V' - V)) x S = ((1 - t : ℝ) : ℂ) * V x S + (t : ℂ) * V' x S := fun x S => by simp; ring
  have cv : ∀ {a b M : ℝ}, a ≤ M → b ≤ M → (1 - t) * a + t * b ≤ M := fun {a b M} ha hb => by nlinarith
  have nn : ∀ (c : ℂ) x S {M : ℝ}, ‖c * V x S‖ ≤ M → ‖c * V' x S‖ ≤ M → ‖c * (V + (t : ℂ) • (V' - V)) x S‖ ≤ M := fun c x S M h h' => by
    rw [e, show c * (((1 - t : ℝ) : ℂ) * V x S + (t : ℂ) * V' x S) = ((1 - t : ℝ) : ℂ) * (c * V x S) + (t : ℂ) * (c * V' x S) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul ((1 - t : ℝ) : ℂ), norm_mul (t : ℂ), Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith)]
    exact cv h h'
  have re : ∀ x, (4 * (V + (t : ℂ) • (V' - V)) x .four).re = (1 - t) * (4 * V x .four).re + t * (4 * V' x .four).re := fun x => by
    rw [e, show (4:ℂ) * (((1 - t : ℝ) : ℂ) * V x .four + (t : ℂ) * V' x .four) = ((1 - t : ℝ) : ℂ) * (4 * V x .four) + (t : ℂ) * (4 * V' x .four) by ring,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  refine ⟨fun x S => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => nn 2 x _ (H.ν x) (H'.ν x), fun x S a b c => ?_⟩
  · rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, H.real, H'.real]; simp
  · rw [e, H.u, H'.u]; simp
  · rw [re]; nlinarith [H.g_lo x, H'.g_lo x]
  · rw [re]; exact cv (H.g_hi x) (H'.g_hi x)
  · have h2 : ‖(1:ℂ) * V x S‖ ≤ E.Cp * E.g * ((E.L : ℝ) ^ E.j) ^ (sY_dif S : ℤ) / (E.L : ℝ) ^ (2 * E.j) := by rw [one_mul]; exact H.grad x S a b c
    have h3 : ‖(1:ℂ) * V' x S‖ ≤ E.Cp * E.g * ((E.L : ℝ) ^ E.j) ^ (sY_dif S : ℤ) / (E.L : ℝ) ^ (2 * E.j) := by rw [one_mul]; exact H'.grad x S a b c
    have := nn 1 x S h2 h3
    rwa [one_mul] at this
theorem stH_Dat_smul (hE : E.Ok) {γ : ℂ} {Vb : E.Pot} {Kb : E.Act} {V : E.Pot} {K : E.Act} (H : E.Dat γ Vb Kb V K) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    E.Dat γ Vb Kb V ((t : ℂ) • K) := by
  refine ⟨H.bg, H.V, stH_adm_smul _ H.adm, (stH_nK_smul hE.ρ0 _ H.adm).trans (le_trans ?_ H.bd)⟩
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h0]; exact ENNReal.ofReal_le_one.2 h1
theorem stH_nK_scale (hE : E.Ok) {K : E.Act} (hK : st_Adm K) {l : ℝ} (hl : 0 < l) (h : st_nK E.q 1 E.g K ≤ ENNReal.ofReal l) : st_nK E.q 1 E.g (((l⁻¹ : ℝ) : ℂ) • K) ≤ 1 := by
  refine (stH_nK_smul hE.ρ0 _ hK).trans ((mul_le_mul_right h _).trans ?_)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one]
theorem stH_unscale {A : Type*} [AddCommGroup A] [Module ℂ A] {l : ℝ} (hl : l ≠ 0) (K : A) : (l : ℂ) • (((l⁻¹ : ℝ) : ℂ) • K) = K := by
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hl, Complex.ofReal_one, one_smul]

/-- Change of a derivative in direction `d` along the segment from `0` to `K = l d₀`. -/
theorem stH_seg02 (hE : E.Ok) (G : E.Pot → E.Act → E.Actp) (V : E.Pot) (d₀ d : E.Act) {l M : ℝ} (hl : 0 ≤ l) (hM : 0 ≤ M)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, (∀ X, Conn E.Gp X → ∀ φ, AnalyticAt ℂ (st_line (fun V K => G V K X φ) V ((t : ℂ) • ((l : ℂ) • d₀)) (fun _ : Fin 0 => 0) ![d₀, d]) 0) ∧
      st_Adm (fun X φ => st_der (fun V K => G V K X φ) V ((t : ℂ) • ((l : ℂ) • d₀)) (fun _ : Fin 0 => 0) ![d₀, d]) ∧
      st_nK E.q 1 E.gp (fun X φ => st_der (fun V K => G V K X φ) V ((t : ℂ) • ((l : ℂ) • d₀)) (fun _ : Fin 0 => 0) ![d₀, d]) ≤ ENNReal.ofReal M) :
    st_nK E.q 1 E.gp ((fun X φ => deriv (fun w : ℂ => G V ((l : ℂ) • d₀ + w • d) X φ) 0) - fun X φ => deriv (fun w : ℂ => G V (0 + w • d) X φ) 0) ≤ ENNReal.ofReal (l * M) := by
  have hρ := hE.ρ0
  have key := stH_seg_nK hρ (stH_gp hE) (a := 1) (F := fun (t : ℝ) X φ => deriv (fun w : ℂ => G V ((t : ℂ) • ((l : ℂ) • d₀) + w • d) X φ) 0)
    (F' := fun t X φ => (l : ℂ) * st_der (fun V K => G V K X φ) V ((t : ℂ) • ((l : ℂ) • d₀)) (fun _ : Fin 0 => 0) ![d₀, d]) (mul_nonneg hl hM)
    (fun X hX φ t ht => ?_) (fun X hX t ht => contDiff_const.mul ((h t ht).2.1.smooth X hX)) fun t ht => ?_
  · simpa using key
  · refine (stH_der02 ((h t ht).1 X hX φ) l t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    congr 1; funext w
    congr 2
    rw [show (![d₀, d] 0 : E.Act) = d₀ from rfl, ← add_smul, ← Complex.ofReal_add, add_sub_cancel]
  · refine (stH_nK_smul hρ (l : ℂ) (h t ht).2.1).trans ((mul_le_mul_right (h t ht).2.2 _).trans ?_)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hl, ← ENNReal.ofReal_mul hl]
/-- Change of the value along a segment of inputs. -/
theorem stH_seg11 (hE : E.Ok) (G : E.Pot → E.Act → E.Actp) (V : E.Pot) (K : E.Act) (dV : E.Pot) (dK : E.Act) {a b M M' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, (∀ X, Conn E.Gp X → ∀ φ, AnalyticAt ℂ (st_line (fun V K => G V K X φ) (V + (t : ℂ) • ((a : ℂ) • dV)) (K + (t : ℂ) • ((b : ℂ) • dK)) (fun _ : Fin 1 => dV) fun _ : Fin 1 => dK) 0) ∧
      (st_Adm (fun X φ => deriv (fun w : ℂ => G (V + (t : ℂ) • ((a : ℂ) • dV) + w • dV) (K + (t : ℂ) • ((b : ℂ) • dK)) X φ) 0) ∧
      st_nK E.q 1 E.gp (fun X φ => deriv (fun w : ℂ => G (V + (t : ℂ) • ((a : ℂ) • dV) + w • dV) (K + (t : ℂ) • ((b : ℂ) • dK)) X φ) 0) ≤ ENNReal.ofReal M) ∧
      st_Adm (fun X φ => deriv (fun w : ℂ => G (V + (t : ℂ) • ((a : ℂ) • dV)) (K + (t : ℂ) • ((b : ℂ) • dK) + w • dK) X φ) 0) ∧
      st_nK E.q 1 E.gp (fun X φ => deriv (fun w : ℂ => G (V + (t : ℂ) • ((a : ℂ) • dV)) (K + (t : ℂ) • ((b : ℂ) • dK) + w • dK) X φ) 0) ≤ ENNReal.ofReal M') :
    st_nK E.q 1 E.gp (G (V + (a : ℂ) • dV) (K + (b : ℂ) • dK) - G V K) ≤ ENNReal.ofReal (a * M + b * M') := by
  have hρ := hE.ρ0
  have key := stH_seg_nK hρ (stH_gp hE) (a := 1) (F := fun (t : ℝ) => G (V + (t : ℂ) • ((a : ℂ) • dV)) (K + (t : ℂ) • ((b : ℂ) • dK)))
    (F' := fun t => (a : ℂ) • (fun X φ => deriv (fun w : ℂ => G (V + (t : ℂ) • ((a : ℂ) • dV) + w • dV) (K + (t : ℂ) • ((b : ℂ) • dK)) X φ) 0) +
      (b : ℂ) • (fun X φ => deriv (fun w : ℂ => G (V + (t : ℂ) • ((a : ℂ) • dV)) (K + (t : ℂ) • ((b : ℂ) • dK) + w • dK) X φ) 0)) (add_nonneg (mul_nonneg ha hM) (mul_nonneg hb hM'))
    (fun X hX φ t ht => ?_) (fun X hX t ht => (stH_adm_add (stH_adm_smul _ (h t ht).2.1.1) (stH_adm_smul _ (h t ht).2.2.1)).smooth X hX) fun t ht => ?_
  · simpa using key
  · refine (stH_der11 ((h t ht).1 X hX φ) a b t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    have e1 : ∀ {A : Type} [AddCommGroup A] [Module ℂ A] (u v : A), u + (t : ℂ) • v + ((s - t : ℝ) : ℂ) • v = u + (s : ℂ) • v := fun u v => by
      rw [add_assoc, ← add_smul, ← Complex.ofReal_add, add_sub_cancel]
    dsimp only
    rw [e1, e1]
  · obtain ⟨-, ⟨u, u'⟩, v, v'⟩ := h t ht
    refine (stH_nK_add hρ (stH_adm_smul _ u) (stH_adm_smul _ v)).trans ((add_le_add ((stH_nK_smul hρ _ u).trans (mul_le_mul_right u' _)) ((stH_nK_smul hρ _ v).trans (mul_le_mul_right v' _))).trans ?_)
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha hM) (mul_nonneg hb hM')]
end Rg
