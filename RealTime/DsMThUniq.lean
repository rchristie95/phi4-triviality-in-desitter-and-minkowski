import RealTime.DsMThMix

/-!
# One temperature

* `strip_zero`: a bounded function in a strip that vanishes on the lower edge is zero.
* `Weyl.unique`: with mixing, the vacuum is a KMS state at only one temperature.

This general file has the same content as `RealTime/KmsUniq.lean`, in a namespace of its own, so that the two parts of the project do not depend on each other.
-/

open Set Filter Topology Complex
open scoped ComplexConjugate

namespace RealTime.DsM.Th

/-- **A bounded function on a strip that vanishes at the lower edge is zero.** -/
theorem strip_zero {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} (c : ContinuousOn f (strip β)) (d : DifferentiableOn ℂ f (strip' β)) (b : ∃ C : ℝ, ∀ z ∈ strip β, ‖f z‖ ≤ C)
    (h0 : ∀ s : ℝ, f s = 0) {z : ℂ} (hz : z ∈ strip β) : f z = 0 := by
  obtain ⟨C, hC⟩ := b
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hβ.le⟩)
  have small : ∀ z ∈ strip β, z.im < β → f z = 0 := fun z hz hlt => by
    have est : ∀ κ : ℝ, 0 ≤ κ → ‖f z‖ ≤ C * Real.exp (-(κ * (β - z.im))) := fun κ hκ => by
      have ne : ∀ w : ℂ, ‖cexp (I * κ * w)‖ = Real.exp (-(κ * w.im)) := fun w => by rw [norm_exp]; congr 1; simp
      have m := strip_max (f := fun w => f w * cexp (I * κ * w)) (C := C) (M := C * Real.exp (-(κ * β))) hβ (c.mul (by fun_prop)) (d.mul (by fun_prop)) (fun w hw => by
          rw [norm_mul, ne]
          have : Real.exp (-(κ * w.im)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hκ hw.1; linarith)
          calc ‖f w‖ * Real.exp (-(κ * w.im)) ≤ C * 1 := mul_le_mul (hC w hw) this (Real.exp_pos _).le C0
            _ = C := mul_one C) (fun s => by simp only [h0, zero_mul, norm_zero]; positivity) (fun s => by
          rw [norm_mul, ne]
          have : ((s : ℂ) + I * β).im = β := by simp
          rw [this]
          exact mul_le_mul_of_nonneg_right (hC _ ⟨by rw [this]; exact hβ.le, this.le⟩) (Real.exp_pos _).le) hz
      simp only [norm_mul, ne] at m
      have e : Real.exp (-(κ * β)) = Real.exp (-(κ * (β - z.im))) * Real.exp (-(κ * z.im)) := by rw [← Real.exp_add]; congr 1; ring
      rw [e, ← mul_assoc] at m
      exact le_of_mul_le_mul_right m (Real.exp_pos _)
    have t : Tendsto (fun κ : ℝ => C * Real.exp (-(κ * (β - z.im)))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (sub_pos.2 hlt))).const_mul C
    rw [mul_zero] at t
    exact norm_le_zero_iff.1 (ge_of_tendsto t (by filter_upwards [eventually_ge_atTop 0] with κ hκ using est κ hκ))
  have cl : EqOn f 0 (closure (strip' β)) := by
    refine EqOn.of_subset_closure (s := strip' β) (fun z hz => small z (strip'_sub β hz) hz.2) ?_ continuousOn_const subset_closure le_rfl
    rw [strip'_closure hβ]; exact c
  rw [strip'_closure hβ] at cl
  exact cl hz

/-- A function that is a KMS function at two temperatures and has a real limit at infinity is constant. -/
theorem two_temperatures {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h2 : β₁ < β₂) {F : ℝ → ℂ} {L : ℝ} (t : Tendsto F atTop (𝓝 L)) (t' : Tendsto F atBot (𝓝 L))
    (k1 : IsKMS β₁ F fun s => conj (F s)) (k2 : IsKMS β₂ F fun s => conj (F s)) (s : ℝ) : F s = L := by
  obtain ⟨f, c, d, ⟨C, hC⟩, e⟩ := k1
  obtain ⟨g, c', d', ⟨C', hC'⟩, e'⟩ := k2
  have b2 : 0 < β₂ := h1.trans h2
  have ss : strip β₁ ⊆ strip β₂ := fun z hz => ⟨hz.1, hz.2.trans h2.le⟩
  have ss' : strip' β₁ ⊆ strip' β₂ := fun z hz => ⟨hz.1, hz.2.trans h2⟩
  have fg : ∀ z ∈ strip β₁, g z = f z := fun z hz => sub_eq_zero.1 (strip_zero (f := fun z => g z - f z) h1 ((c'.mono ss).sub c) ((d'.mono ss').sub d)
    ⟨C' + C, fun z hz => (norm_sub_le _ _).trans (add_le_add (hC' z (ss hz)) (hC z hz))⟩ (fun s => by rw [(e' s).1, (e s).1, sub_self]) hz)
  have up : ∀ s : ℝ, g (s + I * β₁) = conj (F s) := fun s => by rw [fg _ ⟨by simpa using h1.le, by simp⟩, (e s).2]
  have Fc : Continuous F := by
    have : Continuous fun s : ℝ => g s := continuousOn_univ.1 (c'.comp (by fun_prop) fun s _ => ⟨by simp, by simpa using b2.le⟩)
    exact this.congr fun s => (e' s).1
  by_contra hne
  have p0 : 0 < ‖F s - L‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  -- the maximum of `|F - L|`
  have tn : Tendsto (fun s => ‖F s - L‖) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]
    have a := (tendsto_iff_norm_sub_tendsto_zero.1 t')
    have b := (tendsto_iff_norm_sub_tendsto_zero.1 t)
    exact a.sup b
  obtain ⟨s₀, hs₀⟩ := (by fun_prop : Continuous fun s => ‖F s - L‖).exists_forall_ge' s ((tn.eventually (gt_mem_nhds p0)).mono fun _ h => h.le)
  have cL : ∀ s, ‖conj (F s) - L‖ = ‖F s - L‖ := fun s => by
    rw [← Complex.norm_conj (F s - L), map_sub, conj_ofReal]
  have mx : ∀ z ∈ strip β₂, ‖g z - L‖ ≤ ‖F s₀ - L‖ := fun z hz => strip_max (f := fun z => g z - L) b2 (c'.sub continuousOn_const) (d'.sub_const _) (C := C' + ‖(L : ℂ)‖)
    (fun z hz => (norm_sub_le _ _).trans (by linarith [hC' z hz])) (fun s => by rw [(e' s).1]; exact hs₀ s) (fun s => by rw [(e' s).2, cL]; exact hs₀ s) hz
  have m0 : (s₀ : ℂ) + I * β₁ ∈ strip' β₂ := ⟨by simpa using h1, by simpa using h2⟩
  have eq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (f := fun z => g z - L) (strip'_conv β₂).isPreconnected (strip'_open β₂) (d'.sub_const _) m0 (fun z hz => by
    change ‖g z - L‖ ≤ ‖g (s₀ + I * β₁) - L‖
    rw [up, cL]; exact mx z (strip'_sub _ hz))
  have eqc : EqOn (fun z => g z - L) (Function.const ℂ (g (s₀ + I * β₁) - L)) (strip β₂) := by
    refine EqOn.of_subset_closure (s := strip' β₂) eq (c'.sub continuousOn_const) continuousOn_const (strip'_sub _) (strip'_closure b2).ge
  have cst : ∀ s : ℝ, F s - L = conj (F s₀) - L := fun s => by
    have := eqc (x := (s : ℂ)) ⟨by simp, by simpa using b2.le⟩
    simp only [Function.const_apply, (e' s).1, up] at this; exact this
  have lim : Tendsto (fun s => F s - L) atTop (𝓝 ((L : ℂ) - L)) := t.sub_const _
  have z : conj (F s₀) - (L : ℂ) = 0 := by
    have := tendsto_nhds_unique (lim.congr cst) tendsto_const_nhds
    rw [sub_self] at this; exact this.symm
  exact hne (sub_eq_zero.1 ((cst s).trans z))

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {T : Type*} [AddCommGroup T]
variable {w : T → K} {V : ℝ → K →L[ℂ] K} {e : K → H} {Γ : ℝ → H →L[ℂ] H} {Φ : T → H →L[ℂ] H} (F : Weyl w V e Γ Φ)
include F

/-- **The temperature is unique.** -/
theorem Weyl.unique (m : Mixing V) {f : T} (hf : w f ≠ 0) {𝔄 : Set (H →L[ℂ] H)} (fA : Φ f ∈ 𝔄) {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β') (h : ThermalState β 𝔄 Γ (e 0)) (h' : ThermalState β' 𝔄 Γ (e 0)) : β = β' := by
  have main : ∀ {β β' : ℝ}, 0 < β → β < β' → ThermalState β 𝔄 Γ (e 0) → ThermalState β' 𝔄 Γ (e 0) → False := fun {β β'} hβ lt h h' => by
    set c : ℝ := Real.exp (-‖w f‖ ^ 2 / 2) * Real.exp (-‖w f‖ ^ 2 / 2) with hc
    have c0 : (c : ℂ) ≠ 0 := by exact_mod_cast (by positivity : c ≠ 0)
    set G : ℝ → ℂ := fun s => c * Complex.exp (-inner ℂ (w f) (V s (w f))) with hG
    have I2 : ∀ x y : K, inner ℂ (Complex.I • -x) (Complex.I • y) = -inner ℂ x y := fun x y => by
      rw [inner_smul_left, inner_smul_right, inner_neg_left, Complex.conj_I]; linear_combination (inner ℂ x y) * Complex.I_sq
    have cc : Complex.exp (-(‖w f‖ : ℂ) ^ 2 / 2) = (Real.exp (-‖w f‖ ^ 2 / 2) : ℂ) := by push_cast; rfl
    have e1 : ∀ s, inner ℂ (e 0) (Φ f (Γ s (Φ f (Γ (-s) (e 0))))) = G s := fun s => by
      rw [(F.expr (Φ f) (Φ f) s).1, F.adjoint, F.vac, F.vac, map_smul, F.Γ_e, inner_smul_left, inner_smul_right, F.e_inner, F.w_neg, norm_neg, map_smul, I2, cc, conj_ofReal, hG]
      simp only [hc]; push_cast; ring
    have e2 : ∀ s, inner ℂ (e 0) (Γ s (Φ f (Γ (-s) (Φ f (e 0))))) = conj (G s) := fun s => by
      rw [(F.expr (Φ f) (Φ f) s).2, F.adjoint, F.vac, F.vac, map_smul, F.Γ_e, inner_smul_left, inner_smul_right, F.e_inner, F.w_neg, norm_neg, map_smul, map_neg,
        show inner ℂ (Complex.I • -V s (w f)) (Complex.I • w f) = -inner ℂ (V s (w f)) (w f) from I2 _ _, cc, conj_ofReal, hG]
      simp only [hc, map_mul, conj_ofReal, ← Complex.exp_conj, map_neg, inner_conj_symm]; push_cast; ring
    have lim : ∀ {𝓛 : Filter ℝ}, Tendsto (fun s => inner ℂ (w f) (V s (w f))) 𝓛 (𝓝 0) → Tendsto G 𝓛 (𝓝 (c : ℂ)) := fun {𝓛} t => by
      have := ((Complex.continuous_exp.tendsto _).comp t.neg).const_mul (c : ℂ)
      rw [neg_zero, Complex.exp_zero, mul_one] at this; exact this
    have k := two_temperatures hβ lt (lim (m _ _).1) (lim (m _ _).2) ((h _ fA _ fA).congr e1 e2) ((h' _ fA _ fA).congr e1 e2) 0
    simp only [hG] at k
    rw [F.V_grp.zero] at k
    have k2 : Complex.exp (-inner ℂ (w f) (w f)) = 1 := mul_left_cancel₀ c0 (by rw [mul_one]; exact k)
    have k3 : Real.exp (-‖w f‖ ^ 2) = 1 := by
      have := congrArg norm k2
      rw [norm_exp, norm_one, neg_re] at this
      have q := inner_self_eq_norm_sq (𝕜 := ℂ) (w f)
      rw [show (inner ℂ (w f) (w f)).re = ‖w f‖ ^ 2 from q] at this
      exact this
    have k4 := (Real.exp_eq_one_iff _).1 k3
    have k5 : ‖w f‖ ≠ 0 := norm_ne_zero_iff.2 hf
    have : 0 < ‖w f‖ ^ 2 := by positivity
    linarith
  rcases lt_trichotomy β β' with q | q | q
  · exact (main hβ q h h').elim
  · exact q
  · exact (main hβ' q h' h).elim

end

end RealTime.DsM.Th
