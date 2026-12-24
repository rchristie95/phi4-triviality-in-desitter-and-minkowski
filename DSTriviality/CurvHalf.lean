module

public import DSTriviality.CurvCont
public import DSTriviality.CurvEnergy
public import DSTriviality.BridgeAdS3

/-!
# Anti-de Sitter space: the link with the half-space

The limits (a) and (b) of `AdsConf` in the half-space continue to free fields on anti-de Sitter space (`adS_free`).
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix ENNReal

namespace DSTriviality.Mink

open FlatTriviality

/-! ### The spaces of the two parts -/

section parts

variable {N : ℝ}

/-- The part on which `U(-1)` is multiplication by `σ`. -/
noncomputable def Kp (N σ : ℝ) : Submodule ℂ OneP := LinearMap.ker ((US N .adS (-1) - (σ : ℂ) • ContinuousLinearMap.id ℂ OneP : OneP →L[ℂ] OneP) : OneP →ₗ[ℂ] OneP)

lemma mem_Kp {σ : ℝ} {φ : OneP} : φ ∈ Kp N σ ↔ US N .adS (-1) φ = (σ : ℂ) • φ := by
  unfold Kp; rw [LinearMap.mem_ker]; exact sub_eq_zero

instance (σ : ℝ) : CompleteSpace (Kp N σ) := (ContinuousLinearMap.isClosed_ker (US N .adS (-1) - (σ : ℂ) • ContinuousLinearMap.id ℂ OneP : OneP →L[ℂ] OneP)).completeSpace_coe

/-- `√2` times the projection. -/
noncomputable def Jr (N σ : ℝ) : OneP →L[ℂ] OneP := (((√2)⁻¹ : ℝ) : ℂ) • (ContinuousLinearMap.id ℂ OneP + (σ : ℂ) • US N .adS (-1))

lemma Jr_app (σ : ℝ) (φ : OneP) : Jr N σ φ = (((√2)⁻¹ : ℝ) : ℂ) • (φ + (σ : ℂ) • US N .adS (-1) φ) := rfl

lemma Jr_mem (hN : 0 < N) {σ : ℝ} (s : σ * σ = 1) (φ : OneP) : Jr N σ φ ∈ Kp N σ := by
  have s' : (σ : ℂ) * σ = 1 := by exact_mod_cast s
  rw [mem_Kp, Jr_app, map_smul, map_add, map_smul, neg_sq hN, smul_comm (σ : ℂ) (((√2)⁻¹ : ℝ) : ℂ), smul_add (σ : ℂ), smul_smul (σ : ℂ) (σ : ℂ), s', one_smul, add_comm]

/-- `√2` times the projection, as a map to the subspace. -/
noncomputable def Jp (hN : 0 < N) {σ : ℝ} (s : σ * σ = 1) : OneP →L[ℂ] Kp N σ := (Jr N σ).codRestrict _ (Jr_mem hN s)

/-- The isometries on the subspace. -/
noncomputable def Up (hN : 0 < N) (σ : ℝ) (Λ : Matrix (Fin 5) (Fin 5) ℝ) : Kp N σ →L[ℂ] Kp N σ := open Classical in
  if l : Isom .adS Λ then ((US N .adS Λ).comp (Kp N σ).subtypeL).codRestrict _ (fun φ => by
    have h := mem_Kp.1 φ.2
    change US N .adS Λ φ.1 ∈ _
    rw [mem_Kp, neg_comm' hN l, h, map_smul]) else 0

lemma quot_part (hN : 0 < N) {σ : ℝ} (s : σ * σ = 1) : Quot N σ .adS (Jp hN s) (Up hN σ) where
  surj φ := by
    have h := mem_Kp.1 φ.2
    have s' : (σ : ℂ) * σ = 1 := by exact_mod_cast s
    refine ⟨(((√2)⁻¹ : ℝ) : ℂ) • φ.1, Subtype.ext ?_⟩
    change Jr N σ _ = _
    have t : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; norm_num
    rw [map_smul, Jr_app, h, smul_smul, smul_smul, t, s', one_smul, ← two_smul ℂ, smul_smul]; norm_num
  ip φ ψ := by
    change inner ℂ (Jr N σ φ) (Jr N σ ψ) = _
    have s' : (σ : ℂ) * σ = 1 := by exact_mod_cast s
    have t : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; norm_num
    rw [Jr_app, Jr_app, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, t]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, neg_symm hN, neg_sq hN]
    linear_combination (1 / 2 * inner ℂ φ ψ) * s'
  act Λ l φ := by
    refine Subtype.ext ?_
    unfold Up
    rw [dite_eq_left l]
    change US N .adS Λ (Jr N σ φ) = Jr N σ (US N .adS Λ φ)
    rw [Jr_app, Jr_app, map_smul, map_add, map_smul, neg_comm' hN l]

end parts

/-! ### The half-space -/

section half

variable (g : ℝ → ℝ)

instance : TopologicalSpace (halfE g).Y := inferInstanceAs (TopologicalSpace (Fin 4 → ℝ))
instance : BorelSpace (halfE g).Y := inferInstanceAs (BorelSpace (Fin 4 → ℝ))
instance : SecondCountableTopology (halfE g).Y := inferInstanceAs (SecondCountableTopology (Fin 4 → ℝ))
instance : LocallyCompactSpace (halfE g).Y := inferInstanceAs (LocallyCompactSpace (Fin 4 → ℝ))
instance : T2Space (halfE g).Y := inferInstanceAs (T2Space (Fin 4 → ℝ))
instance : SFinite (halfE g).ν := inferInstanceAs (SFinite ((volume : Measure (Fin 4 → ℝ)).withDensity fun x => ENNReal.ofReal (x 3 ^ 4)⁻¹))

/-- The points at positive time. -/
def quart : Set (Fin 4 → ℝ) := {x | 0 < x 0 ∧ 0 < x 3}

lemma quart_open : IsOpen quart := (isOpen_lt continuous_const (continuous_apply 0)).and (isOpen_lt continuous_const (continuous_apply 3))

/-- The complex point. -/
noncomputable def hp (x : Fin 4 → ℝ) : Fin 5 → ℂ := ![Complex.I * (x 0 / x 3 : ℝ), (x 1 / x 3 : ℝ), (x 2 / x 3 : ℝ), ((1 - ∑ i, x i ^ 2) / (2 * x 3) : ℝ), ((1 + ∑ i, x i ^ 2) / (2 * x 3) : ℝ)]

lemma hp_tube {x : Fin 4 → ℝ} (h : x ∈ quart) : Tube .adS (hp x) := by
  obtain ⟨h0, h3⟩ := h
  have h3' : (x 3 : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [formC, hp, Matrix.cons_val, Space.sgn, Fin.sum_univ_four]
    push_cast; field_simp; ring_nf; simp only [Complex.I_sq]; ring
  · have := div_pos h0 h3
    have e : form .adS (fun i => (hp x i).im) (fun i => (hp x i).im) = -(x 0 / x 3) ^ 2 := by
      simp only [form, hp, Matrix.cons_val, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
    rw [e]; have := pow_pos this 2; linarith
  · change 0 < (hp x 0 * conj (hp x 4)).im
    have e : (hp x 0 * conj (hp x 4)).im = (x 0 / x 3) * ((1 + ∑ i, x i ^ 2) / (2 * x 3)) := by
      simp only [hp, Matrix.cons_val, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
    rw [e]; positivity

lemma hp_cont : ContinuousOn hp quart := by
  have c : ∀ i, Continuous fun x : Fin 4 → ℝ => x i := fun i => continuous_apply i
  have s : Continuous fun x : Fin 4 → ℝ => ∑ i, x i ^ 2 := by fun_prop
  have n : ∀ x ∈ quart, x 3 ≠ 0 := fun x h => h.2.ne'
  have n2 : ∀ x ∈ quart, 2 * x 3 ≠ 0 := fun x h => mul_ne_zero two_ne_zero h.2.ne'
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ((c 0).continuousOn.div₀ (c 3).continuousOn n))
  · exact Complex.continuous_ofReal.comp_continuousOn ((c 1).continuousOn.div₀ (c 3).continuousOn n)
  · exact Complex.continuous_ofReal.comp_continuousOn ((c 2).continuousOn.div₀ (c 3).continuousOn n)
  · exact Complex.continuous_ofReal.comp_continuousOn ((continuous_const.sub s).continuousOn.div₀ (continuous_const.mul (c 3)).continuousOn n2)
  · exact Complex.continuous_ofReal.comp_continuousOn ((continuous_const.add s).continuousOn.div₀ (continuous_const.mul (c 3)).continuousOn n2)

lemma hp_orth {N : ℝ} (hN : 0 < N) {ψ : OneP} (h : ∀ x ∈ quart, inner ℂ ψ (kc N .adS (hp x)) = 0) : ψ = 0 := by
  refine half_orth fun x x0 x3 => ?_
  have k := h x ⟨x0, x3⟩
  have x3' : (x 3 : ℂ) ≠ 0 := by exact_mod_cast x3.ne'
  have L : lc .adS (hp x) = (x 3 : ℂ)⁻¹ := by
    simp only [lc, hp, Matrix.cons_val]; push_cast; field_simp; ring
  have c : ch .adS (hp x) = ![Complex.I * x 0, (x 1 : ℂ), x 2, x 3] := by
    funext i
    fin_cases i <;> simp only [ch, div_eq_mul_inv, L, inv_inv] <;> simp [hp] <;> field_simp
  rw [kc, c, inner_smul_right, L, inv_inv] at k
  exact (mul_eq_zero.1 k).resolve_left (mul_ne_zero (by exact_mod_cast (cn_pos hN).ne') x3')

/-- The reflection of time. -/
def tr (x : Fin 4 → ℝ) : Fin 4 → ℝ := Function.update x 0 (-x 0)

lemma tr_app (x : Fin 4 → ℝ) (i : Fin 4) : tr x i = if i = 0 then -x 0 else x i := by
  unfold tr; by_cases h : i = 0
  · subst h; simp
  · simp [h]

lemma tr_tr (x : Fin 4 → ℝ) : tr (tr x) = x := by
  ext i; rw [tr_app]
  split_ifs with h
  · subst h; rw [tr_app, ite_eq_left rfl, neg_neg]
  · rw [tr_app, ite_eq_right h]

lemma tr_cont : Continuous tr := by
  refine continuous_pi fun i => ?_
  simp only [tr_app]; split_ifs <;> fun_prop

/-- The reflection as a homeomorphism. -/
def trH : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) := ⟨⟨tr, tr, tr_tr, tr_tr⟩, tr_cont, tr_cont⟩

lemma tr_vol : MeasurePreserving tr (volume : Measure (Fin 4 → ℝ)) volume := by
  have := volume_preserving_pi (α' := fun _ : Fin 4 => ℝ) (β' := fun _ : Fin 4 => ℝ) (f := fun i r => if i = 0 then -r else r) fun i => by
    by_cases h : i = 0
    · simp only [h, ite_true]; exact Measure.measurePreserving_neg _
    · simp only [h, ite_false]; exact MeasurePreserving.id _
  refine (congrArg (fun F => MeasurePreserving F (volume : Measure (Fin 4 → ℝ)) volume) ?_).mpr this
  ext y i; rw [tr_app]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma coshD_symm (x y : Fin 4 → ℝ) : coshD x y = coshD y x := by
  simp only [coshD, Fin.sum_univ_four]; ring

lemma coshD_tr (x y : Fin 4 → ℝ) : coshD (tr x) (tr y) = coshD x y := by
  simp only [coshD, Fin.sum_univ_four, tr_app]; simp; ring

lemma inside_tr {f : (Fin 4 → ℝ) → ℝ} (h : Inside f) : Inside (f ∘ tr) := by
  have e : tsupport (f ∘ tr) = tr ⁻¹' tsupport f := by
    unfold tsupport
    rw [Function.support_comp_eq_preimage]
    exact (trH.preimage_closure _).symm
  refine ⟨h.1.comp tr_cont, h.2.1.comp_homeomorph trH, ?_⟩
  rw [e]; intro x hx
  have := h.2.2 hx
  simpa [tr_app] using this

lemma inside_sub {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) : Inside (f - h) :=
  ⟨hf.1.sub hh.1, hf.2.1.sub hh.2.1, (tsupport_sub f h).trans (Set.union_subset hf.2.2 hh.2.2)⟩

variable {g}

/-- The algebra of the covariance. -/
lemma covH_alg (I : ∀ f h, Inside f → Inside h → Integrable (dens g f h)) {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) :
    covH g (h - f ∘ tr) (h - f ∘ tr) = covH g h h + covH g f f - 2 * covH g (f ∘ tr) h := by
  have ft := inside_tr hf
  have sy : covH g h (f ∘ tr) = covH g (f ∘ tr) h := by
    unfold covH; congr 1
    rw [Measure.volume_eq_prod, ← integral_prod_swap]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [dens, Prod.fst_swap, Prod.snd_swap, coshD_symm z.2 z.1]; ring
  have rr : covH g (f ∘ tr) (f ∘ tr) = covH g f f := by
    unfold covH; congr 1
    have m := tr_vol.prod tr_vol
    rw [Measure.volume_eq_prod, ← m.integral_comp (trH.prodCongr trH).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [dens, Prod.map, coshD_tr, Function.comp, tr_tr]; simp only [tr_app]; simp
  have e : covH g (h - f ∘ tr) (h - f ∘ tr) = covH g h h - covH g h (f ∘ tr) - covH g (f ∘ tr) h + covH g (f ∘ tr) (f ∘ tr) := by
    unfold covH
    rw [← sub_div, ← sub_div, ← add_div]
    have i1 := I _ _ hh hh
    have i2 := I _ _ hh ft
    have i3 := I _ _ ft hh
    have i4 := I _ _ ft ft
    have a1 := integral_sub i1 i2
    have a2 := integral_sub (i1.sub i2) i3
    have a3 := integral_add ((i1.sub i2).sub i3) i4
    simp only [Pi.sub_apply] at a1 a2 a3
    rw [← a1, ← a2, ← a3]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [dens, Pi.sub_apply]; ring
  rw [e, sy, rr]; ring

/-- The kernel at the points. -/
lemma hp_ker {x y : Fin 4 → ℝ} (hx : x ∈ quart) (hy : y ∈ quart) : formC .adS (hp y) (bar (hp x)) = -(coshD (tr x) y : ℂ) ∧ 1 < coshD (tr x) y := by
  have x3 := hx.2
  have y3 := hy.2
  have x3' : (x 3 : ℂ) ≠ 0 := by exact_mod_cast x3.ne'
  have y3' : (y 3 : ℂ) ≠ 0 := by exact_mod_cast y3.ne'
  constructor
  · simp only [formC, hp, bar, coshD, Matrix.cons_val, Space.sgn, map_mul, Complex.conj_I, Complex.conj_ofReal, tr_app, Fin.sum_univ_four]
    simp
    field_simp; ring_nf; simp only [Complex.I_sq]; ring
  · unfold coshD
    have a : 0 < ∑ i, (tr x i - y i) ^ 2 := by
      rw [Fin.sum_univ_four]
      have : 0 < (tr x 0 - y 0) ^ 2 := by rw [tr_app]; simp only [ite_true]; have := hx.1; have := hy.1; nlinarith
      positivity
    have b : tr x 3 = x 3 := by rw [tr_app]; simp
    rw [b]
    have : 0 < (∑ i, (tr x i - y i) ^ 2) / (2 * x 3 * y 3) := by positivity
    linarith

/-- The weight of the volume. -/
noncomputable def wt (x : Fin 4 → ℝ) : ℝ≥0∞ := ENNReal.ofReal (x 3 ^ 4)⁻¹

lemma wt_meas : Measurable wt := by unfold wt; fun_prop

lemma vol_compact {C : Set (Fin 4 → ℝ)} (Cc : IsCompact C) (CO : C ⊆ quart) : ((volume : Measure (Fin 4 → ℝ)).withDensity wt) C < ⊤ := by
  rw [withDensity_apply _ Cc.isClosed.measurableSet]
  have c4 : Continuous fun x : Fin 4 → ℝ => x 3 ^ 4 := (continuous_apply 3).pow 4
  have c : ContinuousOn (fun x : Fin 4 → ℝ => (x 3 ^ 4)⁻¹) C := c4.continuousOn.inv₀ fun x hx => pow_ne_zero 4 (CO hx).2.ne'
  have I : IntegrableOn (fun x : Fin 4 → ℝ => (x 3 ^ 4)⁻¹) C := c.integrableOn_compact Cc
  exact Integrable.lintegral_lt_top I

lemma vol_open {V : Set (Fin 4 → ℝ)} (Vo : IsOpen V) (VO : V ⊆ quart) (ne : V.Nonempty) : ((volume : Measure (Fin 4 → ℝ)).withDensity wt) V ≠ 0 := fun h => by
  rw [withDensity_apply_eq_zero wt_meas] at h
  have sub : V ⊆ {x | wt x ≠ 0} ∩ V := fun x hx => by
    have x3 : 0 < x 3 := (VO hx).2
    have p : wt x ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos x3 4))).ne'
    exact Set.mem_inter p hx
  exact (Vo.measure_pos volume ne).ne' (measure_mono_null sub h)

lemma half_cov {σ : ℝ} (e : ∀ c : ℝ, 1 < c → ws unit σ .adS (-(c : ℂ)) = (g c / unit : ℝ)) {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f ∧ tsupport f ⊆ {x | 0 < x 0}) (hh : Inside h ∧ tsupport h ⊆ {x | 0 < x 0}) :
    ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), ((f z.1 * h z.2 : ℝ) : ℂ) * ws unit σ .adS (formC .adS (hp z.2) (bar (hp z.1))) ∂((volume : Measure (Fin 4 → ℝ)).withDensity wt).prod ((volume : Measure (Fin 4 → ℝ)).withDensity wt) = ((covH g (f ∘ tr) h : ℝ) : ℂ) := by
  have wm : Measurable fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => wt z.1 * wt z.2 := (wt_meas.comp measurable_fst).mul (wt_meas.comp measurable_snd)
  rw [prod_withDensity wt_meas wt_meas, integral_withDensity_eq_integral_toReal_smul wm (ae_of_all _ fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  have m := tr_vol.prod (MeasurePreserving.id (volume : Measure (Fin 4 → ℝ)))
  have em : MeasurableEmbedding (Prod.map tr (id : (Fin 4 → ℝ) → (Fin 4 → ℝ))) := trH.measurableEmbedding.prodMap MeasurableEmbedding.id
  unfold covH
  rw [Measure.volume_eq_prod, ← m.integral_comp em (dens g (f ∘ tr) h), ← integral_div, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.map, id, dens, Function.comp, tr_tr]
  by_cases h1 : f z.1 = 0
  · simp [h1]
  by_cases h2 : h z.2 = 0
  · simp [h2]
  have q1 : z.1 ∈ quart := ⟨hf.2 (subset_tsupport _ h1), hf.1.2.2 (subset_tsupport _ h1)⟩
  have q2 : z.2 ∈ quart := ⟨hh.2 (subset_tsupport _ h2), hh.1.2.2 (subset_tsupport _ h2)⟩
  have k := hp_ker q1 q2
  have p1 := q1.2
  have p2 := q2.2
  rw [k.1, e _ k.2, wt, wt, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), tr_app, ite_eq_right (by decide), Complex.real_smul]
  push_cast; ring

theorem half_cont {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {J : OneP →L[ℂ] K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {σ : ℝ} (Q : Quot unit σ .adS J U) {Δ : ℤ}
    (hΔ : Δ = 1 ∨ (Δ = 2 ∧ σ = 1)) (I : ∀ f h, Inside f → Inside h → Integrable (dens g f h)) (e : ∀ c : ℝ, 1 < c → ws unit σ .adS (-(c : ℂ)) = (g c / unit : ℝ)) :
    Continues .adS (ws unit σ .adS) Δ (halfE g) :=
  continues greens.2.2.1 (Or.inr rfl) Q (halfE g) (fun _ _ _ hV hZ _ hn => energy_ker hV hZ hΔ hn) (O := quart) quart_open (fun _ Cc CO => vol_compact Cc CO) (fun _ Vo VO ne => vol_open Vo VO ne)
    (fun _ => ⟨fun h => ⟨h.1.1, h.1.2.1, fun x hx => ⟨h.2 hx, h.1.2.2 hx⟩⟩, fun h => ⟨⟨h.1, h.2.1, fun x hx => (h.2.2 hx).2⟩, fun x hx => (h.2.2 hx).1⟩⟩)
    (fun f _ => ⟨f, rfl⟩) hp_cont (fun _ hy => hp_tube hy) (fun _ h => hp_orth greens.2.2.1 h) (fun _ _ hf hh => half_cov e hf hh) (fun _ _ hf hh => covH_alg I hf.1 hh.1)

/-! ### The statement -/

/-- Only the values of the two-point function away from `b = ±1` are used. -/
lemma cont_congr {W W' : ℂ → ℂ} {Δ : ℤ} {E : Euclid} (h : Continues .adS W Δ E) (e : ∀ b, b ^ 2 ≠ 1 → W b = W' b) : Continues .adS W' Δ E := by
  obtain ⟨kg, K, i1, i2, i3, k, w, U, q, P, rest⟩ := h
  have o : IsOpen {b : ℂ | b ^ 2 ≠ 1} := isOpen_ne_fun (by fun_prop) continuous_const
  have ne : ∀ {V Z : Fin 5 → ℂ}, (Space.adS.sgn : ℂ) - formC .adS Z (bar V) ≠ 0 → (Space.adS.sgn : ℂ) + formC .adS Z (bar V) ≠ 0 → formC .adS Z (bar V) ^ 2 ≠ 1 := fun {V Z} a b c => by
    simp only [Space.sgn, Complex.ofReal_neg, Complex.ofReal_one] at a b
    exact mul_ne_zero a b (by linear_combination -c)
  refine ⟨?_, K, i1, i2, i3, k, w, U, q, { P with k_inner := ?_, w_inner := ?_, w_apart := ?_ }, rest⟩
  · obtain ⟨W1, W2, H⟩ := kg
    refine ⟨W1, W2, fun b hb => ⟨?_, (H b hb).2.1, by rw [← e b hb]; exact (H b hb).2.2⟩⟩
    refine (H b hb).1.congr_of_eventuallyEq ?_
    filter_upwards [o.mem_nhds hb] with c hc using (e c hc).symm
  · intro V Z hV hZ
    rw [P.k_inner V Z hV hZ]
    refine e _ (ne (ker_ne hV hZ) ?_)
    have := ker_ne hV (iso_tube neg_isom hZ)
    rw [mv_neg] at this
    intro k; apply this
    have f : formC .adS (fun i => -Z i) (cj V) = -formC .adS Z (bar V) := by simp only [formC, cj, bar]; ring
    rw [f]; linear_combination k
  · intro f Z hZ
    have a : ∀ᵐ X ∂vol .adS, (f.1 X : ℂ) * W (formC .adS (real X) (bar Z)) = (f.1 X : ℂ) * W' (formC .adS (real X) (bar Z)) := by
      filter_upwards [vol_pt .adS] with X hX
      refine congrArg _ (e _ (ne (Z := real X) (wrr_ne hZ hX) ?_))
      have := wrr_ne hZ (isom_pt neg_isom hX)
      rw [neg_vec] at this
      intro k; apply this
      have f : formC .adS (cx (-X)) (cj Z) = -formC .adS (real X) (bar Z) := by simp only [formC, cj, bar, cx, real, Pi.neg_apply, Complex.ofReal_neg]; ring
      rw [f]; linear_combination k
    have h := P.w_inner f Z hZ
    exact ⟨h.1.congr a, h.2.trans (integral_congr_ae a)⟩
  · intro f g s
    rw [P.w_apart f g s]
    refine integral_congr_ae ?_
    filter_upwards [ae_pt2 (S := .adS)] with z hz
    by_cases h1 : f.1 z.1 = 0
    · simp [h1]
    by_cases h2 : g.1 z.2 = 0
    · simp [h2]
    have := (apart_iff hz.1 hz.2).1 (s _ (subset_tsupport _ h1) _ (subset_tsupport _ h2) hz.1 hz.2)
    simp only [Space.sgn] at this
    rw [e _ (by norm_cast; nlinarith)]

lemma w_eq {b : ℂ} (h : b ^ 2 ≠ 1) : ws unit 0 .adS b = wHalf b ∧ ws unit (-1) .adS b = w1 b ∧ ws unit 1 .adS b = w2 b := by
  have a : -1 - b ≠ 0 := fun k => h (by linear_combination (b - 1) * -k)
  have c : -1 + b ≠ 0 := fun k => h (by linear_combination (b + 1) * k)
  have d : b ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have u0 : (unit : ℂ) ≠ 0 := by exact_mod_cast greens.2.2.1.ne'
  have e1 : ws unit (-1) .adS b = w1 b := by
    simp only [ws, wight, w1, Space.sgn]; push_cast; rw [sub_neg_eq_add]; field_simp; ring
  have e2 : ws unit 1 .adS b = w2 b := by
    simp only [ws, wight, w2, Space.sgn]; push_cast; rw [sub_neg_eq_add]; field_simp; ring
  refine ⟨?_, e1, e2⟩
  rw [wHalf, ← e1, ← e2]; simp only [ws]; push_cast; ring

lemma ws_green {c : ℝ} (hc : 1 < c) : ws unit 0 .adS (-(c : ℂ)) = (greenHalf c / unit : ℝ) ∧ ws unit (-1) .adS (-(c : ℂ)) = (green1 c / unit : ℝ) ∧ ws unit 1 .adS (-(c : ℂ)) = (green2 c / unit : ℝ) := by
  have h : (-(c : ℂ)) ^ 2 ≠ 1 := by norm_cast; nlinarith
  obtain ⟨h0, h1, h2⟩ := w_eq h
  rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [wHalf, w1, w2, greenHalf, green1, green2] <;> push_cast <;> ring

theorem adS_free : FlatTriviality.AntiDeSitterFree := by
  have hN := greens.2.2.1
  have I1 := fun f h hf hh => (greens.2.2.2 f h hf hh).1
  have I2 := fun f h hf hh => (greens.2.2.2 f h hf hh).2
  have Ih : ∀ f h, Inside f → Inside h → Integrable (dens greenHalf f h) := fun f h hf hh => by
    refine (((I1 f h hf hh).add (I2 f h hf hh)).div_const 2).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, dens, greenHalf]; ring
  have Q0 : Quot unit 0 .adS (ContinuousLinearMap.id ℂ OneP) (US unit .adS) := ⟨Function.surjective_id, fun φ ψ => by simp, fun _ _ _ => rfl⟩
  exact ⟨cont_congr (half_cont Q0 (Or.inl rfl) Ih fun c hc => (ws_green hc).1) fun b hb => (w_eq hb).1,
    cont_congr (half_cont (quot_part hN (by norm_num)) (Or.inl rfl) I1 fun c hc => (ws_green hc).2.1) fun b hb => (w_eq hb).2.1,
    cont_congr (half_cont (quot_part hN (by norm_num)) (Or.inr ⟨rfl, rfl⟩) I2 fun c hc => (ws_green hc).2.2) fun b hb => (w_eq hb).2.2⟩

end half

end DSTriviality.Mink
