module

public import DSTriviality.CurvTotal

/-!
# The two-point function at real points, and locality

If no point of the support of `f` is on the light cone of a point of the support of `g`, the inner product of the vectors of `f` and `g` is
`∬ f(X) g(Y) /(4π²(X - Y)²) / N` (`local_ip`), a real number.  So the smeared fields commute.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix ContDiff SchwartzMap

namespace DSTriviality.Mink

open FlatTriviality

variable {N : ℝ} {S : Space}

/-- The two-point function at real points. -/
noncomputable def wrel (N : ℝ) (S : Space) (X Y : Fin 5 → ℝ) : ℝ := 1 / (8 * Real.pi ^ 2 * (S.sgn - form S X Y)) / N

/-- No point of the support of `f` is on the light cone of a point of the support of `g`. -/
def Sep (S : Space) (f g : (Fin 5 → ℝ) → ℝ) : Prop := ∀ X ∈ tsupport f, ∀ Y ∈ tsupport g, Pt S X → Pt S Y → form S X Y ≠ S.sgn

instance : SFinite (vol S) := by unfold vol; infer_instance

/-- The part of the support on the hyperboloid. -/
def Ks (S : Space) (f : (Fin 5 → ℝ) → ℝ) : Set (Fin 5 → ℝ) := tsupport f ∩ {X | Pt S X}

lemma Ks_comp {f : (Fin 5 → ℝ) → ℝ} (h : f ∈ TestFn) : IsCompact (Ks S f) := h.2.isCompact.inter_right (isClosed_eq (form_cont S) continuous_const)

lemma test_vint {f : (Fin 5 → ℝ) → ℝ} (h : f ∈ TestFn) : Integrable f (vol S) := by
  have a : IntegrableOn f (tsupport f) (vol S) := by
    obtain ⟨C, hC⟩ := h.2.isCompact.exists_bound_of_continuousOn h.1.continuous.continuousOn
    exact Measure.integrableOn_of_bounded (vol_fin S h.2.isCompact).ne h.1.continuous.aestronglyMeasurable (M := C) ((ae_restrict_iff' (isClosed_tsupport f).measurableSet).2 (ae_of_all _ hC))
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 a

lemma form_cont2 (S : Space) : Continuous fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => form S z.1 z.2 := by unfold form; fun_prop

lemma ae_pt2 : ∀ᵐ z ∂(vol S).prod (vol S), Pt S z.1 ∧ Pt S z.2 := by
  have a := (Measure.quasiMeasurePreserving_fst (μ := vol S) (ν := vol S)).ae (vol_pt S)
  have b := (Measure.quasiMeasurePreserving_snd (μ := vol S) (ν := vol S)).ae (vol_pt S)
  filter_upwards [a, b] with z h1 h2 using ⟨h1, h2⟩

/-- `f(X) g(Y)` times the kernel is integrable. -/
lemma wrel_int {f g : (Fin 5 → ℝ) → ℝ} (hf : f ∈ TestFn) (hg : g ∈ TestFn) (s : Sep S f g) : Integrable (fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => f z.1 * g z.2 * wrel N S z.1 z.2) ((vol S).prod (vol S)) := by
  have pi0 := Real.pi_pos
  have Kc : IsCompact (Ks S f ×ˢ Ks S g) := (Ks_comp hf).prod (Ks_comp hg)
  have c : ContinuousOn (fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => wrel N S z.1 z.2) (Ks S f ×ˢ Ks S g) := by
    unfold wrel
    refine (ContinuousOn.div₀ continuousOn_const (continuous_const.mul (continuous_const.sub (form_cont2 S))).continuousOn fun z hz => ?_).div_const _
    exact mul_ne_zero (by positivity : (8 * Real.pi ^ 2 : ℝ) ≠ 0) (sub_ne_zero.2 (s _ hz.1.1 _ hz.2.1 hz.1.2 hz.2.2).symm)
  obtain ⟨C, hC⟩ := Kc.exists_bound_of_continuousOn c
  have m : Measurable fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => wrel N S z.1 z.2 := by
    unfold wrel
    have := (form_cont2 S).measurable; fun_prop
  refine (((test_vint (S := S) hf).norm.mul_prod (test_vint (S := S) hg).norm).const_mul C).mono' ?_ ?_
  · exact (((hf.1.continuous.comp continuous_fst).mul (hg.1.continuous.comp continuous_snd)).measurable.mul m).aestronglyMeasurable
  · filter_upwards [ae_pt2 (S := S)] with z hz
    by_cases k : f z.1 * g z.2 = 0
    · rw [k, zero_mul, norm_zero, ← norm_mul, k, norm_zero, mul_zero]
    · have := hC z ⟨⟨subset_tsupport _ (left_ne_zero_of_mul k), hz.1⟩, ⟨subset_tsupport _ (right_ne_zero_of_mul k), hz.2⟩⟩
      rw [norm_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right this (by positivity)

/-! ### The case of a test function in the chart -/

/-- The point `x` moved to the imaginary time `iε`. -/
noncomputable def we (ε : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℂ := fun i => x i + (if i = 0 then (ε : ℂ) * Complex.I else 0)

lemma we_tb {ε : ℝ} (h : 0 < ε) (x : Fin 4 → ℝ) : Tb (we ε x) := by
  have : spi (we ε x) = 0 := by ext i; fin_cases i <;> simp [spi, sp, we]
  unfold Tb; rw [this]; simpa [we] using h

lemma we_zero (x : Fin 4 → ℝ) : we 0 x = cx x := by funext i; simp [we, cx]

lemma we_el (S : Space) (ε : ℝ) {x : Fin 4 → ℝ} (h : rel S x ≠ 0) : el S (we ε x) ≠ 0 := fun k => by
  refine h ?_
  have := congrArg Complex.re k
  cases S <;> simpa [el, we, rel] using this

lemma we_cont : Continuous fun z : ℝ × (Fin 4 → ℝ) => we z.1 z.2 := by
  refine continuous_pi fun i => ?_
  unfold we
  split_ifs <;> fun_prop

/-- Continuity of `hc`. -/
lemma hc_contAt {w : Fin 4 → ℂ} (h : el S w ≠ 0) : ContinuousAt (hc S) w := by
  have p : ∀ i : Fin 4, ContinuousAt (fun w : Fin 4 → ℂ => w i) w := fun i => (continuous_apply i).continuousAt
  refine continuousAt_pi.2 fun i => ?_
  cases S
  · have h0 : w 0 ≠ 0 := fun k => h (by simp [el, k])
    have a := (continuousAt_const (y := (-1 : ℂ))).div₀ (p 0) h0
    have b := (p 0).neg.add (((((p 1).pow 2).add ((p 2).pow 2)).add ((p 3).pow 2)).div₀ (p 0) h0)
    fin_cases i
    · exact (a.sub b).div_const 2
    · exact (p 1).neg.div₀ (p 0) h0
    · exact (p 2).neg.div₀ (p 0) h0
    · exact (p 3).neg.div₀ (p 0) h0
    · exact (a.add b).div_const 2
  · have h0 : w 3 ≠ 0 := h
    have a := (continuousAt_const (y := (1 : ℂ))).div₀ (p 3) h0
    have b := (p 3).neg.add (((((p 0).pow 2).sub ((p 1).pow 2)).sub ((p 2).pow 2)).div₀ (p 3) h0)
    fin_cases i
    · exact (p 0).div₀ (p 3) h0
    · exact (p 1).div₀ (p 3) h0
    · exact (p 2).div₀ (p 3) h0
    · exact (a.add b).div_const 2
    · exact (a.sub b).div_const 2

lemma el_cont (S : Space) : Continuous (el S) := by
  cases S
  · exact (continuous_apply 0).neg
  · exact continuous_apply 3

/-- The denominators on the way to real points. -/
noncomputable def gden (S : Space) (z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ)) : ℂ := (S.sgn - formC S (cx z.2.2) (cj (hc S (we z.1 z.2.1)))) * conj (el S (we z.1 z.2.1))

lemma gden_cont {z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ)} (h : rel S z.2.1 ≠ 0) : ContinuousAt (gden S) z := by
  have a : ContinuousAt (fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => we z.1 z.2.1) z := (we_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt
  have b : ContinuousAt (fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => hc S (we z.1 z.2.1)) z := ContinuousAt.comp (g := hc S) (hc_contAt (we_el S z.1 h)) a
  have c1 : Continuous fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => cx z.2.2 := by unfold cx; fun_prop
  have c : ContinuousAt (fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => formC S (cx z.2.2) (cj (hc S (we z.1 z.2.1)))) z :=
    ContinuousAt.comp (g := fun x : (Fin 5 → ℂ) × (Fin 5 → ℂ) => formC S x.1 (cj x.2)) (f := fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => (cx z.2.2, hc S (we z.1 z.2.1))) formC_cont.continuousAt (c1.continuousAt.prodMk b)
  have d : ContinuousAt (fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => conj (el S (we z.1 z.2.1))) z :=
    ContinuousAt.comp (g := fun w : Fin 4 → ℂ => conj (el S w)) (Complex.continuous_conj.comp (el_cont S)).continuousAt a
  exact (continuousAt_const.sub c).mul d

lemma gden_zero {x : Fin 4 → ℝ} (Y : Fin 5 → ℝ) : gden S (0, x, Y) = ((S.sgn - form S (rhc S x) Y) * rel S x : ℝ) := by
  have a : cj (cx (rhc S x)) = cx (rhc S x) := by funext j; simp [cj, cx]
  have b : form S Y (rhc S x) = form S (rhc S x) Y := by simp only [form]; ring
  simp only [gden, we_zero, hc_cx, a, formC_cx, el_cx, b, Complex.conj_ofReal]; push_cast; ring

lemma gden_ne {f g : (Fin 5 → ℝ) → ℝ} (s : Sep S f g) {z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ)} (h0 : 0 ≤ z.1) (hx : rel S z.2.1 ≠ 0) (hf : rhc S z.2.1 ∈ tsupport f) (hY : z.2.2 ∈ Ks S g) : gden S z ≠ 0 := by
  obtain ⟨ε, x, Y⟩ := z
  rcases h0.eq_or_lt with e | e
  · simp only at e hx hf hY
    subst e
    rw [gden_zero]
    exact_mod_cast mul_ne_zero (sub_ne_zero.2 (s _ hf _ hY.1 (rhc_pt hx) hY.2).symm) hx
  · exact mul_ne_zero (wrr_ne (hc_tube (we_tb e x) (we_el S ε hx)) hY.2) ((map_ne_zero _).2 (we_el S ε hx))

/-- The inner product with the vector moved to imaginary time. -/
lemma mE_wf {ε : ℝ} (e0 : 0 < ε) (g : 𝓢(R4, ℝ)) (ψ : OneP) : inner ℂ (mE ε ((wf_mem g).toLp (wf g))) ψ = ∫ x, (cr g x : ℂ) * inner ℂ (kpt (we ε x)) ψ := by
  have : SFinite cone := by unfold cone; infer_instance
  have pe : ∀ x p, phc (we ε x) p = ((Real.exp (-ε * ‖p‖) : ℝ) : ℂ) * ph x p := fun x p => by
    rw [← phc_real, phc, phc, Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    simp only [we]; simp
    linear_combination (ε * ‖p‖ : ℂ) * Complex.I_sq
  have I0 : Integrable (fun p => ((Real.exp (-ε * ‖p‖) : ℝ) : ℂ) * ψ p) cone := by
    refine (ip_int (kpt (we ε 0)) ψ).congr ?_
    filter_upwards [kpt_ae (we_tb e0 0)] with p hp
    rw [hp, pe, ph_zero, mul_one, Complex.conj_ofReal]
  have I : Integrable (Function.uncurry fun (p : P) (x : Fin 4 → ℝ) => (cr g x : ℂ) * conj (ph x p) * (((Real.exp (-ε * ‖p‖) : ℝ) : ℂ) * ψ p)) (cone.prod volume) := by
    have b : Integrable (fun z : P × (Fin 4 → ℝ) => (((Real.exp (-ε * ‖z.1‖) : ℝ) : ℂ) * ψ z.1) * (cr g z.2 : ℂ)) (cone.prod volume) := I0.mul_prod (cr_int g).ofReal
    have c3 : Continuous fun z : P × (Fin 4 → ℝ) => conj (ph z.2 z.1) := by have := sp_cont; unfold ph; fun_prop
    refine (b.bdd_mul (c := 1) c3.aestronglyMeasurable (ae_of_all _ fun z => by rw [Complex.norm_conj, ph_norm])).congr (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry]; ring
  have a : inner ℂ (mE ε ((wf_mem g).toLp (wf g))) ψ = ∫ p, (∫ x : Fin 4 → ℝ, (cr g x : ℂ) * conj (ph x p) * (((Real.exp (-ε * ‖p‖) : ℝ) : ℂ) * ψ p)) ∂cone := by
    rw [ip_eq]
    refine integral_congr_ae ?_
    filter_upwards [mE_ae (z := (ε : ℂ)) (by simpa using e0.le) ((wf_mem g).toLp (wf g)), (wf_mem g).coeFn_toLp] with p h1 h2
    rw [h1, h2, integral_mul_const, map_mul, wf, ← integral_conj, mul_comm (conj _) (∫ _, _), mul_assoc]
    congr 1
    · exact integral_congr_ae (ae_of_all _ fun x => by simp only [map_mul, Complex.conj_ofReal])
    · congr 1
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.conj_ofReal]
  rw [a, integral_integral_swap I]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [ip_eq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [kpt_ae (we_tb e0 x)] with p hp
  rw [hp, pe, map_mul, Complex.conj_ofReal]; ring

/-- The integrand for the vector moved to imaginary time. -/
noncomputable def FF (N : ℝ) (S : Space) (h : (Fin 4 → ℝ) → ℝ) (g : (Fin 5 → ℝ) → ℝ) (ε : ℝ) (z : (Fin 4 → ℝ) × (Fin 5 → ℝ)) : ℂ :=
  ((h z.1 * g z.2 : ℝ) : ℂ) * (1 / (8 * Real.pi ^ 2 * gden S (ε, z.1, z.2)) / N)

lemma chart_ip (hN : 0 < N) {f g : (Fin 5 → ℝ) → ℝ} (hf : InCh S f) (hg : g ∈ TestFn) (s : Sep S f g) {v w : OneP} (hv : IsV N S f v) (hw : IsV N S g w) :
    inner ℂ v w = ((∫ z, f z.1 * g z.2 * wrel N S z.1 z.2 ∂(vol S).prod (vol S) : ℝ) : ℂ) := by
  have pi0 := Real.pi_pos
  have piC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast pi0.ne'
  obtain ⟨σ, -, hσ⟩ := hch_schwartz hf
  have ev : v = (cn N : ℂ) • (wf_mem σ).toLp (wf σ) := isV_unique (S := S) hN hv fun Z hZ => wS_chart hN hf hσ hZ
  -- the compact set of coordinates
  set K : Set (Fin 4 → ℝ) := rch S '' Ks S f with hK
  have Kc : IsCompact K := (Ks_comp hf.1).image_of_continuousOn fun X hX => (rch_smooth (hf.2 X hX.1)).continuousAt.continuousWithinAt
  have Kp : ∀ x ∈ K, rel S x ≠ 0 ∧ rhc S x ∈ tsupport f := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨by rw [rel_rch]; exact inv_ne_zero (hf.2 X hX.1), by rw [rhc_rch hX.2 (hf.2 X hX.1)]; exact hX.1⟩
  have inK : ∀ x, cr σ x ≠ 0 → x ∈ K := fun x hx => by
    rw [hσ] at hx
    have r : rel S x ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hx)
    exact ⟨rhc S x, ⟨subset_tsupport _ (left_ne_zero_of_mul hx), rhc_pt r⟩, rch_rhc r⟩
  -- a lower bound for the denominators
  obtain ⟨γ, γ0, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ Y ∈ Ks S g, γ ≤ ‖gden S (ε, x, Y)‖ := by
    have Tc : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ Ks S g)) := isCompact_Icc.prod (Kc.prod (Ks_comp hg))
    rcases (Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ Ks S g)).eq_empty_or_nonempty with e | e
    · refine ⟨1, one_pos, fun ε hε x hx Y hY => ?_⟩
      have : (ε, x, Y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ Ks S g) := ⟨hε, hx, hY⟩
      rw [e] at this; exact this.elim
    · obtain ⟨z0, h0, m⟩ := Tc.exists_isMinOn e (f := fun z => ‖gden S z‖) fun z hz => (gden_cont (Kp _ hz.2.1).1).continuousWithinAt.norm
      exact ⟨_, norm_pos_iff.2 (gden_ne s h0.1.1 (Kp _ h0.2.1).1 (Kp _ h0.2.1).2 h0.2.2), fun ε hε x hx Y hY => m (show (ε, x, Y) ∈ _ from ⟨hε, hx, hY⟩)⟩
  set b : (Fin 4 → ℝ) × (Fin 5 → ℝ) → ℝ := fun z => ‖cr σ z.1‖ * ‖g z.2‖ * (1 / (8 * Real.pi ^ 2 * γ) / N) with hb
  have bi : Integrable b (volume.prod (vol S)) := ((cr_int σ).norm.mul_prod (test_vint (S := S) hg).norm).mul_const _
  have aeY : ∀ᵐ z ∂(volume : Measure (Fin 4 → ℝ)).prod (vol S), Pt S z.2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Fin 4 → ℝ))) (ν := vol S)).ae (vol_pt S)
  have gm : ∀ ε, Measurable fun z : (Fin 4 → ℝ) × (Fin 5 → ℝ) => gden S (ε, z.1, z.2) := fun ε => by
    have wm : Measurable fun z : (Fin 4 → ℝ) × (Fin 5 → ℝ) => we ε z.1 := (we_cont.comp (continuous_const.prodMk continuous_fst)).measurable
    have hm : Measurable (hc S) := by
      refine measurable_pi_iff.2 fun i => ?_
      cases S <;> fin_cases i <;> simp only [hc] <;> (try simp) <;> fun_prop
    have c1 : Measurable fun z : (Fin 4 → ℝ) × (Fin 5 → ℝ) => cx z.2 := by unfold cx; fun_prop
    exact (measurable_const.sub (formC_cont.measurable.comp (c1.prodMk (hm.comp wm)))).mul (Complex.continuous_conj.measurable.comp ((el_cont S).measurable.comp wm))
  have Fm : ∀ ε, AEStronglyMeasurable (FF N S (cr σ) g ε) (volume.prod (vol S)) := fun ε => by
    have a1 : Measurable fun z : (Fin 4 → ℝ) × (Fin 5 → ℝ) => ((cr σ z.1 * g z.2 : ℝ) : ℂ) := Complex.measurable_ofReal.comp (((cr_cont σ).comp continuous_fst).mul (hg.1.continuous.comp continuous_snd)).measurable
    exact (a1.mul (((measurable_const.mul (gm ε)).const_div 1).div_const _)).aestronglyMeasurable
  have Fb : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ z ∂volume.prod (vol S), ‖FF N S (cr σ) g ε z‖ ≤ b z := fun ε hε => by
    filter_upwards [aeY] with z hz
    simp only [FF, hb]
    rw [norm_mul, Complex.norm_real, norm_mul]
    by_cases k : cr σ z.1 * g z.2 = 0
    · rw [← norm_mul, k, norm_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have c := hγ ε hε z.1 (inK _ (left_ne_zero_of_mul k)) z.2 ⟨subset_tsupport _ (right_ne_zero_of_mul k), hz⟩
      have n1 : ‖(8 * Real.pi ^ 2 : ℂ)‖ = 8 * Real.pi ^ 2 := by
        rw [show (8 * Real.pi ^ 2 : ℂ) = ((8 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_div, norm_div, norm_one, norm_mul, n1, Complex.norm_real, Real.norm_of_nonneg hN.le]
      refine div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) ?_) hN.le
      exact mul_le_mul_of_nonneg_left c (by positivity)
  -- the inner products at imaginary time
  have step : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → inner ℂ (mE ε v) w = ∫ z, FF N S (cr σ) g ε z ∂volume.prod (vol S) := fun ε e0 e1 => by
    have Fi : Integrable (FF N S (cr σ) g ε) (volume.prod (vol S)) := bi.mono' (Fm ε) (Fb ε ⟨e0.le, e1⟩)
    rw [integral_prod _ Fi, ev, map_smul, inner_smul_left, Complex.conj_ofReal, mE_wf e0, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    by_cases k : cr σ x = 0
    · simp [FF, k]
    · have r := (Kp x (inK x k)).1
      have en := we_el S ε r
      have ec : conj (el S (we ε x)) ≠ 0 := (map_ne_zero _).2 en
      have q := hw _ (hc_tube (we_tb e0 x) en)
      rw [kc_hc en, inner_smul_left, map_mul, Complex.conj_ofReal] at q
      have q' : (cn N : ℂ) * ((cr σ x : ℂ) * inner ℂ (kpt (we ε x)) w) = (cr σ x : ℂ) * (conj (el S (we ε x)))⁻¹ * ∫ X, (g X : ℂ) * wrr N S (hc S (we ε x)) X ∂vol S := by
        rw [← q]; field_simp
      rw [q', ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun Y => ?_)
      simp only [FF, wrr, wight, gden]; push_cast
      rw [← mul_assoc (8 * (Real.pi : ℂ) ^ 2), ← div_div 1 _ (conj (el S (we ε x)))]
      simp only [div_eq_mul_inv]; ring
  have lim : Tendsto (fun ε : ℝ => ∫ z, FF N S (cr σ) g ε z ∂volume.prod (vol S)) (𝓝[>] 0) (𝓝 (∫ z, FF N S (cr σ) g 0 z ∂volume.prod (vol S))) := by
    have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε h using ⟨h.1.le, h.2⟩
    refine tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall Fm) (near.mono Fb) bi ?_
    filter_upwards [aeY] with z hz
    by_cases k : cr σ z.1 * g z.2 = 0
    · simp only [FF, k, Complex.ofReal_zero, zero_mul]; exact tendsto_const_nhds
    · have m := Kp _ (inK _ (left_ne_zero_of_mul k))
      have n := gden_ne (z := (0, z.1, z.2)) s le_rfl m.1 m.2 ⟨subset_tsupport _ (right_ne_zero_of_mul k), hz⟩
      have c : ContinuousAt (fun ε : ℝ => gden S (ε, z.1, z.2)) 0 := ContinuousAt.comp (g := gden S) (f := fun ε : ℝ => (ε, z.1, z.2)) (gden_cont m.1) (by fun_prop)
      have c2 : ContinuousAt (fun ε : ℝ => FF N S (cr σ) g ε z) 0 := by
        unfold FF
        exact continuousAt_const.mul ((continuousAt_const.div₀ (continuousAt_const.mul c) (mul_ne_zero (by simp [piC]) n)).div_const _)
      exact c2.tendsto.mono_left nhdsWithin_le_nhds
  have left : Tendsto (fun ε : ℝ => inner ℂ (mE ε v) w) (𝓝[>] 0) (𝓝 (inner ℂ v w)) := by
    have O := one_evolution
    have c := O.cont v 0 (by simp)
    have t : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝[{z | 0 ≤ z.re}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto 0
        rw [Complex.ofReal_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using (Set.mem_Ioi.1 hs).le
    have d : Tendsto (fun ε : ℝ => mE ε v) (𝓝[>] 0) (𝓝 v) := by
      have := c.tendsto.comp t
      simp only [O.zero] at this
      exact this
    exact d.inner tendsto_const_nhds
  have eq := tendsto_nhds_unique left (lim.congr' (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε h using (step ε h.1 h.2).symm))
  have F0i : Integrable (FF N S (cr σ) g 0) (volume.prod (vol S)) := bi.mono' (Fm 0) (Fb 0 ⟨le_rfl, zero_le_one⟩)
  have Wi := wrel_int (N := N) hf.1 hg s
  rw [eq, integral_prod _ F0i, integral_prod _ Wi, ← integral_complex_ofReal]
  have mF : Measurable fun X => ((∫ Y, f X * g Y * wrel N S X Y ∂vol S : ℝ) : ℂ) := by
    refine Complex.measurable_ofReal.comp (StronglyMeasurable.measurable ?_)
    refine StronglyMeasurable.integral_prod_right (f := fun X Y => f X * g Y * wrel N S X Y) (Measurable.stronglyMeasurable ?_)
    have := (form_cont2 S).measurable
    have := hf.1.1.continuous.measurable
    have := hg.1.continuous.measurable
    unfold Function.uncurry wrel; fun_prop
  rw [vol_int mF]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← Complex.ofReal_mul, ← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  simp only [FF]
  rw [gden_zero, hσ, hch, wrel]
  by_cases r : rel S x = 0
  · simp [r]
  · have rC : (rel S x : ℂ) ≠ 0 := by exact_mod_cast r
    push_cast
    rw [← mul_assoc (8 * (Real.pi : ℂ) ^ 2), ← div_div 1 _ (rel S x : ℂ)]
    simp only [div_eq_mul_inv]
    linear_combination (f (rhc S x) * (|rel S x| ^ 4 : ℂ)⁻¹ * g Y * (8 * (Real.pi : ℂ) ^ 2 * (S.sgn - form S (rhc S x) Y))⁻¹ * (N : ℂ)⁻¹) * (mul_inv_cancel₀ rC)

/-- **The two-point function at separated supports.** -/
theorem local_ip (hN : 0 < N) {f g : TestFn} (s : Sep S f.1 g.1) : inner ℂ (wS N S f) (wS N S g) = ((∫ z, f.1 z.1 * g.1 z.2 * wrel N S z.1 z.2 ∂(vol S).prod (vol S) : ℝ) : ℂ) := by
  obtain ⟨F, h, hh, e⟩ := split (S := S) f.2
  have sep : ∀ i, Sep S (h i) g.1 := fun i X hX Y hY => s X ((hh i).2.1 hX) Y hY
  have a : wS N S f = ∑ i ∈ F, wS N S ⟨h i, (hh i).1⟩ := wS_eq hN (isV_congr (isV_sum F (fun i _ => (hh i).1) fun i _ => wS_ip hN ⟨h i, (hh i).1⟩) fun X hX => (e X hX).symm)
  have b : ∀ i, inner ℂ (wS N S ⟨h i, (hh i).1⟩) (wS N S g) = ((∫ z, h i z.1 * g.1 z.2 * wrel N S z.1 z.2 ∂(vol S).prod (vol S) : ℝ) : ℂ) := fun i => by
    obtain ⟨M, m, p, q⟩ := isom_inv i.2
    have tg := test_comp i.1 p q g.2
    have th := test_comp i.1 p q (hh i).1
    have k1 : IsV N S (fun X => h i (i.1 *ᵥ X)) (wS N S ⟨_, th.1⟩) := wS_ip hN ⟨_, th.1⟩
    have k2 : IsV N S (fun X => g.1 (i.1 *ᵥ X)) (wS N S ⟨_, tg.1⟩) := wS_ip hN ⟨_, tg.1⟩
    have s' : Sep S (fun X => h i (i.1 *ᵥ X)) (fun X => g.1 (i.1 *ᵥ X)) := fun X hX Y hY pX pY => by
      have := sep i _ (th.2 X hX) _ (tg.2 Y hY) (isom_pt i.2 pX) (isom_pt i.2 pY)
      rwa [iso_form i.2] at this
    have c := chart_ip hN (hh i).2.2 tg.1 s' k1 k2
    rw [wS_eq (f := ⟨h i, (hh i).1⟩) hN (isV_move hN i.2 k1), wS_eq (f := g) hN (isV_move hN i.2 k2), US_iso hN i.2, c]
    congr 1
    have mp := (vol_inv i.2).prod (vol_inv i.2)
    have em : MeasurableEmbedding (Prod.map (fun X => i.1 *ᵥ X) (fun X => i.1 *ᵥ X)) := (mulVec_emb q).prodMap (mulVec_emb q)
    refine Eq.trans ?_ (mp.integral_comp em fun z => h i z.1 * g.1 z.2 * wrel N S z.1 z.2)
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Prod.map, wrel, iso_form i.2]
  rw [a, sum_inner, Finset.sum_congr rfl fun i _ => b i, ← Complex.ofReal_sum, ← integral_finsetSum _ fun i _ => wrel_int (hh i).1 g.2 (sep i)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_pt2 (S := S)] with z hz
  rw [e z.1 hz.1, Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]

end DSTriviality.Mink
