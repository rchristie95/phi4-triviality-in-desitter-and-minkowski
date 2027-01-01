import RealTime.KmsDSF

/-!
# Rotations of the sphere and the time of the observer

`ro q U g z` is the vector of the test function `g` on the sphere, moved by the angle `Im z` and then by the real time `Re z` of the observer.  It is holomorphic where the moved function stays
at positive Euclidean time (`ro_holo`): the real time is the continuation of the angle.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.Kms

open DSTriviality.Mink
open FlatTriviality hiding cone

/-- The boost by a complex time. -/
noncomputable def bc (z : ℂ) (Z : Fin 5 → ℂ) : Fin 5 → ℂ := ![Complex.cosh z * Z 0 + Complex.sinh z * Z 4, Z 1, Z 2, Z 3, Complex.sinh z * Z 0 + Complex.cosh z * Z 4]

lemma bc_real (s : ℝ) (Z : Fin 5 → ℂ) : mv (boost s) Z = bc s Z := by
  funext i; fin_cases i <;> simp [mv, boost, bc, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

lemma bc_add (z w : ℂ) (Z : Fin 5 → ℂ) : bc z (bc w Z) = bc (z + w) Z := by
  funext i; fin_cases i <;> simp [bc, Complex.cosh_add, Complex.sinh_add] <;> ring

/-- The point moved by the angle `θ`. -/
noncomputable def rp (θ : ℝ) : FlatTriviality.S4 → FlatTriviality.S4 := DSTriviality.S4.tm (rotS θ).symm

lemma rp_zero (θ : ℝ) (p : FlatTriviality.S4) : (rp θ p : R5) 0 = Real.cos θ * (p : R5) 0 + Real.sin θ * (p : R5) 4 := rfl

lemma bc_rot (θ : ℝ) (p : FlatTriviality.S4) : bc (I * θ) (sphereE.pt p) = sphereE.pt (rp θ p) := by
  have h0 : (rp θ p : R5) 0 = Real.cos θ * (p : R5) 0 + Real.sin θ * (p : R5) 4 := rfl
  have h1 : (rp θ p : R5) 1 = (p : R5) 1 := rfl
  have h2 : (rp θ p : R5) 2 = (p : R5) 2 := rfl
  have h3 : (rp θ p : R5) 3 = (p : R5) 3 := rfl
  have h4 : (rp θ p : R5) 4 = -Real.sin θ * (p : R5) 0 + Real.cos θ * (p : R5) 4 := rfl
  have c : Complex.cosh (I * θ) = Complex.cos θ := by rw [mul_comm, Complex.cosh_mul_I]
  have s : Complex.sinh (I * θ) = Complex.sin θ * I := by rw [mul_comm, Complex.sinh_mul_I]
  funext i
  fin_cases i <;> simp only [bc, sphereE, h0, h1, h2, h3, h4, c, s, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> push_cast
  · ring
  · linear_combination (Complex.sin θ * ((p : R5) 0 : ℂ)) * I_sq

/-- Holomorphy of a bounded family of vectors can be tested on a total set. -/
lemma holo_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Set E} (d : Dense (Submodule.span ℂ A : Set E)) {Ω : Set ℂ} (o : IsOpen Ω) {ψ : ℂ → E} {C : ℝ}
    (hC : ∀ z ∈ Ω, ‖ψ z‖ ≤ C) (h : ∀ a ∈ A, DifferentiableOn ℂ (fun z => inner ℂ a (ψ z)) Ω) (χ : E) : DifferentiableOn ℂ (fun z => inner ℂ χ (ψ z)) Ω := by
  have sp : ∀ a ∈ Submodule.span ℂ A, DifferentiableOn ℂ (fun z => inner ℂ a (ψ z)) Ω := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => simp only [inner_add_left]; exact hx.add hy
    | smul c x _ hx => simpa only [inner_smul_left] using hx.const_mul (conj c)
  obtain ⟨u, hu, lu⟩ := mem_closure_iff_seq_limit.1 (d χ)
  have t : TendstoUniformlyOn (fun n z => inner ℂ (u n) (ψ z)) (fun z => inner ℂ χ (ψ z)) atTop Ω := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε ε0 => ?_
    have l : Tendsto (fun n => ‖χ - u n‖ * (|C| + 1)) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := χ)).sub lu).norm.mul_const (|C| + 1)
      simpa using this
    filter_upwards [l.eventually (gt_mem_nhds ε0)] with n hn z hz
    rw [dist_eq_norm, ← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans_lt ((mul_le_mul_of_nonneg_left (by linarith [hC z hz, le_abs_self C]) (norm_nonneg _)).trans_lt hn)
  exact t.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n => sp _ (hu n)) o

/-- An integral with a parameter. -/
lemma param_holo {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ} (cg : Continuous g)
    (sg : IsCompact (tsupport g)) {b b' : ℂ → X → ℂ} (cb : Continuous fun x : ℂ × X => b x.1 x.2) (cb' : Continuous fun x : ℂ × X => b' x.1 x.2)
    (db : ∀ z p, HasDerivAt (fun z => b z p) (b' z p) z) {Ω : Set ℂ} (o : IsOpen Ω) (ne : ∀ z ∈ Ω, ∀ p ∈ tsupport g, 1 - b z p ≠ 0) (c : ℂ) :
    DifferentiableOn ℂ (fun z => ∫ p, (g p : ℂ) * (c * (1 - b z p)⁻¹) ∂μ) Ω := by
  intro z0 hz0
  obtain ⟨δ, d0, hδ⟩ := Metric.isOpen_iff.1 o z0 hz0
  obtain ⟨B, hB⟩ : ∃ B, B = Metric.closedBall z0 (δ / 2) := ⟨_, rfl⟩
  have BD : B ⊆ Ω := by rw [hB]; exact (Metric.closedBall_subset_ball (by linarith)).trans hδ
  have cB : IsCompact B := by rw [hB]; exact isCompact_closedBall _ _
  have inB : B ∈ 𝓝 z0 := by rw [hB]; exact Metric.closedBall_mem_nhds _ (by positivity)
  have cgc : Continuous fun p => (g p : ℂ) := continuous_ofReal.comp cg
  have c1 : ∀ z : ℂ, Continuous fun p : X => (z, p) := fun z => by fun_prop
  have cF : ContinuousOn (fun x : ℂ × X => (g x.2 : ℂ) * (c * (b' x.1 x.2 / (1 - b x.1 x.2) ^ 2))) (B ×ˢ tsupport g) :=
    (cgc.comp continuous_snd).continuousOn.mul (continuousOn_const.mul (cb'.continuousOn.div ((continuous_const.sub cb).pow 2).continuousOn fun x hx => pow_ne_zero 2 (ne _ (BD hx.1) _ hx.2)))
  obtain ⟨M, hM⟩ := (cB.prod sg).exists_bound_of_continuousOn cF
  have mb : ∀ z, Measurable fun p => b z p := fun z => (cb.comp (c1 z)).measurable
  have mb' : ∀ z, Measurable fun p => b' z p := fun z => (cb'.comp (c1 z)).measurable
  have mF : ∀ z, Measurable fun p => (g p : ℂ) * (c * (1 - b z p)⁻¹) := fun z => cgc.measurable.mul (((measurable_const.sub (mb z)).inv).const_mul _)
  have cG : ContinuousOn (fun p => (g p : ℂ) * (c * (1 - b z0 p)⁻¹)) (tsupport g) :=
    cgc.continuousOn.mul (continuousOn_const.mul (ContinuousOn.inv₀ (continuous_const.sub (cb.comp (c1 z0))).continuousOn fun p hp => ne _ hz0 _ hp))
  obtain ⟨M', hM'⟩ := sg.exists_bound_of_continuousOn cG
  have z0g : ∀ p, p ∉ tsupport g → (g p : ℂ) = 0 := fun p hp => by rw [image_eq_zero_of_notMem_tsupport hp, ofReal_zero]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := μ) (F := fun z p => (g p : ℂ) * (c * (1 - b z p)⁻¹)) (F' := fun z p => (g p : ℂ) * (c * (b' z p / (1 - b z p) ^ 2)))
    (bound := fun _ => max M 0) inB (Eventually.of_forall fun z => (mF z).aestronglyMeasurable) ?_ ?_ (ae_of_all _ fun p z hz => ?_) (integrable_const _) (ae_of_all _ fun p z hz => ?_)
  · exact key.2.differentiableAt.differentiableWithinAt
  · refine (integrable_const (max M' 0)).mono' (mF z0).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ tsupport g
    · exact (hM' p hp).trans (le_max_left _ _)
    · rw [z0g p hp, zero_mul, norm_zero]; exact le_max_right _ _
  · exact (cgc.measurable.mul (((mb' z0).div ((measurable_const.sub (mb z0)).pow_const 2)).const_mul _)).aestronglyMeasurable
  · by_cases hp : p ∈ tsupport g
    · exact (hM (z, p) ⟨hz, hp⟩).trans (le_max_left _ _)
    · rw [z0g p hp, zero_mul, norm_zero]; exact le_max_right _ _
  · by_cases hp : p ∈ tsupport g
    · have h := ((((db z p).const_sub 1).inv (ne z (BD hz) p hp)).const_mul c).const_mul (g p : ℂ)
      refine h.congr_deriv ?_
      rw [neg_neg]
    · simp only [z0g p hp, zero_mul]; exact hasDerivAt_const _ _

/-- The times at which the moved function is at positive Euclidean time. -/
def Dom (g : C(FlatTriviality.S4, ℝ)) : Set ℂ := {z | ∀ p ∈ tsupport g, 0 < Real.cos z.im * (p : R5) 0 + Real.sin z.im * (p : R5) 4}

lemma supp_cpt (g : C(FlatTriviality.S4, ℝ)) : IsCompact (tsupport g) := (isClosed_tsupport _).isCompact

lemma dom_open (g : C(FlatTriviality.S4, ℝ)) : IsOpen (Dom g) := by
  have c0 : ∀ i : Fin 5, Continuous fun x : ℂ × FlatTriviality.S4 => (x.2 : R5) i := fun i => ((EuclideanSpace.proj i : R5 →L[ℝ] ℝ).continuous.comp continuous_subtypeVal).comp continuous_snd
  have c : Continuous fun x : ℂ × FlatTriviality.S4 => Real.cos x.1.im * (x.2 : R5) 0 + Real.sin x.1.im * (x.2 : R5) 4 :=
    ((Real.continuous_cos.comp (continuous_im.comp continuous_fst)).mul (c0 0)).add ((Real.continuous_sin.comp (continuous_im.comp continuous_fst)).mul (c0 4))
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h := (supp_cpt g).eventually_forall_of_forall_eventually (x₀ := z) (P := fun z p => 0 < Real.cos z.im * (p : R5) 0 + Real.sin z.im * (p : R5) 4) fun p hp =>
    c.continuousAt.eventually (lt_mem_nhds (hz p hp))
  exact h

lemma turn_supp (θ : ℝ) (g : C(FlatTriviality.S4, ℝ)) {p : FlatTriviality.S4} : p ∈ tsupport g ↔ rp θ p ∈ tsupport (turn (rotS θ) g) := by
  have h : tsupport (turn (rotS θ) g) = (DSTriviality.S4.tmH (rotS θ)) ⁻¹' tsupport g := tsupport_comp_eq_preimage g (DSTriviality.S4.tmH (rotS θ))
  have e : DSTriviality.S4.tmH (rotS θ) (rp θ p) = p := (DSTriviality.S4.tmH (rotS θ)).apply_symm_apply p
  rw [h, mem_preimage, e]

lemma dom_iff (g : C(FlatTriviality.S4, ℝ)) (z : ℂ) : z ∈ Dom g ↔ PosS (turn (rotS z.im) g) := by
  constructor
  · intro h p hp
    have e : rp z.im (DSTriviality.S4.tm (rotS z.im) p) = p := (DSTriviality.S4.tmH (rotS z.im)).symm_apply_apply p
    rw [← e] at hp ⊢
    exact h _ ((turn_supp z.im g).2 hp)
  · intro h p hp
    exact h ((turn_supp z.im g).1 hp)

lemma dom_tube {g : C(FlatTriviality.S4, ℝ)} {z : ℂ} (hz : z ∈ Dom g) {p : FlatTriviality.S4} (hp : p ∈ tsupport g) : Tube .dS (bc z (sphereE.pt p)) := by
  have e : bc z (sphereE.pt p) = mv (boost z.re) (sphereE.pt (rp z.im p)) := by
    rw [bc_real, ← bc_rot, bc_add]; congr 1; rw [mul_comm]; exact (re_add_im z).symm
  rw [e]
  exact iso_tube (boost_isom _) (sph_tube (hz p hp))

section
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : C(FlatTriviality.S4, ℝ) → K}

/-- The moved vector. -/
noncomputable def ro (q : C(FlatTriviality.S4, ℝ) → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (g : C(FlatTriviality.S4, ℝ)) (z : ℂ) : K := U (boost z.re) (q (turn (rotS z.im) g))

variable (P : Particle .dS wDS 0 sphereE k w U q)
include P

lemma boost_ug : UGroup fun s => U (boost s) := by
  have g := particle_grp P isom_one
  have tb : ∀ s, time 1 s = boost s := fun s => by unfold time; rw [inv_one, Matrix.one_mul, Matrix.mul_one]
  simpa only [tb] using g

/-- The inner products with the vectors of complex points. -/
lemma ro_ip {g : C(FlatTriviality.S4, ℝ)} {z : ℂ} (hz : z ∈ Dom g) {V : Fin 5 → ℂ} (hV : Tube .dS V) :
    inner ℂ (k V) (ro q U g z) = ∫ p, (g p : ℂ) * wDS (formC .dS (bc z (sphereE.pt p)) (bar V)) ∂area := by
  have pos := (dom_iff g z).1 hz
  have h : inner ℂ (k V) (ro q U g z) = ∫ p, (turn (rotS z.im) g p : ℂ) * wDS (formC .dS (bc z.re (sphereE.pt p)) (bar V)) ∂area := by
    unfold ro
    rw [← (boost_ug P).adj]
    refine ((P.q_inner _ pos).2 _).trans (integral_congr_ae (ae_of_all _ fun p => ?_))
    change ((turn (rotS z.im) g p : ℝ) : ℂ) * _ = _
    by_cases h0 : turn (rotS z.im) g p = 0
    · simp only [h0, ofReal_zero, zero_mul]
    have t := (P.q_inner _ pos).1 p h0
    simp only
    rw [(boost_ug P).adj, (P.U_k _ _ (boost_isom _) t).2, P.k_inner _ _ hV (P.U_k _ _ (boost_isom _) t).1, bc_real]
  rw [h, ← ((DSTriviality.S4.area_turn (rotS z.im).symm).integral_comp (DSTriviality.S4.tmH (rotS z.im).symm).measurableEmbedding)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have e1 : turn (rotS z.im) g (rp z.im p) = g p := congrArg g ((DSTriviality.S4.tmH (rotS z.im)).apply_symm_apply p)
  have e2 : bc z.re (sphereE.pt (rp z.im p)) = bc z (sphereE.pt p) := by
    rw [← bc_rot, bc_add]; congr 1; rw [mul_comm]; exact re_add_im z
  change ((turn (rotS z.im) g (rp z.im p) : ℝ) : ℂ) * wDS (formC .dS (bc z.re (sphereE.pt (rp z.im p))) (bar V)) = _
  rw [e1, e2]

/-- Holomorphy of these inner products. -/
lemma ro_holo0 (g : C(FlatTriviality.S4, ℝ)) {V : Fin 5 → ℂ} (hV : Tube .dS V) : DifferentiableOn ℂ (fun z => inner ℂ (k V) (ro q U g z)) (Dom g) := by
  refine DifferentiableOn.congr ?_ fun z hz => ro_ip P hz hV
  set b : ℂ → FlatTriviality.S4 → ℂ := fun z p => formC .dS (bc z (sphereE.pt p)) (bar V) with hb
  set b' : ℂ → FlatTriviality.S4 → ℂ := fun z p => -((Complex.sinh z * sphereE.pt p 0 + Complex.cosh z * sphereE.pt p 4) * bar V 0) +
    (Complex.cosh z * sphereE.pt p 0 + Complex.sinh z * sphereE.pt p 4) * bar V 4 with hb'
  have cp : ∀ i, Continuous fun x : ℂ × FlatTriviality.S4 => sphereE.pt x.2 i := fun i => (continuous_apply i).comp (sph_pt.comp continuous_snd)
  have cc : Continuous fun x : ℂ × FlatTriviality.S4 => Complex.cosh x.1 := Complex.continuous_cosh.comp continuous_fst
  have cs : Continuous fun x : ℂ × FlatTriviality.S4 => Complex.sinh x.1 := Complex.continuous_sinh.comp continuous_fst
  have cb : Continuous fun x : ℂ × FlatTriviality.S4 => b x.1 x.2 := by
    have c0 := cp 0; have c1 := cp 1; have c2 := cp 2; have c3 := cp 3; have c4 := cp 4
    simp only [hb, formC, bc, Matrix.cons_val]
    exact (((((((cc.mul c0).add (cs.mul c4)).mul_const _).neg).add (c1.mul_const _)).add (c2.mul_const _)).add (c3.mul_const _)).add
      (continuous_const.mul (((cs.mul c0).add (cc.mul c4)).mul_const _))
  have cb' : Continuous fun x : ℂ × FlatTriviality.S4 => b' x.1 x.2 := by
    have c0 := cp 0; have c4 := cp 4
    exact ((((cs.mul c0).add (cc.mul c4)).mul_const _).neg).add (((cc.mul c0).add (cs.mul c4)).mul_const _)
  have db : ∀ z p, HasDerivAt (fun z => b z p) (b' z p) z := fun z p => by
    have c := Complex.hasDerivAt_cosh z
    have s := Complex.hasDerivAt_sinh z
    simp only [hb, hb', formC, bc, Matrix.cons_val, Space.sgn, ofReal_one, one_mul]
    have h := ((((((((c.mul_const (sphereE.pt p 0)).add (s.mul_const (sphereE.pt p 4))).mul_const (bar V 0)).neg).add_const (sphereE.pt p 1 * bar V 1)).add_const (sphereE.pt p 2 * bar V 2)).add_const
      (sphereE.pt p 3 * bar V 3))).add (((s.mul_const (sphereE.pt p 0)).add (c.mul_const (sphereE.pt p 4))).mul_const (bar V 4))
    exact h
  have ne : ∀ z ∈ Dom g, ∀ p ∈ tsupport g, 1 - b z p ≠ 0 := fun z hz p hp => by
    have := ker_ne hV (dom_tube hz hp)
    rwa [Space.sgn, ofReal_one] at this
  have pi1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have wc : ∀ x, wDS x = (1 / (8 * Real.pi ^ 2) / (NS : ℂ)) * (1 - x)⁻¹ := fun x => by
    unfold wDS; change _ / (NS : ℂ) = _; simp only [mul_inv, div_eq_mul_inv]; ring
  simp only [wc]
  exact param_holo g.continuous (supp_cpt g) cb cb' db (dom_open g) ne _

/-- A bound for the norm. -/
lemma ro_bdd (g : C(FlatTriviality.S4, ℝ)) : ∃ C : ℝ, ∀ z ∈ Dom g, ‖ro q U g z‖ ≤ C := by
  refine ⟨√(sphCov 1 1 * 0 + (∫ z : FlatTriviality.S4 × FlatTriviality.S4, ‖g‖ * ‖g‖ * green z.1 z.2 ∂area.prod area) / NS), fun z hz => ?_⟩
  have pos := (dom_iff g z).1 hz
  have h := congrArg Complex.re (P.q_cov _ _ pos pos)
  have h' : ‖q (turn (rotS z.im) g)‖ ^ 2 = sphCov (turn flipS (turn (rotS z.im) g)) (turn (rotS z.im) g) := by
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans h
  unfold ro
  rw [(boost_ug P).norm]
  refine Real.le_sqrt_of_sq_le ?_
  rw [h', mul_zero, zero_add]
  refine div_le_div_of_nonneg_right (integral_mono (sphCov_int _ _) (DSTriviality.S4.green_int.const_mul _) fun x => ?_) NS_pos.le
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by simp only [green]; positivity)
  rw [abs_mul]
  exact mul_le_mul (g.norm_coe_le_norm _) (g.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)

/-- **Holomorphy.** -/
theorem ro_holo (g : C(FlatTriviality.S4, ℝ)) (χ : K) : DifferentiableOn ℂ (fun z => inner ℂ χ (ro q U g z)) (Dom g) := by
  obtain ⟨C, hC⟩ := ro_bdd P g
  refine holo_dense P.k_dense (dom_open g) hC ?_ χ
  rintro _ ⟨V, hV, rfl⟩
  exact ro_holo0 P g hV

/-- The vector of the function `0`. -/
lemma q_zero : q 0 = 0 := by
  have h0 : PosS (0 : C(FlatTriviality.S4, ℝ)) := fun p hp => by simp [tsupport] at hp
  refine ext_inner_left ℂ fun x => ?_
  refine ((P.q_inner _ h0).2 x).trans ?_
  rw [inner_zero_right]
  refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
  change ((0 : ℝ) : ℂ) * _ = 0
  rw [ofReal_zero, zero_mul]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H} {Φ : TestFn → H →L[ℂ] H}

lemma expVec_zero : expVec q e 0 = e 0 := by
  have c : sphCov 0 0 = 0 := by simp [sphCov]
  rw [expVec, q_zero P, c]; simp

/-- **The time of the observer is the continuation of the angle.** -/
theorem tie (F : FreeTheory .dS sphereE w U q e Γ Φ) (f g : C(FlatTriviality.S4, ℝ)) {θ₀ : ℝ} (hg : ∀ θ ∈ Icc 0 θ₀, PosS (turn (rotS θ) g)) :
    ∃ 𝓕 : ℂ → ℂ, ContinuousOn 𝓕 (strip θ₀) ∧ DifferentiableOn ℂ 𝓕 (strip' θ₀) ∧ (∃ C : ℝ, ∀ z ∈ strip θ₀, ‖𝓕 z‖ ≤ C) ∧
      ∀ θ ∈ Icc 0 θ₀, ∀ s : ℝ, 𝓕 (s + I * θ) = inner ℂ (expVec q e f) (Γ (time 1 s) (expVec q e (turn (rotS θ) g))) := by
  have sub : strip θ₀ ⊆ Dom g := fun z hz => (dom_iff g z).2 (hg _ hz)
  obtain ⟨C, hC⟩ := ro_bdd P g
  have hol := ro_holo P g (q f)
  refine ⟨fun z => ((Real.exp (-(sphCov f f) / 2) : ℂ) * (Real.exp (-(sphCov g g) / 2) : ℂ)) * cexp (inner ℂ (q f) (ro q U g z)), continuousOn_const.mul (hol.continuousOn.mono sub).cexp,
    (hol.mono ((strip'_sub _).trans sub)).cexp.const_mul _, ⟨‖(Real.exp (-(sphCov f f) / 2) : ℂ) * (Real.exp (-(sphCov g g) / 2) : ℂ)‖ * Real.exp (‖q f‖ * C), fun z hz => ?_⟩, fun θ _ s => ?_⟩
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_exp]
    exact Real.exp_le_exp.2 ((re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC z (sub hz)) (norm_nonneg _))))
  · have t1 : time 1 s = boost s := by unfold time; rw [inv_one, Matrix.one_mul, Matrix.mul_one]
    have z1 : ((s : ℂ) + I * θ).re = s := by simp
    have z2 : ((s : ℂ) + I * θ).im = θ := by simp
    have c : sphCov (turn (rotS θ) g) (turn (rotS θ) g) = sphCov g g := DSTriviality.S4.sphCov_turn _ _ _
    simp only [ro, z1, z2]
    rw [t1, expVec, expVec, c, map_smul, F.Γ_e _ (boost_isom s), inner_smul_left, inner_smul_right, F.e_inner, conj_ofReal, map_smul, inner_smul_left, inner_smul_right, conj_I, mul_assoc]
    congr 3
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

end

end RealTime.Kms
