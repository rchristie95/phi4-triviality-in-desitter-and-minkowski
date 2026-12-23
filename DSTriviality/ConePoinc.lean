module

public import DSTriviality.ConeLorentz
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The unitary representation of the Poincaré group on one-particle space

`(U a Λ ψ)(p) = e^{i(a₀|p| - a·p)} ψ(Λ⁻¹p)`: unitary, `U a Λ U b M = U (a + Λb) (ΛM)`, strongly continuous, and compatible with the time evolution and the
rotations and translations of the Euclidean field.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace ComplexConjugate Matrix

namespace DSTriviality.Mink

open Flat FlatTriviality OS

/-- `e^{i(a₀|p| - a·p)}`. -/
noncomputable def ph (a : Fin 4 → ℝ) (p : P) : ℂ := Complex.exp (Complex.I * ((a 0 * ‖p‖ - ⟪sp a, p⟫ : ℝ) : ℂ))

/-- The Lorentz product. -/
def lip (a v : Fin 4 → ℝ) : ℝ := a 0 * v 0 - a 1 * v 1 - a 2 * v 2 - a 3 * v 3

lemma lip_eq (a v : Fin 4 → ℝ) : lip a v = a ⬝ᵥ (eta *ᵥ v) := by
  simp [lip, eta, dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal]; ring

variable {Λ M : Matrix (Fin 4) (Fin 4) ℝ}

lemma Lor.lip (h : Lor Λ) (a v : Fin 4 → ℝ) : lip (Λ *ᵥ a) (Λ *ᵥ v) = lip a v := by
  rw [lip_eq, lip_eq, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc, h.1]

lemma ph_lip (a : Fin 4 → ℝ) (p : P) : ph a p = Complex.exp (Complex.I * (lip a (sh p) : ℂ)) := by
  unfold ph lip; congr 3
  rw [real_inner_comm, inner_sp]; simp [sh]; ring

lemma ph_norm (a : Fin 4 → ℝ) (p : P) : ‖ph a p‖ = 1 := by unfold ph; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma ph_add (a b : Fin 4 → ℝ) (p : P) : ph (a + b) p = ph a p * ph b p := by
  unfold ph; rw [← Complex.exp_add, sp_add, inner_add_left, Pi.add_apply]; congr 1; push_cast; ring

lemma ph_zero (p : P) : ph 0 p = 1 := by
  have : sp 0 = 0 := by ext i; fin_cases i <;> simp [sp]
  simp [ph, this]

lemma ph_conj (a : Fin 4 → ℝ) (p : P) : conj (ph a p) = ph (-a) p := by
  have h : ph (-a) p * ph a p = 1 := by rw [← ph_add, neg_add_cancel, ph_zero]
  have k : conj (ph a p) * ph a p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ph_norm]; simp
  have n : ph a p ≠ 0 := norm_ne_zero_iff.1 (by rw [ph_norm]; exact one_ne_zero)
  exact mul_right_cancel₀ n (k.trans h.symm)

lemma ph_c1 (p : P) : Continuous fun a => ph a p := by
  have := sp_cont
  unfold ph; fun_prop

lemma ph_c2 (a : Fin 4 → ℝ) : Continuous (ph a) := by unfold ph; fun_prop

lemma ph_bst (h : Lor Λ) (b : Fin 4 → ℝ) (p : P) : ph b (bst Λ⁻¹ p) = ph (Λ *ᵥ b) p := by
  rw [ph_lip, ph_lip, sh_bst h.inv, ← h.lip b, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.det, Matrix.one_mulVec]

/-- The representation of the Poincaré group. -/
noncomputable def U (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) : OneP →L[ℂ] OneP := wop (ph a) (bst Λ⁻¹)

lemma ok_U (h : Lor Λ) (a : Fin 4 → ℝ) : Ok (ph a) (bst Λ⁻¹) := ⟨(ph_c2 a).measurable, fun p => (ph_norm a p).le, cone_inv h.inv⟩

lemma U_ae (h : Lor Λ) (a : Fin 4 → ℝ) (ψ : OneP) : U a Λ ψ =ᵐ[cone] fun p => ph a p * ψ (bst Λ⁻¹ p) := wop_ae (ok_U h a) ψ

lemma U_iso (h : Lor Λ) (a : Fin 4 → ℝ) (χ ψ : OneP) : inner ℂ (U a Λ χ) (U a Λ ψ) = inner ℂ χ ψ := wop_iso (ok_U h a) (ph_norm a) χ ψ

lemma U_mul (h : Lor Λ) (k : Lor M) (a b : Fin 4 → ℝ) : U a Λ * U b M = U (a + Λ *ᵥ b) (Λ * M) := by
  have e1 : (fun p => ph a p * ph b (bst Λ⁻¹ p)) = ph (a + Λ *ᵥ b) := by funext p; rw [ph_bst h, ph_add]
  have e2 : bst M⁻¹ ∘ bst Λ⁻¹ = bst (Λ * M)⁻¹ := by funext p; rw [Function.comp, Matrix.mul_inv_rev, bst_mul k.inv h.inv]
  unfold U
  rw [wop_mul (ok_U h a) (ok_U k b), e1, e2]

lemma U_one : U 0 1 = 1 := by
  ext1 ψ
  refine Lp.ext ?_
  filter_upwards [U_ae lor_one 0 ψ] with p hp
  rw [hp, ph_zero, inv_one, bst_one, one_mul]; rfl

lemma lor_one' (a : Fin 4 → ℝ) (ψ : OneP) : U a 1 ψ =ᵐ[cone] fun p => ph a p * ψ p := by
  filter_upwards [U_ae lor_one a ψ] with p hp
  rw [hp, inv_one, bst_one]

/-- The time evolution is the translation in time. -/
lemma U_time (t : ℝ) : U (timeVec (-t)) 1 = mE (Complex.I * t) := by
  ext1 ψ
  refine Lp.ext ?_
  filter_upwards [lor_one' (timeVec (-t)) ψ, mE_ae (z := Complex.I * t) (by simp) ψ] with p a b
  rw [a, b, ph, timeVec_zero, sp_timeVec, inner_zero_left]; congr 2; push_cast; ring

/-- Translations of space. -/
lemma U_space {a : Fin 4 → ℝ} (ha : a 0 = 0) {f : Test} (hf : PosTime f) : U a 1 (nk f) = nk (shift a f) := by
  refine Lp.ext ?_
  filter_upwards [lor_one' a (nk f), nk_ae hf, nk_ae (pos_shift ha.ge hf)] with p h1 h2 h3
  rw [h1, h2, h3, kk_shift]
  have : ph a p = pw a p := by unfold ph pw; rw [ha]; congr 1; push_cast; ring
  rw [this]; ring

/-! ### Strong continuity -/

lemma U_ip (χ ψ : OneP) (a b : Fin 4 → ℝ) : inner ℂ (U a 1 χ) (U b 1 ψ) = ∫ p, conj (χ p) * ψ p * ph (b - a) p ∂cone := by
  rw [ip_eq]
  refine integral_congr_ae ?_
  filter_upwards [lor_one' a χ, lor_one' b ψ] with p h1 h2
  rw [h1, h2, map_mul, ph_conj, sub_eq_neg_add, ph_add]; ring

lemma ph_int_cont {h : P → ℂ} (hi : Integrable h cone) : Continuous fun a => ∫ p, h p * ph a p ∂cone := by
  refine continuous_of_dominated (bound := fun p => ‖h p‖) (fun a => hi.1.mul (ph_c2 a).aestronglyMeasurable) (fun a => ae_of_all _ fun p => ?_) hi.norm (ae_of_all _ fun p => continuous_const.mul (ph_c1 p))
  rw [norm_mul, ph_norm, mul_one]

lemma trans_cont (ψ : OneP) : Continuous fun a => U a 1 ψ := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hi := ip_int ψ ψ
  have e : ∀ b, ‖U b 1 ψ - U a 1 ψ‖ = √(2 * ‖ψ‖ ^ 2 - 2 * (∫ p, conj (ψ p) * ψ p * ph (a - b) p ∂cone).re) := fun b => by
    have n : ∀ b, ‖U b 1 ψ‖ ^ 2 = ‖ψ‖ ^ 2 := fun b => by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), U_iso lor_one]
    rw [← Real.sqrt_sq (norm_nonneg (U b 1 ψ - U a 1 ψ)), @norm_sub_sq ℂ, n, n, U_ip]
    congr 1
    change _ - 2 * Complex.re _ + _ = _
    ring
  simp only [e]
  have c : Continuous fun b => √(2 * ‖ψ‖ ^ 2 - 2 * (∫ p, conj (ψ p) * ψ p * ph (a - b) p ∂cone).re) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp ((ph_int_cont hi).comp (by fun_prop : Continuous fun b => a - b)))))
  have := c.tendsto a
  simp only [sub_self, ph_zero, mul_one] at this
  have z : (∫ p, conj (ψ p) * ψ p ∂cone).re = ‖ψ‖ ^ 2 := by rw [← ip_eq]; exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  rw [z, sub_self, Real.sqrt_zero] at this
  exact this

instance : IsLocallyFiniteMeasure cone := ⟨fun x => by
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  have i := (cone_dec one_pos).2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => (Real.exp_pos _).le)] at i
  set c := ENNReal.ofReal (Real.exp (-(‖x‖ + 1))) with hc
  have c0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have b : c * cone (Metric.ball x 1) ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (-1 * ‖p‖)) ∂cone := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono (by fun_prop) fun p hp => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans (setLIntegral_le_lintegral _ _)
    have h1 : ‖p - x‖ < 1 := by simpa [dist_eq_norm] using hp
    have := norm_sub_norm_le p x; linarith
  exact ENNReal.lt_top_of_mul_ne_top_right (b.trans_lt i).ne c0⟩

/-- Composition with measure-preserving maps depends continuously on the map. -/
lemma comp_cont {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X] (μ : Measure X) [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    (G : Y → C(X, X)) (Gc : Continuous G) (mp : ∀ y, MeasurePreserving (G y) μ μ) (ψ : Lp ℂ 2 μ) : Continuous fun y => Lp.compMeasurePreserving (G y) (mp y) ψ := by
  have q : Continuous fun y => ((ψ, ⟨G y, mp y⟩) : Lp ℂ 2 μ × {f : C(X, X) // MeasurePreserving f μ μ}) := continuous_const.prodMk (Gc.subtype_mk mp)
  exact (Lp.compMeasurePreserving_continuous (p := 2) μ μ ℂ ENNReal.ofNat_ne_top).comp q

/-- A strongly continuous family of contractions applied to a continuous family of vectors. -/
lemma strong_comp {Y H : Type*} [TopologicalSpace Y] [NormedAddCommGroup H] [NormedSpace ℂ H] {V : Y → H →L[ℂ] H} {W : Y → H} (le : ∀ y x, ‖V y x‖ ≤ ‖x‖)
    (hV : ∀ x, Continuous fun y => V y x) (hW : Continuous W) : Continuous fun y => V y (W y) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have l := (tendsto_iff_norm_sub_tendsto_zero.1 (hW.tendsto x)).add (tendsto_iff_norm_sub_tendsto_zero.1 ((hV (W x)).tendsto x))
  rw [add_zero] at l
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) l
  have : V y (W y) - V x (W x) = V y (W y - W x) + (V y (W x) - V x (W x)) := by rw [map_sub]; abel
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (le _ _) le_rfl)

lemma lor_cont (ψ : OneP) : Continuous fun Λ : {Λ // Lor Λ} => U 0 Λ.1 ψ := by
  have m1 : Continuous fun Λ : {Λ // Lor Λ} => eta * Λ.1ᵀ * eta := (continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul continuous_const
  have m2 : Continuous fun x : {Λ // Lor Λ} × P => (eta * x.1.1ᵀ * eta) *ᵥ sh x.2 := (m1.comp continuous_fst).matrix_mulVec (sh_cont.comp continuous_snd)
  have m3 : Continuous fun x : {Λ // Lor Λ} × P => sp ((eta * x.1.1ᵀ * eta) *ᵥ sh x.2) := sp_cont.comp m2
  have jc : Continuous fun x : {Λ // Lor Λ} × P => bst x.1.1⁻¹ x.2 := m3.congr fun x => by rw [← x.1.2.inv_eq]; rfl
  let G : {Λ // Lor Λ} → C(P, P) := fun Λ => ⟨bst Λ.1⁻¹, bst_cont _⟩
  have Gc : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ jc
  have k := comp_cont cone G Gc (fun Λ => cone_inv Λ.2.inv) ψ
  refine k.congr fun Λ => ?_
  refine Lp.ext ?_
  filter_upwards [U_ae Λ.2 0 ψ, Lp.coeFn_compMeasurePreserving ψ (cone_inv Λ.2.inv)] with p a b
  rw [a, ph_zero, one_mul]; exact b

lemma U_split {Λ} (h : Lor Λ) (a : Fin 4 → ℝ) (ψ : OneP) : U a Λ ψ = U a 1 (U 0 Λ ψ) := by
  have := U_mul lor_one h a 0
  rw [Matrix.mulVec_zero, add_zero, Matrix.one_mul] at this
  rw [← this]; rfl

/-- **Strong continuity.** -/
lemma U_cont (ψ : OneP) : Continuous fun x : (Fin 4 → ℝ) × {Λ // Lor Λ} => U x.1 x.2.1 ψ := by
  have := strong_comp (V := fun x : (Fin 4 → ℝ) × {Λ // Lor Λ} => U x.1 1) (W := fun x => U 0 x.2.1 ψ) (fun y => wop_le (ok_U lor_one _)) (fun χ => (trans_cont χ).comp continuous_fst)
    ((lor_cont ψ).comp continuous_snd)
  exact this.congr fun x => (U_split x.2.2 x.1 ψ).symm

/-- Matrix elements of translations of space go to zero at infinity. -/
lemma decay (χ ψ : OneP) : Tendsto (fun w : P => inner ℂ χ (U (emb w) 1 ψ)) (cocompact P) (𝓝 0) := by
  have fin : ∀ᵐ p : P, ENNReal.ofReal (1 / (2 * ‖p‖)) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  set h : P → ℂ := fun p => (ENNReal.ofReal (1 / (2 * ‖p‖))).toReal • (conj (χ p) * ψ p) with hh
  have k := tendsto_integral_exp_inner_smul_cocompact h
  have c : Tendsto (fun w : P => (2 * Real.pi)⁻¹ • w) (cocompact P) (cocompact P) := (Homeomorph.smulOfNeZero (2 * Real.pi)⁻¹ (by have := Real.pi_pos; positivity)).isClosedEmbedding.tendsto_cocompact
  refine (k.comp c).congr fun w => ?_
  have e : inner ℂ χ (U (emb w) 1 ψ) = ∫ p, conj (χ p) * ψ p * ph (emb w) p ∂cone := by
    have := U_ip χ ψ 0 (emb w)
    rwa [U_one, sub_zero] at this
  rw [e]
  change _ = ∫ p, _ ∂(volume.withDensity _)
  rw [integral_withDensity_eq_integral_toReal_smul cone_dens fin]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have : Real.fourierChar (-⟪p, (2 * Real.pi)⁻¹ • w⟫) • h p = ph (emb w) p * h p := by
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    have := Real.pi_pos
    rw [sp_emb, real_inner_smul_right, real_inner_comm]
    have h0 : emb w 0 = 0 := rfl
    rw [h0]; push_cast; field_simp; ring
  simp only [Function.comp]
  rw [this]; simp only [hh, Complex.real_smul]; ring

end DSTriviality.Mink
