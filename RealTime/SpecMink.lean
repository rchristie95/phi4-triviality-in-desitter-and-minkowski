import RealTime.SpecPvm
import RealTime.SpecModel

/-!
# Translations of the massless field as multiplication by waves

In the one-particle space `L²(d³p/2|p|)` a translation is multiplication by `exp(i (a₀|p| - 𝐚·p))`.  In the model `SpecModel.lean` of the Fock space it is multiplication by the wave of the total
momentum `tot` (`gam_wave`).
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

instance cone_sf : SigmaFinite FlatTriviality.cone := by unfold FlatTriviality.cone; infer_instance

lemma vol_ac : (volume : Measure Mom) ≪ FlatTriviality.cone := by
  unfold FlatTriviality.cone
  refine withDensity_absolutelyContinuous' (by fun_prop) ?_
  have : ∀ᵐ p : Mom, p ≠ 0 := by
    have : (volume : Measure Mom) {0} = 0 := measure_singleton _
    exact measure_eq_zero_iff_ae_notMem.1 this
  filter_upwards [this] with p hp
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]; have := norm_pos_iff.2 hp; positivity

lemma cone_null {S : Set Mom} (h : (volume : Measure Mom) S = 0) : FlatTriviality.cone S = 0 := withDensity_absolutelyContinuous _ _ h

instance cone_open : FlatTriviality.cone.IsOpenPosMeasure := vol_ac.isOpenPosMeasure

lemma four_cont : Continuous fourMom := by unfold fourMom; fun_prop

lemma wave_eq (a : Fin 4 → ℝ) (p : Mom) : wave a p = wv a (fourMom p) := by
  unfold wave wv mdot fourMom; congr 3
  simp only [spatial, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp; ring

lemma spatial_four (p : Mom) : spatial (fourMom p) = p := by ext i; fin_cases i <;> simp [spatial, fourMom]

variable {k : Test → OnePart} {w : Schw → OnePart} {U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart} {E₁ : ℂ → OnePart →L[ℂ] OnePart}

lemma one_wave (O : OneParticle k w U E₁) (a : Fin 4 → ℝ) (ψ : OnePart) : U a 1 ψ =ᵐ[FlatTriviality.cone] fun p => wv a (fourMom p) * ψ p := by
  have l : Lorentz 1 := ⟨by simp, by simp⟩
  filter_upwards [O.U_eq a 1 l ψ] with p h
  rw [h, wave_eq, act, inv_one, Matrix.one_mulVec, spatial_four]

/-- The total momentum. -/
noncomputable def tot (x : Conf Mom) : Fin 4 → ℝ := ∑ i, fourMom (x.2 i)

lemma tot_meas : Measurable tot := conf_meas fun n => by
  have : Continuous fun p : Fin n → Mom => ∑ i, fourMom (p i) := continuous_finsetSum _ fun i _ => four_cont.comp (continuous_apply i)
  exact this.measurable

lemma wv_add (a p q : Fin 4 → ℝ) : wv a (p + q) = wv a p * wv a q := by
  unfold wv; rw [← Complex.exp_add]; congr 1; simp only [mdot, Pi.add_apply]; push_cast; ring

lemma wv_zero (a : Fin 4 → ℝ) : wv a 0 = 1 := by unfold wv mdot; simp

lemma wv_tot (a : Fin 4 → ℝ) (x : Conf Mom) : wv a (tot x) = pr (fun p => wv a (fourMom p)) x := by
  unfold tot pr
  induction (Finset.univ : Finset (Fin x.1)) using Finset.cons_induction with
  | empty => simp [wv_zero]
  | cons i s h ih => rw [Finset.sum_cons, Finset.prod_cons, wv_add, ih]

lemma pr_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {f g : X → ℂ} (h : f =ᵐ[μ] g) : pr f =ᵐ[cm μ] pr g := by
  refine Measure.ae_sum_iff.2 fun n => ?_
  refine Measure.ae_smul_measure ?_ _
  have h' : ∀ᵐ p ∂Measure.pi fun _ : Fin n => μ, ∀ i, f (p i) = g (p i) := by
    refine ae_all_iff.2 fun i => ?_
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae h
  have me : MeasurableEmbedding fun p : Fin n → X => (⟨n, p⟩ : Conf X) := ⟨fun p q h => by simpa using h, mk_meas n, fun S hS => by
    refine MeasurableSpace.measurableSet_iInf.2 fun m => ?_
    change MeasurableSet ((fun p : Fin m → X => (⟨m, p⟩ : Conf X)) ⁻¹' _)
    by_cases e : m = n
    · subst e; rwa [Set.preimage_image_eq _ fun p q h => by simpa using h]
    · convert MeasurableSet.empty
      ext p; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨q, _, hq⟩; exact e (congrArg Sigma.fst hq).symm⟩
  rw [me.ae_map_iff]
  filter_upwards [h'] with p hp
  exact Finset.prod_congr rfl fun i _ => hp i

/-- **A translation of the Fock space multiplies by the wave of the total momentum.** -/
theorem gam_wave {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : OnePart → H} (F : Fock e) {J : H →ₗᵢ[ℂ] Lp ℂ 2 (cm FlatTriviality.cone)} (hJ : ∀ φ, J (e φ) = jv FlatTriviality.cone φ)
    {V : OnePart →L[ℂ] OnePart} {G : H →L[ℂ] H} (hG : ∀ φ, G (e φ) = e (V φ)) {a : Fin 4 → ℝ} (hV : ∀ ψ, V ψ =ᵐ[FlatTriviality.cone] fun p => wv a (fourMom p) * ψ p) (x : H) :
    J (G x) =ᵐ[cm FlatTriviality.cone] fun y => wv a (tot y) * J x y := by
  obtain ⟨M, hM⟩ := exists_mul (cm FlatTriviality.cone) (F := fun y => wv a (tot y)) ((wv_cont a).measurable.comp tot_meas) fun y => (wv_norm a _).le
  have : J.toContinuousLinearMap.comp G = M.comp J.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on F.dense ?_
    rintro _ ⟨φ, rfl⟩
    change J (G (e φ)) = M (J (e φ))
    rw [hG, hJ, hJ]
    refine Lp.ext ?_
    filter_upwards [jv_ae _ (V φ), hM (jv _ φ), jv_ae _ φ, pr_ae (hV φ)] with y h1 h2 h3 h4
    rw [h1, h2, h3, h4, wv_tot, pr_mul]
  have e : J (G x) = M (J x) := congrArg (fun A => A x) this
  rw [e]; exact hM _

end RealTime.Spec
