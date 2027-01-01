import RealTime.DsMCov

/-!
# The free field of every mass on de Sitter space

`continuesM`: for every `M² > 0` and `r > 0` the field on the sphere with covariance `r ∬ f g FM m (p·q)` continues to the free field of mass `M` in real time.
-/

open MeasureTheory Filter Topology DSTriviality.Mink FlatTriviality
open scoped RealInnerProductSpace ComplexConjugate ContDiff Matrix

namespace RealTime.DsM

variable {m r : ℝ}

/-- The Klein-Gordon equation. -/
lemma kgM (km : kap m < 3 / 2) (r : ℝ) : KGM m (dSW m r) := by
  refine ⟨fun b => r * (C3 * (3 / 2 * Ia m (5 / 2) b)), fun b => r * (C3 * (3 / 2 * (5 / 2 * Ia m (7 / 2) b))), fun b hb => ?_⟩
  have hb : b ∈ Cut := Cut_iff.2 hb
  refine ⟨?_, ?_, ?_⟩
  · refine (((Ia_der km hb).const_mul (C3 : ℂ)).const_mul (r : ℂ)).congr_deriv ?_
    norm_num
  · refine ((((Ia_der (a := 5 / 2) (by linarith) hb).const_mul (3 / 2 : ℂ)).const_mul (C3 : ℂ)).const_mul (r : ℂ)).congr_deriv ?_
    norm_num
  · have := Ia_ode km hb
    rw [dSW_eq, FM]; linear_combination (r : ℂ) * C3 * this

/-- The factor. -/
noncomputable def sq (r : ℝ) : ℂ := (√r : ℝ)

lemma sq_mul (h : 0 < r) : conj (sq r) * sq r = r := by
  unfold sq; rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h.le]

lemma sq_ne (h : 0 < r) : sq r ≠ 0 := by unfold sq; exact_mod_cast (Real.sqrt_pos.2 h).ne'

lemma sl (a : ℂ) (φ ψ : Ks m) : inner ℂ (a • φ) ψ = conj a * inner ℂ φ ψ := inner_smul_left (𝕜 := ℂ) (E := Ks m) φ ψ a
lemma sr (a : ℂ) (φ ψ : Ks m) : inner ℂ φ (a • ψ) = a * inner ℂ φ ψ := inner_smul_right (𝕜 := ℂ) (E := Ks m) φ ψ a

lemma sq_ip (h : 0 < r) (φ ψ : Ks m) : inner ℂ (sq r • φ) (sq r • ψ) = r * inner ℂ φ ψ := by
  rw [sl, sr, ← mul_assoc, sq_mul h]

lemma sq_dense (h : 0 < r) {ι : Type*} {v : ι → Ks m} {s : Set ι} (d : ∀ ψ : Ks m, (∀ i ∈ s, inner ℂ (v i) ψ = 0) → ψ = 0) : Dense (Submodule.span ℂ ((fun i => sq r • v i) '' s) : Set (Ks m)) :=
  dense_of_orth fun ψ k => d ψ fun i hi => by
    have : inner ℂ (sq r • v i) ψ = 0 := k _ ⟨i, hi, rfl⟩
    rw [sl] at this
    exact (mul_eq_zero.1 this).resolve_left ((map_ne_zero _).2 (sq_ne h))

/-- The half-sphere. -/
def hlf : Set FlatTriviality.S4 := {p | 0 < (p : R5) 0}

lemma hlf_open : IsOpen hlf := isOpen_lt continuous_const (by fun_prop)

lemma kS_cont (km : kap m < 3 / 2) (r : ℝ) : ContinuousOn (fun p : FlatTriviality.S4 => sq r • kd m (sphereE.pt p)) hlf := by
  have a : ContinuousOn (kd m) {Z | Tube .dS Z} := continuousOn_iff_continuous_domRestrict.2 (kd_cont km)
  have b : ContinuousOn (fun p : FlatTriviality.S4 => sphereE.pt p) hlf := Continuous.continuousOn sph_pt
  have c : ∀ p ∈ hlf, Tube .dS (sphereE.pt p) := fun p hp => sph_tube hp
  exact (continuous_const_smul (T := Ks m) (sq r)).comp_continuousOn (a.comp b c)

lemma tst_of {f : C(FlatTriviality.S4, ℝ)} (h : tsupport f ⊆ hlf) : Tst hlf f := ⟨f.continuous, HasCompactSupport.of_compactSpace _, h⟩

instance : Measure.IsOpenPosMeasure area := inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure R5).toSphere)

lemma area_fin : ∀ C, IsCompact C → C ⊆ hlf → area C < ⊤ := fun C _ _ => measure_lt_top _ C

/-- The vector of a Euclidean test function. -/
noncomputable def qM (m r : ℝ) (f : C(FlatTriviality.S4, ℝ)) : Ks m := Qv area (fun p => sq r • kd m (sphereE.pt p)) f

lemma qM_ip (km : kap m < 3 / 2) (r : ℝ) {f : C(FlatTriviality.S4, ℝ)} (hf : tsupport f ⊆ hlf) (x : Ks m) : inner ℂ x (qM m r f) = ∫ p, (f p : ℂ) * inner ℂ x (sq r • kd m (sphereE.pt p)) ∂area :=
  Qv_ip hlf_open area_fin (kS_cont km r) (tst_of hf) x

lemma qM_cov (km : kap m < 3 / 2) (r0 : 0 < r) {f g : C(FlatTriviality.S4, ℝ)} (hf : tsupport f ⊆ hlf) (hg : tsupport g ⊆ hlf) : inner ℂ (qM m r f) (qM m r g) = ((r * cvM m (turn flipS f) g : ℝ) : ℂ) := by
  unfold qM
  rw [Qv_ip2 hlf_open area_fin (kS_cont km r) (tst_of hf) (tst_of hg), Complex.ofReal_mul, ← cvM_refl m hf hg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  by_cases h1 : f z.1 = 0
  · simp [h1]
  by_cases h2 : g z.2 = 0
  · simp [h2]
  have t1 : Tube .dS (sphereE.pt z.1) := sph_tube (hf (subset_tsupport _ h1))
  have t2 : Tube .dS (sphereE.pt z.2) := sph_tube (hg (subset_tsupport _ h2))
  rw [sq_ip r0, kd_ip km t1 t2]
  exact mul_left_comm _ _ _

lemma qM_dense (km : kap m < 3 / 2) (r0 : 0 < r) : Dense (Submodule.span ℂ (qM m r '' {f | tsupport f ⊆ hlf}) : Set (Ks m)) := dense_of_orth fun ψ h => by
  refine sph_orthM km fun p hp => ?_
  have : inner ℂ ψ (sq r • kd m (sphereE.pt p)) = 0 := Qv_orth (ν := area) hlf_open area_fin (fun V Vo _ ne => (Vo.measure_pos area ne).ne') (kS_cont km r) (ψ := ψ) (fun f hf => by
    have : inner ℂ (Qv area (fun p => sq r • kd m (sphereE.pt p)) f) ψ = 0 := h _ ⟨(⟨f, hf.1⟩ : C(FlatTriviality.S4, ℝ)), hf.2.2, rfl⟩
    rw [← inner_conj_symm, this, map_zero]) (y := p) hp
  rw [sr] at this
  exact (mul_eq_zero.1 this).resolve_left (sq_ne r0)

lemma Apart_sl {f g : TestFn} (h : Apart .dS f g) : Sl f.1 g.1 := fun X hX Y hY pX pY => by
  have := h X hX Y hY pX pY
  simp only [Pt, form, Space.sgn, Pi.sub_apply] at this pX pY ⊢
  linarith

theorem particleM (km : kap m < 3 / 2) (r0 : 0 < r) : Particle .dS (dSW m r) 0 (sphereM m r) (fun Z => sq r • kd m Z) (fun f => sq r • wd m f) (UM m) (qM m r) where
  k_inner V Z hV hZ := by rw [sq_ip r0, kd_ip km hV hZ, dSW_eq]; rfl
  k_dense := sq_dense r0 fun ψ h => kd_orth fun Z hZ => h Z hZ
  w_inner f Z hZ := by
    have e : ∀ X, (f.1 X : ℂ) * dSW m r (formC .dS (real X) (bar Z)) = r * ((f.1 X : ℂ) * wk m Z X) := fun X => by rw [dSW_eq]; simp only [wk]; ring_nf; rfl
    simp only [e]
    exact ⟨(wk_int km f.2 hZ).const_mul _, by rw [sq_ip r0, wd_ip km f Z hZ, integral_const_mul]⟩
  w_add f g := by rw [wd_add km, smul_add]
  w_smul c f := by rw [wd_smul km, smul_comm]
  w_dense := by
    rw [← Set.image_univ]; exact sq_dense r0 fun ψ h => wd_orth km fun f => h f trivial
  w_apart f g s := by
    rw [sq_ip r0, wd_apart km (Apart_sl s), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [dSW_eq]; ring)
  U_unitary Λ l φ ψ := UM_iso km l φ ψ
  U_one := UM_one km
  U_mul Λ M l n := ⟨isom_mul l n, UM_mul km l n⟩
  U_cont ψ := UM_cont km ψ
  U_k Λ Z l hZ := ⟨iso_tube l hZ, by rw [map_smul, UM_kd km l hZ]⟩
  carried Λ f l := by obtain ⟨f', h⟩ := exists_move l f; exact ⟨f', fun X _ => h X⟩
  cov Λ f f' l h := by rw [map_smul, wd_cov km l h]
  energy h := by cases h
  q_inner := fun (f : C(FlatTriviality.S4, ℝ)) (hf : tsupport f ⊆ hlf) => ⟨fun p hp => sph_tube (hf (subset_tsupport f hp)), qM_ip km r hf⟩
  q_cov := fun (f g : C(FlatTriviality.S4, ℝ)) (hf : tsupport f ⊆ hlf) (hg : tsupport g ⊆ hlf) => (qM_cov km r0 hf hg).trans (congrArg Complex.ofReal (cov_eq m r (turn flipS f) g).symm)
  q_dense := qM_dense km r0

lemma cov_alg (km : kap m < 3 / 2) (r : ℝ) (f g : C(FlatTriviality.S4, ℝ)) :
    (sphereM m r).cov (g - turn flipS f) (g - turn flipS f) = (sphereM m r).cov g g + (sphereM m r).cov f f - 2 * (sphereM m r).cov (turn flipS f) g := by
  have a := cov_eq m r (g - turn flipS f) (g - turn flipS f)
  rw [cvM_alg km] at a
  refine a.trans ?_
  rw [cov_eq m r g g, cov_eq m r f f, cov_eq m r (turn flipS f) g]; ring

/-- **The free field of mass `M` in real time.** -/
theorem continuesM (h0 : 0 < m) (r0 : 0 < r) : ContinuesM m (dSW m r) (sphereM m r) := by
  have km := kap_lt h0
  have P := particleM km r0
  obtain ⟨H, i1, i2, i3, e, F⟩ := exists_fock (Ks m)
  let R : Submodule ℝ (Ks m) :=
    { carrier := qM m r '' {f | tsupport f ⊆ hlf}
      add_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f + g, (tsupport_add f g).trans (Set.union_subset hf hg), Qv_add hlf_open area_fin (kS_cont km r) (tst_of hf) (tst_of hg)⟩
      zero_mem' := ⟨0, by simp, by simp [qM, Qv]⟩
      smul_mem' := by
        rintro c _ ⟨f, hf, rfl⟩
        exact ⟨c • f, (closure_mono (Function.support_const_smul_subset c f)).trans hf, (Qv_smul c f).trans (Complex.coe_smul c _)⟩ }
  have re : ∀ f g, Apart .dS f g → (inner ℂ (sq r • wd m f) (sq r • wd m g)).im = 0 := fun f g s => by
    rw [sq_ip r0, Complex.im_ofReal_mul, wd_im km (Apart_sl s), mul_zero]
  exact ⟨kgM km r, Ks m, inferInstance, inferInstance, inferInstance, _, _, _, _, P, H, i1, i2, i3, e, _, _, free_theory P (UM_decay km) re R rfl (fun f g _ _ => cov_alg km r f g) F⟩

theorem all_masses : DeSitterAllMasses := fun _ _ h r0 => continuesM h r0

end RealTime.DsM
