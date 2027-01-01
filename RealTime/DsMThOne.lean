import RealTime.DsMThOrbit
import RealTime.DsMFree
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Regular

/-!
# The KMS condition for one particle of every mass, in every realisation

`kms_wd`: the KMS condition for the concrete vectors `wd m f`, `f` supported in the static patch.  `Lift` is the isometry from an arbitrary one-particle space into `Ks m`, and `particle_kms` is the KMS
condition in every realisation of `Particle` with the two-point function `dSW m r`, for every observer.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix ContDiff Manifold

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m r : ℝ}

/-- A test function that is supported in the patch on de Sitter space agrees there with one that is supported in the patch everywhere. -/
lemma cut {f : TestFn} (hf : f ∈ patch 1) : ∃ f' : TestFn, (∀ X, Pt .dS X → f.1 X = f'.1 X) ∧ ∀ X ∈ tsupport f'.1, |X 0| < X 4 := by
  have cs : IsClosed (tsupport f.1 ∩ {X | Pt .dS X}) := (isClosed_tsupport f.1).inter (isClosed_eq (form_cont .dS) continuous_const)
  have o : IsOpen {X : Fin 5 → ℝ | |X 0| < X 4} := isOpen_lt (by fun_prop) (by fun_prop)
  have sub : tsupport f.1 ∩ {X | Pt .dS X} ⊆ {X : Fin 5 → ℝ | |X 0| < X 4} := fun X hX => by
    obtain ⟨Y, e, h⟩ := hf X hX.1 hX.2
    rw [Matrix.one_mulVec] at e
    rw [e]; exact h
  obtain ⟨V, oV, AV, VW⟩ := normal_exists_closure_subset cs o sub
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, Fin 5 → ℝ) cs (t := closure V) (AV.trans (interior_maximal subset_closure oV))
  have cχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨⟨fun X => f.1 X * χ X, f.2.1.mul cχ, f.2.2.mul_right⟩, fun X hX => ?_, fun X hX => ?_⟩
  · by_cases k : X ∈ tsupport f.1
    · have : χ X = 1 := (h1.self_of_nhdsSet) X ⟨k, hX⟩
      change _ = f.1 X * χ X
      rw [this, mul_one]
    · change _ = f.1 X * χ X
      rw [image_eq_zero_of_notMem_tsupport k, zero_mul]
  · refine VW (closure_minimal (fun Y hY => ?_) isClosed_closure hX)
    by_contra k
    exact hY (by simp [h0 Y k])

lemma rhc_cont {x : Fin 4 → ℝ} (h : x 0 ≠ 0) : ContinuousAt (rhc .dS) x := by
  refine continuousAt_pi.2 fun i => ?_
  have c : ∀ j : Fin 4, ContinuousAt (fun x : Fin 4 → ℝ => x j) x := fun j => (continuous_apply j).continuousAt
  have k : ContinuousAt (fun x : Fin 4 → ℝ => -1 / x 0) x := continuousAt_const.div (c 0) h
  have l : ContinuousAt (fun x : Fin 4 → ℝ => -x 0 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / x 0) x := (c 0).neg.add ((((c 1).pow 2).add ((c 2).pow 2)).add ((c 3).pow 2) |>.div (c 0) h)
  fin_cases i <;> simp only [rhc, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact (k.sub l).div_const 2
  · exact (c 1).neg.div (c 0) h
  · exact (c 2).neg.div (c 0) h
  · exact (c 3).neg.div (c 0) h
  · exact (k.add l).div_const 2

/-- The support in the chart. -/
lemma patch_chart {f : (Fin 5 → ℝ) → ℝ} (hc : InCh .dS f) (hf : ∀ X ∈ tsupport f, |X 0| < X 4) : InC (gch f) := fun x hx => by
  have x0 := (gch_tf hc).2 x hx
  have mem : rhc .dS x ∈ tsupport f := by
    have := (rhc_cont x0).continuousWithinAt (s := Function.support (gch f)) |>.mem_closure hx (t := Function.support f) fun y hy => by
      have hy : gch f y ≠ 0 := hy
      rw [gch_val] at hy; exact right_ne_zero_of_mul hy
    exact this
  have a := abs_lt.1 (hf _ mem)
  simp only [rhc, Matrix.cons_val] at a
  have s1 : 0 < -1 / x 0 := by linarith [a.1]
  have n : x 0 < 0 := by
    by_contra k
    exact absurd s1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (not_lt.1 k)))
  have s2 : 0 < -x 0 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / x 0 := by linarith [a.2]
  have s3 := mul_neg_of_pos_of_neg s2 n
  rw [add_mul, div_mul_cancel₀ _ x0] at s3
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  have e : ‖sp x‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [sp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  rw [e]; nlinarith

/-- **The orbit of `φ(f)Ω`** for `f` in the static patch. -/
theorem exists_orbit (km : kap m < 3 / 2) {f : TestFn} (hf : f ∈ patch 1) : ∃ g, Tf g ∧ InC g ∧ Wz m g 0 = wd m f := by
  obtain ⟨f', e, s⟩ := cut hf
  have c : InCh .dS f'.1 := ⟨f'.2, fun X hX => by
    have := (abs_lt.1 (s X hX)).1
    change X 0 + X 4 ≠ 0
    linarith⟩
  have ic := patch_chart c s
  obtain ⟨t, n⟩ := gch_tf c
  refine ⟨gch f'.1, t, ic, ?_⟩
  have h1 := isVm_congr (isVm_chart km c) fun X hX => (e X hX).symm
  rw [wd_eq km h1]
  exact Subtype.ext ((Wz_val km t ic ⟨le_rfl, Real.pi_pos.le⟩).trans (vec_zero m _))

/-- **The KMS condition for the concrete vectors.** -/
theorem kms_wd (km : kap m < 3 / 2) {f g : TestFn} (hf : f ∈ patch 1) (hg : g ∈ patch 1) :
    IsKMS (2 * Real.pi) (fun s => inner ℂ (wd m f) (UM m (boost s) (wd m g))) (fun s => inner ℂ (UM m (boost s) (wd m g)) (wd m f)) := by
  obtain ⟨h, t, c, e⟩ := exists_orbit km hf
  obtain ⟨h', t', c', e'⟩ := exists_orbit km hg
  refine (isKMS_of_vectors (boost_grp km) (orbit_sc km t c) (orbit_sc km t' c') Real.pi_pos).congr (fun s => ?_) fun s => ?_
  · rw [e, e']
  · rw [Wz_top km t c t' c' s, e, e']

/-! ### Every realisation -/

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : (sphereM m r).T → K}

/-- An isometry that takes one realisation to the concrete one. -/
structure Lift (m r : ℝ) (J : K →L[ℂ] Ks m) (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) : Prop where
  iso : ∀ x y, inner ℂ (J x) (J y) = inner ℂ x y
  point : ∀ Z, Tube .dS Z → J (k Z) = sq r • kd m Z
  test : ∀ f, J (w f) = sq r • wd m f
  act : ∀ Λ, Isom .dS Λ → ∀ x, J (U Λ x) = UM m Λ (J x)

theorem exists_lift (km : kap m < 3 / 2) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) : ∃ J, Lift m r J k w U := by
  set e : (Tp .dS →₀ ℂ) →ₗ[ℂ] K := Finsupp.linearCombination ℂ fun Z : Tp .dS => k Z.1 with he
  set f : (Tp .dS →₀ ℂ) →ₗ[ℂ] Ks m := Finsupp.linearCombination ℂ fun Z : Tp .dS => sq r • kd m Z.1 with hf
  have ker : ∀ V Z : Tp .dS, inner ℂ (sq r • kd m V.1) (sq r • kd m Z.1) = inner ℂ (k V.1) (k Z.1) := fun V Z => by
    rw [P.k_inner _ _ V.2 Z.2, sq_ip r0, kd_ip km V.2 Z.2, dSW_eq]; rfl
  have ef : ∀ c d, inner ℂ (f c) (f d) = inner ℂ (e c) (e d) := fun c d => by
    simp only [he, hf, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, ker, inner_smul_left, inner_smul_right]
  have de : DenseRange e := by
    have := P.k_dense
    have r : (Set.range e) = (Submodule.span ℂ (k '' {Z | Tube .dS Z}) : Set K) := by
      rw [he, ← LinearMap.coe_range, Finsupp.range_linearCombination]
      congr 2
      ext x; simp
    rw [DenseRange, r]; exact this
  have nm : ∀ c, ‖f c‖ = ‖e c‖ := fun c => by
    have := ef c c
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this)
  set J := f.extendOfNorm e with hJ
  have Je : ∀ c, J (e c) = f c := fun c => LinearMap.extendOfNorm_eq de ⟨1, fun x => by rw [one_mul, nm]⟩ c
  have iso : ∀ x y, inner ℂ (J x) (J y) = inner ℂ x y := fun x y => by
    refine de.induction_on₂ (p := fun x y => inner ℂ (J x) (J y) = inner ℂ x y) ?_ (fun a b => ?_) x y
    · exact isClosed_eq ((J.continuous.comp continuous_fst).inner (J.continuous.comp continuous_snd)) (continuous_fst.inner continuous_snd)
    · rw [Je, Je, ef]
  have pt : ∀ Z, Tube .dS Z → J (k Z) = sq r • kd m Z := fun Z hZ => by
    have := Je (Finsupp.single ⟨Z, hZ⟩ 1)
    simpa [he, hf] using this
  refine ⟨J, iso, pt, fun f => ?_, fun Λ l x => ?_⟩
  · rw [← sub_eq_zero]
    refine kd_orth fun Z hZ => ?_
    have h1 : inner ℂ (sq r • kd m Z) (J (w f)) = inner ℂ (sq r • kd m Z) (sq r • wd m f) := by
      rw [← pt Z hZ, iso, (P.w_inner f Z hZ).2, pt Z hZ, sq_ip r0, wd_ip km f Z hZ, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      simp only [dSW_eq, wk]
      exact mul_left_comm _ _ _
    rw [sl, sl] at h1
    rw [inner_sub_right, mul_left_cancel₀ ((map_ne_zero _).2 (sq_ne r0)) h1, sub_self]
  · refine de.induction_on (p := fun x => J (U Λ x) = UM m Λ (J x)) x (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_
    simp only [he, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [(P.U_k Λ Z.1 l Z.2).2, pt _ Z.2, pt _ (P.U_k Λ Z.1 l Z.2).1, map_smul, UM_kd km l Z.2]

/-! ### The observers -/

lemma inv_isom {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : Isom .dS Λ⁻¹ ∧ Λ * Λ⁻¹ = 1 ∧ Λ⁻¹ * Λ = 1 := by
  obtain ⟨M, m, a, b⟩ := isom_inv l
  have : Λ⁻¹ = M := Matrix.inv_eq_left_inv b
  rw [this]; exact ⟨m, a, b⟩

lemma time_isom {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s : ℝ) : Isom .dS (time Λ s) := isom_mul (isom_mul l (boost_isom s)) (inv_isom l).1

lemma time_mul {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s : ℝ) : time Λ s * Λ = Λ * boost s := by
  unfold time; rw [Matrix.mul_assoc, (inv_isom l).2.2, Matrix.mul_one]

lemma time_add {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (s t : ℝ) : time Λ (s + t) = time Λ s * time Λ t := by
  have h := (inv_isom l).2.2
  unfold time
  rw [boost_add]
  calc Λ * (boost s * boost t) * Λ⁻¹ = Λ * boost s * 1 * boost t * Λ⁻¹ := by simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← h]; simp only [Matrix.mul_assoc]

lemma time_zero {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : time Λ 0 = 1 := by unfold time; rw [boost_zero, Matrix.mul_one, (inv_isom l).2.1]

lemma time_one (s : ℝ) : time 1 s = boost s := by unfold time; rw [inv_one, Matrix.one_mul, Matrix.mul_one]

/-- The time translations of an observer on the one-particle space. -/
lemma particle_grp {W : ℂ → ℂ} {E : Euclid} {q : E.T → K} (P : Particle .dS W 0 E k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : UGroup fun s => U (time Λ s) where
  iso s := P.U_unitary _ (time_isom l s)
  zero := by rw [time_zero l, P.U_one]
  add s t := by rw [(P.U_mul _ _ (time_isom l s) (time_isom l t)).2, time_add l]

/-- A test function in the patch of an observer is moved to the patch of the standard one. -/
lemma patch_pull {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f : TestFn} (hf : f ∈ patch Λ) : ∃ f' ∈ patch 1, Carried .dS Λ f' f := by
  obtain ⟨m, a, b⟩ := inv_isom l
  obtain ⟨t1, t2⟩ := test_comp Λ a b f.2
  refine ⟨⟨_, t1⟩, fun X hX hp => ?_, fun X _ => rfl⟩
  obtain ⟨Y, e, h⟩ := hf _ (t2 X hX) (isom_pt l hp)
  refine ⟨Y, ?_, h⟩
  have := congrArg (fun v => Λ⁻¹ *ᵥ v) e
  simpa [Matrix.mulVec_mulVec, b] using this

/-- **The KMS condition for one particle**, for every realisation and every observer. -/
theorem particle_kms (km : kap m < 3 / 2) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f g : TestFn} (hf : f ∈ patch Λ) (hg : g ∈ patch Λ) :
    IsKMS (2 * Real.pi) (fun s => inner ℂ (w f) (U (time Λ s) (w g))) (fun s => inner ℂ (U (time Λ s) (w g)) (w f)) := by
  obtain ⟨J, L⟩ := exists_lift km r0 P
  obtain ⟨f', f1, cf⟩ := patch_pull l hf
  obtain ⟨g', g1, cg⟩ := patch_pull l hg
  have ug : ∀ s, U (time Λ s) (w g) = U Λ (U (boost s) (w g')) := fun s => by
    rw [← P.cov Λ g' g l cg]
    have h := (P.U_mul _ _ (time_isom l s) l).2
    have h' := (P.U_mul _ _ l (boost_isom s)).2
    rw [time_mul l, ← h'] at h
    exact congrArg (fun A : K →L[ℂ] K => A (w g')) h
  have e1 : ∀ s, inner ℂ (w f) (U (time Λ s) (w g)) = r * inner ℂ (wd m f') (UM m (boost s) (wd m g')) := fun s => by
    rw [ug, ← P.cov Λ f' f l cf, P.U_unitary Λ l, ← L.iso, L.act _ (boost_isom s), L.test, L.test, map_smul, sq_ip r0]
  refine ((kms_wd km f1 g1).const_mul (r : ℂ)).congr (fun s => (e1 s).symm) fun s => ?_
  rw [← inner_conj_symm (U (time Λ s) (w g)), e1, map_mul, conj_ofReal, inner_conj_symm]

end RealTime.DsM.Th
