import RealTime.DsMTwo
import DSTriviality.CurvField

/-!
# The one-particle space of mass `M` and the isometries of de Sitter space

`Ks m` is the closed span of the mode functions in `L²(d³p/2|p|)`, `kd m Z` the vector of a complex point `Z` of de Sitter space.  The inner products are `FM m (Z·V̄)` (`kd_ip`), so the
isometries act by unitary operators `UM m Λ` (`UM_kd`, `UM_iso`, `UM_mul`, `UM_cont`).
-/

open MeasureTheory Filter Topology DSTriviality.Mink DSTriviality.OS FlatTriviality
open scoped RealInnerProductSpace ComplexConjugate Matrix

namespace RealTime.DsM

variable {m : ℝ} {V Z : Fin 5 → ℂ}

/-- The product of two points in the two coordinates. -/
lemma Bb_form (hV : Tube .dS V) (hZ : Tube .dS Z) : Bb (ch .dS V) (ch .dS Z) = formC .dS Z (cj V) := by
  have uz := lc_ne hZ
  have uv : conj (lc .dS V) ≠ 0 := (map_ne_zero _).2 (lc_ne hV)
  have k := ch_ker .dS hZ.1 (V := cj V) (by rw [formC_cj, hV.1, sgn_conj]) uz (by rw [lc_cj]; exact uv)
  rw [lc_cj, ch_cj] at k
  unfold Bb
  change 1 + Qc (fun i => ch .dS Z i - cj (ch .dS V) i) / _ = _
  have e1 : ch .dS Z 0 = -1 / lc .dS Z := rfl
  have e2 : ch .dS V 0 = -1 / lc .dS V := rfl
  have e : 2 * ch .dS Z 0 * conj (ch .dS V 0) = 2 / (lc .dS Z * conj (lc .dS V)) := by
    rw [e1, e2, map_div₀, map_neg, map_one]; field_simp
  rw [e, div_div_eq_mul_div, mul_comm, k]
  simp only [Space.sgn, Complex.ofReal_one]; ring

lemma form_cut (hV : Tube .dS V) (hZ : Tube .dS Z) : formC .dS Z (cj V) ∈ Cut := Bb_form hV hZ ▸ Bb_cut (ch_tube hV) (ch_tube hZ)

/-- **The one-particle space.** -/
noncomputable def Ks (m : ℝ) : Submodule ℂ OneP := (Submodule.span ℂ (kM m '' {w | Tb w})).topologicalClosure

instance : CompleteSpace (Ks m) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

lemma kM_mem {w : Fin 4 → ℂ} (h : Tb w) : kM m w ∈ Ks m := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, h, rfl⟩)

/-- The vector of a point of the tube, in the one-particle space. -/
noncomputable def kv (m : ℝ) (w : Fin 4 → ℂ) : Ks m := open Classical in if h : Tb w then ⟨kM m w, kM_mem h⟩ else 0

lemma kv_val {w : Fin 4 → ℂ} (h : Tb w) : (kv m w : OneP) = kM m w := by unfold kv; rw [dite_eq_left h]

/-- The vector of a complex point of de Sitter space. -/
noncomputable def kd (m : ℝ) (Z : Fin 5 → ℂ) : Ks m := kv m (ch .dS Z)

lemma kv_ip (h : kap m < 3 / 2) {v w : Fin 4 → ℂ} (hv : Tb v) (hw : Tb w) : inner ℂ (kv m v) (kv m w) = FM m (Bb v w) := by
  rw [Submodule.coe_inner, kv_val hv, kv_val hw, kM_ip h hv hw]

theorem kd_ip (h : kap m < 3 / 2) (hV : Tube .dS V) (hZ : Tube .dS Z) : inner ℂ (kd m V) (kd m Z) = FM m (formC .dS Z (cj V)) := by
  unfold kd; rw [kv_ip h (ch_tube hV) (ch_tube hZ), Bb_form hV hZ]

lemma kv_orth {ψ : Ks m} (h : ∀ w, Tb w → inner ℂ (kv m w) ψ = 0) : ψ = 0 := by
  have h1 : (ψ : OneP) ∈ (Submodule.span ℂ (kM m '' {w | Tb w}))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      have := h w hw
      rwa [Submodule.coe_inner, kv_val hw] at this
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  have h2 : (ψ : OneP) ∈ (Ks m)ᗮ := by unfold Ks; rwa [Submodule.orthogonal_closure]
  have := (Submodule.mem_orthogonal _ _).1 h2 ψ ψ.2
  exact Subtype.ext (inner_self_eq_zero.1 this)

lemma el_ne {w : Fin 4 → ℂ} (h : Tb w) : el .dS w ≠ 0 := neg_ne_zero.2 fun k => by have := Tb_im h; rw [k] at this; simp at this

lemma kd_hc {w : Fin 4 → ℂ} (h : Tb w) : kd m (hc .dS w) = kv m w := by unfold kd; rw [ch_hc (el_ne h)]

lemma kd_orth {ψ : Ks m} (h : ∀ Z, Tube .dS Z → inner ℂ (kd m Z) ψ = 0) : ψ = 0 := kv_orth fun w hw => by
  rw [← kd_hc hw]; exact h _ (hc_tube hw (el_ne hw))

theorem kd_total (m : ℝ) : Dense (Submodule.span ℂ (kd m '' {Z | Tube .dS Z}) : Set (Ks m)) := dense_of_orth fun _ h => kd_orth fun Z hZ => h _ ⟨Z, hZ, rfl⟩

lemma kd_cont (h : kap m < 3 / 2) : Continuous fun Z : Tp .dS => kd m Z.1 := by
  refine cont_of_ip ?_
  simp only [fun x : Tp .dS × Tp .dS => kd_ip h x.1.2 x.2.2]
  have a : Continuous fun x : Tp .dS × Tp .dS => x.2.1 := continuous_subtypeVal.comp continuous_snd
  have b : Continuous fun x : Tp .dS × Tp .dS => x.1.1 := continuous_subtypeVal.comp continuous_fst
  have c : Continuous fun x : Tp .dS × Tp .dS => formC .dS x.2.1 (cj x.1.1) :=
    Continuous.comp (g := fun y : (Fin 5 → ℂ) × (Fin 5 → ℂ) => formC .dS y.1 (cj y.2)) (f := fun x : Tp .dS × Tp .dS => (x.2.1, x.1.1)) formC_cont (Continuous.prodMk a b)
  exact (FM_holo h).continuousOn.comp_continuous c fun x => form_cut x.1.2 x.2.2

/-- Holomorphic dependence on the point. -/
theorem kv_holo (h : kap m < 3 / 2) (ψ : Ks m) {Ω : Set ℂ} (o : IsOpen Ω) {w : ℂ → Fin 4 → ℂ} (t : ∀ z ∈ Ω, Tb (w z)) (d : ∀ i, DifferentiableOn ℂ (fun z => w z i) Ω) :
    DifferentiableOn ℂ (fun z => inner ℂ ψ (kv m (w z))) Ω :=
  (kM_holo h ψ o t d).congr fun z hz => by rw [Submodule.coe_inner, kv_val (t z hz)]

/-! ### The representation -/

/-- The two-point function as a kernel. -/
noncomputable def KM (m : ℝ) : Matrix (Tp .dS) (Tp .dS) ℂ := .of fun V Z => FM m (formC .dS Z.1 (cj V.1))

lemma kd_rep (h : kap m < 3 / 2) : Rep (KM m) (Ks m) fun Z : Tp .dS => kd m Z.1 where
  ip V Z := kd_ip h V.2 Z.2
  dense := by
    refine (kd_total m).mono ?_
    rw [← LinearMap.coe_range]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Z, hZ, rfl⟩
    exact ⟨Finsupp.single ⟨Z, hZ⟩ 1, by simp⟩

/-- The unitary operator of an isometry. -/
noncomputable def UM (m : ℝ) (Λ : Matrix (Fin 5) (Fin 5) ℝ) : Ks m →L[ℂ] Ks m := op (fun Z : Tp .dS => kd m Z.1) (mvT .dS Λ)

variable {Λ M : Matrix (Fin 5) (Fin 5) ℝ}

lemma KM_sym (l : Isom .dS Λ) (V Z : Tp .dS) : KM m (mvT .dS Λ V) (mvT .dS Λ Z) = KM m V Z := by
  simp only [KM, Matrix.of_apply, mvT_val l, mv_cj, iso_formC l]

theorem UM_kd (h : kap m < 3 / 2) (l : Isom .dS Λ) (hZ : Tube .dS Z) : UM m Λ (kd m Z) = kd m (mv Λ Z) := by
  have R := kd_rep h
  have := R.op_v (R.contr_sym (KM_sym l)) ⟨Z, hZ⟩
  rw [mvT_val l] at this; exact this

theorem UM_iso (h : kap m < 3 / 2) (l : Isom .dS Λ) (χ ψ : Ks m) : inner ℂ (UM m Λ χ) (UM m Λ ψ) = inner ℂ χ ψ := (kd_rep h).op_inner (KM_sym l) χ ψ

lemma UM_le (h : kap m < 3 / 2) (l : Isom .dS Λ) (ψ : Ks m) : ‖UM m Λ ψ‖ ≤ ‖ψ‖ := (kd_rep h).op_norm ((kd_rep h).contr_sym (KM_sym l)) ψ

lemma kd_ext (h : kap m < 3 / 2) {A B : Ks m →L[ℂ] Ks m} (e : ∀ Z, Tube .dS Z → A (kd m Z) = B (kd m Z)) : A = B := (kd_rep h).ext fun Z => e Z.1 Z.2

theorem UM_mul (h : kap m < 3 / 2) (l : Isom .dS Λ) (k : Isom .dS M) : UM m Λ * UM m M = UM m (Λ * M) := kd_ext h fun Z z => by
  change UM m Λ (UM m M _) = _
  rw [UM_kd h k z, UM_kd h l (iso_tube k z), UM_kd h (isom_mul l k) z, mv_mul]

theorem UM_one (h : kap m < 3 / 2) : UM m 1 = 1 := kd_ext h fun Z z => by rw [UM_kd h isom_one z, mv_one]; rfl

theorem UM_cont (h : kap m < 3 / 2) (ψ : Ks m) : Continuous fun Λ : {Λ // Isom .dS Λ} => UM m Λ.1 ψ := continuous_iff_continuousAt.2 fun Λ => by
  refine strong_tot (kd_total m) (fun Λ => UM_le h Λ.2) (UM_le h Λ.2) ?_ ψ
  rintro _ ⟨Z, z, rfl⟩
  have e : ∀ Λ : {Λ // Isom .dS Λ}, UM m Λ.1 (kd m Z) = kd m (mv Λ.1 Z) := fun Λ => UM_kd h Λ.2 z
  simp only [e]
  have c : Continuous fun Λ : {Λ // Isom .dS Λ} => (⟨mv Λ.1 Z, iso_tube Λ.2 z⟩ : Tp .dS) := by
    refine Continuous.subtype_mk ?_ _
    unfold mv
    exact ((continuous_subtypeVal (p := Isom .dS)).matrix_map Complex.continuous_ofReal).matrix_mulVec continuous_const
  exact ((kd_cont h).comp c).tendsto Λ

end RealTime.DsM
