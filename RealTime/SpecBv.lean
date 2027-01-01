import RealTime.SpecTwo
import DSTriviality.CurvWave

/-!
# Boundary values: the general part

`z ε X` are complex points in `Tube` that approach the real point `X`.  If the vectors `∫ g(Y) k(z ε Y) dY` converge to `w g`, then the two-point function of smeared fields is the limit of
`∬ f(X) g(Y) W(X·z ε Y) dX dY` (`bv_gen`).
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

/-- What is used of the two-point function: it is continuous at the values that occur, and real for real arguments. -/
structure Wok (S : Space) (W : ℂ → ℂ) : Prop where
  two : ∀ V Z, Tube S V → Tube S Z → ContinuousAt W (formC S Z (bar V))
  one : ∀ X Z, Pt S X → Tube S Z → ContinuousAt W (formC S (real X) Z)
  cjg : ∀ b, W (conj b) = conj (W b)

lemma cat {Y : Type*} [TopologicalSpace Y] {g : Y → ℂ} {W : ℂ → ℂ} {y : Y} (h : ContinuousAt W (g y)) (c : ContinuousAt g y) : ContinuousAt (fun y => W (g y)) y := ContinuousAt.comp (f := g) h c

instance vol_cpt (S : Space) : IsFiniteMeasureOnCompacts (vol S) := ⟨fun _ h => vol_fin S h⟩

lemma formC_c (S : Space) {Y : Type*} [TopologicalSpace Y] {a b : Y → Fin 5 → ℂ} (ha : Continuous a) (hb : Continuous b) : Continuous fun y => formC S (a y) (b y) := by unfold formC; fun_prop
lemma real_cont : Continuous real := by unfold real; fun_prop
lemma bar_cont : Continuous bar := continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)
lemma bar_bar (Z : Fin 5 → ℂ) : bar (bar Z) = Z := funext fun _ => Complex.conj_conj _
lemma formC_conj (S : Space) (X : Fin 5 → ℝ) (Z : Fin 5 → ℂ) : conj (formC S (real X) (bar Z)) = formC S (real X) Z := by
  simp only [formC, real, bar, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_conj]

lemma pt_closed (S : Space) : IsClosed {X | Pt S X} := isClosed_eq (by unfold form; fun_prop) continuous_const

variable {S : Space} {W : ℂ → ℂ} {Δ : ℤ} {E : Euclid} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K}
  (P : Particle S W Δ E k w U q) (O : Wok S W)
include P O

/-- The vectors of the complex points depend continuously on the point. -/
lemma k_cont : ContinuousOn k {Z | Tube S Z} := by
  refine continuousOn_iff_continuous_domRestrict.2 (cont_of_ip ?_)
  refine (continuous_iff_continuousAt.2 fun x => ?_ : Continuous fun x : {Z | Tube S Z} × {Z | Tube S Z} => W (formC S x.2.1 (bar x.1.1))).congr fun x => (P.k_inner _ _ x.1.2 x.2.2).symm
  have c : Continuous fun x : {Z | Tube S Z} × {Z | Tube S Z} => formC S x.2.1 (bar x.1.1) :=
    formC_c S (continuous_subtypeVal.comp continuous_snd) (bar_cont.comp (continuous_subtypeVal.comp continuous_fst))
  have h := O.two x.1.1 x.2.1 x.1.2 x.2.2
  exact cat (g := fun x : {Z | Tube S Z} × {Z | Tube S Z} => formC S x.2.1 (bar x.1.1)) h c.continuousAt

variable {z : (Fin 5 → ℝ) → Fin 5 → ℂ} (zc : Continuous z) (zt : ∀ X, Pt S X → Tube S (z X))
include zc zt

/-- Smeared vectors. -/
lemma smear_int {φ : (Fin 5 → ℝ) → ℂ} (c : Continuous φ) (s : HasCompactSupport φ) : Integrable (fun Y => φ Y • k (z Y)) (vol S) := by
  have C : IsCompact (tsupport φ ∩ {X | Pt S X}) := s.isCompact.inter_right (pt_closed S)
  have i : IntegrableOn (fun Y => φ Y • k (z Y)) (tsupport φ ∩ {X | Pt S X}) (vol S) :=
    (c.continuousOn.smul ((k_cont P O).comp zc.continuousOn fun X (hX : X ∈ tsupport φ ∩ {X | Pt S X}) => zt X hX.2)).integrableOn_compact C
  refine i.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [vol_pt S] with X hX h
  rw [image_eq_zero_of_notMem_tsupport fun k => h ⟨k, hX⟩, zero_smul]

omit P in
lemma double_int {f g : TestFn} : Integrable (fun x : (Fin 5 → ℝ) × (Fin 5 → ℝ) => ((f.1 x.1 * g.1 x.2 : ℝ) : ℂ) * W (formC S (real x.1) (z x.2))) ((vol S).prod (vol S)) := by
  have sf : SFinite (vol S) := by unfold vol; infer_instance
  have C1 : IsCompact (tsupport f.1 ∩ {X | Pt S X}) := f.2.2.isCompact.inter_right (pt_closed S)
  have C2 : IsCompact (tsupport g.1 ∩ {X | Pt S X}) := g.2.2.isCompact.inter_right (pt_closed S)
  have c : ContinuousOn (fun x : (Fin 5 → ℝ) × (Fin 5 → ℝ) => ((f.1 x.1 * g.1 x.2 : ℝ) : ℂ) * W (formC S (real x.1) (z x.2))) ((tsupport f.1 ∩ {X | Pt S X}) ×ˢ (tsupport g.1 ∩ {X | Pt S X})) := by
    have a : Continuous fun x : (Fin 5 → ℝ) × (Fin 5 → ℝ) => ((f.1 x.1 * g.1 x.2 : ℝ) : ℂ) := Complex.continuous_ofReal.comp ((f.2.1.continuous.comp continuous_fst).mul (g.2.1.continuous.comp continuous_snd))
    have b : Continuous fun x : (Fin 5 → ℝ) × (Fin 5 → ℝ) => formC S (real x.1) (z x.2) := formC_c S (real_cont.comp continuous_fst) (zc.comp continuous_snd)
    have d : ContinuousOn (fun x : (Fin 5 → ℝ) × (Fin 5 → ℝ) => W (formC S (real x.1) (z x.2))) ((tsupport f.1 ∩ {X | Pt S X}) ×ˢ (tsupport g.1 ∩ {X | Pt S X})) := fun x hx => by
      have h := O.one x.1 (z x.2) hx.1.2 (zt _ hx.2.2)
      exact (cat (g := fun x : (Fin 5 → ℝ) × (Fin 5 → ℝ) => formC S (real x.1) (z x.2)) h b.continuousAt).continuousWithinAt
    exact a.continuousOn.mul d
  refine (c.integrableOn_compact (C1.prod C2)).integrable_of_ae_notMem_eq_zero ?_
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := vol S) (ν := vol S)).ae (vol_pt S)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := vol S) (ν := vol S)).ae (vol_pt S)
  filter_upwards [h1, h2] with x p1 p2 h
  by_cases a : x.1 ∈ tsupport f.1
  · have b : x.2 ∉ tsupport g.1 := fun b => h ⟨⟨a, p1⟩, ⟨b, p2⟩⟩
    rw [image_eq_zero_of_notMem_tsupport b]; simp
  · rw [image_eq_zero_of_notMem_tsupport a]; simp

omit zc zt in
lemma w_k (f : TestFn) {Z : Fin 5 → ℂ} (hZ : Tube S Z) : inner ℂ (w f) (k Z) = ∫ X, (f.1 X : ℂ) * W (formC S (real X) Z) ∂vol S := by
  rw [← inner_conj_symm, (P.w_inner f Z hZ).2, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [map_mul, Complex.conj_ofReal, ← O.cjg, formC_conj]

lemma double_eq [CompleteSpace K] (f g : TestFn) : inner ℂ (w f) (∫ Y, (g.1 Y : ℂ) • k (z Y) ∂vol S) = ∫ x : (Fin 5 → ℝ) × (Fin 5 → ℝ), ((f.1 x.1 * g.1 x.2 : ℝ) : ℂ) * W (formC S (real x.1) (z x.2)) ∂(vol S).prod (vol S) := by
  have sf : SFinite (vol S) := by unfold vol; infer_instance
  have i := smear_int P O zc zt (φ := fun Y => (g.1 Y : ℂ)) (Complex.continuous_ofReal.comp g.2.1.continuous) (g.2.2.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero)
  have a := (innerSL ℂ (w f)).integral_comp_comm i
  simp only [innerSL_apply_apply] at a
  rw [← a, integral_prod_symm _ (double_int O zc zt)]
  refine integral_congr_ae ?_
  filter_upwards [vol_pt S] with Y hY
  rw [inner_smul_right, w_k P O f (zt Y hY), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only; push_cast; ring

end RealTime.Spec
