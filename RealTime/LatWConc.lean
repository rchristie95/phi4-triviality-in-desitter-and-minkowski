import RealTime.LatWFock
import RealTime.AdsTReal
import RealTime.AdsTTest
import DSTriviality.CurvHalf
import DSTriviality.BridgeCurved

/-!
# Poincaré time in the free theory on anti-de Sitter space

`para b` is the isometry of anti-de Sitter space which translates the Poincaré coordinates `(x₀, x₁, x₂)` by `b ∈ ℝ³`.  In the one-particle space of the free theory (`Particle`) the evolution in Poincaré time is given on the vectors `k Z` of complex points by the
shift of the time, and at real times by the isometries (`evo_k`, `evo_U`).
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix ENNReal
open FlatTriviality

namespace RealTime.Lat

open RealTime.AdsT (HTest PosT HalfCov slide tvec hvec trefl)
open DSTriviality.Mink (hp quart iso_tube Tst Qv)

/-! ### The translations in Poincaré coordinates -/

/-- The translation of the Poincaré coordinates `(x₀, x₁, x₂)` by `b`, as a matrix on `ℝ⁵`; `x₀` is the time, and `X = (x₀, x₁, x₂, (1 - x·x)/2, (1 + x·x)/2)/x₃`. -/
noncomputable def para (b : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let c := (-(b 0) ^ 2 + b 1 ^ 2 + b 2 ^ 2) / 2
  !![1, 0, 0, b 0, b 0; 0, 1, 0, b 1, b 1; 0, 0, 1, b 2, b 2; b 0, -b 1, -b 2, 1 - c, -c; -b 0, b 1, b 2, c, 1 + c]

lemma para_isom (b : Fin 3 → ℝ) : Isom .adS (para b) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [para, gm, Matrix.mul_apply, Fin.sum_univ_five, Matrix.diagonal, Space.sgn] <;> ring
  · change 0 < para b 0 0 * para b 4 4 - para b 0 4 * para b 4 0
    simp [para]
    nlinarith [sq_nonneg (b 0), sq_nonneg (b 1), sq_nonneg (b 2)]

lemma para_add (a b : Fin 3 → ℝ) : para a * para b = para (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [para, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

lemma para_zero : para 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [para]

/-- What `para b` does in Poincaré coordinates. -/
lemma para_coord (b : Fin 3 → ℝ) (x : Fin 4 → ℝ) (h : x 3 ≠ 0) :
    let P : (Fin 4 → ℝ) → Fin 5 → ℝ := fun x => (x 3)⁻¹ • ![x 0, x 1, x 2, (1 - (-(x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) / 2, (1 + (-(x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) / 2]
    para b *ᵥ P x = P (x + hvec b) := by
  intro P
  ext i
  fin_cases i <;> simp [P, para, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hvec, Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring

/-! ### Complex points -/

/-- The complex point with Euclidean time `ζ`. -/
noncomputable def hpc (y : Fin 4 → ℝ) (ζ : ℂ) : Fin 5 → ℂ :=
  ![Complex.I * (ζ / y 3), y 1 / y 3, y 2 / y 3, (1 - (ζ ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) / (2 * y 3), (1 + (ζ ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) / (2 * y 3)]

lemma hp_hpc (y : Fin 4 → ℝ) : hp y = hpc y (y 0) := by
  ext i; fin_cases i <;> simp [hp, hpc, Fin.sum_univ_four]

lemma hpc_update (y : Fin 4 → ℝ) (r : ℝ) (ζ : ℂ) : hpc (Function.update y 0 r) ζ = hpc y ζ := by
  unfold hpc; simp

lemma para_hpc (b : Fin 3 → ℝ) {y : Fin 4 → ℝ} (h : 0 < y 3) (ζ : ℂ) : FlatTriviality.mv (para b) (hpc y ζ) = hpc (y + hvec b) (ζ - Complex.I * b 0) := by
  have n : (y 3 : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  ext i
  fin_cases i <;> simp [FlatTriviality.mv, hpc, para, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hvec, Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

lemma hpc_time {y : Fin 4 → ℝ} (h : 0 < y 3) (s : ℝ) (ζ : ℂ) : FlatTriviality.mv (para (tvec (-s))) (hpc y ζ) = hpc y (ζ + Complex.I * s) := by
  rw [para_hpc _ h]
  have : y + hvec (tvec (-s)) = Function.update y 0 (y 0 - s) := by
    ext i; fin_cases i <;> simp [hvec, tvec, Matrix.vecHead, Matrix.vecTail, sub_eq_add_neg]
  rw [this, hpc_update]; congr 1; simp [tvec]

lemma hpc_tube {y : Fin 4 → ℝ} (h : 0 < y 3) {ζ : ℂ} (z : 0 < ζ.re) : Tube .adS (hpc y ζ) := by
  have e := hpc_time h ζ.im ζ.re
  have e2 : (ζ.re : ℂ) + Complex.I * ζ.im = ζ := by rw [mul_comm]; exact Complex.re_add_im ζ
  rw [e2] at e
  rw [← e]
  refine iso_tube (para_isom _) ?_
  have := DSTriviality.Mink.hp_tube (x := Function.update y 0 ζ.re) ⟨by simpa using z, by simpa using h⟩
  rwa [hp_hpc, hpc_update, Function.update_self] at this

lemma ker_sq {V Z : Fin 5 → ℂ} (hV : Tube .adS V) (hZ : Tube .adS Z) : formC .adS Z (bar V) ^ 2 ≠ 1 := fun h => by
  have a := DSTriviality.Mink.ker_ne hV hZ
  have b := DSTriviality.Mink.ker_ne hV (iso_tube DSTriviality.Mink.neg_isom hZ)
  rw [DSTriviality.Mink.mv_neg] at b
  have f : formC .adS (fun i => -Z i) (DSTriviality.Mink.cj V) = -formC .adS Z (bar V) := by simp only [formC, DSTriviality.Mink.cj, bar]; ring
  rw [f] at b
  simp only [Space.sgn, Complex.ofReal_neg, Complex.ofReal_one] at a b
  exact mul_ne_zero a b (by change (-1 - formC .adS Z (bar V)) * _ = 0; linear_combination -h)

/-! ### One particle -/

section part
variable {W : ℂ → ℂ} {Δ : ℤ} {g : ℝ → ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : ((Fin 4 → ℝ) → ℝ) → K}
  (KG : KleinGordon .adS W) (P : Particle .adS W Δ (halfE g) k w U q)

include KG in
lemma W_cont : ContinuousOn W {b | b ^ 2 ≠ 1} := by
  obtain ⟨_, _, H⟩ := KG
  exact fun b hb => (H b hb).1.continuousAt.continuousWithinAt

include KG in
lemma W_diff {b : ℂ} (hb : b ^ 2 ≠ 1) : DifferentiableAt ℂ W b := by
  obtain ⟨_, _, H⟩ := KG
  exact (H b hb).1.differentiableAt

lemma form_hpc (y : Fin 4 → ℝ) (V : Fin 5 → ℂ) (z : ℂ) : DifferentiableAt ℂ (fun z : ℂ => formC .adS (hpc y (y 0 + z)) (bar V)) z := by
  have : (fun z : ℂ => formC .adS (hpc y (y 0 + z)) (bar V)) = fun z : ℂ => -(Complex.I * ((y 0 + z) / y 3) * bar V 0) + y 1 / y 3 * bar V 1 + y 2 / y 3 * bar V 2 + (1 - ((y 0 + z) ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) / (2 * y 3) * bar V 3
      + (Space.adS.sgn : ℂ) * ((1 + ((y 0 + z) ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) / (2 * y 3) * bar V 4) := rfl
  rw [this]
  fun_prop

omit [CompleteSpace K] in
include KG P in
lemma k_cont : ContinuousOn k {Z | Tube .adS Z} := by
  intro Z hZ
  have c : ∀ V, Tube .adS V → Tendsto (fun Z' => inner ℂ (k V) (k Z')) (𝓝[{Z | Tube .adS Z}] Z) (𝓝 (inner ℂ (k V) (k Z))) := fun V hV => by
    rw [P.k_inner V Z hV hZ]
    refine Tendsto.congr' ?_ (((W_cont KG).continuousAt ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds (ker_sq hV hZ))).tendsto.comp (f := fun Z' => formC .adS Z' (bar V)) ?_)
    · filter_upwards [self_mem_nhdsWithin] with Z' h; exact (P.k_inner V Z' hV h).symm
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun Z' : Fin 5 → ℂ => formC .adS Z' (bar V) := by unfold formC; fun_prop
      exact this.tendsto Z
  have d : Tendsto (fun Z' => inner ℂ (k Z') (k Z')) (𝓝[{Z | Tube .adS Z}] Z) (𝓝 (inner ℂ (k Z) (k Z))) := by
    rw [P.k_inner Z Z hZ hZ]
    refine Tendsto.congr' ?_ (((W_cont KG).continuousAt ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds (ker_sq hZ hZ))).tendsto.comp (f := fun Z' => formC .adS Z' (bar Z')) ?_)
    · filter_upwards [self_mem_nhdsWithin] with Z' h; exact (P.k_inner Z' Z' h h).symm
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun Z' : Fin 5 → ℂ => formC .adS Z' (bar Z') := by unfold formC bar; fun_prop
      exact this.tendsto Z
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have re := Complex.continuous_re
  have l := ((re.tendsto _).comp d).sub (((re.tendsto _).comp (c Z hZ)).const_mul 2)
  have l2 := (Real.continuous_sqrt.tendsto _).comp (l.add_const (inner ℂ (k Z) (k Z)).re)
  rw [show (inner ℂ (k Z) (k Z)).re - 2 * (inner ℂ (k Z) (k Z)).re + (inner ℂ (k Z) (k Z)).re = 0 by ring, Real.sqrt_zero] at l2
  refine l2.congr fun Z' => ?_
  rw [← Real.sqrt_sq (norm_nonneg (k Z' - k Z)), norm_sub_sq (𝕜 := ℂ)]
  simp only [Function.comp_apply]
  have s : ∀ x : K, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [s, s]; congr 3; exact congrArg _ (inner_re_symm (𝕜 := ℂ) (k Z) (k Z'))

include KG P in
lemma kh_cont : ContinuousOn (fun y => k (hp y)) quart := (k_cont KG P).comp DSTriviality.Mink.hp_cont fun _ h => DSTriviality.Mink.hp_tube h

/-- The volume. -/
noncomputable abbrev nu : Measure (Fin 4 → ℝ) := (volume : Measure (Fin 4 → ℝ)).withDensity DSTriviality.Mink.wt

lemma nu_transl (b : Fin 3 → ℝ) (F : (Fin 4 → ℝ) → ℂ) : ∫ y, F (y + hvec b) ∂nu = ∫ y, F y ∂nu := by
  have f : ∀ x, DSTriviality.Mink.wt x < ⊤ := fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul DSTriviality.Mink.wt_meas (ae_of_all _ f), integral_withDensity_eq_integral_toReal_smul DSTriviality.Mink.wt_meas (ae_of_all _ f),
    ← integral_add_right_eq_self (fun y => (DSTriviality.Mink.wt y).toReal • F y) (hvec b)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have : DSTriviality.Mink.wt (y + hvec b) = DSTriviality.Mink.wt y := by unfold DSTriviality.Mink.wt; simp [hvec]
  simp only [this]

/-- Test functions with support at positive times, in the closed sense. -/
def Str (f : HTest) : Prop := tsupport f.1 ⊆ {x | 0 < x 0}

lemma Str.pos {f : HTest} (h : Str f) : (halfE g).pos ⇑f.1 := ⟨AdsT.inside f, h⟩
lemma Str.posT {f : HTest} (h : Str f) : PosT f := fun _ hy => h (subset_tsupport _ hy)
lemma Str.slide {f : HTest} (h : Str f) {b : Fin 3 → ℝ} (hb : 0 ≤ b 0) : Str (slide b f) := by
  have e : tsupport (AdsT.slide b f).1 = (Homeomorph.subRight (hvec b)) ⁻¹' tsupport f.1 := tsupport_comp_eq_preimage f.1 _
  intro y hy
  rw [e] at hy
  have := h hy
  simp [hvec, Matrix.vecHead] at this ⊢
  linarith

/-- Small shifts make the support strictly positive. -/
lemma str_slide {f : HTest} (h : PosT f) {t : ℝ} (ht : 0 < t) : Str (slide (tvec t) f) := by
  have e : tsupport (AdsT.slide (tvec t) f).1 = (Homeomorph.subRight (hvec (tvec t))) ⁻¹' tsupport f.1 := tsupport_comp_eq_preimage f.1 _
  have c : tsupport f.1 ⊆ {x | 0 ≤ x 0} := closure_minimal (fun y hy => (h y hy).le) (isClosed_le continuous_const (continuous_apply 0))
  intro y hy
  rw [e] at hy
  have := c hy
  simp [hvec, tvec, Matrix.vecHead] at this ⊢
  linarith

omit [CompleteSpace K] in
include P in
lemma q_ip {f : HTest} (h : Str f) (x : K) : inner ℂ x (q f.1) = ∫ y, (f.1 y : ℂ) * inner ℂ x (k (hp y)) ∂nu := (P.q_inner ⇑f.1 h.pos).2 x

include P in
lemma q_slide {f : HTest} (h : Str f) {b : Fin 3 → ℝ} (hb : 0 ≤ b 0) (x : K) : inner ℂ x (q (slide b f).1) = ∫ y, (f.1 y : ℂ) * inner ℂ x (k (hp (y + hvec b))) ∂nu := by
  rw [q_ip P (h.slide hb), ← nu_transl b]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [AdsT.slide_val, add_sub_cancel_right]

omit [CompleteSpace K] in
include P in
lemma U_adj (b : Fin 3 → ℝ) (x y : K) : inner ℂ x (U (para b) y) = inner ℂ (U (para (-b)) x) y := by
  rw [← P.U_unitary _ (para_isom (-b)) x]
  have := (P.U_mul _ _ (para_isom (-b)) (para_isom b)).2
  rw [para_add, neg_add_cancel, para_zero, P.U_one] at this
  have t := congrArg (fun A : K →L[ℂ] K => A y) this
  exact congrArg _ t

include P in
/-- The translations of space. -/
lemma U_space {f : HTest} (h : Str f) {a : Fin 3 → ℝ} (ha : a 0 = 0) : U (para a) (q f.1) = q (slide a f).1 := by
  refine ext_inner_left ℂ fun x => ?_
  rw [U_adj P, q_ip P h, q_slide P h ha.ge]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : f.1 y = 0
  · simp [hy]
  have yq : y ∈ quart := ⟨h (subset_tsupport _ hy), f.2 (subset_tsupport _ hy)⟩
  dsimp only
  rw [← U_adj P, (P.U_k _ _ (para_isom a) (DSTriviality.Mink.hp_tube yq)).2, hp_hpc, hp_hpc, para_hpc _ yq.2, ha]
  simp [hvec, ha]

variable {E₁ : ℂ → K →L[ℂ] K} {kk : HTest → K} {W₁ : (Fin 3 → ℝ) → K →L[ℂ] K} (D : AdsT.Dynamics kk E₁ W₁) (hk : ∀ f, Str f → kk f = q f.1)

include KG P D hk in
/-- Euclidean time on the vectors of points. -/
lemma evo_real {t : ℝ} (ht : 0 ≤ t) {y : Fin 4 → ℝ} (hy : y ∈ quart) : E₁ t (k (hp y)) = k (hpc y (y 0 + t)) := by
  have sh : ∀ y, hp (y + hvec (tvec t)) = hpc y (y 0 + t) := fun y => by
    rw [hp_hpc]
    have : y + hvec (tvec t) = Function.update y 0 (y 0 + t) := by ext i; fin_cases i <;> simp [hvec, tvec, Matrix.vecHead, Matrix.vecTail]
    rw [this, hpc_update]; simp
  have qs : ∀ y ∈ quart, y + hvec (tvec t) ∈ quart := fun y h => ⟨by simpa [hvec, tvec] using add_pos_of_pos_of_nonneg h.1 ht, by simpa [hvec] using h.2⟩
  have c1 := kh_cont KG P
  have c2 : ContinuousOn (fun y => E₁ t (k (hp y)) - k (hp (y + hvec (tvec t)))) quart :=
    ((E₁ t).continuous.comp_continuousOn c1).sub (c1.comp (by fun_prop) qs)
  have fin := fun C (Cc : IsCompact C) CO => DSTriviality.Mink.vol_compact Cc CO
  rw [← sub_eq_zero, ← sh]
  refine ext_inner_left ℂ fun x => ?_
  rw [inner_zero_right]
  refine DSTriviality.Mink.Qv_orth DSTriviality.Mink.quart_open fin (fun V Vo VO ne => DSTriviality.Mink.vol_open Vo VO ne) c2 (ψ := x) (fun f hf => ?_) hy
  let F : HTest := ⟨⟨⟨f, hf.1⟩, hf.2.1⟩, fun y hy => (hf.2.2 hy).2⟩
  have hF : Str F := fun y hy => (hf.2.2 hy).1
  have i1 := DSTriviality.Mink.smear_int (κ := fun y => E₁ t (k (hp y))) DSTriviality.Mink.quart_open fin ((E₁ t).continuous.comp_continuousOn c1) hf
  have i2 := DSTriviality.Mink.smear_int (κ := fun y => k (hp (y + hvec (tvec t)))) DSTriviality.Mink.quart_open fin (c1.comp (by fun_prop) qs) hf
  have e1 : inner ℂ x (∫ y, (f y : ℂ) • E₁ t (k (hp y)) ∂nu) = inner ℂ x (E₁ t (q f)) := by
    have t' : (0 : ℝ) ≤ (t : ℂ).re := ht
    have ad : ∀ v, inner ℂ x (E₁ t v) = inner ℂ (E₁ t x) v := fun v => by rw [D.adj _ t']; congr 2
    rw [← integral_inner i1, ad]
    refine Eq.trans ?_ (q_ip P hF (E₁ t x)).symm
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [inner_smul_right, ad]; rfl)
  have e2 : inner ℂ x (∫ y, (f y : ℂ) • k (hp (y + hvec (tvec t))) ∂nu) = inner ℂ x (q (slide (tvec t) F).1) := by
    rw [← integral_inner i2, q_slide P hF (by simpa [tvec] using ht)]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [inner_smul_right]; rfl)
  unfold Qv
  simp only [smul_sub]
  rw [integral_sub i1 i2, inner_sub_right, e1, e2, ← hk _ (hF.slide (by simpa [tvec] using ht)), ← D.euclid t ht F hF.posT, hk F hF]
  exact sub_self _

omit [CompleteSpace K] in
include KG P in
lemma ker_holo {V : Fin 5 → ℂ} (hV : Tube .adS V) {y : Fin 4 → ℝ} (hy : y ∈ quart) : DifferentiableOn ℂ (fun z : ℂ => inner ℂ (k V) (k (hpc y (y 0 + z)))) {z | -y 0 < z.re} := by
  have tb : ∀ z : ℂ, -y 0 < z.re → Tube .adS (hpc y (y 0 + z)) := fun z hz => hpc_tube hy.2 (by simp; linarith)
  have e : ∀ z ∈ {z : ℂ | -y 0 < z.re}, inner ℂ (k V) (k (hpc y (y 0 + z))) = W (formC .adS (hpc y (y 0 + z)) (bar V)) := fun z hz => P.k_inner V _ hV (tb z hz)
  have d : DifferentiableOn ℂ (fun z : ℂ => W (formC .adS (hpc y (y 0 + z)) (bar V))) {z | -y 0 < z.re} := fun z hz => by
    have a := form_hpc y V z
    have b := W_diff KG (ker_sq hV (tb z hz))
    have c : DifferentiableAt ℂ (W ∘ fun z : ℂ => formC .adS (hpc y (y 0 + z)) (bar V)) z := DifferentiableAt.comp z b a
    exact c.differentiableWithinAt
  exact d.congr e

include KG P D hk in
/-- **Poincaré time on the vectors of points**: `exp(-zH)` shifts the Euclidean time by `z`. -/
theorem evo_k {z : ℂ} (hz : 0 ≤ z.re) {y : Fin 4 → ℝ} (hy : y ∈ quart) : E₁ z (k (hp y)) = k (hpc y (y 0 + z)) := by
  refine P.k_dense.eq_of_inner_right (𝕜 := ℂ) fun x hx => ?_
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, inner_add_left, ha, hb]
  | smul c a _ h => rw [inner_smul_left, inner_smul_left, h]
  | mem x hx =>
    obtain ⟨V, hV, rfl⟩ := hx
    have h2 := ker_holo KG P hV hy
    have y0 : 0 < y 0 := hy.1
    have o : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : DifferentiableOn ℂ (fun z => inner ℂ (k V) (E₁ z (k (hp y)))) {z | 0 < z.re} := fun z hz =>
      ((innerSL ℂ (k V)).differentiableAt.comp z (((D.holo z hz).differentiableAt (o.mem_nhds hz)).clm_apply (differentiableAt_const _))).differentiableWithinAt
    have inn : ∀ z : ℂ, 0 < z.re → inner ℂ (k V) (E₁ z (k (hp y))) = inner ℂ (k V) (k (hpc y (y 0 + z))) := by
      intro z hz
      have cv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
      have := DSTriviality.Mink.ident o cv (h1.sub (h2.mono fun z (hz : 0 < z.re) => show -y 0 < z.re by linarith)) (z0 := 1) (e := 1) (by simp) one_ne_zero (by
        filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
        have ht' : 0 ≤ 1 + t := by have : -1 < t := ht; linarith
        have := evo_real KG P D hk ht' hy
        push_cast at this
        simp only [Pi.sub_apply, mul_one]
        rw [this, sub_self]) z hz
      exact sub_eq_zero.1 this
    have cl : z ∈ closure {z : ℂ | 0 < z.re} := by rw [Complex.closure_setOfPred_lt_re]; exact hz
    have ne := mem_closure_iff_nhdsWithin_neBot.1 cl
    have l1 : Tendsto (fun z => inner ℂ (k V) (E₁ z (k (hp y)))) (𝓝[{z : ℂ | 0 < z.re}] z) (𝓝 (inner ℂ (k V) (E₁ z (k (hp y))))) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp ((D.cont (k (hp y)) z hz).mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.re) => hz.le))
    have l2 := ((h2.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show -y 0 < z.re by linarith))).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := {z : ℂ | 0 < z.re}))
    exact tendsto_nhds_unique l1 (l2.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (inn z hz).symm))

include KG P D hk in
/-- **Poincaré time is the isometry** `x₀ ↦ x₀ - s`. -/
theorem evo_U (s : ℝ) : E₁ (Complex.I * s) = U (para (tvec (-s))) := by
  have hs : ∀ s : ℝ, 0 ≤ (Complex.I * s).re := fun s => by simp
  refine ContinuousLinearMap.ext fun x => ?_
  refine congrFun (Continuous.ext_on P.q_dense (E₁ _).continuous (U _).continuous fun x hx => ?_) x
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ h => rw [map_smul, map_smul, h]
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    let F : HTest := ⟨⟨⟨f, hf.1.1⟩, hf.1.2.1⟩, hf.1.2.2⟩
    have hF : Str F := hf.2
    refine ext_inner_left ℂ fun x => ?_
    have hs' : 0 ≤ (star (Complex.I * (s : ℂ))).re := by simp
    have ad : ∀ v, inner ℂ x (E₁ (Complex.I * s) v) = inner ℂ (E₁ (star (Complex.I * s)) x) v := fun v => by
      rw [D.adj _ hs', star_star]
    rw [ad, U_adj P]
    refine (q_ip P hF _).trans (Eq.trans ?_ (q_ip P hF _).symm)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : F.1 y = 0
    · simp [hy]
    have yq : y ∈ quart := ⟨hF (subset_tsupport _ hy), F.2 (subset_tsupport _ hy)⟩
    dsimp only
    rw [← ad, ← U_adj P, evo_k KG P D hk (hs s) yq, (P.U_k _ _ (para_isom _) (DSTriviality.Mink.hp_tube yq)).2, hp_hpc, hpc_time yq.2]

end part

end RealTime.Lat
