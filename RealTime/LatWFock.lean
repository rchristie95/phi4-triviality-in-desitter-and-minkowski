import RealTime.LatWDefs
import RealTime.LatLim
import RealTime.LatAds

/-!
# The Fock space of a theory on anti-de Sitter space

`coherent_exists`: every theory `AdsT.Theory` has exponential vectors on which the evolution acts by the one-particle evolution.  `word_vac`: Wick's theorem for words of Weyl operators and evolutions.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Mink
open RealTime.AdsT (HTest PosT HalfCov trefl)

section gram
variable {ι G G' : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] {v : ι → G'} {v' : ι → G}

omit [CompleteSpace G] in
lemma lc_ip (gr : ∀ f g, inner ℂ (v f) (v g) = inner ℂ (v' f) (v' g)) (c : ι →₀ ℂ) : ‖lc v' c‖ = ‖lc v c‖ := by
  have : (inner ℂ (lc v' c) (lc v' c) : ℂ) = inner ℂ (lc v c) (lc v c) := by
    simp only [lc, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, gr]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have : ‖lc v' c‖ ^ 2 = ‖lc v c‖ ^ 2 := by exact_mod_cast this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- Families with the same inner products. -/
lemma gram_map (d : DenseRange (lc v)) (gr : ∀ f g, inner ℂ (v f) (v g) = inner ℂ (v' f) (v' g)) : ∃ B : G' →L[ℂ] G, (∀ f, B (v f) = v' f) ∧ ∀ x y, inner ℂ (B x) (B y) = inner ℂ x y := by
  have n1 : ∀ l, ‖lc v' l‖ ≤ 1 * ‖lc v l‖ := fun l => by rw [one_mul, lc_ip gr]
  set B : G' →L[ℂ] G := (Finsupp.linearCombination ℂ v').extendOfNorm (Finsupp.linearCombination ℂ v) with hB
  have b1 : ∀ l, B (lc v l) = lc v' l := fun l => LinearMap.extendOfNorm_eq d ⟨1, n1⟩ l
  have nB : ∀ x, ‖B x‖ = ‖x‖ := fun x => congrFun (d.equalizer (B.continuous.norm) continuous_norm (funext fun l => by simp only [Function.comp_apply]; rw [b1, lc_ip gr])) x
  refine ⟨B, fun f => by simpa using b1 (Finsupp.single f 1), fun x y => ?_⟩
  exact (LinearIsometry.mk B.toLinearMap nB).inner_map_map x y

end gram

lemma ip_I {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (a b : K) : inner ℂ (Complex.I • a) (Complex.I • b) = inner ℂ a b := by
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-! ### Functions on a complex space that are determined by their values on a real subspace -/

section ext
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma zero_line {P : ℂ → ℂ} (h : Differentiable ℂ P) (z : ∀ t : ℝ, P t = 0) : P Complex.I = 0 := by
  have an := h.differentiableOn.analyticOnNhd (s := Set.univ) isOpen_univ
  have fr : ∃ᶠ c in 𝓝[≠] (0 : ℂ), P c = 0 := by
    have t : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto 0; rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using hs
    exact t.frequently (Frequently.of_forall z)
  exact an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) fr (Set.mem_univ Complex.I)

lemma span_form (R : Submodule ℝ K) : ∀ φ ∈ Submodule.span ℂ (R : Set K), ∃ r ∈ R, ∃ r' ∈ R, φ = r + Complex.I • r' := fun φ hφ => by
  induction hφ using Submodule.span_induction with
  | mem φ h => exact ⟨φ, h, 0, R.zero_mem, by simp⟩
  | zero => exact ⟨0, R.zero_mem, 0, R.zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨r, hr, r', hr', rfl⟩ := ha
    obtain ⟨q, hq, q', hq', rfl⟩ := hb
    exact ⟨r + q, R.add_mem hr hq, r' + q', R.add_mem hr' hq', by module⟩
  | smul c a _ ha =>
    obtain ⟨r, hr, r', hr', rfl⟩ := ha
    refine ⟨c.re • r - c.im • r', R.sub_mem (R.smul_mem _ hr) (R.smul_mem _ hr'), c.im • r + c.re • r', R.add_mem (R.smul_mem _ hr) (R.smul_mem _ hr'), ?_⟩
    have k : ∀ (t : ℝ) (v : K), t • v = (t : ℂ) • v := fun t v => (Complex.coe_smul t v).symm
    simp only [k]
    nth_rw 1 [← Complex.re_add_im c]
    have I2 : Complex.I • Complex.I • r' = -r' := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have e1 : (((c.re : ℂ) + c.im * Complex.I) • (r + Complex.I • r')) = (c.re : ℂ) • r + (c.im : ℂ) • Complex.I • r + (c.re : ℂ) • Complex.I • r' + (c.im : ℂ) • (Complex.I • Complex.I • r') := by module
    rw [e1, I2]; module

lemma ext_real {P : K → ℂ} (c : Continuous P) (h : ∀ r r', Differentiable ℂ fun t : ℂ => P (r + t • r')) (R : Submodule ℝ K) (hR : Dense (Submodule.span ℂ (R : Set K) : Set K)) (z : ∀ r ∈ R, P r = 0) (φ : K) : P φ = 0 := by
  have : Set.EqOn P (fun _ => 0) (Submodule.span ℂ (R : Set K)) := fun φ hφ => by
    obtain ⟨r, hr, r', hr', rfl⟩ := span_form R φ hφ
    refine zero_line (h r r') fun t => z _ (R.add_mem hr ?_)
    have := R.smul_mem t hr'; rwa [← Complex.coe_smul] at this
  exact congrFun (c.ext_on hR continuous_const this) φ

end ext

/-! ### Exponential vectors -/

section theory
variable {C : HTest → HTest → ℝ} {G K : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {w : HTest → G} {EE : ℂ → G →L[ℂ] G} {P : (Fin 3 → ℝ) → G →L[ℂ] G} {k : HTest → K} {E₁ : ℂ → K →L[ℂ] K} {P₁ : (Fin 3 → ℝ) → K →L[ℂ] K} (X : AdsT.Theory C w EE P k E₁ P₁) (hC : HalfCov C)

include X hC in
omit [CompleteSpace G] in
lemma k_add {f g : HTest} (hf : PosT f) (hg : PosT g) : k (f + g) = k f + k g := by
  have hs := AdsT.posT_add hf hg
  have hr : ∀ a b c, C a (b + c) = C a b + C a c := fun a b c => by rw [hC.symm, hC.add, hC.symm b, hC.symm c]
  have : inner ℂ (k (f + g) - (k f + k g)) (k (f + g) - (k f + k g)) = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, X.inner_one _ _ hf hf, X.inner_one _ _ hf hg, X.inner_one _ _ hg hf, X.inner_one _ _ hg hg, X.inner_one _ _ hs hs, X.inner_one _ _ hs hf,
      X.inner_one _ _ hs hg, X.inner_one _ _ hf hs, X.inner_one _ _ hg hs, AdsT.trefl_add, hC.add, hr]
    push_cast; ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

include X hC in
omit [CompleteSpace G] in
lemma k_smul (c : ℝ) {f : HTest} (hf : PosT f) : k (c • f) = (c : ℂ) • k f := by
  have hs := AdsT.posT_smul c hf
  have hr : ∀ a b, C a (c • b) = c * C a b := fun a b => by rw [hC.symm, hC.smul, hC.symm b]
  have : inner ℂ (k (c • f) - (c : ℂ) • k f) (k (c • f) - (c : ℂ) • k f) = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, X.inner_one _ _ hf hf, X.inner_one _ _ hs hs, X.inner_one _ _ hs hf, X.inner_one _ _ hf hs, AdsT.trefl_smul, hC.smul, hr, Complex.conj_ofReal]
    push_cast; ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- The real subspace of the vectors `i k f`. -/
def ikR (X : AdsT.Theory C w EE P k E₁ P₁) (hC : HalfCov C) : Submodule ℝ K where
  carrier := {φ | ∃ f, PosT f ∧ φ = Complex.I • k f}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, AdsT.posT_add hf hg, by rw [k_add X hC hf hg, smul_add]⟩
  zero_mem' := ⟨(0 : ℝ) • 0, AdsT.posT_smul 0 AdsT.posT_zero, by rw [k_smul X hC 0 AdsT.posT_zero]; simp⟩
  smul_mem' c := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨c • f, AdsT.posT_smul c hf, by rw [k_smul X hC c hf, smul_comm, Complex.coe_smul]⟩

omit [CompleteSpace G] in
lemma ikR_dense : Dense (Submodule.span ℂ (ikR X hC : Set K) : Set K) := by
  refine X.dyn_one.dense.mono (Submodule.span_le.2 ?_)
  rintro _ ⟨f, hf, rfl⟩
  have : k f = (-Complex.I) • (Complex.I • k f) := by rw [smul_smul]; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩)

include X hC in
/-- **Every theory has exponential vectors.** -/
theorem coherent_exists : ∃ e : K → G, Coherent C w EE k E₁ e := by
  obtain ⟨G', i1, i2, i3, e', F⟩ := exists_fock K
  let w' : PA → G' := fun f => (Real.exp (-(C f.1 f.1) / 2) : ℂ) • e' (Complex.I • k f.1)
  have gr : ∀ f g : PA, inner ℂ (w' f) (w' g) = inner ℂ (w f.1) (w g.1) := fun f g => by
    have h := X.free 0 le_rfl f.1 g.1 f.2 g.2
    rw [X.dyn.zero, X.dyn_one.zero] at h
    refine Eq.trans ?_ h.symm
    simp only [w']
    rw [inner_smul_left, inner_smul_right, F.ip, ip_I, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show -(C f.1 f.1) / 2 + -(C g.1 g.1) / 2 = -(C f.1 f.1 + C g.1 g.1) / 2 by ring]
    rfl
  have dw' : DenseRange (lc w') := by
    refine dense_lc ((F.total _ (ikR_dense X hC)).mono (Submodule.span_le.2 ?_))
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have : e' (Complex.I • k f) = (Real.exp (C f f / 2) : ℂ) • w' ⟨f, hf⟩ := by
      simp only [w']
      rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, show C f f / 2 + -(C f f) / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩)
  obtain ⟨B, Bv, Bi⟩ := gram_map dw' gr
  have vec : ∀ f, PosT f → w f = (Real.exp (-(C f f) / 2) : ℂ) • B (e' (Complex.I • k f)) := fun f hf => by
    rw [← map_smul]; exact (Bv ⟨f, hf⟩).symm
  have vec' : ∀ f, PosT f → B (e' (Complex.I • k f)) = (Real.exp (C f f / 2) : ℂ) • w f := fun f hf => by
    rw [vec f hf, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, show C f f / 2 + -(C f f) / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
  have Fk : Fock fun φ => B (e' φ) := by
    refine ⟨fun φ ψ => by rw [Bi, F.ip], X.dyn.dense.mono (Submodule.span_le.2 ?_)⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [vec f hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  refine ⟨fun φ => B (e' φ), Fk.ip, Fk.dense, vec, fun z hz φ => ?_⟩
  -- the evolution
  have key : ∀ f, PosT f → ∀ φ, inner ℂ (B (e' (Complex.I • k f))) (EE z (B (e' φ))) - Complex.exp (inner ℂ (Complex.I • k f) (E₁ z φ)) = 0 := fun f hf => by
    have hz' : 0 ≤ (star z).re := by simpa using hz
    have a : ∀ x y, inner ℂ x (EE z y) = inner ℂ (EE (star z) x) y := fun x y => by rw [X.dyn.adj _ hz', star_star]
    refine ext_real ?_ (fun r r' => ?_) (ikR X hC) (ikR_dense X hC) ?_
    · have := Fk.cont
      exact (continuous_const.inner ((EE z).continuous.comp this)).sub (Complex.continuous_exp.comp (continuous_const.inner (E₁ z).continuous))
    · simp only [a]
      refine (Fk.entire _ r r').sub ?_
      simp only [map_add, map_smul, inner_add_right, inner_smul_right]
      fun_prop
    · rintro _ ⟨g, hg, rfl⟩
      rw [vec' f hf, vec' g hg, map_smul, inner_smul_left, inner_smul_right, X.free z hz f g hf hg, map_smul, ip_I, Complex.conj_ofReal, sub_eq_zero, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add, show C f f / 2 + C g g / 2 + -(C f f + C g g) / 2 = 0 by ring, Real.exp_zero,
        Complex.ofReal_one, one_mul]
  refine X.dyn.dense.eq_of_inner_right (𝕜 := ℂ) fun x hx => ?_
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨f, hf, rfl⟩ := h
    rw [vec f hf, inner_smul_left, inner_smul_left, sub_eq_zero.1 (key f hf φ), ← Fk.ip]
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, inner_add_left, ha, hb]
  | smul c a _ ha => rw [inner_smul_left, inner_smul_left, ha]

end theory

/-! ### Words -/

section words
variable {C : HTest → HTest → ℝ} {G K X : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {w : HTest → G} {EE : ℂ → G →L[ℂ] G} {k : HTest → K} {E₁ : ℂ → K →L[ℂ] K} {e : K → G} (F : Coherent C w EE k E₁ e)
include F

/-- **Wick's theorem** for words of Weyl operators and evolutions at complex times. -/
theorem word_vac {ψ : X → K} {A : X → G →L[ℂ] G} (hA : ∀ h, IsWeylOp e (ψ h) (A h)) (l : List (ℂ × X)) (hl : ∀ p ∈ l, 0 ≤ p.1.re) :
    word A EE l (e 0) = Complex.exp (-wickA E₁ ψ l) • e (Complex.I • createdA E₁ ψ l) := by
  induction l with
  | nil => simp [word, wickA, createdA]
  | cons p l ih =>
    have h : word A EE (p :: l) (e 0) = A p.2 (EE p.1 (word A EE l (e 0))) := rfl
    rw [h, ih fun q hq => hl q (List.mem_cons_of_mem _ hq), map_smul, F.evo _ (hl p List.mem_cons_self), map_smul, hA, smul_smul, ← Complex.exp_add, map_smul]
    have i : inner ℂ (Complex.I • ψ p.2) (Complex.I • E₁ p.1 (createdA E₁ ψ l)) = inner ℂ (ψ p.2) (E₁ p.1 (createdA E₁ ψ l)) := by
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [i, ← smul_add, add_comm (E₁ _ _)]
    congr 2
    have w : wickA E₁ ψ (p :: l) = (‖ψ p.2‖ : ℂ) ^ 2 / 2 + inner ℂ (ψ p.2) (E₁ p.1 (createdA E₁ ψ l)) + wickA E₁ ψ l := rfl
    rw [w]; ring

/-- Weyl operators are isometries. -/
lemma weylOp_iso {ψ : K} {A : G →L[ℂ] G} (h : IsWeylOp e ψ A) (x : G) : ‖A x‖ = ‖x‖ := by
  refine ip_total (dense_lc F.dense) (fun φ χ => ?_) x
  rw [h, h, inner_smul_left, inner_smul_right, F.ip, F.ip, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have n : inner ℂ (Complex.I • ψ) (Complex.I • ψ) = (‖ψ‖ : ℂ) ^ 2 := by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]; exact inner_self_eq_norm_sq_to_K ψ
  have s : (starRingEnd ℂ) (inner ℂ (Complex.I • ψ) φ) = inner ℂ φ (Complex.I • ψ) := inner_conj_symm _ _
  rw [inner_add_left, inner_add_right, inner_add_right, n, map_sub, s]
  simp only [map_div₀, map_neg, map_pow, Complex.conj_ofReal, map_ofNat]; ring

lemma Coherent.fock : Fock e := ⟨F.ip, F.dense⟩

theorem weylOp_exists [CompleteSpace G] (ψ : K) : ∃ A, IsWeylOp e ψ A := ⟨Wey e (Complex.I • ψ), fun φ => by rw [Wey_e F.fock, norm_smul, Complex.norm_I, one_mul]⟩

end words

end RealTime.Lat
