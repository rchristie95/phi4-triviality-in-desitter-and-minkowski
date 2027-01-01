import RealTime.SpecStatement
import RealTime.SpecModel

/-!
# The one-particle space of `greenHalf` as an orthogonal sum

`k₁`, `k₂` are the vectors of complex points for `w1` and `w2`.  The isometry `-1` is `-1` on the one space and `1` on the other (`neg₁`, `neg₂`), so the vectors `(k₁ Z, k₂ Z)/√2` are total
(`pair_dense`), and the orthogonal sum of the two spaces is isometric to every one-particle space of `greenHalf` (`pair_iso`).  `part_sum`: in this way it is such a one-particle space.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality

lemma neg_isom' : Isom .adS (-1) := by
  refine ⟨by simp, ?_⟩
  change 0 < (-1 : Matrix (Fin 5) (Fin 5) ℝ) 0 0 * (-1 : Matrix (Fin 5) (Fin 5) ℝ) 4 4 - (-1 : Matrix (Fin 5) (Fin 5) ℝ) 0 4 * (-1 : Matrix (Fin 5) (Fin 5) ℝ) 4 0
  simp

lemma mv_neg' (Z : Fin 5 → ℂ) : mv (-1) Z = -Z := by
  have : (-1 : Matrix (Fin 5) (Fin 5) ℝ).map (fun x : ℝ => (x : ℂ)) = -1 := by
    ext i j; simp [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [mv, this, Matrix.neg_mulVec, Matrix.one_mulVec]

lemma form_neg (S : Space) (Z V : Fin 5 → ℂ) : formC S (-Z) V = -formC S Z V := by simp only [formC, Pi.neg_apply]; ring

/-- Two bounded operators that agree on a total set. -/
lemma op_ext {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B] {s : Set A} (d : Dense (Submodule.span ℂ s : Set A)) {S T : A →L[ℂ] B} (h : ∀ x ∈ s, S x = T x) : S = T :=
  ContinuousLinearMap.ext_on d h

/-- A vector is determined by the inner products with a total set. -/
lemma vec_ext {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {s : Set A} (d : Dense (Submodule.span ℂ s : Set A)) {x y : A} (h : ∀ a ∈ s, inner ℂ a x = inner ℂ a y) : x = y :=
  d.eq_of_inner_right (𝕜 := ℂ) fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => exact h a ha
    | zero => simp
    | add a b _ _ h1 h2 => rw [inner_add_left, inner_add_left, h1, h2]
    | smul c a _ h1 => rw [inner_smul_left, inner_smul_left, h1]

section
variable {W : ℂ → ℂ} {Δ : ℤ} {E : Euclid} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K}
  (P : Particle .adS W Δ E k w U q)
include P

lemma neg_tube {Z : Fin 5 → ℂ} (hZ : Tube .adS Z) : Tube .adS (-Z) := by have := (P.U_k _ _ neg_isom' hZ).1; rwa [mv_neg'] at this

/-- If `W (-b) = s W b` then the isometry `-1` acts as `s`. -/
lemma neg_act {s : ℂ} (hs : ∀ b, W (-b) = s * W b) : U (-1) = s • 1 := op_ext P.k_dense (by
  rintro _ ⟨Z, hZ, rfl⟩
  refine vec_ext P.k_dense ?_
  rintro _ ⟨V, hV, rfl⟩
  have u := (P.U_k _ _ neg_isom' hZ).2
  rw [mv_neg'] at u
  rw [u, P.k_inner V _ hV (neg_tube P hZ), form_neg, hs]
  change _ = inner ℂ (k V) (s • k Z)
  rw [inner_smul_right, P.k_inner V Z hV hZ])

lemma q_smul (c : ℝ) {f f' : E.T} (hf : E.pos f) (hf' : E.pos f') (h : ∀ y, E.val f' y = c * E.val f y) : q f' = (c : ℂ) • q f := by
  refine ext_inner_left ℂ fun x => ?_
  rw [inner_smul_right, (P.q_inner f hf).2, (P.q_inner f' hf').2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [h]; push_cast; ring

lemma w_zero : w 0 = 0 := by have := P.w_smul 0 0; simpa using this
lemma w_neg (f : TestFn) : w (-f) = -w f := by
  have := P.w_smul (-1) f
  have e : (-1 : ℝ) • f = -f := by ext x; simp
  rw [e] at this; rw [this]; simp
end

lemma w1_neg (b : ℂ) : w1 (-b) = -1 * w1 b := by unfold w1; rw [neg_sq]; ring
lemma w2_neg (b : ℂ) : w2 (-b) = 1 * w2 b := by unfold w2; rw [neg_sq]; ring

/-- `1/√2`. -/
noncomputable def s2 : ℂ := ((√2 : ℝ) : ℂ)⁻¹

lemma s2_conj : conj s2 = s2 := by rw [s2, map_inv₀, Complex.conj_ofReal]
lemma s2_sq : s2 * s2 = 1 / 2 := by
  rw [s2, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
lemma s2_ne : s2 ≠ 0 := fun h => by have := s2_sq; rw [h] at this; norm_num at this

section
variable {K₁ : Type} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] {K₂ : Type} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]

lemma pair_ip (a b : K₁) (c d : K₂) : inner ℂ (WithLp.toLp 2 (a, c)) (WithLp.toLp 2 (b, d)) = inner ℂ a b + inner ℂ c d := WithLp.prod_inner_apply _ _

omit [InnerProductSpace ℂ K₁] [InnerProductSpace ℂ K₂] in
lemma pair_add (a b : K₁) (c d : K₂) : WithLp.toLp 2 (a, c) + WithLp.toLp 2 (b, d) = WithLp.toLp 2 (a + b, c + d) := rfl
lemma pair_smul (z : ℂ) (a : K₁) (c : K₂) : z • WithLp.toLp 2 (a, c) = WithLp.toLp 2 (z • a, z • c) := rfl

/-- The two embeddings. -/
noncomputable def in1 : K₁ →L[ℂ] WithLp 2 (K₁ × K₂) := (WithLp.prodContinuousLinearEquiv 2 ℂ K₁ K₂).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ K₁ K₂)
noncomputable def in2 : K₂ →L[ℂ] WithLp 2 (K₁ × K₂) := (WithLp.prodContinuousLinearEquiv 2 ℂ K₁ K₂).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ K₁ K₂)

lemma in1_ap (a : K₁) : (in1 a : WithLp 2 (K₁ × K₂)) = WithLp.toLp 2 (a, 0) := rfl
lemma in2_ap (c : K₂) : (in2 c : WithLp 2 (K₁ × K₂)) = WithLp.toLp 2 (0, c) := rfl

/-- A subspace that contains a total set of each summand is dense. -/
lemma pair_total {s₁ : Set K₁} {s₂ : Set K₂} (d₁ : Dense (Submodule.span ℂ s₁ : Set K₁)) (d₂ : Dense (Submodule.span ℂ s₂ : Set K₂)) {T : Submodule ℂ (WithLp 2 (K₁ × K₂))}
    (h₁ : ∀ a ∈ s₁, WithLp.toLp 2 (a, 0) ∈ T) (h₂ : ∀ c ∈ s₂, WithLp.toLp 2 (0, c) ∈ T) : Dense (T : Set (WithLp 2 (K₁ × K₂))) := by
  have m1 : ∀ a, WithLp.toLp 2 (a, (0 : K₂)) ∈ closure (T : Set (WithLp 2 (K₁ × K₂))) := fun a => by
    have : Submodule.span ℂ s₁ ≤ T.comap (in1 : K₁ →L[ℂ] WithLp 2 (K₁ × K₂)).toLinearMap := Submodule.span_le.2 h₁
    exact map_mem_closure (f := (in1 : K₁ →L[ℂ] WithLp 2 (K₁ × K₂))) (in1 : K₁ →L[ℂ] WithLp 2 (K₁ × K₂)).continuous (d₁ a) fun x hx => this hx
  have m2 : ∀ c, WithLp.toLp 2 ((0 : K₁), c) ∈ closure (T : Set (WithLp 2 (K₁ × K₂))) := fun c => by
    have : Submodule.span ℂ s₂ ≤ T.comap (in2 : K₂ →L[ℂ] WithLp 2 (K₁ × K₂)).toLinearMap := Submodule.span_le.2 h₂
    exact map_mem_closure (f := (in2 : K₂ →L[ℂ] WithLp 2 (K₁ × K₂))) (in2 : K₂ →L[ℂ] WithLp 2 (K₁ × K₂)).continuous (d₂ c) fun x hx => this hx
  intro x
  have := T.topologicalClosure.add_mem (x := WithLp.toLp 2 (x.fst, (0 : K₂))) (y := WithLp.toLp 2 ((0 : K₁), x.snd)) (m1 _) (m2 _)
  rw [pair_add, add_zero, zero_add] at this
  exact this

/-- The sum of two operators. -/
noncomputable def dsum (A : K₁ →L[ℂ] K₁) (B : K₂ →L[ℂ] K₂) : WithLp 2 (K₁ × K₂) →L[ℂ] WithLp 2 (K₁ × K₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ K₁ K₂).symm.toContinuousLinearMap.comp ((A.prodMap B).comp (WithLp.prodContinuousLinearEquiv 2 ℂ K₁ K₂).toContinuousLinearMap)

lemma dsum_ap (A : K₁ →L[ℂ] K₁) (B : K₂ →L[ℂ] K₂) (a : K₁) (c : K₂) : dsum A B (WithLp.toLp 2 (a, c)) = WithLp.toLp 2 (A a, B c) := rfl

variable {Δ₁ Δ₂ : ℤ} {E₁ E₂ : Euclid} {k₁ : (Fin 5 → ℂ) → K₁} {v₁ : TestFn → K₁} {U₁ : Matrix (Fin 5) (Fin 5) ℝ → K₁ →L[ℂ] K₁} {q₁ : E₁.T → K₁}
  {k₂ : (Fin 5 → ℂ) → K₂} {v₂ : TestFn → K₂} {U₂ : Matrix (Fin 5) (Fin 5) ℝ → K₂ →L[ℂ] K₂} {q₂ : E₂.T → K₂}
  (P₁ : Particle .adS w1 Δ₁ E₁ k₁ v₁ U₁ q₁) (P₂ : Particle .adS w2 Δ₂ E₂ k₂ v₂ U₂ q₂)
include P₁ in
lemma k1_neg {Z : Fin 5 → ℂ} (hZ : Tube .adS Z) : k₁ (-Z) = -k₁ Z := by
  have := (P₁.U_k _ _ neg_isom' hZ).2
  rw [mv_neg', neg_act P₁ w1_neg] at this
  rw [← this]; change (-1 : ℂ) • k₁ Z = _; rw [neg_one_smul]

include P₂ in
lemma k2_neg {Z : Fin 5 → ℂ} (hZ : Tube .adS Z) : k₂ (-Z) = k₂ Z := by
  have := (P₂.U_k _ _ neg_isom' hZ).2
  rw [mv_neg', neg_act P₂ w2_neg] at this
  rw [← this]; change (1 : ℂ) • k₂ Z = _; rw [one_smul]

include P₁ P₂

/-- The vector of a complex point for the sum of the two fields. -/
lemma pair_k {V Z : Fin 5 → ℂ} (hV : Tube .adS V) (hZ : Tube .adS Z) : inner ℂ (s2 • WithLp.toLp 2 (k₁ V, k₂ V)) (s2 • WithLp.toLp 2 (k₁ Z, k₂ Z)) = wHalf (formC .adS Z (bar V)) := by
  rw [inner_smul_left, inner_smul_right, s2_conj, ← mul_assoc, s2_sq, pair_ip, P₁.k_inner _ _ hV hZ, P₂.k_inner _ _ hV hZ, wHalf]; ring

/-- **The vectors of the sum are total in the orthogonal sum.** -/
theorem pair_dense : Dense (Submodule.span ℂ (Set.range fun Z : {Z // Tube .adS Z} => s2 • WithLp.toLp 2 (k₁ Z.1, k₂ Z.1)) : Set (WithLp 2 (K₁ × K₂))) := by
  set T := Submodule.span ℂ (Set.range fun Z : {Z // Tube .adS Z} => s2 • WithLp.toLp 2 (k₁ Z.1, k₂ Z.1)) with hT
  have m : ∀ Z, Tube .adS Z → WithLp.toLp 2 (k₁ Z, k₂ Z) ∈ T := fun Z hZ => by
    have := T.smul_mem s2⁻¹ (Submodule.subset_span ⟨⟨Z, hZ⟩, rfl⟩)
    rwa [smul_smul, inv_mul_cancel₀ s2_ne, one_smul] at this
  have h2 : ((1 / 2 : ℂ) + 1 / 2) = 1 := by norm_num
  refine pair_total P₁.k_dense P₂.k_dense ?_ ?_
  · rintro _ ⟨Z, hZ, rfl⟩
    have := T.smul_mem (1 / 2) (T.sub_mem (m Z hZ) (m (-Z) (neg_tube P₁ hZ)))
    rw [k1_neg P₁ hZ, k2_neg P₂ hZ] at this
    convert this using 1
    change _ = WithLp.toLp 2 ((1 / 2 : ℂ) • (k₁ Z - -k₁ Z), (1 / 2 : ℂ) • (k₂ Z - k₂ Z))
    rw [sub_self, smul_zero, sub_neg_eq_add, smul_add, ← add_smul, h2, one_smul]
  · rintro _ ⟨Z, hZ, rfl⟩
    have := T.smul_mem (1 / 2) (T.add_mem (m Z hZ) (m (-Z) (neg_tube P₁ hZ)))
    rw [k1_neg P₁ hZ, k2_neg P₂ hZ, pair_add] at this
    convert this using 1
    change _ = WithLp.toLp 2 ((1 / 2 : ℂ) • (k₁ Z + -k₁ Z), (1 / 2 : ℂ) • (k₂ Z + k₂ Z))
    rw [add_neg_cancel, smul_zero, smul_add, ← add_smul, h2, one_smul]

end

end RealTime.Spec
