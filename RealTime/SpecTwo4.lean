import RealTime.SpecTwo3

/-! # The two fields on one Fock space: the structure `TwoFields`, and the sum of the fields -/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

/-- A real multiple of a test function at positive times. -/
lemma pos_smul {g : ℝ → ℝ} {f : (Fin 4 → ℝ) → ℝ} (hf : (halfE g).pos f) (c : ℝ) : (halfE g).pos (fun y => c * f y) := by
  obtain ⟨⟨a, b, d⟩, p⟩ := hf
  have s : tsupport (fun y => c * f y) ⊆ tsupport f := closure_mono fun y hy => by
    simp only [Function.mem_support] at hy ⊢; exact right_ne_zero_of_mul hy
  exact ⟨⟨continuous_const.mul a, b.mul_left, s.trans d⟩, s.trans p⟩

lemma hf_w {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {W : ℂ → ℂ} {Δ : ℤ} {E : Euclid} {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K}
    (P : Particle .adS W Δ E k w U q) (f : TestFn) : w (hf f) = s2 • w f := by rw [hf, P.w_smul, s2]; push_cast; rfl

variable {K₁ : Type} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] {K₂ : Type} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
  {k₁ : (Fin 5 → ℂ) → K₁} {v₁ : TestFn → K₁} {U₁ : Matrix (Fin 5) (Fin 5) ℝ → K₁ →L[ℂ] K₁} {q₁ : (halfE green1).T → K₁}
  {k₂ : (Fin 5 → ℂ) → K₂} {v₂ : TestFn → K₂} {U₂ : Matrix (Fin 5) (Fin 5) ℝ → K₂ →L[ℂ] K₂} {q₂ : (halfE green2).T → K₂}
  (P₁ : Particle .adS w1 1 (halfE green1) k₁ v₁ U₁ q₁) (P₂ : Particle .adS w2 2 (halfE green2) k₂ v₂ U₂ q₂)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : WithLp 2 (K₁ × K₂) → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H}
include P₁ P₂

/-- `Φ₁(f/√2) Φ₂(f/√2)` is the Weyl operator of the sum. -/
lemma F_half (F : Fock e) (f : TestFn) : F₁ e v₁ (hf f) * F₂ e v₂ (hf f) = Wey e (Complex.I • s2 • WithLp.toLp 2 (v₁ f, v₂ f)) := by
  rw [F12 F, hf_w P₁, hf_w P₂]; rfl

/-- **Each of the fields is given by the sum.** -/
lemma F_split (F : Fock e) {f f' : TestFn} (h : ∀ X, f'.1 X = f.1 (-X)) :
    F₁ e v₁ f = F₁ e v₁ (hf (hf (f - f'))) * F₂ e v₂ (hf (hf (f - f'))) ∧ F₂ e v₂ f = F₁ e v₁ (hf (hf (f + f'))) * F₂ e v₂ (hf (hf (f + f'))) := by
  have c : Carried .adS (-1) f f' := fun X _ => by rw [h, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
  have u1 : v₁ f' = -v₁ f := by
    have := P₁.cov _ _ _ neg_isom' c
    rw [neg_act P₁ w1_neg] at this
    rw [← this]; change (-1 : ℂ) • v₁ f = _; rw [neg_one_smul]
  have u2 : v₂ f' = v₂ f := by
    have := P₂.cov _ _ _ neg_isom' c
    rw [neg_act P₂ w2_neg] at this
    rw [← this]; change (1 : ℂ) • v₂ f = _; rw [one_smul]
  have h2 : ((1 / 2 : ℂ) + 1 / 2) = 1 := by norm_num
  constructor
  · rw [F12 F, hf_w P₁, hf_w P₁, hf_w P₂, hf_w P₂, smul_smul, smul_smul, s2_sq, sub_eq_add_neg, P₁.w_add, P₂.w_add, w_neg P₁, w_neg P₂, u1, u2, neg_neg, add_neg_cancel, smul_zero, smul_add, ← add_smul, h2, one_smul, F₁]
  · rw [F12 F, hf_w P₁, hf_w P₁, hf_w P₂, hf_w P₂, smul_smul, smul_smul, s2_sq, P₁.w_add, P₂.w_add, u1, u2, add_neg_cancel, smul_zero, smul_add, ← add_smul, h2, one_smul, F₂]

/-- **The two fields.** -/
theorem two_fields {q : (halfE greenHalf).T → WithLp 2 (K₁ × K₂)} (hq : ∀ f, (halfE greenHalf).pos f → q f = s2 • WithLp.toLp 2 (q₁ f, q₂ f)) {Φ : TestFn → H →L[ℂ] H}
    (T : FreeTheory .adS (halfE greenHalf) (fun f => s2 • WithLp.toLp 2 (v₁ f, v₂ f)) (fun Λ => dsum (U₁ Λ) (U₂ Λ)) q e Γ Φ)
    (A₁ : ∀ f g, (halfE green1).pos f → (halfE green1).pos g → -((halfE green1).cov (g - (halfE green1).refl f) (g - (halfE green1).refl f)) / 2 = -((halfE green1).cov f f) / 2 + -((halfE green1).cov g g) / 2 + (halfE green1).cov ((halfE green1).refl f) g)
    (A₂ : ∀ f g, (halfE green2).pos f → (halfE green2).pos g → -((halfE green2).cov (g - (halfE green2).refl f) (g - (halfE green2).refl f)) / 2 = -((halfE green2).cov f f) / 2 + -((halfE green2).cov g g) / 2 + (halfE green2).cov ((halfE green2).refl f) g) :
    TwoFields v₁ U₁ q₁ v₂ U₂ q₂ e Γ (F₁ e v₁) (F₂ e v₂) ∧ FreeTheory .adS (halfE greenHalf) (fun f => s2 • WithLp.toLp 2 (v₁ f, v₂ f)) (fun Λ => dsum (U₁ Λ) (U₂ Λ)) q e Γ fun f => F₁ e v₁ (hf f) * F₂ e v₂ (hf f) := by
  have F : Fock e := ⟨T.e_inner, T.e_dense⟩
  have ΦW : Φ = fun f => F₁ e v₁ (hf f) * F₂ e v₂ (hf f) := funext fun f => F.ext fun ψ => by 
    have n : ‖Complex.I • s2 • WithLp.toLp 2 (v₁ f, v₂ f)‖ = ‖s2 • WithLp.toLp 2 (v₁ f, v₂ f)‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [F_half P₁ P₂ F, Wey_e F, T.Φ_e, n]
  have iso : ∀ Λ, Isom .adS Λ → ∀ x y, inner ℂ (dsum (U₁ Λ) (U₂ Λ) x) (dsum (U₁ Λ) (U₂ Λ) y) = inner ℂ x y := fun Λ l x y => by
    change inner ℂ (WithLp.toLp 2 (U₁ Λ x.fst, U₂ Λ x.snd)) (WithLp.toLp 2 (U₁ Λ y.fst, U₂ Λ y.snd)) = inner ℂ (WithLp.toLp 2 (x.fst, x.snd)) (WithLp.toLp 2 (y.fst, y.snd))
    rw [pair_ip, pair_ip, P₁.U_unitary Λ l, P₂.U_unitary Λ l]
  have ΓG : ∀ Λ, Isom .adS Λ → Γ Λ = Gam e (dsum (U₁ Λ) (U₂ Λ)) := fun Λ l => F.ext fun ψ => by rw [T.Γ_e Λ l, Gam_e F (iso Λ l)]
  rw [ΦW] at T
  refine ⟨
  { e_inner := T.e_inner
    e_dense := T.e_dense
    Γ_e := fun Λ l φ χ => by rw [T.Γ_e Λ l, dsum_ap]
    cov₁ := fun Λ f f' l c => by rw [ΓG Λ l, F₁, Gam_Wey F (iso Λ l), map_smul, dsum_ap, P₁.cov Λ f f' l c, map_zero, F₁]
    cov₂ := fun Λ f f' l c => by rw [ΓG Λ l, F₂, Gam_Wey F (iso Λ l), map_smul, dsum_ap, P₂.cov Λ f f' l c, map_zero, F₂]
    Φ₁_e := fun f ψ => by rw [F₁, Wey_e F, n1]
    Φ₂_e := fun f ψ => by rw [F₂, Wey_e F, n2]
    comm := F21 F v₁ v₂
    indep := fun A hA B hB => F_indep F v₁ v₂ (w_zero P₁) (w_zero P₂) P₁.w_add P₂.w_add hA hB
    vac := F12_vac F v₁ v₂
    cyclic := ?_
    rec_inner := fun f h f' h' pf ph pf' ph' => ?_
    rec_dense := ?_ }, T⟩
  · refine T.Φ_cyclic.mono (Submodule.span_mono ?_)
    rintro _ ⟨f, rfl⟩; exact ⟨(hf f, hf f), rfl⟩
  · have c1 : inner ℂ (q₁ f) (q₁ f') = (covH green1 ((halfE green1).refl f) f' : ℂ) := P₁.q_cov f f' pf pf'
    have c2 : inner ℂ (q₂ h) (q₂ h') = (covH green2 ((halfE green2).refl h) h' : ℂ) := P₂.q_cov h h' ph ph'
    have a1 : -(covH green1 (f' - (halfE green1).refl f) (f' - (halfE green1).refl f)) / 2 = -(covH green1 f f) / 2 + -(covH green1 f' f') / 2 + covH green1 ((halfE green1).refl f) f' := A₁ f f' pf pf'
    have a2 : -(covH green2 (h' - (halfE green2).refl h) (h' - (halfE green2).refl h)) / 2 = -(covH green2 h h) / 2 + -(covH green2 h' h') / 2 + covH green2 ((halfE green2).refl h) h' := A₂ h h' ph ph'
    unfold pairVec
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, T.e_inner, i_ip, pair_ip, c1, c2, a1, a2]
    norm_cast
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  · refine T.rec_dense.mono (Submodule.span_le.2 ?_)
    rintro _ ⟨f, pf, rfl⟩
    set g : (Fin 4 → ℝ) → ℝ := fun y => (√2)⁻¹ * f y with hg
    have s : (((√2)⁻¹ : ℝ) : ℂ) = s2 := by rw [s2]; push_cast; rfl
    have pg : (halfE greenHalf).pos g := pos_smul pf _
    have e1 : q₁ g = s2 • q₁ f := by rw [← s]; exact q_smul P₁ _ pf pg fun _ => rfl
    have e2 : q₂ g = s2 • q₂ f := by rw [← s]; exact q_smul P₂ _ pf pg fun _ => rfl
    have m : pairVec q₁ q₂ e g g ∈ Submodule.span ℂ {x | ∃ f h, (halfE green1).pos f ∧ (halfE green2).pos h ∧ x = pairVec q₁ q₂ e f h} := Submodule.subset_span ⟨g, g, pg, pg, rfl⟩
    have n : (Real.exp (-(covH green1 g g + covH green2 g g) / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have m' := Submodule.smul_mem _ (Real.exp (-(covH green1 g g + covH green2 g g) / 2) : ℂ)⁻¹ m
    rw [pairVec, smul_smul, inv_mul_cancel₀ n, one_smul, e1, e2, ← pair_smul, ← hq f pf] at m'
    exact Submodule.smul_mem _ _ m'

end RealTime.Spec
