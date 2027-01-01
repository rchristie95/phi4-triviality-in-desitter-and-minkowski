import RealTime.KmsConc
import DSTriviality.CurvVec

/-!
# Mixing of the boosts of Minkowski space, and the other facts that `KmsMix.lean`, `KmsUniq.lean` and `KmsGround.lean` need
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix ContDiff

namespace RealTime.Kms

open DSTriviality.Mink

/-- The boost at complex points. -/
noncomputable def bz (s : ℝ) (w : Fin 4 → ℂ) : Fin 4 → ℂ := ![Complex.cosh s * w 0 + Complex.sinh s * w 1, Complex.sinh s * w 0 + Complex.cosh s * w 1, w 2, w 3]

lemma tb_iff {w : Fin 4 → ℂ} (h : Tb w) : 0 < (w 0).im ∧ (w 1).im ^ 2 + (w 2).im ^ 2 + (w 3).im ^ 2 < (w 0).im ^ 2 := by
  have h0 : ‖spi w‖ < (w 0).im := h
  have p := (norm_nonneg _).trans_lt h0
  refine ⟨p, ?_⟩
  rw [← sp_norm fun i => (w i).im]
  exact pow_lt_pow_left₀ h0 (norm_nonneg _) two_ne_zero

lemma bz_tb {w : Fin 4 → ℂ} (h : Tb w) (s : ℝ) : Tb (bz s w) := by
  obtain ⟨p, q⟩ := tb_iff h
  have c := Real.cosh_sq s
  have sr : (Complex.sinh (s : ℂ)).re = Real.sinh s := by rw [← ofReal_sinh, ofReal_re]
  have i0 : (bz s w 0).im = Real.cosh s * (w 0).im + Real.sinh s * (w 1).im := by simp [bz, sr]
  have i1 : (bz s w 1).im = Real.sinh s * (w 0).im + Real.cosh s * (w 1).im := by simp [bz, sr]
  have l := abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (w 2).im, sq_nonneg (w 3).im] : (w 1).im ^ 2 < (w 0).im ^ 2) p.le)
  have e1 : 0 < (Real.cosh s + Real.sinh s) * ((w 0).im + (w 1).im) := by rw [Real.cosh_add_sinh]; exact mul_pos (Real.exp_pos _) (by linarith)
  have e2 : 0 < (Real.cosh s - Real.sinh s) * ((w 0).im - (w 1).im) := by rw [Real.cosh_sub_sinh]; exact mul_pos (Real.exp_pos _) (by linarith)
  have p' : 0 < (bz s w 0).im := by rw [i0]; nlinarith
  refine lt_of_pow_lt_pow_left₀ 2 p'.le ?_
  change ‖sp fun i => (bz s w i).im‖ ^ 2 < _
  rw [sp_norm, i0, i1]
  change _ + (w 2).im ^ 2 + (w 3).im ^ 2 < _
  nlinarith

/-- The boosts act on the vectors of complex points. -/
lemma U_bz {w : Fin 4 → ℂ} (h : Tb w) (s : ℝ) : U 0 (boostM s) (kpt w) = kpt (bz s w) := by
  refine Lp.ext ?_
  have a := (cone_inv (boostM_lor s).inv).quasiMeasurePreserving.ae (kpt_ae h)
  filter_upwards [U_ae (boostM_lor s) 0 (kpt w), a, kpt_ae (bz_tb h s)] with p h1 h2 h3
  obtain ⟨b0, b1, b2, bn⟩ := bst_boost s p
  rw [h1, h2, h3, ph_zero, one_mul, boostM_inv, phc, phc, b0, b1, b2, bn]
  congr 1
  simp only [bz, Matrix.cons_val]; push_cast; ring

lemma bz_inner {v w : Fin 4 → ℂ} (hv : Tb v) (hw : Tb w) (s : ℝ) : inner ℂ (kpt v) (U 0 (boostM s) (kpt w)) =
    2 * Real.pi * ((w 0 + w 1) * conj (v 0 - v 1) * Real.exp s + (w 0 - w 1) * conj (v 0 + v 1) * Real.exp (-s) + (-Qc w - Qc (fun i => conj (v i)) - 2 * (w 2 * conj (v 2) + w 3 * conj (v 3))))⁻¹ := by
  rw [U_bz hw, kpt_ip hv (bz_tb hw s), div_eq_mul_inv]
  congr 2
  have c := Complex.cosh_sq s
  have e1 : (Real.exp s : ℂ) = Complex.cosh s + Complex.sinh s := by rw [Complex.cosh_add_sinh, ofReal_exp]
  have e2 : (Real.exp (-s) : ℂ) = Complex.cosh s - Complex.sinh s := by rw [Complex.cosh_sub_sinh, ofReal_exp, ofReal_neg]
  rw [e1, e2, map_sub, map_add]
  simp only [Qc, bz, Matrix.cons_val]
  linear_combination (w 1 ^ 2 - w 0 ^ 2) * c

/-- **Mixing** of the boosts. -/
theorem boostM_mix : Mixing fun s => U 0 (boostM s) := by
  refine mixing_of (A := kpt '' {w | Tb w}) boostM_grp (dense_of_orth fun _ h => kpt_total fun w hw => h _ ⟨w, hw, rfl⟩) ?_
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  have ne : ∀ {w : Fin 4 → ℂ}, Tb w → w 0 + w 1 ≠ 0 ∧ w 0 - w 1 ≠ 0 := fun {w} h => by
    obtain ⟨p, q⟩ := tb_iff h
    have l := abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (w 2).im, sq_nonneg (w 3).im] : (w 1).im ^ 2 < (w 0).im ^ 2) p.le)
    constructor <;> intro h <;> have := congrArg Complex.im h <;> simp at this <;> linarith [l.1, l.2]
  have t := (exp_decay (mul_ne_zero (ne hw).1 ((map_ne_zero (starRingEnd ℂ)).2 (ne hv).2)) ((w 0 - w 1) * conj (v 0 + v 1))
    (-Qc w - Qc (fun i => conj (v i)) - 2 * (w 2 * conj (v 2) + w 3 * conj (v 3)))).const_mul (2 * (Real.pi : ℂ))
  rw [mul_zero] at t
  exact t.congr fun s => (bz_inner hv hw s).symm

variable {k : FlatTriviality.Test → FlatTriviality.OnePart} {w : FlatTriviality.Schw → FlatTriviality.OnePart}
  {V : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart} {E₁ : ℂ → FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart}

/-- The boosts of a wedge are conjugate to the standard ones. -/
lemma wedge_split (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) :
    ∃ W : FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart, (∀ (s : ℝ) (φ ψ : FlatTriviality.OnePart),
      inner ℂ φ (V (b - timeM Λ s *ᵥ b) (timeM Λ s) ψ) = inner ℂ (W φ) (V 0 (boostM s) (W ψ))) ∧ W * V b Λ = 1 := by
  obtain ⟨a1, a2⟩ := linv l
  have li := l.inv
  have e0 : ∀ s, timeM Λ s = Λ * boostM s * Λ⁻¹ := fun s => rfl
  have tl := timeM_lor l
  generalize Λ⁻¹ = M at a1 a2 li e0
  refine ⟨V (-(M *ᵥ b)) M, fun s φ ψ => ?_, ?_⟩
  · have h1 := P.U_mul (-(M *ᵥ b)) (b - timeM Λ s *ᵥ b) _ _ li (tl s)
    have h2 := P.U_mul 0 (-(M *ᵥ b)) _ _ (boostM_lor s) li
    have e : M * timeM Λ s = boostM s * M := by rw [e0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a2, Matrix.one_mul]
    have e' : -(M *ᵥ b) + M *ᵥ (b - timeM Λ s *ᵥ b) = 0 + boostM s *ᵥ -(M *ᵥ b) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, e, Matrix.mulVec_neg, Matrix.mulVec_mulVec]; abel
    rw [e, e', ← h2] at h1
    rw [← P.U_unitary _ _ li]
    have h3 : V (-(M *ᵥ b)) M (V (b - timeM Λ s *ᵥ b) (timeM Λ s) ψ) = V 0 (boostM s) (V (-(M *ᵥ b)) M ψ) :=
      congrArg (fun A : FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart => A ψ) h1
    rw [h3]
  · rw [P.U_mul _ _ _ _ li l, a2, neg_add_cancel, P.U_one]

theorem wedge_mix (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) : Mixing fun s => V (b - timeM Λ s *ᵥ b) (timeM Λ s) := fun φ ψ => by
  obtain ⟨W, h, -⟩ := wedge_split P b l
  have t := boostM_mix (W φ) (W ψ)
  simp only [← one_U P 0 (boostM_lor _)] at t
  exact ⟨t.1.congr fun s => (h s φ ψ).symm, t.2.congr fun s => (h s φ ψ).symm⟩

/-- The matrix element with a singularity at `iπ`. -/
theorem wedge_sech (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) :
    ∃ φ : FlatTriviality.OnePart, ∃ a : ℝ, 0 < a ∧ ∀ s : ℝ, inner ℂ φ (V (b - timeM Λ s *ᵥ b) (timeM Λ s) φ) = sech a s := by
  have pi0 := Real.pi_pos
  have t : Tb ![I, 0, 0, 0] := by
    have : spi ![I, 0, 0, 0] = 0 := by ext i; fin_cases i <;> simp [spi, sp]
    unfold Tb; rw [this]; simp
  obtain ⟨W, h, i⟩ := wedge_split P b l
  have inv : W (V b Λ (kpt ![I, 0, 0, 0])) = kpt ![I, 0, 0, 0] := congrArg (fun A : FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart => A (kpt ![I, 0, 0, 0])) i
  refine ⟨V b Λ (kpt ![I, 0, 0, 0]), Real.pi / 2, by positivity, fun s => ?_⟩
  rw [h, inv, one_U P 0 (boostM_lor s)]
  refine (bz_inner t t s).trans ?_
  have c := Complex.cosh_two_mul (s / 2 : ℂ)
  have c' := Complex.cosh_sq (s / 2 : ℂ)
  rw [mul_div_cancel₀ _ two_ne_zero] at c
  have e1 : (Real.exp s : ℂ) = Complex.cosh s + Complex.sinh s := by rw [Complex.cosh_add_sinh, ofReal_exp]
  have e2 : (Real.exp (-s) : ℂ) = Complex.cosh s - Complex.sinh s := by rw [Complex.cosh_sub_sinh, ofReal_exp, ofReal_neg]
  have f : ((![I, 0, 0, 0] : Fin 4 → ℂ) 0 + (![I, 0, 0, 0] : Fin 4 → ℂ) 1) * conj ((![I, 0, 0, 0] : Fin 4 → ℂ) 0 - (![I, 0, 0, 0] : Fin 4 → ℂ) 1) * Real.exp s +
      ((![I, 0, 0, 0] : Fin 4 → ℂ) 0 - (![I, 0, 0, 0] : Fin 4 → ℂ) 1) * conj ((![I, 0, 0, 0] : Fin 4 → ℂ) 0 + (![I, 0, 0, 0] : Fin 4 → ℂ) 1) * Real.exp (-s) +
      (-Qc ![I, 0, 0, 0] - Qc (fun i => conj ((![I, 0, 0, 0] : Fin 4 → ℂ) i)) - 2 * ((![I, 0, 0, 0] : Fin 4 → ℂ) 2 * conj ((![I, 0, 0, 0] : Fin 4 → ℂ) 2) +
        (![I, 0, 0, 0] : Fin 4 → ℂ) 3 * conj ((![I, 0, 0, 0] : Fin 4 → ℂ) 3))) = 4 * Complex.cosh (s / 2) ^ 2 := by
    rw [e1, e2]
    simp only [Qc, Matrix.cons_val, add_zero, sub_zero, map_zero, conj_I, mul_zero]
    linear_combination 2 * c - 2 * c' - (2 * Complex.cosh s + 2) * I_sq
  rw [f, sech]
  push_cast
  rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]; congr 1; ring

/-- In every wedge there is a test function whose vector does not vanish. -/
theorem wedge_ne (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) : ∃ h ∈ wedge b Λ, w h ≠ 0 := by
  let χ : ContDiffBump (WithLp.toLp 2 ![0, 2, 0, 0] : R4) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : 𝓢(R4, ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  have fv : ∀ x, cr f x = χ (WithLp.toLp 2 x) := fun x => rfl
  have inw : InW f := fun x hx => by
    have hX : (WithLp.toLp 2 x : R4) ∈ Metric.closedBall (WithLp.toLp 2 ![0, 2, 0, 0] : R4) 1 := by rw [← χ.tsupport_eq]; exact subset_tsupport _ hx
    have n := mem_closedBall_iff_norm.1 hX
    have h0 := abs_le.1 ((PiLp.norm_apply_le (WithLp.toLp 2 x - WithLp.toLp 2 ![0, 2, 0, 0] : R4) 0).trans n)
    have h1 := abs_le.1 ((PiLp.norm_apply_le (WithLp.toLp 2 x - WithLp.toLp 2 ![0, 2, 0, 0] : R4) 1).trans n)
    simp at h0 h1
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have ne : wv f ≠ 0 := fun z => by
    have c0' : (c0 : ℂ) ≠ 0 := by
      intro q
      -- otherwise all vectors vanish
      have all : ∀ h, wv h = 0 := fun h => Lp.ext (by
        filter_upwards [wv_ae h, Lp.coeFn_zero ℂ 2 cone] with p h1 h2
        rw [h1, h2, q, zero_mul]; rfl)
      have t : Tb ![I, 0, 0, 0] := by
        have : spi ![I, 0, 0, 0] = 0 := by ext i; fin_cases i <;> simp [spi, sp]
        unfold Tb; rw [this]; simp
      have d := wv_dense (kpt ![I, 0, 0, 0])
      have r : Set.range wv ⊆ {0} := by rintro _ ⟨h, rfl⟩; exact all h
      have z0 : kpt ![I, 0, 0, 0] = 0 := by simpa using closure_mono r d
      have ip := kpt_ip t t
      rw [z0, inner_zero_left] at ip
      have := div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne' : (Real.pi : ℂ) ≠ 0)) (neg_ne_zero.2 (Qc_ne t t))
      exact this ip.symm
    refine wf_ne (h := f) (fun x => χ.nonneg) (x₀ := ![0, 2, 0, 0]) (by rw [fv, χ.one_of_mem_closedBall (by simp [χ])]; exact one_pos) ?_
    have := wv_ae f
    rw [z] at this
    filter_upwards [this, Lp.coeFn_zero ℂ 2 cone] with p h1 h2
    rw [h2] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left c0'
  obtain ⟨f', m⟩ := exists_moved l b f
  have cov := P.cov b Λ f f' l m
  refine ⟨f', fun x hx => ?_, fun z => ne ?_⟩
  · obtain ⟨a1, a2⟩ := linv l
    have e : x = Λ *ᵥ (Λ⁻¹ *ᵥ (x - b)) + b := by rw [Matrix.mulVec_mulVec, a1, Matrix.one_mulVec, sub_add_cancel]
    refine ⟨Λ⁻¹ *ᵥ (x - b), by rw [add_comm]; exact e, inw _ ?_⟩
    have := m (Λ⁻¹ *ᵥ (x - b))
    rw [← e] at this
    intro q
    exact hx (this.trans q)
  · rw [z] at cov
    have n := P.U_unitary b Λ l (w f) (w f)
    rw [cov, inner_zero_left] at n
    rw [← one_w P]
    exact inner_self_eq_zero.1 n.symm

end RealTime.Kms
