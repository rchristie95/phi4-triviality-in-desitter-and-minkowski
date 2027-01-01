import RealTime.KmsRS
import RealTime.KmsCyc
import RealTime.KmsConcM

/-!
# The Reeh–Schlieder property of the wedge

`region_rs`: the vectors `φ(h)Ω`, `h` supported in the image of a ball, are total.  `spacelike_im`: the fields of a wedge commute with those of a ball in the opposite wedge, also when the supports are not
compact.  `wedge_time`: the boosts carry the wedge into itself.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix

namespace RealTime.Kms

open DSTriviality.Mink

/-- **Locality**: for supports at a spacelike distance that is bounded below, the two-point function is real. -/
theorem spacelike_im {h g : 𝓢(R4, ℝ)} {γ : ℝ} (γ0 : 0 < γ) (s : ∀ x y, cr h x ≠ 0 → cr g y ≠ 0 → γ ≤ -Q (x - y)) : (inner ℂ (wv h) (wv g)).im = 0 := by
  have Qc : Continuous Q := by unfold Q; fun_prop
  have hγ : ∀ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), cr h z.1 * cr g z.2 ≠ 0 → γ ≤ -Q (z.1 - z.2) := fun z hz => s _ _ (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)
  have den : ∀ (ε : ℝ) (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)), (((ε : ℂ) + Complex.I * ((z.1 0 - z.2 0 : ℝ) : ℂ)) ^ 2 + (‖sp z.1 - sp z.2‖ : ℂ) ^ 2) = ((ε ^ 2 - Q (z.1 - z.2) : ℝ) : ℂ) + ((2 * ε * (z.1 0 - z.2 0) : ℝ) : ℂ) * Complex.I := fun ε z => by
    have n := sp_norm (z.1 - z.2)
    rw [← Complex.ofReal_pow ‖sp z.1 - sp z.2‖, ← sp_sub, n]
    simp only [Q, Pi.sub_apply]
    push_cast
    linear_combination ((z.1 0 : ℂ) - z.2 0) ^ 2 * Complex.I_sq
  have L : Tendsto (fun ε : ℝ => ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), ((cr h z.1 * cr g z.2 : ℝ) : ℂ) * wker ε z.1 z.2) (𝓝[>] 0) (𝓝 (∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), ((cr h z.1 * cr g z.2 * (1 / -Q (z.1 - z.2)) : ℝ) : ℂ))) := by
    have I : Integrable (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => |cr h z.1| * |cr g z.2|) ((volume : Measure (Fin 4 → ℝ)).prod (volume : Measure (Fin 4 → ℝ))) := (cr_int h).abs.mul_prod (cr_int g).abs
    have hc := cr_cont h
    have gc := cr_cont g
    have sc := sp_cont
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |cr h z.1| * |cr g z.2| * (1 / γ)) (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ae_of_all _ fun z => ?_) (I.mul_const _) (ae_of_all _ fun z => ?_)
    · refine (Continuous.aestronglyMeasurable (by fun_prop)).mul (Measurable.aestronglyMeasurable ?_)
      unfold wker
      have := sc.measurable
      fun_prop
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      by_cases k : cr h z.1 * cr g z.2 = 0
      · rw [← abs_mul, k]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have a := hγ z k
        unfold wker
        rw [den, norm_div, norm_one]
        refine one_div_le_one_div_of_le γ0 ?_
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        refine le_trans ?_ (le_abs_self _); nlinarith [sq_nonneg ε]
    · by_cases k : cr h z.1 * cr g z.2 = 0
      · simp only [k, Complex.ofReal_zero, zero_mul]; exact tendsto_const_nhds
      · have a := hγ z k
        have ne : ((-Q (z.1 - z.2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (γ0.trans_le a).ne'
        have c : Tendsto (fun ε : ℝ => ((ε ^ 2 - Q (z.1 - z.2) : ℝ) : ℂ) + ((2 * ε * (z.1 0 - z.2 0) : ℝ) : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 ((-Q (z.1 - z.2) : ℝ) : ℂ)) := by
          have := (by fun_prop : Continuous fun ε : ℝ => ((ε ^ 2 - Q (z.1 - z.2) : ℝ) : ℂ) + ((2 * ε * (z.1 0 - z.2 0) : ℝ) : ℂ) * Complex.I).tendsto 0
          refine (this.mono_left nhdsWithin_le_nhds).trans (le_of_eq ?_)
          congr 1; simp
        have := (c.inv₀ ne).const_mul ((cr h z.1 * cr g z.2 : ℝ) : ℂ)
        refine (this.congr fun ε => ?_).trans (le_of_eq ?_)
        · unfold wker; rw [den, one_div]
        · congr 1; push_cast; rw [one_div]
  rw [tendsto_nhds_unique (two_point h g) (L.const_mul _), integral_complex_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]

variable {k : FlatTriviality.Test → FlatTriviality.OnePart} {w : FlatTriviality.Schw → FlatTriviality.OnePart}
  {V : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart} {E₁ : ℂ → FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart}

/-- The test functions that vanish outside of `b + Λ (ball x₀ r)`. -/
def region (b : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (x₀ : Fin 4 → ℝ) (r : ℝ) : Set FlatTriviality.Schw := {h | ∀ x, cr h x ≠ 0 → ∃ y, x = b + Λ *ᵥ y ∧ ‖y - x₀‖ < r}

/-- **Reeh–Schlieder** for the image of a ball under a Poincaré transformation. -/
theorem region_rs (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) (x₀ : Fin 4 → ℝ) {r : ℝ} (r0 : 0 < r) {ψ : FlatTriviality.OnePart}
    (h : ∀ g ∈ region b Λ x₀ r, inner ℂ (w g) ψ = 0) : ψ = 0 := by
  obtain ⟨a1, a2⟩ := linv l
  have inv : V b Λ (V (-(Λ⁻¹ *ᵥ b)) Λ⁻¹ ψ) = ψ := by
    have := P.U_mul b (-(Λ⁻¹ *ᵥ b)) _ _ l l.inv
    rw [a1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, a1, Matrix.one_mulVec, add_neg_cancel, P.U_one] at this
    exact congrArg (fun A : FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart => A ψ) this
  have z : V (-(Λ⁻¹ *ᵥ b)) Λ⁻¹ ψ = 0 := rs_ball x₀ r0 fun g hg => by
    obtain ⟨g', m⟩ := exists_moved l b g
    refine (inner_conj_symm (𝕜 := ℂ) (V (-(Λ⁻¹ *ᵥ b)) Λ⁻¹ ψ) (wv g)).symm.trans ((map_eq_zero _).2 ?_)
    rw [← one_w P]
    have := P.U_unitary b Λ l (w g) (V (-(Λ⁻¹ *ᵥ b)) Λ⁻¹ ψ)
    rw [inv, P.cov b Λ g g' l m] at this
    refine this.symm.trans (h g' fun x hx => ⟨Λ⁻¹ *ᵥ (x - b), ?_, hg _ ?_⟩)
    · rw [Matrix.mulVec_mulVec, a1, Matrix.one_mulVec, add_sub_cancel]
    · have e := m (Λ⁻¹ *ᵥ (x - b))
      rw [Matrix.mulVec_mulVec, a1, Matrix.one_mulVec, sub_add_cancel] at e
      exact fun q => hx (e.trans q)
  rw [← inv, z, map_zero]

/-- The vectors of a real space of test functions form a real space. -/
lemma real_space (P : FlatTriviality.OneParticle k w V E₁) {S : Set FlatTriviality.Schw} (h0 : 0 ∈ S) (ha : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S) (hs : ∀ (c : ℝ), ∀ f ∈ S, c • f ∈ S) :
    ∃ R : Submodule ℝ FlatTriviality.OnePart, (R : Set FlatTriviality.OnePart) = w '' S := by
  have e : ∀ f, w f = wL f := fun f => one_w P f
  refine ⟨{ carrier := w '' S
            add_mem' := ?_
            zero_mem' := ⟨0, h0, by rw [e, map_zero]; rfl⟩
            smul_mem' := ?_ }, rfl⟩
  · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, ha f hf g hg, by rw [e, e, e, map_add]; rfl⟩
  · rintro c _ ⟨f, hf, rfl⟩; exact ⟨c • f, hs c f hf, by rw [e, e, map_smul]; rfl⟩

lemma region_space (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (x₀ : Fin 4 → ℝ) (r : ℝ) :
    ∃ R : Submodule ℝ FlatTriviality.OnePart, (R : Set FlatTriviality.OnePart) = w '' region b Λ x₀ r := by
  refine real_space P (fun x hx => (hx rfl).elim) (fun f hf g hg x hx => ?_) fun c f hf x hx => hf x fun q => hx ?_
  · by_cases q : cr f x = 0
    · refine hg x fun q' => hx ?_
      change cr f x + cr g x = 0
      rw [q, q', add_zero]
    · exact hf x q
  · change c * cr f x = 0
    rw [q, mul_zero]

lemma wedge_space (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ R : Submodule ℝ FlatTriviality.OnePart, (R : Set FlatTriviality.OnePart) = w '' wedge b Λ := by
  refine real_space P (wedge b Λ).zero_mem (fun f hf g hg => (wedge b Λ).add_mem hf hg) fun c f hf x hx => hf x fun q => hx ?_
  change c * cr f x = 0
  rw [show cr f x = 0 from q, mul_zero]

/-- A ball in the wedge. -/
lemma region_sub (b : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) : region b Λ ![0, 2, 0, 0] (1 / 2) ⊆ wedge b Λ := fun h hh x hx => by
  obtain ⟨y, e, hy⟩ := hh x hx
  refine ⟨y, e, ?_⟩
  have h0 := abs_le.1 ((norm_le_pi_norm (y - ![0, 2, 0, 0]) 0).trans hy.le)
  have h1 := abs_le.1 ((norm_le_pi_norm (y - ![0, 2, 0, 0]) 1).trans hy.le)
  simp at h0 h1
  rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- The wedge and a ball in the opposite wedge are spacelike to each other. -/
lemma wedge_sep {b : Fin 4 → ℝ} {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) {h g : FlatTriviality.Schw} (hh : h ∈ wedge b Λ) (hg : g ∈ region b Λ ![0, -2, 0, 0] (1 / 2)) :
    ∀ x y, cr h x ≠ 0 → cr g y ≠ 0 → 2 ≤ -Q (x - y) := fun x y hx hy => by
  obtain ⟨u, rfl, hu⟩ := hh x hx
  obtain ⟨v, rfl, hv⟩ := hg y hy
  rw [add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, l.Q]
  have h0 := abs_le.1 ((norm_le_pi_norm (v - ![0, -2, 0, 0]) 0).trans hv.le)
  have h1 := abs_le.1 ((norm_le_pi_norm (v - ![0, -2, 0, 0]) 1).trans hv.le)
  have hu := abs_le.1 hu
  simp at h0 h1
  simp only [Q, Pi.sub_apply]
  have a1 : 1 ≤ (u 1 - v 1) - (u 0 - v 0) := by linarith [h0.2, h0.1, h1.1, h1.2, hu.1, hu.2]
  have a2 : 1 ≤ (u 1 - v 1) + (u 0 - v 0) := by linarith [h0.2, h0.1, h1.1, h1.2, hu.1, hu.2]
  have a3 : 3 ≤ ((u 1 - v 1) - (u 0 - v 0)) + ((u 1 - v 1) + (u 0 - v 0)) := by linarith [h0.2, h0.1, h1.1, h1.2, hu.1, hu.2]
  nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]

/-- The fields of the wedge commute with those of a ball in the opposite wedge. -/
lemma wedge_comm (P : FlatTriviality.OneParticle k w V E₁) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : FlatTriviality.OnePart → H} {E : ℂ → H →L[ℂ] H}
    {Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → H →L[ℂ] H} {Φ : FlatTriviality.Schw → H →L[ℂ] H} (F : FlatTriviality.FreeField k w V e E Γ Φ) {b : Fin 4 → ℝ} {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (l : Lor Λ) {h g : FlatTriviality.Schw} (hh : h ∈ wedge b Λ) (hg : g ∈ region b Λ ![0, -2, 0, 0] (1 / 2)) : Φ h * Φ g = Φ g * Φ h := by
  have i0 : (inner ℂ (w h) (w g)).im = 0 := by rw [one_w P, one_w P]; exact spacelike_im two_pos (wedge_sep l hh hg)
  have i1 : (inner ℂ (w g) (w h)).im = 0 := by rw [← inner_conj_symm, conj_im, i0, neg_zero]
  rw [F.Φ_mul, F.Φ_mul, i0, i1, add_comm]

/-- The boosts carry the wedge into itself. -/
lemma wedge_time (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) (s : ℝ) {h : FlatTriviality.Schw} (hh : h ∈ wedge b Λ) :
    ∃ h' ∈ wedge b Λ, FlatTriviality.Moved (b - timeM Λ s *ᵥ b) (timeM Λ s) h h' := by
  have tl := timeM_lor l s
  obtain ⟨a1, a2⟩ := linv tl
  obtain ⟨h', m⟩ := exists_moved tl (b - timeM Λ s *ᵥ b) h
  refine ⟨h', fun x hx => ?_, m⟩
  obtain ⟨z, rfl⟩ : ∃ z, x = timeM Λ s *ᵥ z + (b - timeM Λ s *ᵥ b) := ⟨(timeM Λ s)⁻¹ *ᵥ (x - (b - timeM Λ s *ᵥ b)), by rw [Matrix.mulVec_mulVec, a1, Matrix.one_mulVec, sub_add_cancel]⟩
  obtain ⟨y, rfl, hy⟩ := hh z fun q => hx ((m z).trans q)
  refine ⟨boostM s *ᵥ y, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, timeM_mul l]; abel
  · have a := abs_le.1 hy
    have b0 : (boostM s *ᵥ y) 0 = Real.cosh s * y 0 + Real.sinh s * y 1 := by simp [boostM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have b1 : (boostM s *ᵥ y) 1 = Real.sinh s * y 0 + Real.cosh s * y 1 := by simp [boostM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have e1 : 0 ≤ (Real.cosh s + Real.sinh s) * (y 1 + y 0) := by rw [Real.cosh_add_sinh]; exact mul_nonneg (Real.exp_pos _).le (by linarith)
    have e2 : 0 ≤ (Real.cosh s - Real.sinh s) * (y 1 - y 0) := by rw [Real.cosh_sub_sinh]; exact mul_nonneg (Real.exp_pos _).le (by linarith)
    rw [b0, b1, abs_le]
    exact ⟨by linarith, by linarith⟩

end RealTime.Kms
