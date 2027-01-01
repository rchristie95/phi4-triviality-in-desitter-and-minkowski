import RealTime.DsMThCr2
import RealTime.DsMThHv5
import RealTime.DsMThFock

/-!
# The field operators at late times

`Weyl.exact`: `⟨x, B(s) y⟩ = ⟨x, y⟩⟨Ω, B Ω⟩ exp(⟨φ(f) φ(g_s)⟩ - conj ⟨φ(h) φ(g_s)⟩)` for `x = exp(iφ(f))Ω`, `y = exp(iφ(h))Ω`, `B = exp(iφ(g))`.  `exp_tail`, `exp_rate`: what follows for the leading terms and for
the bounds.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {T : Type*} [AddCommGroup T]
  {w : T → K} {V : ℝ → K →L[ℂ] K} {e : K → H} {Γ : ℝ → H →L[ℂ] H} {Φ : T → H →L[ℂ] H} (F : Weyl w V e Γ Φ)
include F

/-- **The correlation functions of the field operators**, exactly. -/
theorem Weyl.exact (f g h : T) (s : ℝ) : inner ℂ (Φ f (e 0)) (Γ s (Φ g (Γ (-s) (Φ h (e 0))))) = inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) * cexp (inner ℂ (w f) (V s (w g)) - conj (inner ℂ (w h) (V s (w g)))) := by
  have b := F.V_grp.adj (-s) (w g) (w h)
  rw [neg_neg] at b
  rw [F.vac, F.vac, F.vac, map_smul, map_smul, map_smul, F.Γ_e, F.Φ_e, map_smul, F.Γ_e]
  simp only [inner_smul_left, inner_smul_right, F.e_inner, inner_zero_left, map_add, map_smul, F.V_grp.cancel, inner_add_right, conj_I, inner_conj_symm, b]
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = inner ℂ (w g) (V (-s) (w h)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ, Y = inner ℂ (w f) (V s (w g)) := ⟨_, rfl⟩
  rw [← hX, ← hY]
  rw [show cexp (-(‖w g‖ : ℂ) ^ 2 / 2 - I * (-I * X)) = cexp (-(‖w g‖ : ℂ) ^ 2 / 2) * cexp (-X) by rw [← Complex.exp_add]; congr 1; linear_combination X * I_sq,
    show cexp (I * (-I * inner ℂ (w f) (w h)) + I * (-I * Y)) = cexp (I * (-I * inner ℂ (w f) (w h))) * cexp Y by rw [← Complex.exp_add]; congr 1; linear_combination -Y * I_sq,
    show cexp (Y - X) = cexp Y * cexp (-X) by rw [← Complex.exp_add, sub_eq_add_neg], mul_zero, Complex.exp_zero]
  ring

/-- The factor does not vanish. -/
lemma Weyl.fac_ne (f g h : T) : inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) ≠ (0 : ℂ) := by
  have a : ∀ x : ℂ, conj (cexp x) ≠ 0 := fun x => by rw [← Complex.exp_conj]; exact Complex.exp_ne_zero _
  rw [F.vac, F.vac, F.vac, inner_smul_left, inner_smul_right, inner_smul_right, F.e_inner, F.e_inner]
  exact mul_ne_zero (mul_ne_zero (a _) (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))) (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
end

/-- The leading term of an exponential. -/
theorem exp_tail {a : ℝ → ℝ} (ha : Tendsto a atTop atTop) {z R : ℝ → ℂ} {B : ℝ} (hB : ∀ s, ‖R s‖ ≤ B) (h : Tendsto (fun s => (a s : ℂ) * z s - R s) atTop (𝓝 0)) (M : ℂ) :
    Tendsto (fun s => (a s : ℂ) * (M * cexp (z s) - M) - M * R s) atTop (𝓝 0) := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  -- the product is bounded
  have b1 : ∀ᶠ s in atTop, ‖(a s : ℂ) * z s‖ ≤ B + 1 := by
    filter_upwards [h.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))] with s hs
    calc _ = ‖((a s : ℂ) * z s - R s) + R s‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hB s])
  have iv : Tendsto (fun s => (B + 1) ^ 2 * (a s)⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp ha).const_mul ((B + 1) ^ 2)
  have q : Tendsto (fun s => (a s : ℂ) * (cexp (z s) - 1 - z s)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ iv
    filter_upwards [b1, ha.eventually_ge_atTop (B + 1)] with s h1 h2
    have a0 : 0 < a s := by linarith
    have n : a s * ‖z s‖ ≤ B + 1 := by rwa [norm_mul, norm_real, Real.norm_of_nonneg a0.le] at h1
    have z1 : ‖z s‖ ≤ 1 := by
      have : a s * ‖z s‖ ≤ a s * 1 := by linarith
      exact le_of_mul_le_mul_left this a0
    have E := Complex.norm_exp_sub_one_sub_id_le z1
    rw [norm_mul, norm_real, Real.norm_of_nonneg a0.le]
    calc _ ≤ a s * ‖z s‖ ^ 2 := mul_le_mul_of_nonneg_left E a0.le
      _ = (a s * ‖z s‖) ^ 2 * (a s)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have t := (q.add h).const_mul M
  rw [add_zero, mul_zero] at t
  exact t.congr fun s => by ring

/-- A bound for an exponential. -/
lemma exp_rate {z : ℝ → ℂ} {b : ℝ → ℝ} {C D : ℝ} (h : ∀ s, ‖z s‖ ≤ C * b s) (hb : ∀ s, C * b s ≤ D) (M : ℂ) (s : ℝ) : ‖M * cexp (z s) - M‖ ≤ ‖M‖ * Real.exp D * C * b s := by
  have ex := Complex.norm_exp_sub_sum_le_norm_mul_exp (z s) 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one] at ex
  rw [show M * cexp (z s) - M = M * (cexp (z s) - 1) by ring, norm_mul]
  calc _ ≤ ‖M‖ * (C * b s * Real.exp D) := by
        refine mul_le_mul_of_nonneg_left (ex.trans ?_) (norm_nonneg M)
        exact mul_le_mul (h s) (Real.exp_le_exp.2 ((h s).trans (hb s))) (Real.exp_pos _).le ((norm_nonneg _).trans (h s))
    _ = _ := by ring

/-- **The rate for the field at the critical mass.** -/
theorem Weyl.rate_cr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {T : Type*} [AddCommGroup T]
    {w : T → K} {V : ℝ → K →L[ℂ] K} {e : K → H} {Γ : ℝ → H →L[ℂ] H} {Φ : T → H →L[ℂ] H} (F : Weyl w V e Γ Φ) {f g h : T}
    (r1 : ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (V s (w g)) : ℂ)‖ ≤ C * ((1 + |s|) * Real.exp (-(3 / 2 * |s|)))) (r2 : ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w h) (V s (w g)) : ℂ)‖ ≤ C * ((1 + |s|) * Real.exp (-(3 / 2 * |s|)))) :
    ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (Φ f (e 0)) (Γ s (Φ g (Γ (-s) (Φ h (e 0))))) - inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) : ℂ)‖ ≤ C * ((1 + |s|) * Real.exp (-(3 / 2 * |s|))) := by
  obtain ⟨C₁, h1⟩ := r1
  obtain ⟨C₂, h2⟩ := r2
  have C1 : 0 ≤ C₁ := by have := (norm_nonneg _).trans (h1 0); simpa using this
  have C2 : 0 ≤ C₂ := by have := (norm_nonneg _).trans (h2 0); simpa using this
  have b1 : ∀ s : ℝ, (1 + |s|) * Real.exp (-(3 / 2 * |s|)) ≤ 1 := fun s => by
    have q := Real.add_one_le_exp |s|
    have a0 := abs_nonneg s
    calc _ ≤ Real.exp |s| * Real.exp (-(3 / 2 * |s|)) := by gcongr; linarith
      _ = Real.exp (-(1 / 2 * |s|)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨‖(inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) : ℂ)‖ * Real.exp (C₁ + C₂) * (C₁ + C₂), fun s => ?_⟩
  rw [F.exact]
  refine exp_rate (z := fun s => inner ℂ (w f) (V s (w g)) - conj (inner ℂ (w h) (V s (w g)))) (b := fun s => (1 + |s|) * Real.exp (-(3 / 2 * |s|))) (fun s => ?_) (fun s => ?_) _ s
  · rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h1 s) (by rw [RCLike.norm_conj]; exact h2 s))
  · exact mul_le_of_le_one_right (by positivity) (b1 s)

/-! ### Overlaps with real exponents -/

/-- In the static patch the base of the powers is positive. -/
lemma base_pos {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {X : Fin 5 → ℝ} (h : InPatch Λ X) : 0 < (Λ⁻¹ *ᵥ X) 4 + 1 * (Λ⁻¹ *ᵥ X) 0 ∧ 0 < (Λ⁻¹ *ᵥ X) 4 + -1 * (Λ⁻¹ *ᵥ X) 0 := by
  obtain ⟨-, a, b⟩ := inv_isom l
  obtain ⟨Y, rfl, h⟩ := h
  rw [Matrix.mulVec_mulVec, b, Matrix.one_mulVec]
  have := abs_lt.1 h
  constructor <;> linarith [this.1, this.2]

set_option maxRecDepth 4000 in
lemma base_nn {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {X : Fin 5 → ℝ} (h : InPatch Λ X) : 0 ≤ (Λ⁻¹ *ᵥ X) 4 + σ * (Λ⁻¹ *ᵥ X) 0 := by
  have b := base_pos l h
  rcases hσ with rfl | rfl
  · exact b.1.le
  · exact b.2.le

lemma ov_real {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (Δ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {f : TestFn} (hf : f ∈ patch Λ) : overlapC Λ Δ σ f = (overlap Λ Δ σ f : ℂ) := by
  unfold overlapC overlap
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (vol_pt .dS |>.mono fun X hX => ?_)
  by_cases q : f.1 X = 0
  · simp [q]
  simp only
  rw [ofReal_mul, ofReal_cpow (base_nn l hσ (hf X (subset_tsupport _ q) hX)), ofReal_neg]

/-- There are test functions in the static patch whose overlaps do not vanish. -/
lemma ov_ex {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : ∃ f ∈ patch Λ, ∀ Δ : ℝ, overlap Λ Δ 1 f ≠ 0 ∧ overlap Λ Δ (-1) f ≠ 0 := by
  obtain ⟨f, hf, H⟩ := ovC_ex l 0
  refine ⟨f, hf, fun Δ => ?_⟩
  have h := H ((3 / 2 - Δ : ℝ) : ℂ) (by simp)
  rw [show (3 / 2 : ℂ) - ((3 / 2 - Δ : ℝ) : ℂ) = (Δ : ℂ) by push_cast; ring, ov_real l Δ (Or.inl rfl) hf, ov_real l Δ (Or.inr rfl) hf] at h
  exact ⟨ofReal_ne_zero.1 h.1, ofReal_ne_zero.1 h.2⟩

lemma ov_zero (Λ : Matrix (Fin 5) (Fin 5) ℝ) (Δ σ : ℝ) : overlap Λ Δ σ 0 = 0 := by unfold overlap; simp

lemma ovC_zero (Λ : Matrix (Fin 5) (Fin 5) ℝ) (Δ : ℂ) (σ : ℝ) : overlapC Λ Δ σ 0 = 0 := by unfold overlapC; simp

end RealTime.DsM.Th
