import RealTime.KmsRate

/-!
# The rate of the return to equilibrium: Minkowski space, and the field

* `cone_boost`: `∫ (1 + |p| + |Λₛp|)⁻³ d³p/2|p| = π/(2(1 + cosh s))` for the boosts `Λₛ`.
* `mink_rate`: `⟨φ(h) φ(g boosted by s)⟩ = O(e^{-|s|})`.
* `Weyl.rate`: the same rate for the expectations of the `exp(iφ(g))` in the field theory.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix RealInnerProductSpace ENNReal

namespace RealTime.Kms

open DSTriviality.Mink

/-- The energy of the boosted momentum. -/
noncomputable def eb (s : ℝ) (p : P) : ℝ := Real.cosh s * ‖p‖ - Real.sinh s * p 0

lemma eb_cont (s : ℝ) : Continuous (eb s) := by unfold eb; fun_prop

lemma eb_nonneg (s : ℝ) (p : P) : 0 ≤ eb s p := by
  have := (bst_boost s p).2.2.2
  unfold eb; rw [← this]; exact norm_nonneg _

/-- `∫ e^{-u(|p| + |Λₛp|)} d³p/2|p|`. -/
lemma cone_two {u : ℝ} (u0 : 0 < u) (s : ℝ) : ∫⁻ p, ENNReal.ofReal (Real.exp (-(u * (‖p‖ + eb s p)))) ∂cone = ENNReal.ofReal (Real.pi / (u ^ 2 * (1 + Real.cosh s))) := by
  have c := Real.cosh_sq s
  have c1 := Real.one_le_cosh s
  obtain ⟨v, hv⟩ : ∃ v : P, v = sp ![0, u * Real.sinh s, 0, 0] := ⟨_, rfl⟩
  have iv : ∀ p : P, ⟪v, p⟫ = u * Real.sinh s * p 0 := fun p => by rw [hv, real_inner_comm, inner_sp]; simp; ring
  have nv : ‖v‖ ^ 2 = (u * Real.sinh s) ^ 2 := by rw [hv, sp_norm]; simp
  have hlt : ‖v‖ < u * (1 + Real.cosh s) := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [nv]; nlinarith [mul_pos u0 u0])
  obtain ⟨J, E⟩ := cone_kernC (τ := ((u * (1 + Real.cosh s) : ℝ) : ℂ)) v 0 (by rw [ofReal_re]; exact hlt)
  have e : ∀ p : P, cexp (-((u * (1 + Real.cosh s) : ℝ) : ℂ) * ‖p‖ + ⟪v, p⟫ + I * ⟪(0 : P), p⟫) = ((Real.exp (-(u * (‖p‖ + eb s p))) : ℝ) : ℂ) := fun p => by
    rw [inner_zero_left, iv, ofReal_exp]; congr 1; unfold eb; push_cast; ring
  simp only [e] at J E
  have I' : Integrable (fun p => Real.exp (-(u * (‖p‖ + eb s p)))) cone := by exact_mod_cast J.re
  rw [← ofReal_integral_eq_lintegral_ofReal I' (ae_of_all _ fun p => (Real.exp_pos _).le)]
  congr 1
  rw [integral_complex_ofReal] at E
  have E' : ((u * (1 + Real.cosh s)) ^ 2 - ‖v‖ ^ 2) * ∫ p, Real.exp (-(u * (‖p‖ + eb s p))) ∂cone = 2 * Real.pi := by
    have : ((((u * (1 + Real.cosh s)) ^ 2 - ‖v‖ ^ 2) * ∫ p, Real.exp (-(u * (‖p‖ + eb s p))) ∂cone : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      rw [← ofReal_ofNat 2] at E
      refine Eq.trans ?_ (E.trans (by push_cast; rfl))
      push_cast
      rw [norm_zero, inner_zero_right]; push_cast; ring
    exact ofReal_injective this
  rw [nv, show (u * (1 + Real.cosh s)) ^ 2 - (u * Real.sinh s) ^ 2 = 2 * (u ^ 2 * (1 + Real.cosh s)) by linear_combination u ^ 2 * c] at E'
  rw [eq_div_iff (by positivity)]; linarith

/-- `x⁻³` as an integral of exponentials. -/
lemma inv_cube {x : ℝ} (x0 : 0 < x) : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ 2 / 2 * Real.exp (-(u * x))) = ENNReal.ofReal ((x ^ 3)⁻¹) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) x0
  have g : Real.Gamma 3 = 2 := by rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have e : ∀ u ∈ Ioi (0 : ℝ), u ^ ((3 : ℝ) - 1) * Real.exp (-(x * u)) = 2 * (u ^ 2 / 2 * Real.exp (-(u * x))) := fun u _ => by
    rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_comm x u]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, g, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h
  have v : ∫ u in Ioi (0 : ℝ), u ^ 2 / 2 * Real.exp (-(u * x)) = (x ^ 3)⁻¹ := by
    have : (1 / x) ^ 3 = (x ^ 3)⁻¹ := by rw [one_div, inv_pow]
    rw [this] at h; linarith
  have i : IntegrableOn (fun u : ℝ => u ^ 2 / 2 * Real.exp (-(u * x))) (Ioi 0) := by
    by_contra k
    have z : ∫ u in Ioi (0 : ℝ), u ^ 2 / 2 * Real.exp (-(u * x)) = 0 := integral_undef k
    rw [z] at v
    exact (by positivity : (x ^ 3)⁻¹ ≠ 0) v.symm
  rw [← v, ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun u => by positivity)]

/-- **The overlap of a momentum and the boosted momentum.** -/
theorem cone_boost (s : ℝ) : ∫⁻ p, ENNReal.ofReal (((1 + ‖p‖ + eb s p) ^ 3)⁻¹) ∂cone = ENNReal.ofReal (Real.pi / (2 * (1 + Real.cosh s))) := by
  have : SFinite cone := by unfold cone; infer_instance
  have c := eb_cont s
  have c1 := Real.one_le_cosh s
  have sp : ∀ (p : P) (u : ℝ), ENNReal.ofReal (u ^ 2 / 2 * Real.exp (-(u * (1 + ‖p‖ + eb s p)))) = ENNReal.ofReal (u ^ 2 / 2 * Real.exp (-u)) * ENNReal.ofReal (Real.exp (-(u * (‖p‖ + eb s p)))) := fun p u => by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; congr 3; ring
  calc ∫⁻ p, ENNReal.ofReal (((1 + ‖p‖ + eb s p) ^ 3)⁻¹) ∂cone = ∫⁻ p, (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ 2 / 2 * Real.exp (-(u * (1 + ‖p‖ + eb s p))))) ∂cone :=
        lintegral_congr fun p => (inv_cube (by linarith [norm_nonneg p, eb_nonneg s p])).symm
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ p, ENNReal.ofReal (u ^ 2 / 2 * Real.exp (-(u * (1 + ‖p‖ + eb s p)))) ∂cone :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; exact (by fun_prop : Continuous fun z : P × ℝ => z.2 ^ 2 / 2 * Real.exp (-(z.2 * (1 + ‖z.1‖ + eb s z.1)))).measurable.ennreal_ofReal))
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.pi / (2 * (1 + Real.cosh s))) * ENNReal.ofReal (Real.exp (-u)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu : 0 < u := hu
        simp only [sp]
        rw [lintegral_const_mul _ (by fun_prop), cone_two hu, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0) (ae_of_all _ fun u => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one, mul_one]

/-- **The rate for the boosts of Minkowski space**, for one particle and all Schwartz functions. -/
theorem mink_rate0 (h g : 𝓢(R4, ℝ)) : ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (wv h) (U 0 (boostM s) (wv g)) : ℂ)‖ ≤ C * Real.exp (-|s|) := by
  obtain ⟨A, A0, hA⟩ := wf_dec h 3
  obtain ⟨B, B0, hB⟩ := wf_dec g 3
  refine ⟨|c0| * |c0| * (A * B) * Real.pi, fun s => ?_⟩
  have c1 := Real.one_le_cosh s
  have pi0 := Real.pi_pos
  have q : ∀ p : P, 0 < 1 + ‖p‖ + eb s p := fun p => by linarith [norm_nonneg p, eb_nonneg s p]
  have L := cone_boost s
  have I : Integrable (fun p => ((1 + ‖p‖ + eb s p) ^ 3)⁻¹) cone := by
    have c := eb_cont s
    have m : Measurable fun p : P => ((1 + ‖p‖ + eb s p) ^ 3)⁻¹ := (by fun_prop : Continuous fun p : P => (1 + ‖p‖ + eb s p) ^ 3).measurable.inv
    refine ⟨m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => (by have := q p; positivity)), L]
    exact ENNReal.ofReal_lt_top
  have v : ∫ p, ((1 + ‖p‖ + eb s p) ^ 3)⁻¹ ∂cone = Real.pi / (2 * (1 + Real.cosh s)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => (by have := q p; positivity)) I.1, L, ENNReal.toReal_ofReal (by positivity)]
  rw [ip_eq]
  refine (norm_integral_le_of_norm_le (I.const_mul (|c0| * |c0| * (A * B))) ?_).trans ?_
  · have a := (cone_inv (boostM_lor s).inv).quasiMeasurePreserving.ae (wv_ae g)
    filter_upwards [wv_ae h, U_ae (boostM_lor s) 0 (wv g), a] with p h1 h2 h3
    have n := (bst_boost s p).2.2.2
    rw [h1, h2, h3, ph_zero, one_mul, boostM_inv]
    have b := hB (bst (boostM (-s)) p)
    rw [n] at b
    have a := hA p
    have e0 := eb_nonneg s p
    have n0 := norm_nonneg p
    have q' := q p
    change (1 + eb s p) ^ 3 * _ ≤ B at b
    rw [norm_mul, RCLike.norm_conj, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have le : (1 + ‖p‖ + eb s p) ^ 3 ≤ (1 + ‖p‖) ^ 3 * (1 + eb s p) ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ q'.le (by nlinarith [mul_nonneg n0 e0]) 3
    have m := mul_le_mul a b (by positivity) A0
    calc |c0| * ‖wf h p‖ * (|c0| * ‖wf g (bst (boostM (-s)) p)‖) * (1 + ‖p‖ + eb s p) ^ 3
        ≤ |c0| * ‖wf h p‖ * (|c0| * ‖wf g (bst (boostM (-s)) p)‖) * ((1 + ‖p‖) ^ 3 * (1 + eb s p) ^ 3) := mul_le_mul_of_nonneg_left le (by positivity)
      _ = |c0| * |c0| * ((1 + ‖p‖) ^ 3 * ‖wf h p‖ * ((1 + eb s p) ^ 3 * ‖wf g (bst (boostM (-s)) p)‖)) := by ring
      _ ≤ |c0| * |c0| * (A * B) := mul_le_mul_of_nonneg_left m (by positivity)
  · rw [integral_const_mul, v, mul_assoc (|c0| * |c0| * (A * B))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have k : Real.exp |s| ≤ 2 * (1 + Real.cosh s) := by
      rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|s|)]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left pi0.le (Real.exp_pos _) k

variable {k : FlatTriviality.Test → FlatTriviality.OnePart} {w : FlatTriviality.Schw → FlatTriviality.OnePart}
  {V : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart} {E₁ : ℂ → FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart}

/-- The same for the boosts of every wedge. -/
theorem mink_rate (P : FlatTriviality.OneParticle k w V E₁) (b : Fin 4 → ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lor Λ) (h g : FlatTriviality.Schw) :
    ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w h) (V (b - timeM Λ s *ᵥ b) (timeM Λ s) (w g)) : ℂ)‖ ≤ C * Real.exp (-|s|) := by
  obtain ⟨a1, a2⟩ := linv l
  have back : ∀ h : FlatTriviality.Schw, ∃ h', FlatTriviality.Moved b Λ h' h := fun h => by
    obtain ⟨h', m⟩ := exists_moved l.inv (-(Λ⁻¹ *ᵥ b)) h
    refine ⟨h', fun y => ?_⟩
    have := m (Λ *ᵥ y + b)
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, a2, Matrix.one_mulVec, add_neg_cancel_right] at this
    exact this.symm
  obtain ⟨h', mh⟩ := back h
  obtain ⟨g', mg⟩ := back g
  obtain ⟨C, hC⟩ := mink_rate0 h' g'
  refine ⟨C, fun s => ?_⟩
  have ug : V (b - timeM Λ s *ᵥ b) (timeM Λ s) (w g) = V b Λ (V 0 (boostM s) (w g')) := by
    rw [← P.cov b Λ g' g l mg]
    have a := P.U_mul (b - timeM Λ s *ᵥ b) b _ _ (timeM_lor l s) l
    have a' := P.U_mul b 0 _ _ l (boostM_lor s)
    rw [timeM_mul l, sub_add_cancel] at a
    rw [Matrix.mulVec_zero, add_zero] at a'
    exact congrArg (fun A : FlatTriviality.OnePart →L[ℂ] FlatTriviality.OnePart => A (w g')) (a.trans a'.symm)
  rw [ug, ← P.cov b Λ h' h l mh, P.U_unitary b Λ l, one_w P, one_w P, one_U P 0 (boostM_lor s)]
  exact hC s

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {T : Type*} [AddCommGroup T]
variable {w : T → K} {V : ℝ → K →L[ℂ] K} {e : K → H} {Γ : ℝ → H →L[ℂ] H} {Φ : T → H →L[ℂ] H} (F : Weyl w V e Γ Φ)
include F

/-- **The rate for the field.** -/
theorem Weyl.rate {f g h : T} (r1 : ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w f) (V s (w g)) : ℂ)‖ ≤ C * Real.exp (-|s|)) (r2 : ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (w h) (V s (w g)) : ℂ)‖ ≤ C * Real.exp (-|s|)) :
    ∃ C : ℝ, ∀ s : ℝ, ‖(inner ℂ (Φ f (e 0)) (Γ s (Φ g (Γ (-s) (Φ h (e 0))))) - inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) : ℂ)‖ ≤ C * Real.exp (-|s|) := by
  obtain ⟨C₁, h1⟩ := r1
  obtain ⟨C₂, h2⟩ := r2
  have C1 : 0 ≤ C₁ := by have := (norm_nonneg _).trans (h1 0); simpa using this
  have C2 : 0 ≤ C₂ := by have := (norm_nonneg _).trans (h2 0); simpa using this
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = inner ℂ (Φ f (e 0)) (Φ h (e 0)) * inner ℂ (e 0) (Φ g (e 0)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℂ, z = fun s => inner ℂ (w f) (V s (w g)) - conj (inner ℂ (w h) (V s (w g))) := ⟨_, rfl⟩
  have key : ∀ s, inner ℂ (Φ f (e 0)) (Γ s (Φ g (Γ (-s) (Φ h (e 0))))) = M * cexp (z s) := fun s => by
    have b := F.V_grp.adj (-s) (w g) (w h)
    rw [neg_neg] at b
    rw [hM, hz, F.vac, F.vac, F.vac, map_smul, map_smul, map_smul, F.Γ_e, F.Φ_e, map_smul, F.Γ_e]
    simp only [inner_smul_left, inner_smul_right, F.e_inner, inner_zero_left, map_add, map_smul, F.V_grp.cancel, inner_add_right, conj_I, inner_conj_symm, b]
    obtain ⟨X, hX⟩ : ∃ X : ℂ, X = inner ℂ (w g) (V (-s) (w h)) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℂ, Y = inner ℂ (w f) (V s (w g)) := ⟨_, rfl⟩
    rw [← hX, ← hY]
    rw [show cexp (-(‖w g‖ : ℂ) ^ 2 / 2 - I * (-I * X)) = cexp (-(‖w g‖ : ℂ) ^ 2 / 2) * cexp (-X) by rw [← Complex.exp_add]; congr 1; linear_combination X * I_sq,
      show cexp (I * (-I * inner ℂ (w f) (w h)) + I * (-I * Y)) = cexp (I * (-I * inner ℂ (w f) (w h))) * cexp Y by rw [← Complex.exp_add]; congr 1; linear_combination -Y * I_sq,
      show cexp (Y - X) = cexp Y * cexp (-X) by rw [← Complex.exp_add, sub_eq_add_neg], mul_zero, Complex.exp_zero]
    ring
  refine ⟨‖M‖ * ((C₁ + C₂) * Real.exp (C₁ + C₂)), fun s => ?_⟩
  have x1 : Real.exp (-|s|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg s))
  have x0 := Real.exp_pos (-|s|)
  have zs : ‖z s‖ ≤ (C₁ + C₂) * Real.exp (-|s|) := by
    rw [hz, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h1 s) (by rw [RCLike.norm_conj]; exact h2 s))
  have zs' : ‖z s‖ ≤ C₁ + C₂ := zs.trans (mul_le_of_le_one_right (by positivity) x1)
  have ex := Complex.norm_exp_sub_sum_le_norm_mul_exp (z s) 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one] at ex
  rw [← hM, key, show M * cexp (z s) - M = M * (cexp (z s) - 1) by ring, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (ex.trans ?_) (norm_nonneg M)
  calc ‖z s‖ * Real.exp ‖z s‖ ≤ (C₁ + C₂) * Real.exp (-|s|) * Real.exp (C₁ + C₂) := mul_le_mul zs (Real.exp_le_exp.2 zs') (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end

end RealTime.Kms
