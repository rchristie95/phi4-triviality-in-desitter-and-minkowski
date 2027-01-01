import RealTime.SpecDs3
import RealTime.SpecStatement

/-!
# Boundary values in de Sitter space

`S r = ∑ r^n Pr R n` with `r = e^{-ε}` maps `w h` to `∫ h(X) (D5 X)⁻¹ k(X_ε) dX`, where `X_ε = dq r X` is the shifted point.  With `h = D5 · g` and `S r → 1` this gives the limit (`bdry_dS`).
-/

open Filter Topology MeasureTheory Metric
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

/-- From the limit of the vectors to the limit of the two-point function. -/
lemma bv_of {S : Space} {W : ℂ → ℂ} {Δ : ℤ} {E : Euclid} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K}
    (P : Particle S W Δ E k w U q) (O : Wok S W) (c : ∀ ε, 0 < ε → Continuous (shiftT S ε)) (t : ∀ ε, 0 < ε → ∀ X, Pt S X → Tube S (shiftT S ε X))
    (h : ∀ g : TestFn, Tendsto (fun ε => ∫ Y, (g.1 Y : ℂ) • k (shiftT S ε Y) ∂vol S) (𝓝[>] 0) (𝓝 (w g))) (f g : TestFn) :
    (∀ ε, 0 < ε → Integrable (fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => ((f.1 z.1 * g.1 z.2 : ℝ) : ℂ) * W (formC S (real z.1) (shiftT S ε z.2))) ((vol S).prod (vol S))) ∧
      Tendsto (fun ε => ∫ z : (Fin 5 → ℝ) × (Fin 5 → ℝ), ((f.1 z.1 * g.1 z.2 : ℝ) : ℂ) * W (formC S (real z.1) (shiftT S ε z.2)) ∂(vol S).prod (vol S)) (𝓝[>] 0) (𝓝 (inner ℂ (w f) (w g))) := by
  refine ⟨fun ε e => double_int O (c ε e) (t ε e), ?_⟩
  refine (((continuous_const.inner continuous_id).tendsto (w g)).comp (h g)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε e
  exact double_eq P O (c ε e) (t ε e) f g

/-- `e^{-ε}`. -/
noncomputable def re (ε : ℝ) : ℝ := Real.exp (-ε)
lemma re_ne (ε : ℝ) : (re ε : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
lemma re_lt {ε : ℝ} (h : 0 < ε) : ‖(re ε : ℂ)‖ < 1 := by
  rw [Complex.norm_real, re, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
lemma re_inv (ε : ℝ) : ((re ε : ℂ))⁻¹ = Complex.cosh ε + Complex.sinh ε ∧ (re ε : ℂ) = Complex.cosh ε - Complex.sinh ε := by
  have a : (re ε : ℂ) = Complex.exp (-ε) := by rw [re]; push_cast; rfl
  rw [a, ← Complex.exp_neg, neg_neg, Complex.cosh_add_sinh, Complex.cosh_sub_sinh]; exact ⟨rfl, rfl⟩

/-- The semigroup converges to the identity. -/
lemma Sm_lim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : ℝ → H →L[ℂ] H} (C : Circ V) (g : Ge V 0) (x : H) : Tendsto (fun ε => Sm V (re ε) x) (𝓝[>] 0) (𝓝 x) := by
  have c : Continuous fun ε : ℝ => ((re |ε| : ℝ) : ℂ) := by unfold re; fun_prop
  have l : Tendsto (fun ε : ℝ => ((re |ε| : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [re] using this
  refine (C.Sm_one g (fun ε => ?_) l x).congr' ?_
  · rw [Complex.norm_real, re, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; linarith [abs_nonneg ε]
  · filter_upwards [self_mem_nhdsWithin] with ε e
    rw [abs_of_pos e]

lemma shift_dS (ε : ℝ) (X : Fin 5 → ℝ) : D5 (re ε) (real X) = Real.cosh ε - Complex.I * X 0 * Real.sinh ε ∧ shiftT .dS ε X = dq (re ε) (real X) := by
  obtain ⟨a, b⟩ := re_inv ε
  have h5 : D5 (re ε) (real X) = Real.cosh ε - Complex.I * X 0 * Real.sinh ε := by
    rw [D5, a, b, pu, pm, real]; push_cast; field_simp [Complex.I_ne_zero]; linear_combination ((X 0 : ℂ) * Complex.sinh ε * 2) * Complex.I_sq
  have h0 : D0 (re ε) (real X) = X 0 * Real.cosh ε + Complex.I * Real.sinh ε := by
    rw [D0, a, b, pu, pm, real]; push_cast; ring
  refine ⟨h5, funext fun i => ?_⟩
  rw [dq, h5, h0]; rfl

lemma den_ne (ε x : ℝ) : (Real.cosh ε - Complex.I * x * Real.sinh ε : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, mul_zero, zero_mul, sub_zero, one_mul, sub_self, add_zero] at this
  exact (Real.cosh_pos ε).ne' this

lemma aff_cont (a b : ℂ) (i : Fin 5) : Continuous fun X : Fin 5 → ℝ => a * X i + b := by fun_prop
lemma ch_cont (a b : ℂ) : Continuous fun ε : ℝ => a * (Real.cosh ε : ℂ) + b * (Real.sinh ε : ℂ) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cosh)).add (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sinh))

lemma den_cont (ε : ℝ) : Continuous fun X : Fin 5 → ℝ => (Real.cosh ε - Complex.I * X 0 * Real.sinh ε : ℂ) := (aff_cont (-Complex.I * Real.sinh ε) (Real.cosh ε) 0).congr fun X => by ring
lemma den_cont' (x : ℝ) : Continuous fun ε : ℝ => (Real.cosh ε - Complex.I * x * Real.sinh ε : ℂ) := (ch_cont 1 (-Complex.I * x)).congr fun X => by ring

lemma quo_c {Y : Type*} [TopologicalSpace Y] {f g : Y → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, g t ≠ 0) : Continuous fun t => f t / g t := hf.div₀ hg h

lemma shift_ap (ε : ℝ) (X : Fin 5 → ℝ) (i : Fin 5) : shiftT .dS ε X i = (if i = 0 then (X 0 * Real.cosh ε + Complex.I * Real.sinh ε : ℂ) else X i) / (Real.cosh ε - Complex.I * X 0 * Real.sinh ε) := rfl

lemma shift_cont_dS (ε : ℝ) : Continuous (shiftT .dS ε) := by
  refine continuous_pi fun i => ?_
  simp only [shift_ap]
  refine quo_c ?_ (den_cont ε) fun X => den_ne ε _
  by_cases h : i = 0
  · simp only [h, ↓reduceIte]; exact (aff_cont (Real.cosh ε) (Complex.I * Real.sinh ε) 0).congr fun X => by ring
  · simp only [h, ↓reduceIte]; exact Complex.continuous_ofReal.comp (continuous_apply i)

lemma shift_lim_dS (X : Fin 5 → ℝ) : Tendsto (fun ε => shiftT .dS ε X) (𝓝[>] 0) (𝓝 (real X)) := by
  have c : Continuous fun ε => shiftT .dS ε X := by
    refine continuous_pi fun i => ?_
    simp only [shift_ap]
    refine quo_c ?_ (den_cont' (X 0)) fun ε => den_ne ε _
    by_cases h : i = 0
    · simp only [h, ↓reduceIte]; exact ch_cont _ _
    · simp only [h, ↓reduceIte]; exact continuous_const
  have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e : shiftT .dS 0 X = real X := funext fun i => by
    rw [shift_ap]
    simp only [real, Real.cosh_zero, Real.sinh_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, mul_one, add_zero, sub_zero, div_one]
    split_ifs with h
    · rw [h]
    · rfl
  rwa [e] at h

/-- `X₀ g(X)`. -/
noncomputable def xg (g : TestFn) : TestFn := ⟨fun X => X 0 * g.1 X, (show ContDiff ℝ _ fun X : Fin 5 → ℝ => X 0 by fun_prop).mul g.2.1, g.2.2.mul_left⟩

theorem bdry_dS {Δ : ℤ} {E : Euclid} : BoundaryValue .dS wDS Δ E := by
  have t : ∀ ε, 0 < ε → ∀ X, Pt .dS X → Tube .dS (shiftT .dS ε X) := fun ε e X hX => by rw [(shift_dS ε X).2]; exact (dq_real (re_ne ε) (re_lt e) hX).2
  refine ⟨t, shift_lim_dS, fun K _ _ _ k w U q P => ?_⟩
  refine (fun h => ⟨h, bv_of P wok_dS (fun ε _ => shift_cont_dS ε) t h⟩) fun g => ?_
  obtain ⟨R, C, gR, hR⟩ := rot_rep P
  -- the semigroup on the vectors of test functions
  have A : ∀ ε, 0 < ε → ∀ h : TestFn, Sm R (re ε) (w h) = ∫ X, ((h.1 X : ℂ) * (Real.cosh ε - Complex.I * X 0 * Real.sinh ε : ℂ)⁻¹) • k (shiftT .dS ε X) ∂vol .dS := fun ε e h => by
    refine act_w P wok_dS (shift_cont_dS ε) (t ε e) (A := Sm R (re ε)) (C.Sm_symm (re_lt e).le) (c := fun Z => (D5 (re ε) Z)⁻¹) (z' := dq (re ε)) (fun V hV => ⟨(dq_tube (re_ne ε) (re_lt e).le hV).2, rot_Sm P C gR hR (re_ne ε) (re_lt e).le hV⟩)
      (φ := fun X => (Real.cosh ε - Complex.I * X 0 * Real.sinh ε : ℂ)⁻¹) ((den_cont ε).inv₀ fun X => den_ne ε _) (fun V hV X hX => ?_) h
    obtain ⟨d, T⟩ := dq_tube (re_ne ε) (re_lt e).le hV
    obtain ⟨d', T'⟩ := dq_real (re_ne ε) (re_lt e) hX
    have r0 := re_ne ε
    have e1 := pd_eq (real X) r0 d
    have e2 := pd_eq V r0 d'
    have e3 := congrArg conj e1
    have e4 : conj (formC .dS (dq (re ε) V) (bar (real X))) = formC .dS (real X) (bar (dq (re ε) V)) := by
      simp only [formC, real, bar, Space.sgn, Complex.ofReal_one, map_add, map_neg, map_mul, map_one, Complex.conj_conj]; ring
    rw [pd_symm, ← e2, map_mul, map_mul, map_sub, map_one, e4, Complex.conj_ofReal] at e3
    have e5 := mul_left_cancel₀ r0 e3
    rw [(shift_dS ε X).2, ← (shift_dS ε X).1, wDS_eq, wDS_eq, map_inv₀]
    rw [mul_left_comm, ← mul_inv, e5, mul_inv]; ring
  have l1 := ((Complex.continuous_ofReal.comp Real.continuous_cosh).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have l2 := ((Complex.continuous_ofReal.comp Real.continuous_sinh).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have L := (l1.smul (Sm_lim C gR (w g))).sub ((l2.const_mul Complex.I).smul (Sm_lim C gR (w (xg g))))
  simp only [Function.comp, Real.cosh_zero, Real.sinh_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul, mul_zero, zero_smul, sub_zero] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε e
  have i : ∀ h : TestFn, Integrable (fun X => ((h.1 X : ℂ) * (Real.cosh ε - Complex.I * X 0 * Real.sinh ε : ℂ)⁻¹) • k (shiftT .dS ε X)) (vol .dS) := fun h =>
    smear_int P wok_dS (shift_cont_dS ε) (t ε e) ((Complex.continuous_ofReal.comp h.2.1.continuous).mul ((den_cont ε).inv₀ fun X => den_ne ε _)) ((h.2.2.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right)
  have i1 := (i g).smul (Real.cosh ε : ℂ)
  have i2 := (i (xg g)).smul (Complex.I * Real.sinh ε : ℂ)
  rw [A ε e, A ε e, ← integral_smul, ← integral_smul]
  refine (integral_sub i1 i2).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [Pi.smul_apply, smul_smul, ← sub_smul, xg]
  congr 1
  have n := den_ne ε (X 0)
  rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← div_eq_mul_inv, div_eq_iff n]; push_cast; ring

end RealTime.Spec
