import DSTriviality.QuarticLaw
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Tilting (end of claim A of Theorem 6)

* `range_low`: lowering the offset by `θ √λ` keeps `s` bounded below, uniformly in the lattice;
* `tilt_err`: replacing `U - ⟨U⟩` by `V (Y² - s)` in the density of the tilt costs `O(√(Var X))`;
* `tilt_lim`: if the law of `Y` converges to `ρ` and `Var X → 0`, then the expectations at the offset `A - θ √λ` converge to those of the law
  `∝ exp(-θ V y²/2) ρ`.
-/

open MeasureTheory Filter Topology Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Propagator

universe u

/-! ### General facts -/

section gen
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J N : Matrix ι ι ℝ)
include hl

lemma avg_const (K : Matrix ι ι ℝ) (c : ℝ) : avg lam b K (fun _ => c) = c := by
  have h := avg_smul' (lam := lam) (b := b) K c fun _ => 1
  rw [avg_one hl] at h; simpa using h

/-- One-sided version of `exp_mom`. -/
lemma exp_mom_neg {a h c : ℝ} (h0 : 0 < h) (hc : ∀ t ∈ Set.Icc (a - h) a, cv lam b (J + t • N) (pair N) (pair N) ≤ c) :
    avg lam b (J + a • N) (fun φ => exp (-h * (pair N φ - avg lam b (J + a • N) (pair N)))) ≤ exp (c * h ^ 2) := by
  set q : ℝ → ℝ := fun t => avg lam b (J + t • N) (pair N) with hq
  have dq : ∀ t, HasDerivAt q (cv lam b (J + t • N) (pair N) (pair N)) t := avg_line hl J N (.pair N)
  have dZ := lZ_deriv (b := b) hl J N
  have cq : Continuous q := continuous_iff_continuousAt.2 fun t => (dq t).continuousAt
  have cZ : Continuous (lZ lam b J N) := continuous_iff_continuousAt.2 fun t => (dZ t).continuousAt
  have c0 : 0 ≤ c := (cv_nonneg hl _ (.pair N)).trans (hc a ⟨by linarith, le_rfl⟩)
  have e : (fun φ => exp (-h * (pair N φ - q a))) = fun φ => exp (h * q a) * exp (-h * pair N φ) := by
    ext φ; rw [← exp_add]; congr 1; ring
  change avg lam b (J + a • N) (fun φ => exp (-h * (pair N φ - q a))) ≤ _
  rw [e, avg_smul', avg_exp hl, ← exp_add]
  obtain ⟨ξ, ⟨x1, x2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (lZ lam b J N) q (by linarith : a - h < a) cZ.continuousOn fun t _ => dZ t
  obtain ⟨ζ, ⟨z1, z2⟩, hζ⟩ := exists_hasDerivAt_eq_slope q _ x2 cq.continuousOn fun t _ => dq t
  have b1 := hc ζ ⟨by linarith, z2.le⟩
  rw [hζ, div_le_iff₀ (by linarith)] at b1
  have b2 : c * (a - ξ) ≤ c * h := mul_le_mul_of_nonneg_left (by linarith) c0
  rw [show a - (a - h) = h by ring, eq_div_iff h0.ne'] at hξ
  refine exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_right (b1.trans b2) h0.le
  rw [show a + -h = a - h by ring]
  nlinarith

/-- Expectations at a shifted coupling. -/
lemma avg_shift_line (a h : ℝ) (p : (ι → ℝ) → ℝ) : avg lam b (J + (a + h) • N) p
    = avg lam b (J + a • N) (fun φ => p φ * exp (h * pair N φ)) / avg lam b (J + a • N) fun φ => exp (h * pair N φ) := by
  have e : ∀ φ, exp (h * pair N φ) * weight lam b (J + a • N) φ = weight lam b (J + (a + h) • N) φ := fun φ => by
    unfold weight
    rw [← exp_add, pair_add_smul, pair_add_smul]; congr 1; ring
  unfold avg
  simp only [mul_assoc, e]
  rw [div_div_div_cancel_right₀ (part_pos hl _).ne']

end gen

lemma exp_diff (x y : ℝ) : |exp x - exp y| ≤ |x - y| * (exp x + exp y) := by
  have key : ∀ x y : ℝ, y ≤ x → exp x - exp y ≤ (x - y) * exp x := fun x y _ => by
    have h := add_one_le_exp (y - x)
    have e : exp y = exp x * exp (y - x) := by rw [← exp_add]; congr 1; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h (exp_pos x).le
    linarith
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    have := key x y h
    have := mul_nonneg (sub_nonneg.2 h) (exp_pos y).le
    linarith
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    have := key y x h
    have := mul_nonneg (sub_nonneg.2 h) (exp_pos x).le
    linarith

namespace Model

variable {B κ V1 V2 s1 s2 : ℝ} (D : Model.{u} B κ V1 V2 s1 s2)

/-! ### The range of `s` -/

lemma sA_eq (a : ℝ) : D.sA a = D.aA a fun χ => D.Y χ ^ 2 := by
  have e : (fun χ => D.Y χ ^ 2) = fun χ => (√D.lam / D.V ^ 2) * (∑ x, D.m x * χ x) ^ 2 := by
    ext χ; unfold Y; rw [mul_pow, D.r4, div_pow]; ring
  unfold aA sA
  rw [e, avg_smul', mean2 D.hl']; ring

/-- Constant in `cov_UY_le`. -/
noncomputable def cr (B V1 V2 : ℝ) : ℝ := 2 * c3 B V2 ^ 2 / V1

lemma cov_UY_le (B0 : 0 ≤ B) (hV1 : 0 < V1) (hs1 : 0 < s1) (hr : √D.lam ≤ D.s) :
    D.cov D.U (fun χ => D.Y χ ^ 2) ≤ cr B V1 V2 * D.s ^ 2 := by
  have P := D.data B0
  obtain ⟨V0, vV1, vV2, r0, sl, sr, rT, -, T0⟩ := D.basic B0 hV1 hs1
  have s0 := hs1.trans_le sl
  have V20 : 0 ≤ V2 := V0.le.trans vV2
  have bt0 : 0 ≤ D.bt := mul_nonneg (div_nonneg D.hl.le (sq_nonneg _)) (sum_nonneg fun x _ => mul_nonneg (D.hm x).le (D.om_nonneg x x))
  have c30 : 0 ≤ c3 B V2 := by unfold c3; positivity
  have b : ∀ x, √D.lam * bar D.m D.G x ≤ c3 B V2 * D.s := fun x => by
    have h := mul_le_mul_of_nonneg_left (P.bar_le x) r0.le
    have e : √D.lam * gam B (tot D.m D.G) = 13 * √D.lam + 27 * B * (D.s * D.V ^ 2) := by rw [← rT]; unfold gam T; ring
    rw [e] at h
    have : 27 * B * (D.s * D.V ^ 2) ≤ 27 * B * (D.s * V2 ^ 2) := by gcongr
    unfold c3; linarith
  have b0 : ∀ x, 0 ≤ √D.lam * bar D.m D.G x := fun x => mul_nonneg r0.le (P.bar0 x)
  rw [D.cov_UY]
  have : ∑ x, D.m x * (√D.lam * bar D.m D.G x / D.V) ^ 2 ≤ c3 B V2 ^ 2 / V1 * D.s ^ 2 := by
    calc _ ≤ ∑ x, D.m x * (c3 B V2 * D.s / D.V) ^ 2 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (b0 x) V0.le) (div_le_div_of_nonneg_right (b x) V0.le) 2) (D.hm x).le
      _ = (c3 B V2 * D.s) ^ 2 / D.V := by rw [← sum_mul]; change D.V * _ = _; field_simp
      _ ≤ (c3 B V2 * D.s) ^ 2 / V1 := div_le_div_of_nonneg_left (by positivity) hV1 vV1
      _ = _ := by ring
  have e : cr B V1 V2 * D.s ^ 2 = 2 * (c3 B V2 ^ 2 / V1 * D.s ^ 2) := by unfold cr; ring
  linarith

/-- **`s` stays bounded below when the offset is lowered by `θ √λ`.** -/
lemma range_low (B0 : 0 ≤ B) (hV1 : 0 < V1) {σ θ : ℝ} (σ0 : 0 < σ) (θ0 : 0 ≤ θ) (hσ : σ ≤ s1) (hθ : 1 / s1 + cr B V1 V2 * θ / 2 < 1 / σ)
    (hr : √D.lam ≤ σ) (hr' : √D.lam / V1 < σ) {a : ℝ} (a0 : 0 ≤ a) (aA' : a ≤ D.A) (ha : s1 ≤ D.sA a) :
    0 ≤ a - θ * √D.lam ∧ σ ≤ D.sA (a - θ * √D.lam) := by
  have r0 : 0 < √D.lam := Real.sqrt_pos.2 D.hl
  have k0 : 0 ≤ θ * √D.lam := by positivity
  have c0 : 0 ≤ cr B V1 V2 := by unfold cr; positivity
  have s10 : 0 < s1 := σ0.trans_le hσ
  have top : ∀ t, 0 ≤ t → t ≤ D.A → D.sA t ≤ s2 := fun t h0 h1 =>
    (D.sA_mono h0 h1).trans (by rw [D.sA_self, D.s_eq]; exact D.s2')
  set a' := max (a - θ * √D.lam) 0 with ha'
  have a'0 : 0 ≤ a' := le_max_right _ _
  have a'a : a' ≤ a := max_le (by linarith) a0
  have main : σ ≤ D.sA a' := by
    by_contra hn
    rw [not_le] at hn
    obtain ⟨a2, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc a'a D.sA_cont.continuousOn ⟨hn.le, hσ.trans ha⟩
    have sge : ∀ t, a2 ≤ t → σ ≤ D.sA t := fun t ht => h3.ge.trans (D.sA_mono (a'0.trans h1) ht)
    have d : ∀ t, HasDerivAt D.sA (D.cA t (fun χ => D.Y χ ^ 2) D.U / (2 * √D.lam)) t := fun t => by
      have : D.sA = fun a => D.aA a fun χ => D.Y χ ^ 2 := funext D.sA_eq
      rw [this]; exact D.aA_deriv D.tame_Y2 t
    have cb : ∀ t, a2 ≤ t → t ≤ a → D.cA t (fun χ => D.Y χ ^ 2) D.U ≤ cr B V1 V2 * D.sA t ^ 2 := fun t t1 t2 => by
      have t0 := (a'0.trans h1).trans t1
      set E := D.re t t0 ((t2.trans aA').trans D.A3) (sge t t1) (top t t0 (t2.trans aA'))
      have Es : E.s = D.sA t := E.s_eq
      have := E.cov_UY_le B0 hV1 σ0 (by rw [Es]; exact hr.trans (sge t t1))
      rw [E.cov_symm, Es] at this
      exact this
    set f : ℝ → ℝ := fun t => cr B V1 V2 / (2 * √D.lam) * t + (D.sA t)⁻¹ with hf
    have df : ∀ t ∈ Set.Icc a2 a, HasDerivAt f (cr B V1 V2 / (2 * √D.lam) + -(D.cA t (fun χ => D.Y χ ^ 2) D.U / (2 * √D.lam)) / D.sA t ^ 2) t := fun t ht => by
      have := ((hasDerivAt_id t).const_mul (cr B V1 V2 / (2 * √D.lam))).add ((d t).inv (σ0.trans_le (sge t ht.1)).ne')
      exact this.congr_deriv (by ring)
    have m : MonotoneOn f (Set.Icc a2 a) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (fun x hx => (df x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => by
        have hx' := interior_subset hx
        rw [(df x hx').deriv]
        have sp := σ0.trans_le (sge x hx'.1)
        have := cb x hx'.1 hx'.2
        have e : cr B V1 V2 / (2 * √D.lam) + -(D.cA x (fun χ => D.Y χ ^ 2) D.U / (2 * √D.lam)) / D.sA x ^ 2
            = (cr B V1 V2 * D.sA x ^ 2 - D.cA x (fun χ => D.Y χ ^ 2) D.U) / (2 * √D.lam * D.sA x ^ 2) := by field_simp; ring
        rw [e]
        exact div_nonneg (by linarith) (by positivity)
    have h4 := m (Set.left_mem_Icc.2 h2) (Set.right_mem_Icc.2 h2) h2
    simp only [hf] at h4
    rw [h3] at h4
    have h5 : (D.sA a)⁻¹ ≤ 1 / s1 := by rw [← one_div]; exact one_div_le_one_div_of_le s10 ha
    have h6 : cr B V1 V2 / (2 * √D.lam) * (a - a2) ≤ cr B V1 V2 * θ / 2 := by
      have : a - a2 ≤ θ * √D.lam := by have := (le_max_left _ _ : a - θ * √D.lam ≤ a'); linarith
      calc _ ≤ cr B V1 V2 / (2 * √D.lam) * (θ * √D.lam) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by field_simp
    rw [one_div σ] at hθ
    linarith
  have pos : 0 ≤ a - θ * √D.lam := by
    by_contra hn
    have : a' = 0 := max_eq_right (not_le.1 hn).le
    rw [this] at main
    linarith [D.sA_zero hV1]
  refine ⟨pos, ?_⟩
  rwa [show a - θ * √D.lam = a' from (max_eq_left pos).symm]

/-! ### Newman's inequalities for `Y` -/

lemma Y_sum (χ : D.ι → ℝ) : D.Y χ = ∑ i, (√(√D.lam) / D.V * D.m i) * χ i := by
  unfold Y; rw [← mul_div_assoc, mul_sum, sum_div]; exact sum_congr rfl fun _ _ => by ring

lemma newmanY (hV1 : 0 < V1) : 0 ≤ D.ev (fun χ => D.Y χ ^ 6) - 15 * D.s * D.ev (fun χ => D.Y χ ^ 4) + 30 * D.s ^ 3 ∧ ∀ z : ℝ,
    D.s / 2 * z ^ 2 - (3 * D.s ^ 2 - D.ev fun χ => D.Y χ ^ 4) / 24 * z ^ 4 ≤ Real.log (D.ev fun χ => exp (z * D.Y χ))
    ∧ Real.log (D.ev fun χ => exp (z * D.Y χ)) ≤ D.s / 2 * z ^ 2 - (3 * D.s ^ 2 - D.ev fun χ => D.Y χ ^ 4) / 24 * z ^ 4
      + (D.ev (fun χ => D.Y χ ^ 6) - 15 * D.s * D.ev (fun χ => D.Y χ ^ 4) + 30 * D.s ^ 3) / 720 * z ^ 6
    ∧ Real.log (D.ev fun χ => exp (z * D.Y χ)) ≤ D.s / 2 * z ^ 2 := by
  have V0 : 0 < D.V := hV1.trans_le D.vol1
  have hc : ∀ i, 0 < √(√D.lam) / D.V * D.m i := fun i =>
    mul_pos (div_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 D.hl)) V0) (D.hm i)
  have h := LeeYang.newman (b := D.b) D.hl' D.nK D.sK hc rfl rfl rfl
  simp only [← D.Y_sum] at h
  exact h

lemma tame_expY (z : ℝ) : Tame fun χ => exp (z * D.Y χ) := by
  refine ⟨by have := D.tame_Y.1; fun_prop, exp (∑ i, (z * (√(√D.lam) / D.V * D.m i)) ^ 2), 1, (exp_pos _).le, fun φ => ?_⟩
  rw [abs_of_pos (exp_pos _), ← exp_add]
  refine exp_le_exp.2 ?_
  rw [D.Y_sum, nsq, one_mul, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    nlinarith [sq_nonneg (z * (√(√D.lam) / D.V * D.m i) - φ i), sq_nonneg (z * (√(√D.lam) / D.V * D.m i)), sq_nonneg (φ i)]

lemma exp_mul_le (hV1 : 0 < V1) (z : ℝ) : D.ev (fun χ => exp (z * D.Y χ)) ≤ exp (D.s / 2 * z ^ 2) := by
  have h := ((D.newmanY hV1).2 z).2.2
  have p : 0 < D.ev fun χ => exp (z * D.Y χ) := by
    have : D.ev (fun _ => (0:ℝ)) ≤ _ := avg_nonneg' (b := D.b) D.hl' D.K (p := fun χ => exp (z * D.Y χ)) (fun _ => (exp_pos _).le) |> fun h => (avg_const D.hl' D.K 0).le.trans h
    refine lt_of_le_of_ne (avg_nonneg' D.hl' D.K fun _ => (exp_pos _).le) fun h0 => ?_
    -- the integral of a positive function is positive
    unfold ev avg at h0
    have i := tame_int (b := D.b) D.hl' D.K (D.tame_expY z)
    have e : (fun φ => exp (z * D.Y φ) * weight (fun x => D.lam * D.m x) D.b D.K φ)
        = fun φ => exp (z * D.Y φ + (-site (fun x => D.lam * D.m x) D.b φ + pair D.K φ)) := by ext φ; unfold weight; rw [← exp_add]
    rw [e] at i h0
    exact (div_pos (integral_exp_pos i) (part_pos D.hl' D.K)).ne h0
  rw [← Real.exp_log p]; exact exp_le_exp.2 h

/-! ### The error of the tilt -/

/-- Growth class of the observables. -/
def Gr (φ : ℝ → ℝ) (C c : ℝ) : Prop := 0 ≤ C ∧ 0 ≤ c ∧ ∀ y, |φ y| ≤ C * (exp (c * y) + exp (-c * y))

lemma tame_gr {φ : ℝ → ℝ} (mφ : Measurable φ) {C c : ℝ} (hφ : Gr φ C c) : Tame fun χ => φ (D.Y χ) := by
  obtain ⟨m, C', c', C0, h⟩ := (Tame.const C).mul ((D.tame_expY c).add (D.tame_expY (-c)))
  refine ⟨mφ.comp D.tame_Y.1, C', c', C0, fun χ => (hφ.2.2 _).trans ((le_abs_self _).trans (h χ))⟩

/-- The two tilting factors. -/
noncomputable def ta (θ : ℝ) (χ : D.ι → ℝ) : ℝ := exp (-(θ / 2) * (D.U χ - D.ev D.U))
noncomputable def tb (θ : ℝ) (χ : D.ι → ℝ) : ℝ := exp (-(θ / 2) * (D.V * D.Y χ ^ 2 - D.V * D.s))

lemma tame_ta (θ : ℝ) : Tame (D.ta θ) := by
  have e : D.ta θ = fun χ => exp (θ / 2 * D.ev D.U) * exp (-(θ * √D.lam) * pair (Matrix.diagonal D.m) χ) := by
    ext χ; unfold ta; rw [← exp_add, D.U_pair]; congr 1; ring
  rw [e]; exact (Tame.const _).mul (tame_exp D.hl' _ _)

lemma tame_tb (V0 : 0 < D.V) {θ : ℝ} (θ0 : 0 ≤ θ) : Tame (D.tb θ) := by
  refine ⟨by have := D.tame_Y.1; unfold tb; fun_prop, exp (θ / 2 * (D.V * D.s)), 0, (exp_pos _).le, fun χ => ?_⟩
  unfold tb
  rw [abs_of_pos (exp_pos _), zero_mul, exp_zero, mul_one]
  refine exp_le_exp.2 ?_
  have : 0 ≤ θ / 2 * (D.V * D.Y χ ^ 2) := by positivity
  linarith

/-- Constant in `tilt_err`. -/
noncomputable def kt (V2 s2 θ C c : ℝ) : ℝ := 32 * C ^ 4 * exp (8 * c ^ 2 * s2) + exp (4 * cU V2 s2 * θ ^ 2) + exp (2 * θ * V2 * s2)

lemma tilt_err (B0 : 0 ≤ B) (hV1 : 0 < V1) (hs1 : 0 < s1)
    (hl2 : ∀ E : Model.{u} B κ V1 V2 s1 s2, E.lam = D.lam → E.lam * Qq E.m E.G0 = D.lam * Qq D.m D.G0 → E.e = D.e → E.l2 ≤ 1)
    {θ : ℝ} (θ0 : 0 < θ) (h0 : 0 ≤ D.A - 4 * θ * √D.lam) (hs : s1 ≤ D.sA (D.A - 4 * θ * √D.lam)) {φ : ℝ → ℝ} (mφ : Measurable φ) {C c : ℝ} (hφ : Gr φ C c) :
    |D.ev (fun χ => φ (D.Y χ) * D.ta θ χ) - D.ev (fun χ => φ (D.Y χ) * D.tb θ χ)| ≤ θ / 2 * √(D.cov D.X D.X * kt V2 s2 θ C c) := by
  obtain ⟨V0, vV1, vV2, r0, sl, sr, -, -, -⟩ := D.basic B0 hV1 hs1
  have s0 := hs1.trans_le sl
  have C0 := hφ.1
  have tφ := D.tame_gr mφ hφ
  have t1 := D.tame_ta θ
  have t2 := D.tame_tb V0 θ0.le
  have tX := tame_shift D.hl' D.tame_X (D.ev D.X)
  have xe : D.ev D.X = D.ev D.U - D.V * D.s := by
    unfold s; rw [← D.ev_mul, ← D.ev_sub D.tame_U ((Tame.const _).mul D.tame_Y2)]; rfl
  -- pointwise
  set W : (D.ι → ℝ) → ℝ := fun χ => |φ (D.Y χ)| * (D.ta θ χ + D.tb θ χ) with hW
  have tW : Tame W := tφ.abs.mul (t1.add t2)
  have pw : ∀ χ, |φ (D.Y χ) * D.ta θ χ - φ (D.Y χ) * D.tb θ χ| ≤ θ / 2 * (|D.X χ - D.ev D.X| * W χ) := fun χ => by
    rw [← mul_sub, abs_mul]
    have h := exp_diff (-(θ / 2) * (D.U χ - D.ev D.U)) (-(θ / 2) * (D.V * D.Y χ ^ 2 - D.V * D.s))
    have e : -(θ / 2) * (D.U χ - D.ev D.U) - -(θ / 2) * (D.V * D.Y χ ^ 2 - D.V * D.s) = -(θ / 2) * (D.X χ - D.ev D.X) := by
      rw [xe]; unfold X; ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < θ / 2)] at h
    have := mul_le_mul_of_nonneg_left h (abs_nonneg (φ (D.Y χ)))
    refine this.trans (le_of_eq ?_)
    simp only [hW, ta, tb]; ring
  have t3 := tφ.mul t1
  have t4 := tφ.mul t2
  have tR : Tame fun χ => |D.X χ - D.ev D.X| * W χ := tX.abs.mul tW
  have step1 : |D.ev (fun χ => φ (D.Y χ) * D.ta θ χ) - D.ev (fun χ => φ (D.Y χ) * D.tb θ χ)| ≤ θ / 2 * D.ev fun χ => |D.X χ - D.ev D.X| * W χ := by
    have tz := (Tame.const (θ / 2)).mul tR
    have u1 := avg_mono' (b := D.b) D.hl' D.K t3 (t4.add tz) fun χ => by have := (abs_le.1 (pw χ)).2; linarith
    have u2 := avg_mono' (b := D.b) D.hl' D.K t4 (t3.add tz) fun χ => by have := (abs_le.1 (pw χ)).1; linarith
    rw [avg_add' D.hl' D.K t4 tz, avg_smul'] at u1
    rw [avg_add' D.hl' D.K t3 tz, avg_smul'] at u2
    unfold ev at *
    rw [abs_le]; constructor <;> linarith
  refine step1.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity))
  -- Cauchy--Schwarz
  have cs := avg_cs (b := D.b) D.hl' D.K tX.abs tW
  have vX : avg (fun x => D.lam * D.m x) D.b D.K (fun χ => |D.X χ - D.ev D.X| ^ 2) = D.cov D.X D.X := by
    simp only [sq_abs]
    have := cv_eq (b := D.b) D.hl' D.K D.tame_X D.tame_X
    change D.cov D.X D.X = _ at this
    rw [this]; congr 1; ext χ; rw [sq]; rfl
  rw [vX] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (cv_nonneg (b := D.b) D.hl' D.K D.tame_X))
  -- the second factor
  have e4 : ∀ χ, D.ta θ χ ^ 4 = exp (-(4 * θ * √D.lam) * (pair (Matrix.diagonal D.m) χ - D.ev (pair (Matrix.diagonal D.m)))) := fun χ => by
    have : D.ev D.U = 2 * √D.lam * D.ev (pair (Matrix.diagonal D.m)) := by rw [← D.ev_mul]; congr 1; exact D.U_fun
    unfold ta; rw [← exp_nat_mul, this, D.U_pair]; congr 1; push_cast; ring
  have q1 : D.ev (fun χ => D.ta θ χ ^ 4) ≤ exp (4 * cU V2 s2 * θ ^ 2) := by
    have m := exp_mom_neg (b := D.b) D.hl' D.J (Matrix.diagonal D.m) (a := D.A) (h := 4 * θ * √D.lam) (c := cU V2 s2 / (4 * D.lam)) (by positivity) fun t ht => by
      rw [le_div_iff₀ (by have := D.hl; positivity)]
      have t0 := h0.trans ht.1
      have h := cUU B0 hV1 hs1 hl2 t0 ht.2 (hs.trans (D.sA_mono h0 ht.1))
      have ht' : D.cA t D.U D.U = 4 * D.lam * cv (fun x => D.lam * D.m x) D.b (D.J + t • Matrix.diagonal D.m)
          (pair (Matrix.diagonal D.m)) (pair (Matrix.diagonal D.m)) := by
        rw [D.U_fun, D.cv_smul_right, ← D.KA_smul]
        unfold cA cv
        have : (fun χ => 2 * √D.lam * pair (Matrix.diagonal D.m) χ * pair (Matrix.diagonal D.m) χ)
            = fun χ => 2 * √D.lam * (pair (Matrix.diagonal D.m) χ * pair (Matrix.diagonal D.m) χ) := by ext χ; ring
        rw [this, avg_smul', avg_smul']
        linear_combination (4 * (avg (fun x => D.lam * D.m x) D.b (D.KA t) (fun χ => pair (Matrix.diagonal D.m) χ * pair (Matrix.diagonal D.m) χ)
          - avg (fun x => D.lam * D.m x) D.b (D.KA t) (pair (Matrix.diagonal D.m)) * avg (fun x => D.lam * D.m x) D.b (D.KA t) (pair (Matrix.diagonal D.m)))) * D.r2
      rw [ht'] at h; linarith
    rw [← D.KA_smul] at m
    simp only [e4]
    refine m.trans (le_of_eq ?_)
    congr 1
    have := D.r2
    have hl := D.hl
    rw [mul_pow, this]; field_simp
  have q2 : D.ev (fun χ => D.tb θ χ ^ 4) ≤ exp (2 * θ * V2 * s2) := by
    have h := avg_mono' (b := D.b) D.hl' D.K (tame_npow D.hl' t2 4) (Tame.const (exp (2 * θ * V2 * s2))) fun χ => by
      unfold tb
      rw [← exp_nat_mul]
      refine exp_le_exp.2 ?_
      push_cast
      have h1 : 0 ≤ 2 * θ * (D.V * D.Y χ ^ 2) := by positivity
      have h2 : D.V * D.s ≤ V2 * s2 := mul_le_mul vV2 sr s0.le (V0.le.trans vV2)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * θ)
      linarith
    rwa [avg_const D.hl'] at h
  have q3 : D.ev (fun χ => φ (D.Y χ) ^ 4) ≤ 16 * C ^ 4 * exp (8 * c ^ 2 * s2) := by
    have te : ∀ z, Tame fun χ => exp (z * D.Y χ) := D.tame_expY
    have h := avg_mono' (b := D.b) D.hl' D.K (tame_npow D.hl' tφ 4)
      ((Tame.const (8 * C ^ 4)).mul ((te (4 * c)).add (te (-(4 * c))))) fun χ => by
        have h1 := hφ.2.2 (D.Y χ)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 4
        rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ φ (D.Y χ) ^ 4), mul_pow] at h2
        set x := exp (c * D.Y χ) with hx
        set y := exp (-c * D.Y χ) with hy
        have ex : exp (4 * c * D.Y χ) = x ^ 4 := by rw [hx, ← exp_nat_mul]; congr 1; push_cast; ring
        have ey : exp (-(4 * c) * D.Y χ) = y ^ 4 := by rw [hy, ← exp_nat_mul]; congr 1; push_cast; ring
        rw [ex, ey]
        have h3 : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
          nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg ((x - y) ^ 2), sq_nonneg ((x + y) ^ 2), sq_nonneg (x * y),
            mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x + y)), mul_nonneg (sq_nonneg (x - y)) (add_nonneg (sq_nonneg x) (sq_nonneg y))]
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C ^ 4)
        linarith
    rw [avg_smul', avg_add' D.hl' D.K (te _) (te _)] at h
    have b1 := D.exp_mul_le hV1 (4 * c)
    have b2 := D.exp_mul_le hV1 (-(4 * c))
    have b3 : D.s / 2 * (4 * c) ^ 2 ≤ 8 * c ^ 2 * s2 := by nlinarith [sq_nonneg c]
    have b4 : D.s / 2 * (-(4 * c)) ^ 2 ≤ 8 * c ^ 2 * s2 := by nlinarith [sq_nonneg c]
    have b5 := b1.trans (exp_le_exp.2 b3)
    have b6 := b2.trans (exp_le_exp.2 b4)
    have := mul_le_mul_of_nonneg_left (add_le_add b5 b6) (by positivity : 0 ≤ 8 * C ^ 4)
    refine h.trans ?_
    unfold ev at this
    linarith
  have tf := tame_npow D.hl' tφ 4
  have ta4 := tame_npow D.hl' t1 4
  have tb4 := tame_npow D.hl' t2 4
  have fin := avg_mono' (b := D.b) D.hl' D.K (tame_npow D.hl' tW 2) ((((Tame.const 2).mul tf).add ta4).add tb4) fun χ => by
    simp only [hW]
    set x := D.ta θ χ
    set y := D.tb θ χ
    rw [mul_pow, sq_abs]
    set p := φ (D.Y χ)
    nlinarith [sq_nonneg (x - y), mul_nonneg (sq_nonneg p) (sq_nonneg (x - y)), sq_nonneg (p ^ 2 - x ^ 2), sq_nonneg (p ^ 2 - y ^ 2)]
  rw [avg_add' D.hl' D.K (((Tame.const 2).mul tf).add ta4) tb4, avg_add' D.hl' D.K ((Tame.const 2).mul tf) ta4, avg_smul'] at fin
  refine fin.trans ?_
  unfold ev at q1 q2 q3
  unfold kt; linarith

/-- Expectations at the offset `A - θ √λ`. -/
lemma aA_tilt (θ : ℝ) (p : (D.ι → ℝ) → ℝ) :
    D.aA (D.A - θ * √D.lam) p = D.ev (fun χ => p χ * D.ta θ χ) / D.ev (D.ta θ) := by
  have h := avg_shift_line (b := D.b) D.hl' D.J (Matrix.diagonal D.m) D.A (-(θ * √D.lam)) p
  have e : ∀ χ, D.ta θ χ = exp (θ / 2 * D.ev D.U) * exp (-(θ * √D.lam) * pair (Matrix.diagonal D.m) χ) := fun χ => by
    unfold ta; rw [← exp_add, D.U_pair]; congr 1; ring
  have e1 : D.ev (D.ta θ) = exp (θ / 2 * D.ev D.U) * D.ev fun χ => exp (-(θ * √D.lam) * pair (Matrix.diagonal D.m) χ) := by
    rw [← D.ev_mul]; congr 1; exact funext e
  have e2 : D.ev (fun χ => p χ * D.ta θ χ) = exp (θ / 2 * D.ev D.U) * D.ev fun χ => p χ * exp (-(θ * √D.lam) * pair (Matrix.diagonal D.m) χ) := by
    rw [← D.ev_mul]; congr 1; ext χ; rw [e]; ring
  rw [e1, e2, mul_div_mul_left _ _ (exp_pos _).ne']
  unfold aA ev
  rw [D.KA_smul, sub_eq_add_neg, h, ← D.KA_smul]; rfl

/-! ### The law of `Y` -/

omit D in
lemma weight_pos' {ι : Type*} [Fintype ι] (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (χ : ι → ℝ) : 0 < weight lam b J χ := exp_pos _

/-- The Gibbs measure. -/
noncomputable def gibbs : Measure (D.ι → ℝ) := (volume : Measure (D.ι → ℝ)).withDensity fun χ =>
  ENNReal.ofReal (weight (fun x => D.lam * D.m x) D.b D.K χ / ∫ χ, weight (fun x => D.lam * D.m x) D.b D.K χ)

lemma gibbs_int (p : (D.ι → ℝ) → ℝ) : ∫ χ, p χ ∂D.gibbs = D.ev p := by
  have Z := part_pos (b := D.b) D.hl' D.K
  unfold gibbs
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have : ∀ χ, (ENNReal.ofReal (weight (fun x => D.lam * D.m x) D.b D.K χ / ∫ χ, weight (fun x => D.lam * D.m x) D.b D.K χ)).toReal • p χ
      = p χ * weight (fun x => D.lam * D.m x) D.b D.K χ / ∫ χ, weight (fun x => D.lam * D.m x) D.b D.K χ := fun χ => by
    rw [ENNReal.toReal_ofReal (div_nonneg (weight_pos' _ _ _ χ).le Z.le), smul_eq_mul]; ring
  simp only [this]
  rw [integral_div]; rfl

instance : IsProbabilityMeasure D.gibbs := by
  have Z := part_pos (b := D.b) D.hl' D.K
  constructor
  unfold gibbs
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
    ((weight_int D.hl' D.K).div_const _) (ae_of_all _ fun χ => div_nonneg (exp_pos _).le Z.le), integral_div, div_self Z.ne', ENNReal.ofReal_one]

/-- The law of `Y`. -/
noncomputable def law : ProbabilityMeasure ℝ := ⟨D.gibbs.map D.Y, (Measure.isProbabilityMeasure_map_iff D.tame_Y.1.aemeasurable).2 inferInstance⟩

lemma law_int {f : ℝ → ℝ} (hf : Measurable f) : ∫ y, f y ∂(D.law : Measure ℝ) = D.ev fun χ => f (D.Y χ) := by
  change ∫ y, f y ∂(D.gibbs.map D.Y) = _
  rw [integral_map D.tame_Y.1.aemeasurable hf.aestronglyMeasurable, D.gibbs_int]

end Model

/-! ### Limits -/

/-- A Gaussian absorbs the growth. -/
lemma gr_bd {φ : ℝ → ℝ} {C c γ : ℝ} (hφ : Model.Gr φ C c) (γ0 : 0 < γ) (n : ℕ) : ∃ M, 0 ≤ M ∧ ∀ y, |φ y| * (|y| ^ n * exp (-(γ * y ^ 2))) ≤ M := by
  obtain ⟨C0, c0, h⟩ := hφ
  have E : ∀ z y : ℝ, exp (z * y) * exp (-(γ / 2 * y ^ 2)) ≤ exp (z ^ 2 / (2 * γ)) := fun z y => by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have h1 : 0 ≤ (z - γ * y) ^ 2 / (2 * γ) := by positivity
    have h2 : (z - γ * y) ^ 2 / (2 * γ) = z ^ 2 / (2 * γ) - z * y + γ / 2 * y ^ 2 := by field_simp; ring
    linarith
  refine ⟨C * (exp (c ^ 2 / (2 * γ)) + exp ((-c) ^ 2 / (2 * γ))) * (n.factorial * exp (1 / (4 * (γ / 2)))), by positivity, fun y => ?_⟩
  have p := QuarticLaw.pow_bd n (half_pos γ0) y
  have e : exp (-(γ * y ^ 2)) = exp (-(γ / 2 * y ^ 2)) * exp (-(γ / 2 * y ^ 2)) := by rw [← exp_add]; congr 1; ring
  calc _ ≤ C * (exp (c * y) + exp (-c * y)) * (|y| ^ n * exp (-(γ * y ^ 2))) := mul_le_mul_of_nonneg_right (h y) (by positivity)
    _ = C * (exp (c * y) * exp (-(γ / 2 * y ^ 2)) + exp (-c * y) * exp (-(γ / 2 * y ^ 2))) * (|y| ^ n * exp (-(γ / 2 * y ^ 2))) := by rw [e]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (E c y) (E (-c) y)) C0) p (by positivity) (by positivity)

/-- `Var U` and `l2` are bounded eventually, uniformly in the offset. -/
lemma ev_l2 {B κ V1 V2 s1 s2 : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) {σ : ℝ} (σ0 : 0 < σ) (D : ℕ → Model.{u} B κ V1 V2 s1 s2)
    (h1 : Tendsto (fun n => (D n).lam) atTop (𝓝 0)) (h2 : Tendsto (fun n => (D n).lam * Qq (D n).m (D n).G0) atTop (𝓝 0))
    (h3 : Tendsto (fun n => (D n).e) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ E : Model.{u} B κ V1 V2 σ s2, E.lam = (D n).lam → E.lam * Qq E.m E.G0 = (D n).lam * Qq (D n).m (D n).G0 →
      E.e = (D n).e → E.l2 ≤ c := by
  have hr : Tendsto (fun n => √(D n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  have cc : Continuous fun p : ℝ × ℝ × ℝ => Model.e2' B κ V1 V2 σ s2 p.1 p.2.1 p.2.2 := by
    unfold Model.e2' Model.e1' Model.ea Model.ed; fun_prop
  have t := (cc.tendsto (0, 0, 0)).comp (hr.prodMk_nhds (h2.prodMk_nhds h3))
  have t' : Tendsto (fun n => Model.e2' B κ V1 V2 σ s2 (√(D n).lam) ((D n).lam * Qq (D n).m (D n).G0) (D n).e) atTop (𝓝 0) := by
    simpa [Function.comp_def, Model.e2', Model.e1', Model.ea, Model.ed] using t
  filter_upwards [t'.eventually_le_const hc] with n hn E e1 e2 e3
  have := (E.bounds B0 k0 hV1 σ0).2.2.1
  rw [e2, e3, e1] at this
  exact this.trans hn

lemma exists_low {c s1 θ : ℝ} (hs1 : 0 < s1) (c0 : 0 ≤ c) (θ0 : 0 ≤ θ) : ∃ σ, 0 < σ ∧ σ ≤ s1 ∧ 1 / s1 + c * θ / 2 < 1 / σ := by
  have p : 0 < 1 / s1 := by positivity
  have q : 0 ≤ c * θ / 2 := by positivity
  refine ⟨1 / (1 / s1 + c * θ / 2 + 1), by positivity, ?_, by rw [one_div_one_div]; linarith⟩
  rw [div_le_iff₀ (by positivity)]
  have : s1 * (1 / s1) = 1 := by field_simp
  nlinarith

/-- The offset may be lowered by `θ √λ` eventually. -/
lemma ev_low {B κ V1 V2 s1 s2 : ℝ} (B0 : 0 ≤ B) (hV1 : 0 < V1) (hs1 : 0 < s1) (D : ℕ → Model.{u} B κ V1 V2 s1 s2)
    (h1 : Tendsto (fun n => (D n).lam) atTop (𝓝 0)) {θ : ℝ} (θ0 : 0 ≤ θ) : ∃ σ, 0 < σ ∧ σ ≤ s1 ∧
      ∀ᶠ n in atTop, ∀ a, 0 ≤ a → a ≤ (D n).A → s1 ≤ (D n).sA a → 0 ≤ a - θ * √(D n).lam ∧ σ ≤ (D n).sA (a - θ * √(D n).lam) := by
  have hr : Tendsto (fun n => √(D n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  obtain ⟨σ, σ0, σ1, hσ⟩ := exists_low hs1 (by unfold Model.cr; positivity : 0 ≤ Model.cr B V1 V2) θ0
  refine ⟨σ, σ0, σ1, ?_⟩
  filter_upwards [hr.eventually_le_const σ0, hr.eventually_lt_const (mul_pos σ0 hV1)] with n a1 a2 a a0 aA ha
  exact (D n).range_low B0 hV1 σ0 θ0 σ1 hσ a1 (by rwa [div_lt_iff₀ hV1]) a0 aA ha

/-- **Tilting.** -/
theorem tilt_lim {B κ V1 V2 s1 s2 V : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) (hs1 : 0 < s1) (D : ℕ → Model.{u} B κ V1 V2 s1 s2)
    (h1 : Tendsto (fun n => (D n).lam) atTop (𝓝 0)) (h2 : Tendsto (fun n => (D n).lam * Qq (D n).m (D n).G0) atTop (𝓝 0))
    (h3 : Tendsto (fun n => (D n).e) atTop (𝓝 0)) (hV : Tendsto (fun n => (D n).V) atTop (𝓝 V))
    (var : Tendsto (fun n => (D n).cov (D n).X (D n).X) atTop (𝓝 0)) {ρ : ProbabilityMeasure ℝ} (hρ : Tendsto (fun n => (D n).law) atTop (𝓝 ρ))
    {θ : ℝ} (θ0 : 0 < θ) {φ : ℝ → ℝ} (cφ : Continuous φ) {C c : ℝ} (hφ : Model.Gr φ C c) :
    Tendsto (fun n => (D n).aA ((D n).A - θ * √(D n).lam) fun χ => φ ((D n).Y χ)) atTop
      (𝓝 ((∫ y, φ y * QuarticLaw.w V θ y ∂(ρ : Measure ℝ)) / ∫ y, QuarticLaw.w V θ y ∂(ρ : Measure ℝ))) := by
  have VV1 : V1 ≤ V := ge_of_tendsto' hV fun n => (D n).vol1
  have V0 : 0 < V := hV1.trans_le VV1
  obtain ⟨σ, σ0, σ1, low⟩ := ev_low B0 hV1 hs1 D h1 (θ := 4 * θ) (by positivity)
  have l2 := ev_l2 B0 k0 hV1 σ0 D h1 h2 h3 one_pos
  have g1 : Model.Gr (fun _ => (1:ℝ)) 1 0 := ⟨zero_le_one, le_rfl, fun y => by simp⟩
  -- numerators
  have num : ∀ (φ : ℝ → ℝ) (C c : ℝ), Continuous φ → Model.Gr φ C c →
      Tendsto (fun n => exp (-(θ / 2 * ((D n).V * (D n).s))) * (D n).ev fun χ => φ ((D n).Y χ) * (D n).ta θ χ) atTop
        (𝓝 (∫ y, φ y * QuarticLaw.w V θ y ∂(ρ : Measure ℝ))) := fun φ C c cφ hφ => by
    -- limit law
    obtain ⟨M0, -, hM0⟩ := gr_bd hφ (by positivity : 0 < θ * V / 2) 0
    have weak : Tendsto (fun n => (D n).ev fun χ => φ ((D n).Y χ) * QuarticLaw.w V θ ((D n).Y χ)) atTop
        (𝓝 (∫ y, φ y * QuarticLaw.w V θ y ∂(ρ : Measure ℝ))) := by
      have cg : Continuous fun y => φ y * QuarticLaw.w V θ y := by fun_prop
      have bg : ∀ y, ‖φ y * QuarticLaw.w V θ y‖ ≤ M0 := fun y => by
        have := hM0 y
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (QuarticLaw.w_pos V θ y)]
        simpa [QuarticLaw.w] using this
      have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ) (BoundedContinuousFunction.ofNormedAddCommGroup _ cg M0 bg)
      refine this.congr fun n => ?_
      exact (D n).law_int cg.measurable
    -- change of the volume
    obtain ⟨M2, M20, hM2⟩ := gr_bd hφ (by positivity : 0 < θ * V1 / 2) 2
    have vol : Tendsto (fun n => (D n).ev (fun χ => φ ((D n).Y χ) * QuarticLaw.w (D n).V θ ((D n).Y χ))
        - (D n).ev fun χ => φ ((D n).Y χ) * QuarticLaw.w V θ ((D n).Y χ)) atTop (𝓝 0) := by
      have z : Tendsto (fun n => θ * |(D n).V - V| * M2) atTop (𝓝 0) := by
        have := (((hV.sub_const V).abs).const_mul θ).mul_const M2
        simpa using this
      refine squeeze_zero_norm (fun n => ?_) z
      have E := D n
      have tY := (D n).tame_gr cφ.measurable hφ
      have tw : ∀ W : ℝ, 0 ≤ W → Tame fun χ => QuarticLaw.w W θ ((D n).Y χ) := fun W hW => by
        refine ⟨(QuarticLaw.w_cont W θ).measurable.comp (D n).tame_Y.1, 1, 0, zero_le_one, fun χ => ?_⟩
        rw [abs_of_pos (QuarticLaw.w_pos _ _ _), zero_mul, exp_zero, mul_one]
        unfold QuarticLaw.w
        rw [← exp_zero]
        exact exp_le_exp.2 (neg_nonpos.2 (by positivity))
      have Vn : V1 ≤ (D n).V := (D n).vol1
      have a1 := tY.mul (tw (D n).V (hV1.le.trans Vn))
      have a2 := tY.mul (tw V V0.le)
      have pw : ∀ χ, |φ ((D n).Y χ) * QuarticLaw.w (D n).V θ ((D n).Y χ) - φ ((D n).Y χ) * QuarticLaw.w V θ ((D n).Y χ)| ≤ θ * |(D n).V - V| * M2 := fun χ => by
        set y := (D n).Y χ
        have h := exp_diff (-(θ * (D n).V / 2 * y ^ 2)) (-(θ * V / 2 * y ^ 2))
        have e : |-(θ * (D n).V / 2 * y ^ 2) - -(θ * V / 2 * y ^ 2)| = θ / 2 * |(D n).V - V| * y ^ 2 := by
          rw [show -(θ * (D n).V / 2 * y ^ 2) - -(θ * V / 2 * y ^ 2) = -(θ / 2 * y ^ 2 * ((D n).V - V)) by ring, abs_neg, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ θ / 2 * y ^ 2)]; ring
        rw [e] at h
        have b1 : exp (-(θ * (D n).V / 2 * y ^ 2)) ≤ exp (-(θ * V1 / 2 * y ^ 2)) := exp_le_exp.2 (neg_le_neg (by gcongr))
        have b2 : exp (-(θ * V / 2 * y ^ 2)) ≤ exp (-(θ * V1 / 2 * y ^ 2)) := exp_le_exp.2 (neg_le_neg (by gcongr))
        have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity))
        rw [← mul_sub, abs_mul]
        unfold QuarticLaw.w
        have m := hM2 y
        rw [sq_abs] at m
        calc _ ≤ |φ y| * (θ / 2 * |(D n).V - V| * y ^ 2 * (exp (-(θ * V1 / 2 * y ^ 2)) + exp (-(θ * V1 / 2 * y ^ 2)))) :=
              mul_le_mul_of_nonneg_left h' (abs_nonneg _)
          _ = θ * |(D n).V - V| * (|φ y| * (y ^ 2 * exp (-(θ * V1 / 2 * y ^ 2)))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left m (by positivity)
      have tz := Tame.const (ι := (D n).ι) (θ * |(D n).V - V| * M2)
      have u1 := avg_mono' (b := (D n).b) (D n).hl' (D n).K a1 (a2.add tz) fun χ => by have := (abs_le.1 (pw χ)).2; linarith
      have u2 := avg_mono' (b := (D n).b) (D n).hl' (D n).K a2 (a1.add tz) fun χ => by have := (abs_le.1 (pw χ)).1; linarith
      rw [avg_add' (D n).hl' (D n).K a2 tz, avg_const (D n).hl'] at u1
      rw [avg_add' (D n).hl' (D n).K a1 tz, avg_const (D n).hl'] at u2
      unfold Model.ev
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    -- the tilt
    have til : Tendsto (fun n => exp (-(θ / 2 * ((D n).V * (D n).s))) * ((D n).ev (fun χ => φ ((D n).Y χ) * (D n).ta θ χ)
        - (D n).ev fun χ => φ ((D n).Y χ) * (D n).tb θ χ)) atTop (𝓝 0) := by
      have z : Tendsto (fun n => θ / 2 * √((D n).cov (D n).X (D n).X * Model.kt V2 s2 θ C c)) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp (by simpa using var.mul_const (Model.kt V2 s2 θ C c) :
          Tendsto (fun n => (D n).cov (D n).X (D n).X * Model.kt V2 s2 θ C c) atTop (𝓝 0))
        simpa [Function.comp_def] using h.const_mul (θ / 2)
      refine squeeze_zero_norm' ?_ z
      filter_upwards [low, l2] with n ln l2n
      obtain ⟨V0', -, -, -, sl, -, -⟩ := (D n).basic B0 hV1 hs1
      have q0 : 0 ≤ (D n).A := (D n).A0
      have q1 : s1 ≤ (D n).sA (D n).A := by rw [(D n).sA_self]; exact sl
      obtain ⟨p1, p2⟩ := ln (D n).A q0 le_rfl q1
      set E : Model.{u} B κ V1 V2 σ s2 := (D n).re (D n).A q0 (D n).A3 (σ1.trans q1) (by rw [(D n).sA_self, (D n).s_eq]; exact (D n).s2')
      have h := E.tilt_err B0 hV1 σ0 l2n θ0 p1 p2 cφ.measurable hφ
      change |(D n).ev (fun χ => φ ((D n).Y χ) * (D n).ta θ χ) - (D n).ev (fun χ => φ ((D n).Y χ) * (D n).tb θ χ)|
        ≤ θ / 2 * √((D n).cov (D n).X (D n).X * Model.kt V2 s2 θ C c) at h
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      have g : exp (-(θ / 2 * ((D n).V * (D n).s))) ≤ 1 := by
        rw [← exp_zero]; refine exp_le_exp.2 (neg_nonpos.2 ?_)
        have := hs1.le.trans sl
        positivity
      exact (mul_le_of_le_one_left (abs_nonneg _) g).trans h
    have := (til.add vol).add weak
    rw [zero_add, zero_add] at this
    refine this.congr fun n => ?_
    have e : exp (-(θ / 2 * ((D n).V * (D n).s))) * (D n).ev (fun χ => φ ((D n).Y χ) * (D n).tb θ χ)
        = (D n).ev fun χ => φ ((D n).Y χ) * QuarticLaw.w (D n).V θ ((D n).Y χ) := by
      rw [← (D n).ev_mul]; congr 1; ext χ
      unfold Model.tb QuarticLaw.w
      rw [mul_left_comm, ← exp_add]; congr 2; ring
    rw [mul_sub, e]; ring
  have n1 := num φ C c cφ hφ
  have n2 := num (fun _ => 1) 1 0 continuous_const g1
  simp only [one_mul] at n2
  have p2 : 0 < ∫ y, QuarticLaw.w V θ y ∂(ρ : Measure ℝ) := by
    have := QuarticLaw.N0_pos V0 (ρ : Measure ℝ) θ0
    simpa [QuarticLaw.N] using this
  refine (n1.div n2 p2.ne').congr fun n => ?_
  rw [(D n).aA_tilt]
  exact mul_div_mul_left _ _ (exp_pos _).ne'

end DSTriviality.PhiFour
