import FixedCoupling.RgFlow2
import FixedCoupling.RgBbs
/-!
# Package C6, part 3: the change of variables `T_j` near zero, with constants that depend on the bound `A` only
-/
open Finset
namespace Rg

/-- The quadratic part of `T`. -/
def crE_Q (a b : ℝ) (V : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (4 * V.1 * V.2.2 * a, 2 * V.2.1 * V.2.2 * a - V.2.2 ^ 2 * b, V.2.2 ^ 2 * a)
theorem crE_T_eq (a b : ℝ) (V : ℝ × ℝ × ℝ) : flow_T a b V = V + crE_Q a b V := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [flow_T, crE_Q, flow_Tg, flow_Tz, flow_Tm, Prod.fst_add, Prod.snd_add] <;> ring

theorem crE_co (V : ℝ × ℝ × ℝ) : |V.1| ≤ ‖V‖ ∧ |V.2.1| ≤ ‖V‖ ∧ |V.2.2| ≤ ‖V‖ :=
  ⟨norm_fst_le V, (norm_fst_le V.2).trans (norm_snd_le V), (norm_snd_le V.2).trans (norm_snd_le V)⟩
theorem crE_le {V : ℝ × ℝ × ℝ} {M : ℝ} (h1 : |V.1| ≤ M) (h2 : |V.2.1| ≤ M) (h3 : |V.2.2| ≤ M) : ‖V‖ ≤ M :=
  norm_prod_le_iff.2 ⟨h1, norm_prod_le_iff.2 ⟨h2, h3⟩⟩

/-- second difference of a product -/
theorem crE_mul2 {x y x' y' s t s' t' r d e f : ℝ} (hr : 0 ≤ r) (h1 : |s| ≤ r) (h2 : |y| ≤ r) (d1 : |(x - y) - (x' - y')| ≤ d) (d2 : |(s - t) - (s' - t')| ≤ d)
    (e1 : |x' - y'| ≤ e) (e2 : |s' - t'| ≤ e) (f1 : |s - s'| ≤ f) (f2 : |y - y'| ≤ f) :
    |(x * s - y * t) - (x' * s' - y' * t')| ≤ 2 * r * d + 2 * e * f := by
  have E : (x * s - y * t) - (x' * s' - y' * t') = ((x - y) - (x' - y')) * s + (x' - y') * (s - s') + (y * ((s - t) - (s' - t')) + (y - y') * (s' - t')) := by ring
  have d0 := (abs_nonneg _).trans d1
  have e0 := (abs_nonneg _).trans e1
  have f0 := (abs_nonneg _).trans f1
  rw [E]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have a1 := mul_le_mul d1 h1 (abs_nonneg _) d0
  have a2 := mul_le_mul e1 f1 (abs_nonneg _) e0
  have a3 := mul_le_mul h2 d2 (abs_nonneg _) hr
  have a4 := mul_le_mul f2 e2 (abs_nonneg _) f0
  linarith

section
variable {A a b : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hb : |b| ≤ A)
include hA ha hb

/-- **Second difference of the quadratic part.** -/
theorem crE_Q2 {x y x' y' : ℝ × ℝ × ℝ} {r f : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (f1 : ‖x - x'‖ ≤ f) (f2 : ‖y - y'‖ ≤ f) :
    ‖(crE_Q a b x - crE_Q a b y) - (crE_Q a b x' - crE_Q a b y')‖ ≤ 8 * A * (r * ‖(x - y) - (x' - y')‖ + ‖x' - y'‖ * f) := by
  have r0 := (norm_nonneg _).trans hx
  have f0 := (norm_nonneg _).trans f1
  obtain ⟨x1, x2, x3⟩ := crE_co x
  obtain ⟨y1, y2, y3⟩ := crE_co y
  obtain ⟨d1, d2, d3⟩ := crE_co ((x - y) - (x' - y'))
  obtain ⟨e1, e2, e3⟩ := crE_co (x' - y')
  obtain ⟨p1, p2, p3⟩ := crE_co (x - x')
  obtain ⟨q1, q2, q3⟩ := crE_co (y - y')
  simp only [Prod.fst_sub, Prod.snd_sub] at d1 d2 d3 e1 e2 e3 p1 p2 p3 q1 q2 q3
  set d := ‖(x - y) - (x' - y')‖
  set e := ‖x' - y'‖
  have d0 : 0 ≤ d := norm_nonneg _
  have e0 : 0 ≤ e := norm_nonneg _
  have m1 := crE_mul2 r0 (x3.trans hx) (y1.trans hy) d1 d3 e1 e3 (p3.trans f1) (q1.trans f2)
  have m2 := crE_mul2 r0 (x3.trans hx) (y2.trans hy) d2 d3 e2 e3 (p3.trans f1) (q2.trans f2)
  have m3 := crE_mul2 r0 (x3.trans hx) (y3.trans hy) d3 d3 e3 e3 (p3.trans f1) (q3.trans f2)
  set S := 2 * r * d + 2 * e * f with hS
  have S0 : 0 ≤ S := by positivity
  have bd : ∀ {t c : ℝ}, |t| ≤ S → |c| ≤ A → |t * c| ≤ S * A := fun h h' => by rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) S0
  have AS : 0 ≤ S * A := by positivity
  have fin : 8 * A * (r * d + e * f) = 4 * (S * A) := by rw [hS]; ring
  rw [fin]
  refine crE_le ?_ ?_ ?_ <;> simp only [crE_Q, Prod.fst_sub, Prod.snd_sub]
  · have := bd m1 ha
    rw [show 4 * x.1 * x.2.2 * a - 4 * y.1 * y.2.2 * a - (4 * x'.1 * x'.2.2 * a - 4 * y'.1 * y'.2.2 * a) =
      4 * ((x.1 * x.2.2 - y.1 * y.2.2 - (x'.1 * x'.2.2 - y'.1 * y'.2.2)) * a) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith
  · have t1 := bd m2 ha
    have t2 := bd m3 hb
    rw [show 2 * x.2.1 * x.2.2 * a - x.2.2 ^ 2 * b - (2 * y.2.1 * y.2.2 * a - y.2.2 ^ 2 * b) - (2 * x'.2.1 * x'.2.2 * a - x'.2.2 ^ 2 * b - (2 * y'.2.1 * y'.2.2 * a - y'.2.2 ^ 2 * b)) =
      2 * ((x.2.1 * x.2.2 - y.2.1 * y.2.2 - (x'.2.1 * x'.2.2 - y'.2.1 * y'.2.2)) * a) - (x.2.2 * x.2.2 - y.2.2 * y.2.2 - (x'.2.2 * x'.2.2 - y'.2.2 * y'.2.2)) * b by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul 2, abs_two]
    linarith
  · have t1 := bd m3 ha
    rw [show x.2.2 ^ 2 * a - y.2.2 ^ 2 * a - (x'.2.2 ^ 2 * a - y'.2.2 ^ 2 * a) = (x.2.2 * x.2.2 - y.2.2 * y.2.2 - (x'.2.2 * x'.2.2 - y'.2.2 * y'.2.2)) * a by ring]
    linarith

theorem crE_Q_zero : crE_Q a b 0 = 0 := by simp [crE_Q]

/-- Lipschitz bound of the quadratic part. -/
theorem crE_Q1 {x y : ℝ × ℝ × ℝ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖crE_Q a b x - crE_Q a b y‖ ≤ 8 * A * r * ‖x - y‖ := by
  have := crE_Q2 hA ha hb (x := x) (y := y) (x' := 0) (y' := 0) (f := r) hx hy (by simpa using hx) (by simpa using hy)
  simp only [sub_self, sub_zero, norm_zero, zero_mul, add_zero] at this
  linarith
theorem crE_Q0 (x : ℝ × ℝ × ℝ) : ‖crE_Q a b x‖ ≤ 8 * A * ‖x‖ ^ 2 := by
  have := crE_Q1 hA ha hb (x := x) (y := 0) (r := ‖x‖) le_rfl (by simp)
  rw [crE_Q_zero hA ha hb, sub_zero, sub_zero] at this
  linarith

/-- The inverse: values. -/
theorem crE_inv {U : ℝ × ℝ × ℝ} (hU : ‖U‖ ≤ flow_rad A) : ‖flow_Tinv a b U‖ ≤ 2 * ‖U‖ ∧ ‖flow_Tinv a b U - U‖ ≤ 32 * A * ‖U‖ ^ 2 := by
  have h1 := flow_Tinv_norm hA ha hb hU
  refine ⟨h1, ?_⟩
  have h2 := flow_T_inv (b := b) hA ha hU
  rw [crE_T_eq] at h2
  have h3 : flow_Tinv a b U - U = -crE_Q a b (flow_Tinv a b U) := by
    nth_rw 2 [← h2]; abel
  rw [h3, norm_neg]
  refine (crE_Q0 hA ha hb _).trans ?_
  calc _ ≤ 8 * A * (2 * ‖U‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- The inverse: Lipschitz bound. -/
theorem crE_invL {U U' : ℝ × ℝ × ℝ} (hU : ‖U‖ ≤ flow_rad A / 2) (hU' : ‖U'‖ ≤ flow_rad A / 2) : ‖flow_Tinv a b U - flow_Tinv a b U'‖ ≤ 2 * ‖U - U'‖ := by
  have r0 := flow_rad_pos hA
  have rm := flow_rad_mul hA
  have k : ∀ W : ℝ × ℝ × ℝ, ‖W‖ ≤ flow_rad A / 2 → flow_Tinv a b W + crE_Q a b (flow_Tinv a b W) = W ∧ ‖flow_Tinv a b W‖ ≤ flow_rad A := fun W hW => by
    have hW' : ‖W‖ ≤ flow_rad A := by linarith
    refine ⟨by rw [← crE_T_eq]; exact flow_T_inv hA ha hW', (crE_inv hA ha hb hW').1.trans (by linarith)⟩
  obtain ⟨e, n⟩ := k U hU
  obtain ⟨e', n'⟩ := k U' hU'
  have q := crE_Q1 hA ha hb n n'
  have E : flow_Tinv a b U - flow_Tinv a b U' = (U - U') - (crE_Q a b (flow_Tinv a b U) - crE_Q a b (flow_Tinv a b U')) := by
    exact (show ∀ X X' V V' q q' : ℝ × ℝ × ℝ, X + q = V → X' + q' = V' → X - X' = (V - V') - (q - q') from fun X X' V V' q q' h h' => by subst h; subst h'; abel) _ _ _ _ _ _ e e'
  have t := norm_sub_le (U - U') (crE_Q a b (flow_Tinv a b U) - crE_Q a b (flow_Tinv a b U'))
  rw [← E] at t
  have : 8 * A * flow_rad A * ‖flow_Tinv a b U - flow_Tinv a b U'‖ ≤ 1 / 2 * ‖flow_Tinv a b U - flow_Tinv a b U'‖ := by
    gcongr; linarith
  linarith

/-- `T` is Lipschitz on the unit ball. -/
theorem crE_TL {x y : ℝ × ℝ × ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖flow_T a b x - flow_T a b y‖ ≤ (1 + 8 * A) * ‖x - y‖ := by
  have := crE_Q1 hA ha hb hx hy
  rw [crE_T_eq, crE_T_eq, add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith)
end

/-- The error `R` is Lipschitz with constant `O(r²)` on the ball of radius `r`. -/
theorem crE_RL (A : ℝ) (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c, flow_Adm A 1 c → ∀ r : ℝ, r ≤ 1 → ∀ x y : ℝ × ℝ × ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r →
    ‖flow_R c x‖ ≤ C * r ^ 3 ∧ ‖flow_R c x - flow_R c y‖ ≤ C * r ^ 2 * ‖x - y‖ := by
  obtain ⟨C, C0, hC⟩ := flow_rem_bound A hA
  obtain ⟨D, D0, hD⟩ := flow_rem_deriv A hA 1
  refine ⟨C + D, by positivity, fun c hc r hr x y hx hy => ⟨?_, ?_⟩⟩
  · refine (hC 1 c hc x (hx.trans hr)).trans ?_
    have : ‖x‖ ^ 3 ≤ r ^ 3 := by gcongr
    have r3 := (pow_nonneg (norm_nonneg x) 3).trans this
    nlinarith
  · have key := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := flow_R c) (s := Metric.closedBall (0 : ℝ × ℝ × ℝ) r) (C := (C + D) * r ^ 2)
      (fun z _ => ((flow_R_contDiff c).differentiable (by simp)).differentiableAt) (fun z hz => ?_) (convex_closedBall _ _)
      (mem_closedBall_zero_iff.2 hy) (mem_closedBall_zero_iff.2 hx)
    · exact key
    · have hz' := mem_closedBall_zero_iff.1 hz
      have := hD 1 c hc z (hz'.trans hr)
      rw [norm_iteratedFDeriv_one, mul_one] at this
      refine this.trans ?_
      have : ‖z‖ ^ (3 - 1) ≤ r ^ 2 := by show ‖z‖ ^ 2 ≤ _; gcongr
      have r2 := sq_nonneg r
      nlinarith

/-- The coefficients as a vector. -/
def crE_cv (c : flow_Coef ℝ) : Fin 11 → ℝ := ![c.lam, c.a, c.a', c.b, c.b', c.β, c.γ, c.θ, c.η, c.ξ, c.π]
def crE_vc (t : Fin 11 → ℝ) : flow_Coef ℝ := ⟨t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9, t 10⟩

/-- The second-order map is Lipschitz on the unit ball, uniformly. -/
theorem crE_ptL (A : ℝ) (_hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c, flow_Adm A 1 c → ∀ x y : ℝ × ℝ × ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖flow_pt c x - flow_pt c y‖ ≤ C * ‖x - y‖ := by
  let F : (Fin 11 → ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun p => flow_pt (crE_vc p.1) p.2
  have hF : ContDiff ℝ 1 F := by
    unfold F flow_pt flow_ptg flow_ptz flow_ptm flow_dq flow_M crE_vc
    fun_prop
  obtain ⟨K, hK⟩ := hF.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_closedBall (0 : Fin 11 → ℝ) A).prod (isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1))
  refine ⟨K, K.2, fun c hc x y hx hy => ?_⟩
  have hcv : crE_cv c ∈ Metric.closedBall (0 : Fin 11 → ℝ) A := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg _hA]
    intro i
    have h1 := hc.hβ; have h2 := hc.hθ; have h3 := hc.hη; have h4 := hc.hξ; have h5 := hc.hπ
    rw [mul_one] at h1 h2 h3 h4 h5
    fin_cases i
    exacts [hc.hlam, hc.ha, hc.ha', hc.hb, hc.hb', h1, hc.hγ, h2, h3, h4, h5]
  have := hK.norm_sub_le (x := (crE_cv c, x)) (y := (crE_cv c, y)) ⟨hcv, mem_closedBall_zero_iff.2 hx⟩ ⟨hcv, mem_closedBall_zero_iff.2 hy⟩
  have e : ‖((crE_cv c, x) : (Fin 11 → ℝ) × (ℝ × ℝ × ℝ)) - (crE_cv c, y)‖ = ‖x - y‖ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  rw [e] at this
  exact this
theorem crE_pt0 (c : flow_Coef ℝ) : flow_pt c 0 = 0 := by simp [flow_pt, flow_ptg, flow_ptz, flow_ptm, flow_dq, flow_M]
end Rg
