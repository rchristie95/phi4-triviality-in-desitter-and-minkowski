import FixedCoupling.RgFlow6

/-!
# Flow near a non-hyperbolic fixed point, part 1: the triangular flow and its linearisation

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`, "What the flow theorem says, and what it needs". There Theorem 1.4 and Proposition 1.2 of arXiv
1211.2477 (Bauerschmidt, Brydges, Slade) are quoted. The files `RgBbs` to `RgBbs9` prove what the appendix uses of them, with an own proof, so
that they are no longer an input. The statement and the list of differences are in `RgBbs4` (existence and uniqueness), `RgBbs7` and
`RgBbs8` (dependence on `g_0` and `m²`) and `RgBbs9` (everything together).

This file: weights `u_j = χ_j g_j³` (`bbs_u`), `w_j = g_j² |log g_j|` (`bbs_w`); `bbs_Hyp`: (A1), (A2), the triangular flow
`V̄_j = (g_j, z̄_j, μ̄_j)` and conditions `g_0 ≤ e^(-4)`, `B g_0 ≤ ½`, `γ B g_0 ≤ ½`.
* `bbs_Vbar_bound`: `|z̄_j|, |μ̄_j| ≤ Z χ_j g_j` (Proposition 1.2 of the source);
* `bbs_lin`, `bbs_lin_exists`: the flow linearised at `V̄`, with sources `r_j`, `x` (for `g`) solved forwards from `x_0`, `y, m` (for `z, μ`)
  backwards from `0`: if `|r_j| ≤ S u_j` and `|x_0| ≤ τ g_0²` then `|x_j| ≤ C₀ (τ+S) w_j`, `|y_j|, |m_j| ≤ C₀ (τ+S) χ_j w_j`.
  `C₀` depends on `Λ, γ, B, c, N, T` only. The factor `1 - 2β_j g_j` is at most `(g_{j+1}/g_j)²`, so `x_j/g_j²` is a sum.

Differences: `β_j ≥ 0` (true in the text by (betaj); the source allows either sign at a bounded number of scales); `Λ = L² ≥ 4` and `γ ≥ 0` do not
depend on `j` (`γ = 1/3` in the text).
-/

open Finset Filter Topology

namespace Rg

/-- Coefficients of the triangular quadratic map. `Λ` is `L²`, `γ` is `1/3` in the text. -/
structure bbs_Coef where
  (β θ η ξ π : ℕ → ℝ)
  (Λ γ : ℝ)

/-- The triangular quadratic map `φ̄_j`. -/
def bbs_phi (c : bbs_Coef) (j : ℕ) (V : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (V.1 - c.β j * V.1 ^ 2, V.2.1 - c.θ j * V.1 ^ 2,
    c.Λ * V.2.2 * (1 - c.γ * c.β j * V.1) + c.η j * V.1 - c.ξ j * V.1 ^ 2 - c.π j * V.1 * V.2.1)

/-- weight of `K`: `χ_j g_j³` -/
noncomputable def bbs_u (J : ℕ∞) (g : ℕ → ℝ) (j : ℕ) : ℝ := flow_chi J j * g j ^ 3
/-- weight of `g`: `g_j² |log g_j|` -/
noncomputable def bbs_w (g : ℕ → ℝ) (j : ℕ) : ℝ := g j ^ 2 * |Real.log (g j)|

/-- Assumptions (A1), (A2) and the triangular flow `V̄_j = (g_j, z̄_j, μ̄_j)`, `z̄_∞ = μ̄_∞ = 0`. -/
structure bbs_Hyp (c : bbs_Coef) (J : ℕ∞) (B cc : ℝ) (N : ℕ) (T : ℝ) (g zb mb : ℕ → ℝ) : Prop where
  A1 : flow_A1 c.β J B cc N
  rc : flow_Rec c.β g B
  T0 : 0 ≤ T
  hθ : ∀ l, |c.θ l| ≤ T * flow_chi J l
  hη : ∀ l, |c.η l| ≤ T * flow_chi J l
  hξ : ∀ l, |c.ξ l| ≤ T * flow_chi J l
  hπ : ∀ l, |c.π l| ≤ T * flow_chi J l
  hΛ : 4 ≤ c.Λ
  hγ : 0 ≤ c.γ
  e4 : g 0 ≤ Real.exp (-4)
  sγ : c.γ * (B * g 0) ≤ 1 / 2
  zr : ∀ j, zb (j + 1) = zb j - c.θ j * g j ^ 2
  mr : ∀ j, mb (j + 1) = c.Λ * mb j * (1 - c.γ * c.β j * g j) + c.η j * g j - c.ξ j * g j ^ 2
    - c.π j * g j * zb j
  zl : Tendsto zb atTop (𝓝 0)
  ml : Tendsto mb atTop (𝓝 0)

/-- constant in `|z̄_j|, |μ̄_j| ≤ Z χ_j g_j` -/
noncomputable def bbs_Z (cc : ℝ) (N : ℕ) (T : ℝ) : ℝ := T * flow_cs cc N + T * (2 + T * flow_cs cc N)

section
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ}

theorem bbs_gp (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) : 0 < g j := flow_g_pos h.rc j

theorem bbs_lg (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) : 4 ≤ |Real.log (g j)| := by
  have : Real.log (g j) ≤ -4 :=
    (Real.log_le_iff_le_exp (bbs_gp h j)).2 ((flow_g_pos_le h.rc j).2.trans h.e4)
  rw [abs_of_neg (by linarith)]; linarith

theorem bbs_u_pos (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) : 0 < bbs_u J g j :=
  mul_pos (flow_chi_pos J j) (pow_pos (bbs_gp h j) 3)

theorem bbs_w_pos (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) : 0 < bbs_w g j :=
  mul_pos (pow_pos (bbs_gp h j) 2) (by linarith [bbs_lg h j])

theorem bbs_glog (h : bbs_Hyp c J B cc N T g zb mb) (m : ℕ) (hm : m ≤ 2) (j : ℕ) :
    g j * |Real.log (g j)| ^ m ≤ g 0 * |Real.log (g 0)| ^ 2 := by
  have g0 := bbs_gp h
  have hl := bbs_lg h j
  have a : g j * |Real.log (g j)| ^ m ≤ g j * |Real.log (g j)| ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hm) (g0 j).le
  refine a.trans ?_
  have e : ∀ l, g l * |Real.log (g l)| ^ 2 = √(g l) * (√(g l) * |Real.log (g l)| ^ 2) := fun l => by
    rw [← mul_assoc, Real.mul_self_sqrt (g0 l).le]
  have w := flow_sqrt_log_mono 2 (g0 j) (flow_g_pos_le h.rc j).2 (by convert h.e4 using 2; norm_num)
  rw [e, e]
  exact mul_le_mul (Real.sqrt_le_sqrt (flow_g_pos_le h.rc j).2) w (by positivity) (by positivity)

theorem bbs_w_anti (h : bbs_Hyp c J B cc N T g zb mb) : Antitone (bbs_w g) := by
  intro i j hij
  have g0 := bbs_gp h
  have e : ∀ l, bbs_w g l = (g l * √(g l)) * (√(g l) * |Real.log (g l)| ^ 1) := fun l => by
    rw [bbs_w, pow_one]
    calc _ = g l * |Real.log (g l)| * g l := by ring
      _ = g l * |Real.log (g l)| * (√(g l) * √(g l)) := by rw [Real.mul_self_sqrt (g0 l).le]
      _ = _ := by ring
  have hg := flow_g_anti h.rc hij
  have w := flow_sqrt_log_mono 1 (g0 j) hg ((flow_g_pos_le h.rc i).2.trans (h.e4.trans
    (Real.exp_le_exp.2 (by norm_num))))
  rw [e, e]
  have := g0 i
  have := g0 j
  exact mul_le_mul (mul_le_mul hg (Real.sqrt_le_sqrt hg) (by positivity) (by positivity)) w (by positivity)
    (by positivity)

theorem bbs_w_le (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) : bbs_w g j ≤ g j := by
  have a := flow_mul_log_le (bbs_gp h j) (flow_g_le_one h.rc j)
  have := mul_le_mul_of_nonneg_left a (bbs_gp h j).le
  rw [bbs_w]; linarith

theorem bbs_g2_le_w (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) : g j ^ 2 ≤ bbs_w g j :=
  le_mul_of_one_le_right (sq_nonneg _) (by linarith [bbs_lg h j])

theorem bbs_g3_le_w (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) : g j ^ 3 ≤ bbs_w g j := by
  refine le_trans ?_ (bbs_g2_le_w h j)
  exact pow_le_pow_of_le_one (bbs_gp h j).le (flow_g_le_one h.rc j) (by norm_num)

theorem bbs_w_half (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) : bbs_w g j ≤ 4 * bbs_w g (j + 1) := by
  have a := pow_le_pow_left₀ (by have := bbs_gp h j; positivity) (flow_g_half h.rc j) 2
  have p0 := bbs_gp h j
  have p1 := bbs_gp h (j + 1)
  have b : |Real.log (g j)| ≤ |Real.log (g (j + 1))| := by
    rw [abs_of_nonpos (Real.log_nonpos p0.le (flow_g_le_one h.rc j)),
      abs_of_nonpos (Real.log_nonpos p1.le (flow_g_le_one h.rc _))]
    linarith [Real.log_le_log p1 (flow_g_anti h.rc (Nat.le_succ j))]
  calc _ ≤ (4 * g (j + 1) ^ 2) * |Real.log (g (j + 1))| :=
        mul_le_mul (by nlinarith) b (abs_nonneg _) (by positivity)
    _ = _ := by rw [bbs_w]; ring

theorem bbs_u_anti (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) : bbs_u J g (j + 1) ≤ bbs_u J g j :=
  mul_le_mul (flow_chi_anti J (Nat.le_succ j))
    (pow_le_pow_left₀ (bbs_gp h _).le (flow_g_anti h.rc (Nat.le_succ j)) 3) (pow_pos (bbs_gp h _) 3).le
    (flow_chi_pos J j).le

/-- **Proposition 1.2 of the source** for the given triangular flow. -/
theorem bbs_Vbar_bound (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) :
    |zb j| ≤ bbs_Z cc N T * (flow_chi J j * g j) ∧ |mb j| ≤ bbs_Z cc N T * (flow_chi J j * g j) := by
  obtain ⟨p, ⟨p1, p2⟩, -⟩ := flow_tri_solution h.A1 h.rc h.T0 h.hθ h.hη h.hξ h.hπ h.hΛ h.hγ h.sγ
  obtain ⟨z1, z2, -, z4⟩ := flow_back_z h.A1 h.rc h.T0 h.hθ
  have cs := flow_cs_pos h.A1
  have T0 := h.T0
  -- `flow_tri_solution` states uniqueness together with the bounds; use the components
  have ez : zb = p.1 := by
    rw [z4 zb h.zr h.zl, z4 p.1 p1.1 p1.2.2.1]
  have em : mb = p.2 := by
    have hl : ∀ l, (2 : ℝ) ≤ c.Λ * (1 - c.γ * (c.β l * g l)) := fun l => by
      have := flow_gbg h.rc h.hγ h.sγ l; nlinarith [h.hΛ]
    funext i
    by_contra hne
    have d0 : 0 < |mb i - p.2 i| := abs_pos.2 (sub_ne_zero.2 hne)
    have gr : ∀ n, 1 * |mb i - p.2 i| ≤ |mb (i + n) - p.2 (i + n)| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← add_assoc, h.mr, p1.2.1, ← ez,
          show ∀ x y u s t r : ℝ, x * y * u + s - t - r - (x * p.2 (i + n) * u + s - t - r)
            = (x * u) * (y - p.2 (i + n)) by intros; ring, abs_mul]
        have e := hl (i + n)
        rw [mul_assoc c.γ, abs_of_pos (by linarith : 0 < c.Λ * (1 - c.γ * (c.β (i + n) * g (i + n))))]
        nlinarith [abs_nonneg (mb (i + n) - p.2 (i + n))]
    have l1 : Tendsto (fun n => |mb (i + n) - p.2 (i + n)|) atTop (𝓝 0) := by
      have := ((h.ml.sub p1.2.2.2).comp (tendsto_add_atTop_nat i)).abs
      simp only [sub_zero, abs_zero] at this
      exact this.congr fun n => by simp [add_comm]
    have := ge_of_tendsto' l1 gr
    linarith
  have pos : 0 ≤ flow_chi J j * g j := mul_nonneg (flow_chi_pos J j).le (bbs_gp h j).le
  have q1 := p2 j
  rw [← ez, ← em] at q1
  have r1 : 0 ≤ T * flow_cs cc N := by positivity
  have r2 : 0 ≤ T * (2 + T * flow_cs cc N) := by positivity
  constructor
  · refine q1.1.trans (mul_le_mul_of_nonneg_right ?_ pos); rw [bbs_Z]; linarith
  · refine q1.2.trans (mul_le_mul_of_nonneg_right ?_ pos); rw [bbs_Z]; linarith

/-! ### The three linear equations -/

/-- `x_{j+1} = (1 - 2 β_j g_j) x_j + r_j`, `|r_j| ≤ S χ_j g_j³`. The factor is at most `(g_{j+1}/g_j)²`. -/
theorem bbs_lin_g (h : bbs_Hyp c J B cc N T g zb mb) {x r : ℕ → ℝ} {S τ : ℝ} (hS : 0 ≤ S)
    (h0 : |x 0| ≤ τ * g 0 ^ 2) (hx : ∀ j, x (j + 1) = (1 - 2 * (c.β j * g j)) * x j + r j)
    (hr : ∀ j, |r j| ≤ S * bbs_u J g j) (j : ℕ) :
    |x j| ≤ (τ + 4 * S * (1 / cc + N + 2)) * bbs_w g j := by
  have gp := bbs_gp h
  have t0 : 0 ≤ τ := by
    by_contra hh; push Not at hh
    have := mul_neg_of_neg_of_pos hh (pow_pos (gp 0) 2)
    linarith [abs_nonneg (x 0)]
  have key : ∀ j, |x j| ≤ (τ + 4 * S * ∑ l ∈ Ico 0 j, flow_chi J l * g l) * g j ^ 2 := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      rw [sum_Ico_succ_top (Nat.zero_le j), hx]
      have b := flow_bg h.rc j
      have p := gp j
      have p' := gp (j + 1)
      have e : (1 - 2 * (c.β j * g j)) * g j ^ 2 ≤ g (j + 1) ^ 2 := by
        rw [flow_g_step h.rc]
        nlinarith [mul_nonneg (sq_nonneg (c.β j * g j)) (sq_nonneg (g j))]
      have hh := pow_le_pow_left₀ (by positivity) (flow_g_half h.rc j) 2
      have b0 : 0 ≤ 1 - 2 * (c.β j * g j) := by linarith
      set A := τ + 4 * S * ∑ l ∈ Ico 0 j, flow_chi J l * g l
      have A0 : 0 ≤ A := by
        have : 0 ≤ ∑ l ∈ Ico 0 j, flow_chi J l * g l :=
          sum_nonneg fun l _ => mul_nonneg (flow_chi_pos J l).le (gp l).le
        positivity
      have c1 : |(1 - 2 * (c.β j * g j)) * x j| ≤ A * g (j + 1) ^ 2 := by
        rw [abs_mul, abs_of_nonneg b0]
        calc _ ≤ (1 - 2 * (c.β j * g j)) * (A * g j ^ 2) := mul_le_mul_of_nonneg_left ih b0
          _ = A * ((1 - 2 * (c.β j * g j)) * g j ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e A0
      have c2 : |r j| ≤ 4 * S * (flow_chi J j * g j) * g (j + 1) ^ 2 := by
        refine (hr j).trans ?_
        have ch := (flow_chi_pos J j).le
        have q : 0 ≤ S * (flow_chi J j * g j) := by positivity
        have := mul_le_mul_of_nonneg_left hh q
        rw [bbs_u]
        nlinarith
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add c1 c2
        _ = _ := by simp only [A]; ring
  have s := flow_sum_one h.A1 h.rc 0 (h.e4.trans (Real.exp_le_exp.2 (by norm_num))) (Nat.zero_le j)
  simp only [pow_zero, mul_one, zero_add, pow_one] at s
  refine (key j).trans ?_
  have l1 := bbs_lg h j
  have p := gp j
  calc _ ≤ (τ * |Real.log (g j)| + 4 * S * ((1 / cc + N + 2) * |Real.log (g j)|)) * g j ^ 2 := by
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (sq_nonneg _)
        · exact le_mul_of_one_le_right t0 (by linarith)
        · exact mul_le_mul_of_nonneg_left s (by positivity)
    _ = _ := by rw [bbs_w]; ring

/-- `y_{j+1} = y_j + r_j`, `y → 0`, `|r_j| ≤ S χ_j g_j³ |log g_j|`. -/
theorem bbs_lin_z (h : bbs_Hyp c J B cc N T g zb mb) {y r : ℕ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hy : ∀ j, y (j + 1) = y j + r j) (hl : Tendsto y atTop (𝓝 0))
    (hr : ∀ j, |r j| ≤ S * (flow_chi J j * (g j ^ 3 * |Real.log (g j)|))) (j : ℕ) :
    |y j| ≤ S * flow_cs cc N * (flow_chi J j * bbs_w g j) := by
  have st : ∀ n, j ≤ n → |y j| ≤ |y n| + S * flow_cs cc N * (flow_chi J j * bbs_w g j) := by
    intro n hn
    have e := flow_back_split (z := y) (a := fun l => -r l) (fun j => by rw [hy]; ring) hn
    have s := flow_sum_ge2 h.A1 h.rc 1 1 (h.e4.trans (Real.exp_le_exp.2 (by norm_num))) hn
    simp only [pow_one] at s
    have s2 := mul_le_mul_of_nonneg_left s hS
    rw [e]
    have : |∑ l ∈ Ico j n, -r l| ≤ S * ∑ l ∈ Ico j n, flow_chi J l * (g l ^ (1 + 2) * |Real.log (g l)|) := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      rw [abs_neg]; exact hr l
    refine (abs_add_le _ _).trans ?_
    rw [bbs_w, flow_cs]
    norm_num at s2 this ⊢
    nlinarith
  have lim : Tendsto (fun n => |y n| + S * flow_cs cc N * (flow_chi J j * bbs_w g j)) atTop
      (𝓝 (|0| + S * flow_cs cc N * (flow_chi J j * bbs_w g j))) := hl.abs.add_const _
  rw [abs_zero, zero_add] at lim
  exact ge_of_tendsto lim (eventually_atTop.2 ⟨j, st⟩)

theorem bbs_chiw_anti (h : bbs_Hyp c J B cc N T g zb mb) : Antitone fun j => flow_chi J j * bbs_w g j :=
  fun _ _ hij => mul_le_mul (flow_chi_anti J hij) (bbs_w_anti h hij) (bbs_w_pos h _).le (flow_chi_pos J _).le

theorem bbs_lam (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) : 2 ≤ c.Λ * (1 - c.γ * (c.β j * g j)) := by
  have := flow_gbg h.rc h.hγ h.sγ j; nlinarith [h.hΛ]

/-- `m_{j+1} = λ_j m_j + r_j`, `λ_j ≥ 2`, `m` bounded, `|r_j| ≤ S χ_j w_j`. -/
theorem bbs_lin_m (h : bbs_Hyp c J B cc N T g zb mb) {m r : ℕ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hm : ∀ j, m (j + 1) = c.Λ * (1 - c.γ * (c.β j * g j)) * m j + r j) (hb : ∃ A, ∀ j, |m j| ≤ A)
    (hr : ∀ j, |r j| ≤ S * (flow_chi J j * bbs_w g j)) (j : ℕ) :
    |m j| ≤ S * (flow_chi J j * bbs_w g j) := by
  set W := S * (flow_chi J j * bbs_w g j) with hW
  by_contra hh
  push Not at hh
  -- the excess at least doubles
  have gr : ∀ n, W + 2 ^ n * (|m j| - W) ≤ |m (j + n)| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, hm]
      have a := bbs_lam h (j + n)
      have r1 : |r (j + n)| ≤ W := (hr _).trans
        (mul_le_mul_of_nonneg_left (bbs_chiw_anti h (Nat.le_add_right j n)) hS)
      have t := abs_sub_abs_le_abs_sub (c.Λ * (1 - c.γ * (c.β (j + n) * g (j + n))) * m (j + n)) (-r (j + n))
      rw [sub_neg_eq_add, abs_neg, abs_mul,
        abs_of_pos (by linarith : 0 < c.Λ * (1 - c.γ * (c.β (j + n) * g (j + n))))] at t
      have := mul_le_mul_of_nonneg_right a (abs_nonneg (m (j + n)))
      rw [pow_succ]
      linarith
  obtain ⟨A, hA⟩ := hb
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((A - W) / (|m j| - W)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [gr n, hA (j + n)]

/-- bound of the coefficient of `x` in the equation for `μ` -/
noncomputable def bbs_A (Λ γ B cc : ℝ) (N : ℕ) (T : ℝ) : ℝ := Λ * γ * B * bbs_Z cc N T + 3 * T + T * bbs_Z cc N T
noncomputable def bbs_Cx (cc : ℝ) (N : ℕ) : ℝ := 1 + 4 * (1 / cc + N + 2)
noncomputable def bbs_Cy (cc : ℝ) (N : ℕ) (T : ℝ) : ℝ := (2 * T * bbs_Cx cc N + 1) * flow_cs cc N
/-- The constant of the linearised flow. It depends on `Λ, γ, B, c, N, T` only. -/
noncomputable def bbs_C0 (Λ γ B cc : ℝ) (N : ℕ) (T : ℝ) : ℝ :=
  bbs_Cx cc N + bbs_Cy cc N T + (bbs_A Λ γ B cc N T * bbs_Cx cc N + T * bbs_Cy cc N T + 1)

theorem bbs_const_pos (h : bbs_Hyp c J B cc N T g zb mb) : 0 ≤ bbs_Z cc N T ∧ 0 ≤ bbs_A c.Λ c.γ B cc N T ∧
    1 ≤ bbs_Cx cc N ∧ 0 ≤ bbs_Cy cc N T := by
  have cs := flow_cs_pos h.A1
  have c0 := h.A1.c0
  have B0 := h.A1.B0
  have T0 := h.T0
  have := h.hΛ
  have := h.hγ
  have L0 : 0 ≤ c.Λ := by linarith
  have Z : 0 ≤ bbs_Z cc N T := by unfold bbs_Z; positivity
  have X : 1 ≤ bbs_Cx cc N := by unfold bbs_Cx; linarith [show 0 ≤ 4 * (1 / cc + N + 2) by positivity]
  have X0 : 0 ≤ bbs_Cx cc N := by linarith
  exact ⟨Z, by unfold bbs_A; positivity, X, by unfold bbs_Cy; positivity⟩

/-- The linearised triangular flow at `V̄` with sources `r` -/
structure bbs_LinFlow (c : bbs_Coef) (g zb mb : ℕ → ℝ) (x y m : ℕ → ℝ) (r : ℕ → ℝ × ℝ × ℝ) : Prop where
  hx : ∀ j, x (j + 1) = (1 - 2 * (c.β j * g j)) * x j + (r j).1
  hy : ∀ j, y (j + 1) = y j + (-(2 * c.θ j * g j * x j) + (r j).2.1)
  hm : ∀ j, m (j + 1) = c.Λ * (1 - c.γ * (c.β j * g j)) * m j
    + ((-(c.Λ * c.γ * c.β j * mb j) + c.η j - 2 * c.ξ j * g j - c.π j * zb j) * x j
      - c.π j * g j * y j + (r j).2.2)
  yl : Tendsto y atTop (𝓝 0)
  mb : ∃ A, ∀ j, |m j| ≤ A

theorem bbs_src_z (h : bbs_Hyp c J B cc N T g zb mb) {x r : ℕ → ℝ} {S P A : ℝ} (hSP : S ≤ P) (hP : 0 ≤ P)
    (_hA : 0 ≤ A) (X : ∀ j, |x j| ≤ A * P * bbs_w g j) (r2 : ∀ j, |r j| ≤ S * bbs_u J g j) (j : ℕ) :
    |-(2 * c.θ j * g j * x j) + r j| ≤ (2 * T * A + 1) * P * (flow_chi J j * (g j ^ 3 * |Real.log (g j)|)) := by
  have gj := bbs_gp h j
  have cj := flow_chi_pos J j
  have l1 := bbs_lg h j
  have T0 := h.T0
  calc _ ≤ |2 * c.θ j * g j * x j| + |r j| := (abs_add_le _ _).trans (by rw [abs_neg])
    _ ≤ 2 * (T * flow_chi J j) * g j * (A * P * bbs_w g j) + S * bbs_u J g j := by
      refine add_le_add ?_ (r2 j)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos gj, abs_two]
      have := h.hθ j
      have := X j
      gcongr
    _ ≤ 2 * (T * flow_chi J j) * g j * (A * P * bbs_w g j) + P * (bbs_u J g j * |Real.log (g j)|) := by
      refine add_le_add le_rfl (mul_le_mul hSP ?_ (bbs_u_pos h j).le hP)
      exact le_mul_of_one_le_right (bbs_u_pos h j).le (by linarith)
    _ = _ := by rw [bbs_u, bbs_w]; ring

theorem bbs_co (h : bbs_Hyp c J B cc N T g zb mb) (j : ℕ) :
    |-(c.Λ * c.γ * c.β j * mb j) + c.η j - 2 * c.ξ j * g j - c.π j * zb j|
      ≤ bbs_A c.Λ c.γ B cc N T * flow_chi J j := by
  obtain ⟨Z0, A0, -, -⟩ := bbs_const_pos h
  have T0 := h.T0
  have gj := bbs_gp h j
  have g1 := flow_g_le_one h.rc j
  have cj := flow_chi_pos J j
  have cj1 := flow_chi_le_one J j
  have B0 := h.A1.B0
  obtain ⟨vz, vm⟩ := bbs_Vbar_bound h j
  have cg : flow_chi J j * g j ≤ 1 := (mul_le_of_le_one_left gj.le cj1).trans g1
  have vz' : |zb j| ≤ bbs_Z cc N T := vz.trans (mul_le_of_le_one_right Z0 cg)
  have vm' : |mb j| ≤ bbs_Z cc N T := vm.trans (mul_le_of_le_one_right Z0 cg)
  have hγ := h.hγ
  have L0 : 0 ≤ c.Λ := by linarith [h.hΛ]
  have b0 := h.A1.nonneg j
  have e1 : |c.Λ * c.γ * c.β j * mb j| ≤ c.Λ * c.γ * (B * flow_chi J j) * bbs_Z cc N T := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have := h.A1.le j
    gcongr
  have e2 : |2 * c.ξ j * g j| ≤ 2 * (T * flow_chi J j) * 1 := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos gj]
    have := h.hξ j
    gcongr
  have e3 : |c.π j * zb j| ≤ T * flow_chi J j * bbs_Z cc N T := by
    rw [abs_mul]
    exact mul_le_mul (h.hπ j) vz' (abs_nonneg _) (by positivity)
  calc _ ≤ |c.Λ * c.γ * c.β j * mb j| + |c.η j| + |2 * c.ξ j * g j| + |c.π j * zb j| := by
        refine (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left
          ((abs_add_le _ _).trans (by rw [abs_neg])) _)) _)
    _ ≤ c.Λ * c.γ * (B * flow_chi J j) * bbs_Z cc N T + T * flow_chi J j + 2 * (T * flow_chi J j) * 1
        + T * flow_chi J j * bbs_Z cc N T := by
      have := h.hη j; linarith
    _ = _ := by rw [bbs_A]; ring

theorem bbs_src_m (h : bbs_Hyp c J B cc N T g zb mb) {x y r : ℕ → ℝ} {S P A D : ℝ} (hSP : S ≤ P) (hP : 0 ≤ P)
    (_hA : 0 ≤ A) (hD : 0 ≤ D) (X : ∀ j, |x j| ≤ A * P * bbs_w g j)
    (Y : ∀ j, |y j| ≤ D * P * (flow_chi J j * bbs_w g j)) (r3 : ∀ j, |r j| ≤ S * bbs_u J g j) (j : ℕ) :
    |(-(c.Λ * c.γ * c.β j * mb j) + c.η j - 2 * c.ξ j * g j - c.π j * zb j) * x j
      - c.π j * g j * y j + r j| ≤ (bbs_A c.Λ c.γ B cc N T * A + T * D + 1) * P * (flow_chi J j * bbs_w g j) := by
  obtain ⟨Z0, A0, -, -⟩ := bbs_const_pos h
  have T0 := h.T0
  have gj := bbs_gp h j
  have g1 := flow_g_le_one h.rc j
  have cj := flow_chi_pos J j
  have cj1 := flow_chi_le_one J j
  have B0 := h.A1.B0
  obtain ⟨vz, vm⟩ := bbs_Vbar_bound h j
  have cg : flow_chi J j * g j ≤ 1 := (mul_le_of_le_one_left gj.le cj1).trans g1
  have vz' : |zb j| ≤ bbs_Z cc N T := vz.trans (mul_le_of_le_one_right Z0 cg)
  have vm' : |mb j| ≤ bbs_Z cc N T := vm.trans (mul_le_of_le_one_right Z0 cg)
  have hγ := h.hγ
  have L0 : 0 ≤ c.Λ := by linarith [h.hΛ]
  have b0 := h.A1.nonneg j
  have co := bbs_co h j
  have w0 := bbs_w_pos h j
  have d1 : |(-(c.Λ * c.γ * c.β j * mb j) + c.η j - 2 * c.ξ j * g j - c.π j * zb j) * x j|
      ≤ bbs_A c.Λ c.γ B cc N T * flow_chi J j * (A * P * bbs_w g j) := by
    rw [abs_mul]; exact mul_le_mul co (X j) (abs_nonneg _) (by positivity)
  have d2 : |c.π j * g j * y j| ≤ T * flow_chi J j * 1 * (D * P * bbs_w g j) := by
    rw [abs_mul, abs_mul, abs_of_pos gj]
    refine mul_le_mul (mul_le_mul (h.hπ j) g1 gj.le (by positivity)) ((Y j).trans ?_) (abs_nonneg _)
      (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left w0.le cj1) (by positivity)
  have d3 : |r j| ≤ P * (flow_chi J j * bbs_w g j) :=
    (r3 j).trans (mul_le_mul hSP (mul_le_mul_of_nonneg_left (bbs_g3_le_w h j) cj.le) (bbs_u_pos h j).le hP)
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := add_le_add (add_le_add d1 d2) d3
    _ = _ := by ring

theorem bbs_comp_le {r : ℕ → ℝ × ℝ × ℝ} {S : ℝ} (hr : ∀ j, ‖r j‖ ≤ S * bbs_u J g j) :
    (∀ j, |(r j).1| ≤ S * bbs_u J g j) ∧ (∀ j, |(r j).2.1| ≤ S * bbs_u J g j) ∧
    ∀ j, |(r j).2.2| ≤ S * bbs_u J g j :=
  ⟨fun j => (norm_fst_le (r j)).trans (hr j),
   fun j => ((norm_fst_le (r j).2).trans (norm_snd_le (r j))).trans (hr j),
   fun j => ((norm_snd_le (r j).2).trans (norm_snd_le (r j))).trans (hr j)⟩

theorem bbs_lin_x (h : bbs_Hyp c J B cc N T g zb mb) {x r : ℕ → ℝ} {S τ : ℝ} (hS : 0 ≤ S) (t0 : 0 ≤ τ)
    (h0 : |x 0| ≤ τ * g 0 ^ 2) (hx : ∀ j, x (j + 1) = (1 - 2 * (c.β j * g j)) * x j + r j)
    (hr : ∀ j, |r j| ≤ S * bbs_u J g j) (j : ℕ) : |x j| ≤ bbs_Cx cc N * (τ + S) * bbs_w g j := by
  refine (bbs_lin_g h hS h0 hx hr j).trans (mul_le_mul_of_nonneg_right ?_ (bbs_w_pos h j).le)
  have c0 := h.A1.c0
  have : 0 ≤ (1 / cc + N + 2) * τ := by positivity
  rw [bbs_Cx]; nlinarith

theorem bbs_tau (h : bbs_Hyp c J B cc N T g zb mb) {t τ : ℝ} (h0 : |t| ≤ τ * g 0 ^ 2) : 0 ≤ τ := by
  by_contra hh; push Not at hh
  have := mul_neg_of_neg_of_pos hh (pow_pos (bbs_gp h 0) 2)
  linarith [abs_nonneg t]

/-- **The linearised flow**: `x` forwards from `x_0`, `y` and `m` backwards from `0`. If the sources are at most
`S χ_j g_j³`, then `|x_j| ≤ C₀ (τ + S) w_j` and `|y_j|, |m_j| ≤ C₀ (τ + S) χ_j w_j`, `τ = |x_0| / g_0²`. -/
theorem bbs_lin (h : bbs_Hyp c J B cc N T g zb mb) {x y m : ℕ → ℝ} {r : ℕ → ℝ × ℝ × ℝ} {S τ : ℝ} (hS : 0 ≤ S)
    (h0 : |x 0| ≤ τ * g 0 ^ 2) (hf : bbs_LinFlow c g zb mb x y m r) (hr : ∀ j, ‖r j‖ ≤ S * bbs_u J g j) (j : ℕ) :
    |x j| ≤ bbs_C0 c.Λ c.γ B cc N T * (τ + S) * bbs_w g j ∧
    |y j| ≤ bbs_C0 c.Λ c.γ B cc N T * (τ + S) * (flow_chi J j * bbs_w g j) ∧
    |m j| ≤ bbs_C0 c.Λ c.γ B cc N T * (τ + S) * (flow_chi J j * bbs_w g j) := by
  obtain ⟨Z0, A0, X1, Y0⟩ := bbs_const_pos h
  have T0 := h.T0
  have t0 := bbs_tau h h0
  obtain ⟨r1, r2, r3⟩ := bbs_comp_le hr
  have ts : 0 ≤ τ + S := by linarith
  have X0 : 0 ≤ bbs_Cx cc N := by linarith
  have X := bbs_lin_x h hS t0 h0 hf.hx r1
  have Y : ∀ j, |y j| ≤ bbs_Cy cc N T * (τ + S) * (flow_chi J j * bbs_w g j) := by
    intro j
    refine (bbs_lin_z h (by positivity) hf.hy hf.yl
      (bbs_src_z h (by linarith) ts X0 X r2) j).trans (le_of_eq ?_)
    rw [bbs_Cy]; ring
  have M := bbs_lin_m h (by positivity) hf.hm hf.mb (bbs_src_m h (by linarith) ts X0 Y0 X Y r3)
  have T3 : 0 ≤ bbs_A c.Λ c.γ B cc N T * bbs_Cx cc N + T * bbs_Cy cc N T + 1 := by positivity
  have w0 := bbs_w_pos h j
  have cw : 0 ≤ flow_chi J j * bbs_w g j := mul_nonneg (flow_chi_pos J j).le w0.le
  refine ⟨(X j).trans ?_, (Y j).trans ?_, (M j).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [bbs_C0]; linarith) ts) w0.le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [bbs_C0]; linarith) ts) cw
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [bbs_C0]; linarith) ts) cw

/-- Existence of the solution of the linearised flow with given `x_0` and sources. -/
theorem bbs_lin_exists (h : bbs_Hyp c J B cc N T g zb mb) (t : ℝ) {r : ℕ → ℝ × ℝ × ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hr : ∀ j, ‖r j‖ ≤ S * bbs_u J g j) :
    ∃ x y m : ℕ → ℝ, x 0 = t ∧ bbs_LinFlow c g zb mb x y m r := by
  obtain ⟨Z0, A0, X1, Y0⟩ := bbs_const_pos h
  have T0 := h.T0
  have gp := bbs_gp h
  obtain ⟨r1, r2, r3⟩ := bbs_comp_le hr
  have X0 : 0 ≤ bbs_Cx cc N := by linarith
  let x : ℕ → ℝ := fun n => Nat.rec t (fun j v => (1 - 2 * (c.β j * g j)) * v + (r j).1) n
  have hx : ∀ j, x (j + 1) = (1 - 2 * (c.β j * g j)) * x j + (r j).1 := fun j => rfl
  have h0 : |x 0| ≤ (|t| / g 0 ^ 2) * g 0 ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_pos (gp 0) 2).ne']; exact le_rfl
  have t0 := bbs_tau h h0
  have ts : 0 ≤ |t| / g 0 ^ 2 + S := by linarith
  have X := bbs_lin_x h hS t0 h0 hx r1
  have sz := bbs_src_z h (by linarith) ts X0 X r2
  set s : ℕ → ℝ := fun j => -(2 * c.θ j * g j * x j) + (r j).2.1
  have D0 : 0 ≤ (2 * T * bbs_Cx cc N + 1) * (|t| / g 0 ^ 2 + S) := by positivity
  obtain ⟨y1, -, y3, -⟩ := flow_back_z h.A1 h.rc D0 (θ := fun l => -s l / g l ^ 2) (fun l => by
    have p := gp l
    rw [abs_div, abs_neg, abs_of_pos (pow_pos p 2), div_le_iff₀ (pow_pos p 2)]
    refine (sz l).trans ?_
    rw [mul_assoc _ (flow_chi J l)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (flow_chi_pos J l).le) D0
    have := mul_le_mul_of_nonneg_left (flow_mul_log_le p (flow_g_le_one h.rc l)) (sq_nonneg (g l))
    calc _ = g l ^ 2 * (g l * |Real.log (g l)|) := by ring
      _ ≤ _ := by linarith)
  set y : ℕ → ℝ := fun j => ∑' l, -s (l + j) / g (l + j) ^ 2 * g (l + j) ^ 2
  have hy : ∀ j, y (j + 1) = y j + s j := fun j => by
    have := y1 j
    rw [div_mul_cancel₀ _ (pow_pos (gp j) 2).ne'] at this
    rw [show y (j + 1) = y j - -s j from this]; ring
  have Y : ∀ j, |y j| ≤ bbs_Cy cc N T * (|t| / g 0 ^ 2 + S) * (flow_chi J j * bbs_w g j) := by
    intro j
    refine (bbs_lin_z h D0 hy y3 sz j).trans (le_of_eq ?_)
    rw [bbs_Cy]; ring
  have sm := bbs_src_m h (by linarith) ts X0 Y0 X Y r3
  obtain ⟨m1, m2, -⟩ := flow_back_mu (J := J) h.rc one_lt_two (by positivity)
    (lm := fun j => c.Λ * (1 - c.γ * (c.β j * g j))) (bbs_lam h) (fun l => (sm l).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bbs_w_le h l) (flow_chi_pos J l).le) (by positivity)))
  refine ⟨x, y, _, rfl, hx, hy, m1, y3, _, fun j => (m2 j).trans
    (mul_le_of_le_one_right (by positivity) ?_)⟩
  exact (mul_le_of_le_one_left (gp j).le (flow_chi_le_one J j)).trans (flow_g_le_one h.rc j)

end
end Rg
