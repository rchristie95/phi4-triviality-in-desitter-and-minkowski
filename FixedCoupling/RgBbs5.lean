import FixedCoupling.RgBbs4

/-!
# Flow near a non-hyperbolic fixed point, part 5: dependence on `g_0`, uniform constant

Text: `notes/small_coupling_revised.tex`, Appendix `sec:crit`: "Moreover `∂z_0/∂g_0` and `∂μ_0/∂g_0` are bounded".

* `bbs_lin2`: the linearised flow in the weight `g_j²`, without a logarithm, for sources of fourth order;
* `bbs_refine`: two flows with starts `g_0 + t`, `g_0 + t'` differ in `V_j` by at most `C_r |t - t'| g_j²/g_0²` (with `χ_j` for `z, μ`). `C_r` (`bbs_Cr`)
  depends on `Λ, γ, B, c, N, T` only. The bound of `bbs_compare` alone would lose a factor `|log g_0|`.
`bbs_Small2` are further explicit conditions on `g_0`; they hold for small `g_0` (`bbs_small2` in `RgBbs7`).
-/

open Finset Filter Topology

namespace Rg

section
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}

/-! ### The linearised flow in the weight `g_j²` -/

/-- `x_{j+1} = (1 - 2 β_j g_j) x_j + r_j` with sources of fourth order: `x_j = O(g_j²)`, without a logarithm. -/
theorem bbs_lin2_g (h : bbs_Hyp c J B cc N T g zb mb) {x r : ℕ → ℝ} {S τ : ℝ} (hS : 0 ≤ S)
    (h0 : |x 0| ≤ τ * g 0 ^ 2) (hx : ∀ j, x (j + 1) = (1 - 2 * (c.β j * g j)) * x j + r j)
    (hr : ∀ j, |r j| ≤ S * (flow_chi J j * (g j ^ 4 * |Real.log (g j)| ^ 2)))
    (hs : 4 * S * (flow_cs cc N * (g 0 * |Real.log (g 0)| ^ 2)) ≤ τ) (j : ℕ) :
    |x j| ≤ 2 * τ * g j ^ 2 := by
  have gp := bbs_gp h
  have t0 := bbs_tau h h0
  have key : ∀ j, |x j| ≤ (τ + 4 * S * ∑ l ∈ Ico 0 j, flow_chi J l * (g l ^ 2 * |Real.log (g l)| ^ 2)) * g j ^ 2 := by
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
      set A := τ + 4 * S * ∑ l ∈ Ico 0 j, flow_chi J l * (g l ^ 2 * |Real.log (g l)| ^ 2)
      have A0 : 0 ≤ A := by
        have : 0 ≤ ∑ l ∈ Ico 0 j, flow_chi J l * (g l ^ 2 * |Real.log (g l)| ^ 2) :=
          sum_nonneg fun l _ => mul_nonneg (flow_chi_pos J l).le (by positivity)
        positivity
      have c1 : |(1 - 2 * (c.β j * g j)) * x j| ≤ A * g (j + 1) ^ 2 := by
        rw [abs_mul, abs_of_nonneg b0]
        calc _ ≤ (1 - 2 * (c.β j * g j)) * (A * g j ^ 2) := mul_le_mul_of_nonneg_left ih b0
          _ = A * ((1 - 2 * (c.β j * g j)) * g j ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e A0
      have c2 : |r j| ≤ 4 * S * (flow_chi J j * (g j ^ 2 * |Real.log (g j)| ^ 2)) * g (j + 1) ^ 2 := by
        refine (hr j).trans ?_
        have ch := (flow_chi_pos J j).le
        have q : 0 ≤ S * (flow_chi J j * (g j ^ 2 * |Real.log (g j)| ^ 2)) := by positivity
        have := mul_le_mul_of_nonneg_left hh q
        nlinarith
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add c1 c2
        _ = _ := by simp only [A]; ring
  have s := flow_sum_ge2 h.A1 h.rc 0 2 (by convert h.e4 using 2; norm_num) (Nat.zero_le j)
  simp only [zero_add, pow_one] at s
  refine (key j).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have q : (2 / cc + N + 2) * flow_chi J 0 * (g 0 * |Real.log (g 0)| ^ 2) ≤
      flow_cs cc N * (g 0 * |Real.log (g 0)| ^ 2) := by
    have := gp 0
    have cs := flow_cs_pos h.A1
    rw [← flow_cs]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right cs.le (flow_chi_le_one J 0)) (by positivity)
  have := mul_le_mul_of_nonneg_left (s.trans q) (show 0 ≤ 4 * S by positivity)
  linarith

theorem bbs_lin2_z (h : bbs_Hyp c J B cc N T g zb mb) {y r : ℕ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hy : ∀ j, y (j + 1) = y j + r j) (hl : Tendsto y atTop (𝓝 0)) (hr : ∀ j, |r j| ≤ S * bbs_u J g j) (j : ℕ) :
    |y j| ≤ S * flow_cs cc N * (flow_chi J j * g j ^ 2) := by
  have st : ∀ n, j ≤ n → |y j| ≤ |y n| + S * flow_cs cc N * (flow_chi J j * g j ^ 2) := by
    intro n hn
    have e := flow_back_split (z := y) (a := fun l => -r l) (fun j => by rw [hy]; ring) hn
    have s := flow_sum_ge2 h.A1 h.rc 1 0 (by simpa using h.rc.g1) hn
    simp only [pow_zero, mul_one] at s
    have s2 := mul_le_mul_of_nonneg_left s hS
    rw [e]
    have : |∑ l ∈ Ico j n, -r l| ≤ S * ∑ l ∈ Ico j n, flow_chi J l * g l ^ (1 + 2) := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      rw [abs_neg]; exact hr l
    refine (abs_add_le _ _).trans ?_
    rw [flow_cs]
    norm_num at s2 this ⊢
    nlinarith
  have lim : Tendsto (fun n => |y n| + S * flow_cs cc N * (flow_chi J j * g j ^ 2)) atTop
      (𝓝 (|0| + S * flow_cs cc N * (flow_chi J j * g j ^ 2))) := hl.abs.add_const _
  rw [abs_zero, zero_add] at lim
  exact ge_of_tendsto lim (eventually_atTop.2 ⟨j, st⟩)

/-- `m_{j+1} = λ_j m_j + r_j`, `λ_j ≥ 2`, `m` bounded, `|r_j| ≤ W_j`, `W` decreasing. -/
theorem bbs_lin2_m (h : bbs_Hyp c J B cc N T g zb mb) {m r W : ℕ → ℝ} (hW : Antitone W)
    (hm : ∀ j, m (j + 1) = c.Λ * (1 - c.γ * (c.β j * g j)) * m j + r j) (hb : ∃ A, ∀ j, |m j| ≤ A)
    (hr : ∀ j, |r j| ≤ W j) (j : ℕ) : |m j| ≤ W j := by
  by_contra hh
  push Not at hh
  have gr : ∀ n, W j + 2 ^ n * (|m j| - W j) ≤ |m (j + n)| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, hm]
      have a := bbs_lam h (j + n)
      have r1 : |r (j + n)| ≤ W j := (hr _).trans (hW (Nat.le_add_right j n))
      have t := abs_sub_abs_le_abs_sub (c.Λ * (1 - c.γ * (c.β (j + n) * g (j + n))) * m (j + n)) (-r (j + n))
      rw [sub_neg_eq_add, abs_neg, abs_mul,
        abs_of_pos (by linarith : 0 < c.Λ * (1 - c.γ * (c.β (j + n) * g (j + n))))] at t
      have := mul_le_mul_of_nonneg_right a (abs_nonneg (m (j + n)))
      rw [pow_succ]
      linarith
  obtain ⟨A, hA⟩ := hb
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((A - W j) / (|m j| - W j)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [gr n, hA (j + n)]

/-- constant of the derivative in `g_0`; it depends on `Λ, γ, B, c, N, T` only -/
noncomputable def bbs_Cr (Λ γ B cc : ℝ) (N : ℕ) (T : ℝ) : ℝ :=
  2 + (4 * T + 1) * flow_cs cc N + (2 * bbs_A Λ γ B cc N T + T * ((4 * T + 1) * flow_cs cc N) + 1)

theorem bbs_lin2 (h : bbs_Hyp c J B cc N T g zb mb) {x y m : ℕ → ℝ} {r : ℕ → ℝ × ℝ × ℝ} {S τ : ℝ} (hS : 0 ≤ S)
    (h0 : |x 0| ≤ τ * g 0 ^ 2) (hf : bbs_LinFlow c g zb mb x y m r)
    (hr : ∀ j, ‖r j‖ ≤ S * (flow_chi J j * (g j ^ 4 * |Real.log (g j)| ^ 2)))
    (hs : (4 * flow_cs cc N + 1) * (S * (g 0 * |Real.log (g 0)| ^ 2)) ≤ τ) (j : ℕ) :
    |x j| ≤ bbs_Cr c.Λ c.γ B cc N T * τ * g j ^ 2 ∧
    |y j| ≤ bbs_Cr c.Λ c.γ B cc N T * τ * (flow_chi J j * g j ^ 2) ∧
    |m j| ≤ bbs_Cr c.Λ c.γ B cc N T * τ * (flow_chi J j * g j ^ 2) := by
  obtain ⟨Z0, A0, X1, Y0⟩ := bbs_const_pos h
  have T0 := h.T0
  have t0 := bbs_tau h h0
  have cs := flow_cs_pos h.A1
  have gp := bbs_gp h
  set ε := g 0 * |Real.log (g 0)| ^ 2 with hε
  have ε0 : 0 ≤ ε := by have := gp 0; positivity
  have Se : S * ε ≤ τ := by
    have : 0 ≤ 4 * flow_cs cc N * (S * ε) := by positivity
    linarith
  have X := bbs_lin2_g h hS h0 hf.hx (fun j => (norm_fst_le (r j)).trans (hr j)) (by
    have : 0 ≤ S * ε := by positivity
    linarith)
  have ch := flow_chi_pos J
  have r' : ∀ j, ‖r j‖ ≤ τ * bbs_u J g j := by
    intro j
    refine (hr j).trans ?_
    have a1 := bbs_glog h 2 le_rfl j
    have cj := ch j
    have gj := gp j
    calc _ = S * flow_chi J j * g j ^ 3 * (g j * |Real.log (g j)| ^ 2) := by ring
      _ ≤ S * flow_chi J j * g j ^ 3 * ε := by gcongr
      _ = (S * ε) * bbs_u J g j := by rw [bbs_u]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right Se (bbs_u_pos h j).le
  obtain ⟨r1, r2, r3⟩ := bbs_comp_le r'
  have Y : ∀ j, |y j| ≤ (4 * T + 1) * flow_cs cc N * τ * (flow_chi J j * g j ^ 2) := by
    intro j
    have := bbs_lin2_z h (S := (4 * T + 1) * τ) (by positivity) hf.hy hf.yl (fun j => by
      have gj := gp j
      have cj := ch j
      calc _ ≤ |2 * c.θ j * g j * x j| + |(r j).2.1| := (abs_add_le _ _).trans (by rw [abs_neg])
        _ ≤ 2 * (T * flow_chi J j) * g j * (2 * τ * g j ^ 2) + τ * bbs_u J g j := by
          refine add_le_add ?_ (r2 j)
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos gj, abs_two]
          have := h.hθ j
          have := X j
          gcongr
        _ = _ := by rw [bbs_u]; ring) j
    exact this.trans (le_of_eq (by ring))
  have g2 : ∀ j, g (j + 1) ^ 2 ≤ g j ^ 2 := fun j =>
    pow_le_pow_left₀ (gp _).le (flow_g_anti h.rc (Nat.le_succ j)) 2
  set A1 := bbs_A c.Λ c.γ B cc N T with hA1
  set P := 2 * A1 + T * ((4 * T + 1) * flow_cs cc N) + 1 with hP
  have P0 : 0 ≤ P * τ := by positivity
  have Mm := bbs_lin2_m h (W := fun j => P * τ * (flow_chi J j * g j ^ 2))
    (antitone_nat_of_succ_le fun j => mul_le_mul_of_nonneg_left
      (mul_le_mul (flow_chi_anti J (Nat.le_succ j)) (g2 j) (sq_nonneg _) (ch j).le) P0) hf.hm hf.mb (fun j => by
      have gj := gp j
      have g1 := flow_g_le_one h.rc j
      have cj := ch j
      have cj1 := flow_chi_le_one J j
      have d1 : |(-(c.Λ * c.γ * c.β j * mb j) + c.η j - 2 * c.ξ j * g j - c.π j * zb j) * x j|
          ≤ A1 * flow_chi J j * (2 * τ * g j ^ 2) := by
        rw [abs_mul]; exact mul_le_mul (bbs_co h j) (X j) (abs_nonneg _) (by positivity)
      have d2 : |c.π j * g j * y j| ≤ T * flow_chi J j * 1 * ((4 * T + 1) * flow_cs cc N * τ * g j ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos gj]
        refine mul_le_mul (mul_le_mul (h.hπ j) g1 gj.le (by positivity)) ((Y j).trans ?_) (abs_nonneg _)
          (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) cj1) (by positivity)
      have d3 : |(r j).2.2| ≤ τ * (flow_chi J j * g j ^ 2) :=
        (r3 j).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one gj.le g1 (by norm_num)) cj.le) t0)
      calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
        _ ≤ _ := add_le_add (add_le_add d1 d2) d3
        _ = _ := by rw [hP]; ring) j
  have e1 : 0 ≤ (4 * T + 1) * flow_cs cc N := by positivity
  have P1 : 0 ≤ P := by positivity
  have eC : bbs_Cr c.Λ c.γ B cc N T = 2 + (4 * T + 1) * flow_cs cc N + P := rfl
  have c2 : 0 ≤ flow_chi J j * g j ^ 2 := mul_nonneg (ch j).le (sq_nonneg _)
  rw [eC]
  refine ⟨(X j).trans ?_, (Y j).trans ?_, Mm.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) t0) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) t0) c2
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) t0) c2

theorem bbs_lin2_K (h : bbs_Hyp c J B cc N T g zb mb) {k : ℕ → ℝ} {F : ℝ} (hF : 0 ≤ F) (hκ : 0 ≤ κ)
    (h1 : θ < 1) (hs' : 4 * B * g 0 < 1) (hs : 2 * κ ≤ θ * (1 - 4 * B * g 0)) (k0 : k 0 ≤ 0)
    (hk : ∀ j, k (j + 1) ≤ κ * k j + F * (flow_chi J (j + 1) * (g (j + 1) ^ 4 * |Real.log (g (j + 1))|))) (j : ℕ) :
    k j ≤ F / (1 - θ) * (flow_chi J j * (g j ^ 4 * |Real.log (g j)|)) := by
  have q : 0 < 1 - θ := by linarith
  have gp := bbs_gp h
  have ch := flow_chi_pos J
  have pos : ∀ j, 0 ≤ flow_chi J j * (g j ^ 4 * |Real.log (g j)|) := fun j => by
    have := ch j; positivity
  have C0 : 0 ≤ F / (1 - θ) := by positivity
  induction j with
  | zero => exact k0.trans (mul_nonneg C0 (pos 0))
  | succ j ih =>
    have t0 : 0 < 1 - 4 * B * g 0 := by linarith
    have p0 := gp j
    have p1 := gp (j + 1)
    have c1 := ch (j + 1)
    have h1' := flow_bg h.rc j
    have h2 := mul_le_mul_of_nonneg_left (flow_g_pos_le h.rc j).2 h.rc.B0.le
    have q1 : (1 - 4 * B * g 0) * g j ^ 4 ≤ g (j + 1) ^ 4 := by
      have h4 := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1 - B * g j) p0.le) (flow_g_ratio h.rc j) 4
      have h5 : 1 - 4 * B * g 0 ≤ (1 - B * g j) ^ 4 := by
        have := one_add_mul_le_pow (a := -(B * g j)) (by linarith) 4
        have e : 1 + -(B * g j) = 1 - B * g j := by ring
        rw [e] at this; push_cast at this; linarith
      calc _ ≤ (1 - B * g j) ^ 4 * g j ^ 4 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = ((1 - B * g j) * g j) ^ 4 := by ring
        _ ≤ _ := h4
    have q2 : |Real.log (g j)| ≤ |Real.log (g (j + 1))| := by
      rw [abs_of_nonpos (Real.log_nonpos p0.le (flow_g_le_one h.rc j)),
        abs_of_nonpos (Real.log_nonpos p1.le (flow_g_le_one h.rc _))]
      linarith [Real.log_le_log p1 (flow_g_anti h.rc (Nat.le_succ j))]
    set Y := flow_chi J (j + 1) * (g (j + 1) ^ 4 * |Real.log (g (j + 1))|) with hY
    have q3 : (1 - 4 * B * g 0) * (flow_chi J j * (g j ^ 4 * |Real.log (g j)|)) ≤ 2 * Y := by
      calc _ = flow_chi J j * (((1 - 4 * B * g 0) * g j ^ 4) * |Real.log (g j)|) := by ring
        _ ≤ (2 * flow_chi J (j + 1)) * (g (j + 1) ^ 4 * |Real.log (g (j + 1))|) :=
          mul_le_mul (flow_chi_succ J j) (mul_le_mul q1 q2 (abs_nonneg _) (by positivity)) (by positivity)
            (by positivity)
        _ = _ := by rw [hY]; ring
    have q4 : κ * (flow_chi J j * (g j ^ 4 * |Real.log (g j)|)) ≤ θ * Y := by
      refine le_of_mul_le_mul_left ?_ t0
      calc _ = κ * ((1 - 4 * B * g 0) * (flow_chi J j * (g j ^ 4 * |Real.log (g j)|))) := by ring
        _ ≤ κ * (2 * Y) := mul_le_mul_of_nonneg_left q3 hκ
        _ = 2 * κ * Y := by ring
        _ ≤ θ * (1 - 4 * B * g 0) * Y := mul_le_mul_of_nonneg_right hs (pos (j + 1))
        _ = _ := by ring
    calc _ ≤ κ * (F / (1 - θ) * (flow_chi J j * (g j ^ 4 * |Real.log (g j)|))) + F * Y :=
          (hk j).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hκ) _)
      _ = F / (1 - θ) * (κ * (flow_chi J j * (g j ^ 4 * |Real.log (g j)|))) + F * Y := by ring
      _ ≤ F / (1 - θ) * (θ * Y) + F * Y := add_le_add_left (mul_le_mul_of_nonneg_left q4 C0) _
      _ = _ := by field_simp; ring

end

/-- Further conditions of smallness, for the dependence on `g_0`. -/
structure bbs_Small2 (C0 C3 B cs a H κ M θ g0 : ℝ) : Prop where
  l1 : 4 * B * g0 < 1
  l2 : 2 * κ ≤ θ * (1 - 4 * B * g0)
  l3 : (4 * cs + 1) * ((1 / a + C0 / H) / (1 - θ) * (4 * M ^ 2 * H / (1 - θ) + M * H + C3 * H ^ 2)
    * (g0 * |Real.log g0| ^ 2)) ≤ 1

section
variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
variable {c : bbs_Coef} {J : ℕ∞} {B cc : ℝ} {N : ℕ} {T : ℝ} {g zb mb : ℕ → ℝ} {a H R κ M τ θ b : ℝ}
  {ψ : ∀ j, E j × ℝ × ℝ × ℝ → E (j + 1)} {ρ : ∀ j, E j × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **Lipschitz dependence on `g_0` with a constant that does not depend on `g_0`**: the difference of two flows with starts
`g_0 + t`, `g_0 + t'` is `O(|t - t'| g_j²/g_0²)`. For `j = 0` this is `|δz_0|, |δμ_0| ≤ C |t - t'|`. -/
theorem bbs_refine (h : bbs_Hyp c J B cc N T g zb mb)
    (s : bbs_Small (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B a H R κ M τ θ b (g 0))
    (s' : bbs_Small2 (bbs_C0 c.Λ c.γ B cc N T) (bbs_C3 c.Λ c.γ B T) B (flow_cs cc N) a H κ M θ (g 0))
    (hl : bbs_Lip J g zb mb a H R κ M ψ ρ) {p q : bbs_St E} {t t' τ' : ℝ}
    (hp : bbs_N J g a H 1 p (bbs_o E g zb mb)) (hq : bbs_N J g a H 1 q (bbs_o E g zb mb))
    (r : bbs_Rel c g zb mb ψ ρ t p p) (r' : bbs_Rel c g zb mb ψ ρ t' q q) (ht : |t - t'| ≤ τ' * g 0 ^ 2) (j : ℕ) :
    |(p.2 j).1 - (q.2 j).1| ≤ bbs_Cr c.Λ c.γ B cc N T * τ' * g j ^ 2 ∧
    |(p.2 j).2.1 - (q.2 j).2.1| ≤ bbs_Cr c.Λ c.γ B cc N T * τ' * (flow_chi J j * g j ^ 2) ∧
    |(p.2 j).2.2 - (q.2 j).2.2| ≤ bbs_Cr c.Λ c.γ B cc N T * τ' * (flow_chi J j * g j ^ 2) := by
  have C0 := bbs_C0_pos h
  have C3 := bbs_C3_pos h
  have a0 := s.a0
  have H0 := s.H0
  have M0 := s.M0
  have t0 := bbs_tau h ht
  have q0 : 0 < 1 - θ := by linarith [s.θ1]
  have gp := bbs_gp h
  have ch := flow_chi_pos J
  set D := (1 / a + bbs_C0 c.Λ c.γ B cc N T / H) * τ' / (1 - θ) with hD
  have D0 : 0 ≤ D := by positivity
  have cmp := bbs_compare h s hl hp hq r r' ht
  have dv := cmp.norm_v (bbs_pos h a0.le H0.le) D0
  have vp := bbs_dom_v h a0.le H0.le hp
  have vq := bbs_dom_v h a0.le H0.le hq
  have hp' := bbs_mem_dom.1 hp
  have hq' := bbs_mem_dom.1 hq
  have F0 : 0 ≤ 4 * M * H * D := by positivity
  have kb := bbs_lin2_K h (k := fun j => ‖p.1 j - q.1 j‖) F0 s.κ0 s.θ1 s'.l1 s'.l2 (by simp [r.k0, r'.k0])
    (fun j => by
      have k1 := hl.psiL j _ (hp' j) _ (hq' j)
      rw [← r.ks, ← r'.ks] at k1
      refine k1.trans (add_le_add le_rfl ?_)
      have cj := ch (j + 1)
      have := (dv j).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bbs_w_half h j) H0.le) D0)
      calc _ ≤ M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * (D * (H * (4 * bbs_w g (j + 1)))) := by gcongr
        _ = _ := by rw [bbs_w]; ring)
  set G := 4 * M ^ 2 * H / (1 - θ) + M * H + bbs_C3 c.Λ c.γ B T * H ^ 2 with hG
  have G0 : 0 ≤ G := by positivity
  have hr : ∀ j, ‖bbs_r c g zb mb ρ p j - bbs_r c g zb mb ρ q j‖ ≤
      D * G * (flow_chi J j * (g j ^ 4 * |Real.log (g j)| ^ 2)) := by
    intro j
    have q1 := bbs_Q_lip h j (vp j) (vq j)
    have q2 := hl.rhoL j _ (hp' j) _ (hq' j)
    rw [sub_sub_sub_cancel_right] at q1
    simp only at q2
    have cj := ch j
    have gj := gp j
    have lg := bbs_lg h j
    have ll : |Real.log (g j)| ≤ |Real.log (g j)| ^ 2 := by nlinarith
    set X := flow_chi J j * (g j ^ 4 * |Real.log (g j)| ^ 2) with hX
    have X1 : flow_chi J j * (g j ^ 4 * |Real.log (g j)|) ≤ X := by rw [hX]; gcongr
    have e1 : M * ‖p.1 j - q.1 j‖ ≤ 4 * M ^ 2 * H / (1 - θ) * D * X := by
      calc _ ≤ M * (4 * M * H * D / (1 - θ) * X) :=
            mul_le_mul_of_nonneg_left ((kb j).trans (mul_le_mul_of_nonneg_left X1 (by positivity))) M0
        _ = _ := by ring
    have e2 : M * (flow_chi J (j + 1) * g (j + 1) ^ 2) * ‖p.2 j - q.2 j‖ ≤ M * H * D * X := by
      have f1 := flow_chi_anti J (Nat.le_succ j)
      have f2 := pow_le_pow_left₀ (gp (j + 1)).le (flow_g_anti h.rc (Nat.le_succ j)) 2
      have dj := dv j
      calc _ ≤ M * (flow_chi J j * g j ^ 2) * (D * (H * bbs_w g j)) := by gcongr
        _ = M * H * D * (flow_chi J j * (g j ^ 4 * |Real.log (g j)|)) := by rw [bbs_w]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left X1 (by positivity)
    have e3 : bbs_C3 c.Λ c.γ B T * flow_chi J j * (H * bbs_w g j) * ‖p.2 j - q.2 j‖ ≤
        bbs_C3 c.Λ c.γ B T * H ^ 2 * D * X := by
      have := bbs_w_pos h j
      calc _ ≤ bbs_C3 c.Λ c.γ B T * flow_chi J j * (H * bbs_w g j) * (D * (H * bbs_w g j)) :=
            mul_le_mul_of_nonneg_left (dv j) (by positivity)
        _ = _ := by rw [hX, bbs_w]; ring
    simp only [bbs_r]
    rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ _ := add_le_add q1 q2
      _ ≤ bbs_C3 c.Λ c.γ B T * H ^ 2 * D * X + (4 * M ^ 2 * H / (1 - θ) * D * X + M * H * D * X) := by linarith
      _ = _ := by rw [hG]; ring
  have := bbs_lin2 h (S := D * G) (τ := τ') (by positivity)
    (by rw [r.v0, r'.v0, show g 0 + t - g 0 - (g 0 + t' - g 0) = t - t' by ring]; exact ht)
    (r.lin.sub r'.lin) hr (by
      have := mul_le_mul_of_nonneg_left s'.l3 t0
      calc _ = _ := by rw [hD, hG]; ring
        _ ≤ _ := this
        _ = _ := mul_one _) j
  simpa only [sub_sub_sub_cancel_right] using this

end
end Rg
