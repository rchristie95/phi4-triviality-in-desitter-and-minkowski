import FixedCoupling.RgPoly

/-!
# The second-order flow and its change of variables

Text: `notes/small_coupling_revised.tex`, Section 1.2 (displayed formulas for `g_+`, `z_+`, `nu_+`) and
Appendix `sec:crit`, paragraphs "The quadratic flow" and "(A2) and the third-order error".

`V = (g, z, μ)`, `μ = L^(2j) ν`. The numbers of one step are collected in `flow_Coef`:
`lam = L²`, `a = w̄_j^(1)`, `a' = w̄_{j+1}^(1)`, `b = ½ w̄_j^(**)`, `b' = ½ w̄_{j+1}^(**)`, and
`β, γ, θ, η, ξ, π` as in the triangular map `flow_tri`. `flow_pt` is the explicit second-order map,
`flow_T` the change of variables with the sign MINUS in front of `½ μ² w̄^(**)`,
`flow_Tplus` the one with the printed sign PLUS. `flow_pt_display` and `flow_T_display` say that these are
the displayed formulas of the text in the unscaled variable `ν`.

Proved:
* `flow_rem_g/z/mu`: exact identities (in every commutative ring) for `T_{j+1} ∘ V_pt - φ̄ ∘ T_j`;
* `flow_rem_poly`: as polynomials in `(g,z,μ)` all monomials of this remainder have degree at least 3;
* `flow_rem_vanish`: it is zero if `β, θ, η, ξ, π`, `lam a' - a` (`= L^(-2j) ∑ Γ`) and `lam² b' - b`
  (`= ½ L^(-4j) ∑ x₁² Γ`) are zero;
* `flow_rem_deriv`: if these seven numbers are at most `A d` and the others at most `A`, then for `‖V‖ ≤ 1` the
  `m`-th Fréchet derivative of the remainder is at most `C(A,m) d ‖V‖^(3-m)`; `flow_rem_bound` is `m = 0`;
* `flow_plus_second_order`, `flow_plus_iff`, `flow_plus_witness`: with the sign PLUS the error in `z` has the
  second-order part `2 (M² b' - μ² b)`, `M = lam μ + η g`, and no bound `C ‖V‖³` holds
  unless `lam² b' = b` and `b' η = 0`.

Differences from the text: `γ` is any number (`1/3` there). The remainder is written in the old variables,
`T_{j+1} ∘ V_pt - φ̄ ∘ T_j`; the form `T_{j+1} ∘ V_pt ∘ T_j⁻¹ - φ̄` of the text is in `RgFlow2`.
That the explicit formulas are the second-order part of the renormalisation-group map is not touched here: they are
the starting point. So are the bounds of the coefficients by `d`.
-/

open Finset

namespace Rg

/-- The numbers of one step of the second-order flow. `b, b'` contain the factor `½`. -/
structure flow_Coef (R : Type*) where
  (lam a a' b b' β γ θ η ξ π : R)

section Alg
variable {R : Type*} [CommRing R] (c : flow_Coef R) (g z m : R)

/-- the new mass to first order -/
def flow_M : R := c.lam * m + c.η * g
/-- `δ[ν w^(1)]` -/
def flow_dq : R := flow_M c g m * c.a' - m * c.a
/-- explicit second-order map, coefficient `g` -/
def flow_ptg : R := g - c.β * g ^ 2 - 4 * g * flow_dq c g m
/-- explicit second-order map, coefficient `z` -/
def flow_ptz : R := z - c.θ * g ^ 2 + (flow_M c g m ^ 2 * c.b' - m ^ 2 * c.b) - 2 * z * flow_dq c g m
/-- explicit second-order map, coefficient `μ` -/
def flow_ptm : R := c.lam * m + c.η * (g + 4 * g * m * c.a) - c.γ * c.β * c.lam * g * m - c.ξ * g ^ 2
  - c.π * g * z - (flow_M c g m ^ 2 * c.a' - c.lam * m ^ 2 * c.a)

/-- change of variables, `g + 4 g μ w̄^(1)` -/
def flow_Tg (a g m : R) : R := g + 4 * g * m * a
/-- change of variables, `z + 2 z μ w̄^(1) - ½ μ² w̄^(**)`, `b = ½ w̄^(**)` -/
def flow_Tz (a b z m : R) : R := z + 2 * z * m * a - m ^ 2 * b
/-- change of variables, `μ + μ² w̄^(1)` -/
def flow_Tm (a m : R) : R := m + m ^ 2 * a

/-- triangular map, `g` -/
def flow_trig : R := g - c.β * g ^ 2
/-- triangular map, `z` -/
def flow_triz : R := z - c.θ * g ^ 2
/-- triangular map, `μ` -/
def flow_trim : R := c.lam * m * (1 - c.γ * c.β * g) + c.η * g - c.ξ * g ^ 2 - c.π * g * z

/-- error in `g`: `T_{j+1} ∘ V_pt - φ̄ ∘ T_j` -/
def flow_Rg : R := flow_Tg c.a' (flow_ptg c g m) (flow_ptm c g z m) - flow_trig c (flow_Tg c.a g m)
/-- error in `z` -/
def flow_Rz : R := flow_Tz c.a' c.b' (flow_ptz c g z m) (flow_ptm c g z m)
  - flow_triz c (flow_Tg c.a g m) (flow_Tz c.a c.b z m)
/-- error in `μ` -/
def flow_Rm : R := flow_Tm c.a' (flow_ptm c g z m)
  - flow_trim c (flow_Tg c.a g m) (flow_Tz c.a c.b z m) (flow_Tm c.a m)

/-- second-order part of the new mass, with every term containing a small coefficient -/
def flow_r : R := 4 * (c.η * g * m * c.a) - c.γ * c.β * c.lam * (g * m) - c.ξ * (g * g) - c.π * (g * z)
  - (c.lam * (c.lam * c.a' - c.a) * (m * m) + c.η * (2 * c.lam * (m * g) + c.η * (g * g)) * c.a')
/-- `δ[ν w^(1)]`, with every term containing a small coefficient -/
def flow_q : R := (c.lam * c.a' - c.a) * m + c.η * g * c.a'
/-- `δ[ν² w^(**)]/2`, with every term containing a small coefficient -/
def flow_s : R := (c.lam ^ 2 * c.b' - c.b) * (m * m) + c.η * (2 * c.lam * (m * g) + c.η * (g * g)) * c.b'

theorem flow_ptm_eq : flow_ptm c g z m = flow_M c g m + flow_r c g z m := by
  simp only [flow_ptm, flow_r, flow_M]; ring

theorem flow_dq_eq : flow_dq c g m = flow_q c g m := by simp only [flow_dq, flow_q, flow_M]; ring

/-- Exact third-order error in `g`. -/
theorem flow_rem_g : flow_Rg c g z m =
    c.β * (g * g * (8 * (m * c.a) + 16 * (m * m * (c.a * c.a))))
    + 4 * c.a' * ((-(c.β * (g * g)) - 4 * (g * flow_q c g m)) * (flow_M c g m + flow_r c g z m)
      + g * flow_r c g z m) := by
  simp only [flow_Rg, flow_Tg, flow_trig, flow_ptm, flow_ptg, flow_r, flow_M, flow_q, flow_dq]; ring

/-- Exact third-order error in `z` (sign MINUS). -/
theorem flow_rem_z : flow_Rz c g z m =
    c.θ * (g * g * (8 * (m * c.a) + 16 * (m * m * (c.a * c.a))))
    + 2 * c.a' * ((-(c.θ * (g * g)) + flow_s c g m - 2 * (z * flow_q c g m))
        * (flow_M c g m + flow_r c g z m) + z * flow_r c g z m)
    - c.b' * (flow_r c g z m * (2 * flow_M c g m + flow_r c g z m)) := by
  simp only [flow_Rz, flow_Tg, flow_Tz, flow_triz, flow_ptm, flow_ptz, flow_r, flow_M, flow_q, flow_dq,
    flow_s]; ring

/-- Exact third-order error in `μ`. -/
theorem flow_rem_mu : flow_Rm c g z m =
    c.a' * (flow_r c g z m * (2 * flow_M c g m + flow_r c g z m))
    + c.γ * c.β * c.lam * (m * g * (5 * (m * c.a) + 4 * (m * m * (c.a * c.a))))
    + c.ξ * (g * g * (8 * (m * c.a) + 16 * (m * m * (c.a * c.a))))
    + c.π * (g * (4 * (m * c.a) * z + (1 + 4 * (m * c.a)) * (2 * (z * (m * c.a)) - m * m * c.b))) := by
  simp only [flow_Rm, flow_Tg, flow_Tz, flow_Tm, flow_trim, flow_ptm, flow_r, flow_M]; ring

/-- The error vanishes with the small coefficients. -/
theorem flow_rem_vanish (h1 : c.β = 0) (h2 : c.θ = 0) (h3 : c.η = 0) (h4 : c.ξ = 0) (h5 : c.π = 0)
    (h6 : c.lam * c.a' - c.a = 0) (h7 : c.lam ^ 2 * c.b' - c.b = 0) :
    flow_Rg c g z m = 0 ∧ flow_Rz c g z m = 0 ∧ flow_Rm c g z m = 0 := by
  have hr : flow_r c g z m = 0 := by simp [flow_r, h1, h3, h4, h5, h6]
  have hq : flow_q c g m = 0 := by simp [flow_q, h3, h6]
  have hs : flow_s c g m = 0 := by simp [flow_s, h3, h7]
  refine ⟨?_, ?_, ?_⟩
  · rw [flow_rem_g, hr, hq, h1]; ring
  · rw [flow_rem_z, hr, hq, hs, h2]; ring
  · rw [flow_rem_mu, hr, h1, h4, h5]; ring

/-- The change of variables with the sign printed in the source, `z + 2 z μ w̄^(1) + ½ μ² w̄^(**)`. -/
def flow_Tplus (a b z m : R) : R := z + 2 * z * m * a + m ^ 2 * b

/-- error in `z` with the printed sign -/
def flow_Rzplus : R := flow_Tplus c.a' c.b' (flow_ptz c g z m) (flow_ptm c g z m)
  - flow_triz c (flow_Tg c.a g m) (flow_Tplus c.a c.b z m)

/-- With the sign PLUS the error is the one of the sign MINUS, which is of third order, plus
`2 (μ_+² b' - μ² b)`. -/
theorem flow_plus_eq : flow_Rzplus c g z m = flow_Rz c g z m
    + 2 * (flow_M c g m ^ 2 * c.b' - m ^ 2 * c.b)
    + 2 * c.b' * (flow_r c g z m * (2 * flow_M c g m + flow_r c g z m)) := by
  rw [flow_Rzplus, flow_Rz, flow_ptm_eq]; simp only [flow_Tplus, flow_Tz, flow_triz]; ring

end Alg

/-! ### The displayed formulas -/

/-- The scaled numbers made from the unscaled ones of Section 1.2: `ell = L^j`, `w1, w1'` for `w^(1)` at the scales
`j, j+1`, `ww, ww'` for `w^(**)`, `η', ξ', π'` as there. -/
noncomputable def flow_coefOf (L ell w1 w1' ww ww' β θ η' ξ' π' : ℝ) : flow_Coef ℝ where
  lam := L ^ 2
  a := w1 / ell ^ 2
  a' := w1' / (L * ell) ^ 2
  b := (ww / ell ^ 4) / 2
  b' := (ww' / (L * ell) ^ 4) / 2
  β := β
  γ := 1 / 3
  θ := θ
  η := (L * ell) ^ 2 * η'
  ξ := (L * ell) ^ 2 * ξ'
  π := (L * ell) ^ 2 * π'

/-- `flow_pt` with `μ = L^(2j) ν` is the second-order flow as displayed in Section 1.2
(`-θ` stands for `3 δ[(w³)^(**)]`, `n = ν + η' g` is the new mass inside `δ[·]`). -/
theorem flow_pt_display (L ell w1 w1' ww ww' β θ η' ξ' π' g z ν : ℝ) (hL : L ≠ 0) (hl : ell ≠ 0) :
    let c := flow_coefOf L ell w1 w1' ww ww' β θ η' ξ' π'
    let n := ν + η' * g
    flow_ptg c g (ell ^ 2 * ν) = g - β * g ^ 2 - 4 * g * (n * w1' - ν * w1) ∧
    flow_ptz c g z (ell ^ 2 * ν) = z - θ * g ^ 2 + 1 / 2 * (n ^ 2 * ww' - ν ^ 2 * ww)
      - 2 * z * (n * w1' - ν * w1) ∧
    flow_ptm c g z (ell ^ 2 * ν) = (L * ell) ^ 2 * (ν + η' * (g + 4 * g * ν * w1) - 1 / 3 * β * g * ν
      - ξ' * g ^ 2 - π' * g * z - (n ^ 2 * w1' - ν ^ 2 * w1)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [flow_ptg, flow_ptz, flow_ptm, flow_dq, flow_M, flow_coefOf]
    field_simp
    try ring1

/-- The change of variables as displayed in Appendix `sec:crit`. -/
theorem flow_T_display (wb wbb g z μ : ℝ) :
    flow_Tg wb g μ = g + 4 * g * μ * wb ∧
    flow_Tz wb (wbb / 2) z μ = z + 2 * z * μ * wb - 1 / 2 * μ ^ 2 * wbb ∧
    flow_Tm wb μ = μ + μ ^ 2 * wb := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [flow_Tz]; ring

/-- The triangular map as displayed in Appendix `sec:crit`. -/
theorem flow_tri_display (c : flow_Coef ℝ) (g z μ : ℝ) :
    flow_trig c g = g - c.β * g ^ 2 ∧ flow_triz c g z = z - c.θ * g ^ 2 ∧
    flow_trim c g z μ = c.lam * μ * (1 - c.γ * c.β * g) + c.η * g - c.ξ * g ^ 2 - c.π * g * z :=
  ⟨rfl, rfl, rfl⟩

/-! ### Every monomial has degree at least three -/

/-- The coefficients as constant polynomials. -/
noncomputable def flow_Coef.toPoly (c : flow_Coef ℝ) : flow_Coef (MvPolynomial (Fin 3) ℝ) where
  lam := .C c.lam
  a := .C c.a
  a' := .C c.a'
  b := .C c.b
  b' := .C c.b'
  β := .C c.β
  γ := .C c.γ
  θ := .C c.θ
  η := .C c.η
  ξ := .C c.ξ
  π := .C c.π

section Ideal
variable {R : Type*} [CommRing R] (c : flow_Coef R) (J : Ideal R) {g z m : R}

theorem flow_M_mem (hg : g ∈ J) (hm : m ∈ J) : flow_M c g m ∈ J :=
  J.add_mem (J.mul_mem_left _ hm) (J.mul_mem_left _ hg)

theorem flow_q_mem (hg : g ∈ J) (hm : m ∈ J) : flow_q c g m ∈ J :=
  J.add_mem (J.mul_mem_left _ hm) (J.mul_mem_right _ (J.mul_mem_left _ hg))

theorem flow_mul2 {x y : R} (hx : x ∈ J) (hy : y ∈ J) : x * y ∈ J ^ 2 := by
  rw [pow_two]; exact Ideal.mul_mem_mul hx hy

theorem flow_mul3 {x y : R} (hx : x ∈ J ^ 2) (hy : y ∈ J) : x * y ∈ J ^ 3 := by
  rw [pow_succ]; exact Ideal.mul_mem_mul hx hy

theorem flow_quad_mem (hg : g ∈ J) (hm : m ∈ J) :
    2 * c.lam * (m * g) + c.η * (g * g) ∈ J ^ 2 :=
  (J ^ 2).add_mem ((J ^ 2).mul_mem_left _ (flow_mul2 J hm hg))
    ((J ^ 2).mul_mem_left _ (flow_mul2 J hg hg))

theorem flow_r_mem (hg : g ∈ J) (hz : z ∈ J) (hm : m ∈ J) : flow_r c g z m ∈ J ^ 2 := by
  have h1 : 4 * (c.η * g * m * c.a) ∈ J ^ 2 := by
    have := (J ^ 2).mul_mem_left (4 * c.η * c.a) (flow_mul2 J hg hm)
    convert this using 1; ring
  refine (J ^ 2).sub_mem ((J ^ 2).sub_mem ((J ^ 2).sub_mem ((J ^ 2).sub_mem h1 ?_) ?_) ?_)
    ((J ^ 2).add_mem ?_ ?_)
  · exact (J ^ 2).mul_mem_left _ (flow_mul2 J hg hm)
  · exact (J ^ 2).mul_mem_left _ (flow_mul2 J hg hg)
  · exact (J ^ 2).mul_mem_left _ (flow_mul2 J hg hz)
  · exact (J ^ 2).mul_mem_left _ (flow_mul2 J hm hm)
  · exact (J ^ 2).mul_mem_right _ ((J ^ 2).mul_mem_left _ (flow_quad_mem c J hg hm))

theorem flow_s_mem (hg : g ∈ J) (hm : m ∈ J) : flow_s c g m ∈ J ^ 2 :=
  (J ^ 2).add_mem ((J ^ 2).mul_mem_left _ (flow_mul2 J hm hm))
    ((J ^ 2).mul_mem_right _ ((J ^ 2).mul_mem_left _ (flow_quad_mem c J hg hm)))

/-- If `g, z, μ` lie in an ideal, the errors lie in its cube. -/
theorem flow_rem_mem (hg : g ∈ J) (hz : z ∈ J) (hm : m ∈ J) :
    flow_Rg c g z m ∈ J ^ 3 ∧ flow_Rz c g z m ∈ J ^ 3 ∧ flow_Rm c g z m ∈ J ^ 3 := by
  have hr := flow_r_mem c J hg hz hm
  have hs := flow_s_mem c J hg hm
  have hM := flow_M_mem c J hg hm
  have hq := flow_q_mem c J hg hm
  have h21 : ∀ {x}, x ∈ J ^ 2 → x ∈ J := fun h => Ideal.pow_le_self two_ne_zero h
  have hMr := J.add_mem hM (h21 hr)
  have h2Mr : 2 * flow_M c g m + flow_r c g z m ∈ J := J.add_mem (J.mul_mem_left _ hM) (h21 hr)
  have hrr := flow_mul3 J hr h2Mr
  have h8 : 8 * (m * c.a) + 16 * (m * m * (c.a * c.a)) ∈ J :=
    J.add_mem (J.mul_mem_left _ (J.mul_mem_right _ hm))
      (J.mul_mem_left _ (J.mul_mem_right _ (J.mul_mem_right _ hm)))
  have h5 : 5 * (m * c.a) + 4 * (m * m * (c.a * c.a)) ∈ J :=
    J.add_mem (J.mul_mem_left _ (J.mul_mem_right _ hm))
      (J.mul_mem_left _ (J.mul_mem_right _ (J.mul_mem_right _ hm)))
  have hgg := flow_mul3 J (flow_mul2 J hg hg) h8
  have hcomm : ∀ {x y}, x ∈ J → y ∈ J ^ 2 → x * y ∈ J ^ 3 := fun hx hy => by
    rw [mul_comm]; exact flow_mul3 J hy hx
  refine ⟨?_, ?_, ?_⟩
  · rw [flow_rem_g]
    refine (J ^ 3).add_mem ((J ^ 3).mul_mem_left _ hgg)
      ((J ^ 3).mul_mem_left _ ((J ^ 3).add_mem (flow_mul3 J ?_ hMr) (hcomm hg hr)))
    exact (J ^ 2).sub_mem ((J ^ 2).neg_mem ((J ^ 2).mul_mem_left _ (flow_mul2 J hg hg)))
      ((J ^ 2).mul_mem_left _ (flow_mul2 J hg hq))
  · rw [flow_rem_z]
    refine (J ^ 3).sub_mem ((J ^ 3).add_mem ((J ^ 3).mul_mem_left _ hgg)
      ((J ^ 3).mul_mem_left _ ((J ^ 3).add_mem (flow_mul3 J ?_ hMr) (hcomm hz hr))))
      ((J ^ 3).mul_mem_left _ hrr)
    exact (J ^ 2).sub_mem ((J ^ 2).add_mem
      ((J ^ 2).neg_mem ((J ^ 2).mul_mem_left _ (flow_mul2 J hg hg))) hs)
      ((J ^ 2).mul_mem_left _ (flow_mul2 J hz hq))
  · rw [flow_rem_mu]
    refine (J ^ 3).add_mem ((J ^ 3).add_mem ((J ^ 3).add_mem ((J ^ 3).mul_mem_left _ hrr)
      ((J ^ 3).mul_mem_left _ (flow_mul3 J (flow_mul2 J hm hg) h5))) ((J ^ 3).mul_mem_left _ hgg))
      ((J ^ 3).mul_mem_left _ (hcomm hg ((J ^ 2).add_mem (flow_mul2 J ?_ hz)
        ((J ^ 2).mul_mem_left _ ((J ^ 2).sub_mem ((J ^ 2).mul_mem_left _ (flow_mul2 J hz ?_))
          ((J ^ 2).mul_mem_right _ (flow_mul2 J hm hm)))))))
    · exact J.mul_mem_left _ (J.mul_mem_right _ hm)
    · exact J.mul_mem_right _ hm

end Ideal

/-- As polynomials in the three variables `g = X 0`, `z = X 1`, `μ = X 2`, the errors have only monomials of degree at
least 3. -/
theorem flow_rem_poly (c : flow_Coef ℝ) (e : Fin 3 →₀ ℕ) (he : e.degree < 3) :
    (flow_Rg c.toPoly (.X 0) (.X 1) (.X 2)).coeff e = 0 ∧
    (flow_Rz c.toPoly (.X 0) (.X 1) (.X 2)).coeff e = 0 ∧
    (flow_Rm c.toPoly (.X 0) (.X 1) (.X 2)).coeff e = 0 := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ∈
      MvPolynomial.idealOfVars (Fin 3) ℝ := fun i => Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨h1, h2, h3⟩ := flow_rem_mem c.toPoly _ (hX 0) (hX 1) (hX 2)
  exact ⟨(MvPolynomial.mem_pow_idealOfVars_iff' _ _).1 h1 e he,
    (MvPolynomial.mem_pow_idealOfVars_iff' _ _).1 h2 e he,
    (MvPolynomial.mem_pow_idealOfVars_iff' _ _).1 h3 e he⟩

/-! ### Bounds, with derivatives -/

theorem flow_mul_le_one {x y : ℝ} (hx : x ≤ 1) (h0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 := by nlinarith

/-- The space of `V = (g, z, μ)`, with the maximum norm. -/
abbrev flow_E := ℝ × ℝ × ℝ

section Order
variable {ι : Type*} {d : ι → ℝ} {s s' k k' : ℕ} {f h : ι → flow_E → ℝ}

/-- `f = O(d^s ‖V‖^k)` for `‖V‖ ≤ 1`, with all derivatives in `V`, uniformly in the family. -/
def flow_O (d : ι → ℝ) (s k : ℕ) (f : ι → flow_E → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ⊤ (f i)) ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i V, ‖V‖ ≤ 1 →
    ‖iteratedFDeriv ℝ n (f i) V‖ ≤ C * d i ^ s * ‖V‖ ^ (k - n)

theorem flow_O.mono (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hf : flow_O d s k f) (hs : s' ≤ s) (hk : k' ≤ k) :
    flow_O d s' k' f := by
  refine ⟨hf.1, fun n => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 n
  refine ⟨C, hC, fun i V hV => (h i V hV).trans ?_⟩
  have h1 : d i ^ s ≤ d i ^ s' := pow_le_pow_of_le_one (hd i).1 (hd i).2 hs
  have h2 : ‖V‖ ^ (k - n) ≤ ‖V‖ ^ (k' - n) := pow_le_pow_of_le_one (norm_nonneg _) hV (by omega)
  have := pow_nonneg (hd i).1 s'
  gcongr

theorem flow_O.add (hf : flow_O d s k f) (hh : flow_O d s k h) :
    flow_O d s k (fun i V => f i V + h i V) := by
  refine ⟨fun i => (hf.1 i).add (hh.1 i), fun n => ?_⟩
  obtain ⟨C, hC, h1⟩ := hf.2 n
  obtain ⟨C', hC', h2⟩ := hh.2 n
  refine ⟨C + C', by positivity, fun i V hV => ?_⟩
  have e : iteratedFDeriv ℝ n (fun V => f i V + h i V) V
      = iteratedFDeriv ℝ n (f i) V + iteratedFDeriv ℝ n (h i) V :=
    iteratedFDeriv_add_apply ((hf.1 i).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hh.1 i).contDiffAt.of_le (by exact_mod_cast le_top))
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (h1 i V hV) (h2 i V hV)).trans (le_of_eq ?_))
  ring

theorem flow_O.mul (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hf : flow_O d s k f) (hh : flow_O d s' k' h) :
    flow_O d (s + s') (k + k') (fun i V => f i V * h i V) := by
  refine ⟨fun i => (hf.1 i).mul (hh.1 i), fun n => ?_⟩
  choose C hC h1 using hf.2
  choose C' hC' h2 using hh.2
  refine ⟨∑ l ∈ range (n + 1), (n.choose l : ℝ) * C l * C' (n - l),
    sum_nonneg fun l _ => mul_nonneg (mul_nonneg (by positivity) (hC _)) (hC' _), fun i V hV => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (hf.1 i) (hh.1 i) V (n := n) (by exact_mod_cast le_top)).trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun l hl => ?_
  have hln : l ≤ n := by have := mem_range.1 hl; omega
  have a1 := h1 l i V hV
  have a2 := h2 (n - l) i V hV
  have hdi := (hd i).1
  have h3 : ‖V‖ ^ (k - l) * ‖V‖ ^ (k' - (n - l)) ≤ ‖V‖ ^ (k + k' - n) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg _) hV (by omega)
  have p1 := hC l
  have p2 := hC' (n - l)
  calc (n.choose l : ℝ) * ‖iteratedFDeriv ℝ l (f i) V‖ * ‖iteratedFDeriv ℝ (n - l) (h i) V‖
      ≤ (n.choose l : ℝ) * (C l * d i ^ s * ‖V‖ ^ (k - l))
          * (C' (n - l) * d i ^ s' * ‖V‖ ^ (k' - (n - l))) := by gcongr
    _ = (n.choose l : ℝ) * C l * C' (n - l) * d i ^ (s + s')
          * (‖V‖ ^ (k - l) * ‖V‖ ^ (k' - (n - l))) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr

theorem flow_O.const {u : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (hd : ∀ i, 0 ≤ d i)
    (hu : ∀ i, |u i| ≤ A * d i ^ s) : flow_O d s 0 (fun i _ => u i) := by
  refine ⟨fun i => contDiff_const, fun n => ⟨A, hA, fun i V _ => ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hu i
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simpa using mul_nonneg hA (pow_nonneg (hd i) s)

theorem flow_O.lin (l : flow_E →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1) : flow_O d 0 1 (fun _ V => l V) := by
  refine ⟨fun i => l.contDiff, fun n => ⟨1, zero_le_one, fun i V hV => ?_⟩⟩
  have hb : ‖l V‖ ≤ ‖V‖ := (l.le_opNorm V).trans (mul_le_of_le_one_left (norm_nonneg _) hl)
  rcases n with _ | _ | n
  · simpa using hb
  · rw [zero_add, norm_iteratedFDeriv_one]
    simpa [l.fderiv] using hl
  · rw [show iteratedFDeriv ℝ (n + 1 + 1) (fun V => l V) V = 0 from ?_]
    · simp
    · ext v
      rw [iteratedFDeriv_succ_apply_right]
      have : fderiv ℝ (fun V => l V) = fun _ => l := by ext1 x; exact l.fderiv
      rw [this, iteratedFDeriv_const_of_ne (by omega)]; simp

end Order

/-- The data of a step, admissible with the constants `A`, `d`: the bounded numbers are at most `A`, the seven small
ones at most `A d`, `0 ≤ d ≤ 1`. -/
structure flow_Adm (A d : ℝ) (c : flow_Coef ℝ) : Prop where
  d0 : 0 ≤ d
  d1 : d ≤ 1
  hlam : |c.lam| ≤ A
  ha : |c.a| ≤ A
  ha' : |c.a'| ≤ A
  hb : |c.b| ≤ A
  hb' : |c.b'| ≤ A
  hγ : |c.γ| ≤ A
  hβ : |c.β| ≤ A * d
  hθ : |c.θ| ≤ A * d
  hη : |c.η| ≤ A * d
  hξ : |c.ξ| ≤ A * d
  hπ : |c.π| ≤ A * d
  hD : |c.lam * c.a' - c.a| ≤ A * d
  hE : |c.lam ^ 2 * c.b' - c.b| ≤ A * d

/-- The errors `T_{j+1} ∘ V_pt - φ̄ ∘ T_j` as a vector. -/
noncomputable def flow_R (c : flow_Coef ℝ) (V : flow_E) : flow_E :=
  (flow_Rg c V.1 V.2.1 V.2.2, flow_Rz c V.1 V.2.1 V.2.2, flow_Rm c V.1 V.2.1 V.2.2)

/-- All three errors are `O(d ‖V‖³)` with all derivatives. -/
theorem flow_rem_O (A : ℝ) (hA : 0 ≤ A) :
    let ι := {p : ℝ × flow_Coef ℝ // flow_Adm A p.1 p.2}
    let d : ι → ℝ := fun p => p.1.1
    flow_O d 1 3 (fun p V => flow_Rg p.1.2 V.1 V.2.1 V.2.2) ∧
    flow_O d 1 3 (fun p V => flow_Rz p.1.2 V.1 V.2.1 V.2.2) ∧
    flow_O d 1 3 (fun p V => flow_Rm p.1.2 V.1 V.2.1 V.2.2) := by
  intro ι d
  have hd : ∀ i : ι, 0 ≤ d i ∧ d i ≤ 1 := fun i => ⟨i.2.d0, i.2.d1⟩
  have big : ∀ u : ι → ℝ, (∀ i, |u i| ≤ A) → flow_O d 0 0 (fun i _ => u i) := fun u hu =>
    flow_O.const hA (fun i => (hd i).1) (by simpa using hu)
  have sm : ∀ u : ι → ℝ, (∀ i, |u i| ≤ A * d i) → flow_O d 1 0 (fun i _ => u i) := fun u hu =>
    flow_O.const hA (fun i => (hd i).1) (by simpa using hu)
  have num : ∀ t : ℝ, flow_O d 0 0 (fun _ _ => t) := fun t =>
    flow_O.const (abs_nonneg t) (fun i => (hd i).1) (by simp)
  have hg : flow_O d 0 1 (fun _ V => V.1) :=
    flow_O.lin (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (ContinuousLinearMap.norm_fst_le ..)
  have hz : flow_O d 0 1 (fun _ V => V.2.1) :=
    flow_O.lin ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (flow_mul_le_one (ContinuousLinearMap.norm_fst_le ..)
        (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)))
  have hm : flow_O d 0 1 (fun _ V => V.2.2) :=
    flow_O.lin ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (flow_mul_le_one (ContinuousLinearMap.norm_snd_le ..)
        (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)))
  have hlam := big _ (fun i => i.2.hlam)
  have ha := big _ (fun i => i.2.ha)
  have ha' := big _ (fun i => i.2.ha')
  have hb := big _ (fun i => i.2.hb)
  have hb' := big _ (fun i => i.2.hb')
  have hγ := big _ (fun i => i.2.hγ)
  have hβ := sm _ (fun i => i.2.hβ)
  have hθ := sm _ (fun i => i.2.hθ)
  have hη := sm _ (fun i => i.2.hη)
  have hξ := sm _ (fun i => i.2.hξ)
  have hπ := sm _ (fun i => i.2.hπ)
  have hD := sm _ (fun i => i.2.hD)
  have hE := sm _ (fun i => i.2.hE)
  have M1 : ∀ {k k' K : ℕ} {f h : ι → flow_E → ℝ}, flow_O d 0 k f → flow_O d 0 k' h →
      (e : K = k + k' := by rfl) → flow_O d 0 K (fun i V => f i V * h i V) :=
    fun hf hh e => e ▸ hf.mul hd hh
  have M2 : ∀ {k k' K : ℕ} {f h : ι → flow_E → ℝ}, flow_O d 1 k f → flow_O d 0 k' h →
      (e : K = k + k' := by rfl) → flow_O d 1 K (fun i V => f i V * h i V) :=
    fun hf hh e => e ▸ hf.mul hd hh
  have dn : ∀ {k k' : ℕ} {f : ι → flow_E → ℝ}, k' ≤ k → flow_O d 1 k f → flow_O d 0 k' f :=
    fun h hf => hf.mono hd (by omega) h
  have lo : ∀ {s k k' : ℕ} {f : ι → flow_E → ℝ}, k' ≤ k → flow_O d s k f → flow_O d s k' f :=
    fun h hf => hf.mono hd le_rfl h
  have cg : ∀ {s k : ℕ} {f h : ι → flow_E → ℝ}, flow_O d s k f → (∀ i V, h i V = f i V) →
      flow_O d s k h := fun {s k f h} hf e => by
    have : h = f := by funext i V; exact e i V
    rw [this]; exact hf
  -- the building blocks
  have hM : flow_O d 0 1 (fun i V => flow_M i.1.2 V.1 V.2.2) :=
    (M1 hlam hm).add (dn le_rfl (M2 hη hg))
  have hq : flow_O d 1 1 (fun i V => flow_q i.1.2 V.1 V.2.2) :=
    (M2 hD hm).add (M2 (M2 hη hg) ha')
  have hQ : flow_O d 0 2 (fun i V => 2 * i.1.2.lam * (V.2.2 * V.1) + i.1.2.η * (V.1 * V.1)) :=
    (M1 (M1 (num 2) hlam) (M1 hm hg)).add (dn le_rfl (M2 hη (M1 hg hg)))
  have hs : flow_O d 1 2 (fun i V => flow_s i.1.2 V.1 V.2.2) :=
    (M2 hE (M1 hm hm)).add (M2 (M2 hη hQ) hb')
  have hr : flow_O d 1 2 (fun i V => flow_r i.1.2 V.1 V.2.1 V.2.2) := by
    refine cg (((((M2 (M2 hη (M1 hg hm)) (M1 (num 4) ha)).add
      (M2 hβ (M1 (M1 (M1 (num (-1)) hγ) hlam) (M1 hg hm)))).add (M2 hξ (M1 (num (-1)) (M1 hg hg)))).add
      (M2 hπ (M1 (num (-1)) (M1 hg hz)))).add
      ((M2 hD (M1 (M1 (num (-1)) hlam) (M1 hm hm))).add
        (M2 hη (M1 (M1 (num (-1)) ha') hQ)))) (fun i V => ?_)
    simp only [flow_r]; ring
  have hMr : flow_O d 0 1 (fun i V => flow_M i.1.2 V.1 V.2.2 + flow_r i.1.2 V.1 V.2.1 V.2.2) :=
    hM.add (dn (by omega) hr)
  have h2Mr : flow_O d 0 1 (fun i V => 2 * flow_M i.1.2 V.1 V.2.2 + flow_r i.1.2 V.1 V.2.1 V.2.2) :=
    (M1 (num 2) hM).add (dn (by omega) hr)
  have hrr := M2 hr h2Mr
  have hma : flow_O d 0 1 (fun i V => V.2.2 * i.1.2.a) := M1 hm ha
  have h8 : ∀ p q : ℝ, flow_O d 0 1
      (fun i V => p * (V.2.2 * i.1.2.a) + q * (V.2.2 * V.2.2 * (i.1.2.a * i.1.2.a))) := fun p q =>
    (M1 (num p) hma).add (lo (k := 2) (by omega) (M1 (num q) (M1 (M1 hm hm) (M1 ha ha))))
  have hgg := M1 (M1 hg hg) (h8 8 16)
  refine ⟨?_, ?_, ?_⟩
  · refine cg ((M2 hβ hgg).add ((M2 ((M2 (M2 hβ (M1 (num (-1)) (M1 hg hg)))
      (num 1)).add (M2 hq (M1 (num (-4)) hg))) (M1 hMr (M1 (num 4) ha'))).add
      (M2 hr (M1 hg (M1 (num 4) ha'))))) (fun i V => ?_)
    simp only [flow_rem_g]; ring
  · refine cg (((M2 hθ hgg).add ((M2 (((M2 hθ (M1 (num (-1)) (M1 hg hg))).add hs).add
      (M2 hq (M1 (num (-2)) hz))) (M1 hMr (M1 (num 2) ha'))).add
      (M2 hr (M1 hz (M1 (num 2) ha'))))).add (M2 hrr (M1 (num (-1)) hb'))) (fun i V => ?_)
    simp only [flow_rem_z]; ring
  · refine cg ((((M2 hrr ha').add (M2 hβ (M1 (M1 hγ hlam) (M1 (M1 hm hg) (h8 5 4))))).add
      (M2 hξ hgg)).add (M2 hπ (M1 hg ((M1 (M1 (num 4) hma) hz).add
        (M1 (((num 1).add (lo (k := 1) (by omega) (M1 (num 4) hma)))) ((M1 (num 2) (M1 hz hma)).add
          (M1 (M1 hm hm) (M1 (num (-1)) hb)))))))) (fun i V => ?_)
    simp only [flow_rem_mu]; ring

theorem flow_R_contDiff (c : flow_Coef ℝ) : ContDiff ℝ ⊤ (flow_R c) := by
  unfold flow_R flow_Rg flow_Rz flow_Rm flow_Tg flow_Tz flow_Tm flow_trig flow_triz flow_trim flow_ptm
    flow_ptg flow_ptz flow_dq flow_M
  fun_prop

/-- Norm of the derivatives of a function with three components. -/
theorem flow_iter_prod {f : flow_E → flow_E} (hf : ContDiff ℝ ⊤ f) (n : ℕ) (V : flow_E) {C : ℝ}
    (h1 : ‖iteratedFDeriv ℝ n (fun V => (f V).1) V‖ ≤ C)
    (h2 : ‖iteratedFDeriv ℝ n (fun V => (f V).2.1) V‖ ≤ C)
    (h3 : ‖iteratedFDeriv ℝ n (fun V => (f V).2.2) V‖ ≤ C) :
    ‖iteratedFDeriv ℝ n f V‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans h1
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun v => ?_
  have hf' : ContDiffAt ℝ n f V := hf.contDiffAt.of_le (by exact_mod_cast le_top)
  have key : ∀ l : flow_E →L[ℝ] ℝ, ‖iteratedFDeriv ℝ n (fun V => l (f V)) V‖ ≤ C →
      ‖l (iteratedFDeriv ℝ n f V v)‖ ≤ C * ∏ i, ‖v i‖ := by
    intro l hl
    have := l.iteratedFDeriv_comp_left hf' (i := n) le_rfl
    have e : iteratedFDeriv ℝ n (fun V => l (f V)) V v = l (iteratedFDeriv ℝ n f V v) := by
      change iteratedFDeriv ℝ n (l ∘ f) V v = _
      rw [this]; rfl
    rw [← e]
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans (by gcongr)
  refine norm_prod_le_iff.2 ⟨key (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) h1, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact key ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) h2
  · exact key ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) h3

/-- **Third-order error with decay, all derivatives.** The constant depends on `A` and `n` only. -/
theorem flow_rem_deriv (A : ℝ) (hA : 0 ≤ A) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ d c, flow_Adm A d c → ∀ V : flow_E, ‖V‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n (flow_R c) V‖ ≤ C * d * ‖V‖ ^ (3 - n) := by
  obtain ⟨h1, h2, h3⟩ := flow_rem_O A hA
  obtain ⟨C1, p1, h1⟩ := h1.2 n
  obtain ⟨C2, p2, h2⟩ := h2.2 n
  obtain ⟨C3, p3, h3⟩ := h3.2 n
  refine ⟨C1 + C2 + C3, by positivity, fun d c hc V hV => ?_⟩
  have h1 := h1 ⟨(d, c), hc⟩ V hV
  have h2 := h2 ⟨(d, c), hc⟩ V hV
  have h3 := h3 ⟨(d, c), hc⟩ V hV
  simp only [pow_one] at h1 h2 h3
  have hd := hc.d0
  have q : 0 ≤ d * ‖V‖ ^ (3 - n) := by positivity
  refine flow_iter_prod (flow_R_contDiff c) n V (h1.trans ?_) (h2.trans ?_) (h3.trans ?_) <;>
    nlinarith [mul_nonneg p1 q, mul_nonneg p2 q, mul_nonneg p3 q]

/-- **The change of variables with the sign MINUS makes the flow triangular up to `C d ‖V‖³`.** -/
theorem flow_rem_bound (A : ℝ) (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ d c, flow_Adm A d c → ∀ V : flow_E, ‖V‖ ≤ 1 → ‖flow_R c V‖ ≤ C * d * ‖V‖ ^ 3 := by
  obtain ⟨C, h0, h⟩ := flow_rem_deriv A hA 0
  exact ⟨C, h0, fun d c hc V hV => by simpa using h d c hc V hV⟩

/-! ### The printed sign -/

/-- Any fixed coefficients are admissible with `d = 1`. -/
theorem flow_adm_one (c : flow_Coef ℝ) : ∃ A, 0 ≤ A ∧ flow_Adm A 1 c := by
  have n := fun x : ℝ => abs_nonneg x
  refine ⟨|c.lam| + |c.a| + |c.a'| + |c.b| + |c.b'| + |c.γ| + |c.β| + |c.θ| + |c.η| + |c.ξ| + |c.π|
    + |c.lam * c.a' - c.a| + |c.lam ^ 2 * c.b' - c.b|, by positivity, ?_⟩
  constructor
  · exact zero_le_one
  · exact le_rfl
  all_goals
    try rw [mul_one]
    have p1 := n c.lam
    have p2 := n c.a
    have p3 := n c.a'
    have p4 := n c.b
    have p5 := n c.b'
    have p6 := n c.γ
    have p7 := n c.β
    have p8 := n c.θ
    have p9 := n c.η
    have p10 := n c.ξ
    have p11 := n c.π
    have p12 := n (c.lam * c.a' - c.a)
    have p13 := n (c.lam ^ 2 * c.b' - c.b)
    linarith

/-- With the sign PLUS the second-order part of the error in `z` is `2 (M² b' - μ² b)`. -/
theorem flow_plus_second_order (c : flow_Coef ℝ) : ∃ C : ℝ, ∀ V : flow_E, ‖V‖ ≤ 1 →
    |flow_Rzplus c V.1 V.2.1 V.2.2 - 2 * (flow_M c V.1 V.2.2 ^ 2 * c.b' - V.2.2 ^ 2 * c.b)|
      ≤ C * ‖V‖ ^ 3 := by
  obtain ⟨A, hA, hc⟩ := flow_adm_one c
  obtain ⟨C, _, h⟩ := flow_rem_bound A hA
  have key : ∃ K : ℝ, ∀ V : flow_E, ‖V‖ ≤ 1 →
      |flow_r c V.1 V.2.1 V.2.2 * (2 * flow_M c V.1 V.2.2 + flow_r c V.1 V.2.1 V.2.2)| ≤ K * ‖V‖ ^ 3 := by
    have hg : ∀ V : flow_E, |V.1| ≤ ‖V‖ := fun V => norm_fst_le V
    have hz : ∀ V : flow_E, |V.2.1| ≤ ‖V‖ := fun V => (norm_fst_le V.2).trans (norm_snd_le V)
    have hm : ∀ V : flow_E, |V.2.2| ≤ ‖V‖ := fun V => (norm_snd_le V.2).trans (norm_snd_le V)
    let K1 := |4 * c.η * c.a - c.γ * c.β * c.lam - 2 * c.η * c.lam * c.a'| + |c.ξ + c.η ^ 2 * c.a'| + |c.π|
      + |c.lam * (c.lam * c.a' - c.a)|
    have hK1 : 0 ≤ K1 := by positivity
    have hr : ∀ V : flow_E, |flow_r c V.1 V.2.1 V.2.2| ≤ K1 * ‖V‖ ^ 2 := fun V => by
      have n := norm_nonneg V
      have pr : ∀ x y : ℝ, |x| ≤ ‖V‖ → |y| ≤ ‖V‖ → |x * y| ≤ ‖V‖ ^ 2 := fun x y hx hy => by
        rw [abs_mul, pow_two]; exact mul_le_mul hx hy (abs_nonneg _) n
      have e : flow_r c V.1 V.2.1 V.2.2 =
          (4 * c.η * c.a - c.γ * c.β * c.lam - 2 * c.η * c.lam * c.a') * (V.1 * V.2.2)
          - (c.ξ + c.η ^ 2 * c.a') * (V.1 * V.1) - c.π * (V.1 * V.2.1)
          - (c.lam * (c.lam * c.a' - c.a)) * (V.2.2 * V.2.2) := by simp only [flow_r]; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)) _).trans ?_
      simp only [abs_mul (_ : ℝ) (_ * _)]
      have q1 := mul_le_mul_of_nonneg_left (pr _ _ (hg V) (hm V))
        (abs_nonneg (4 * c.η * c.a - c.γ * c.β * c.lam - 2 * c.η * c.lam * c.a'))
      have q2 := mul_le_mul_of_nonneg_left (pr _ _ (hg V) (hg V)) (abs_nonneg (c.ξ + c.η ^ 2 * c.a'))
      have q3 := mul_le_mul_of_nonneg_left (pr _ _ (hg V) (hz V)) (abs_nonneg c.π)
      have q4 := mul_le_mul_of_nonneg_left (pr _ _ (hm V) (hm V))
        (abs_nonneg (c.lam * (c.lam * c.a' - c.a)))
      simp only [K1]; nlinarith
    let K2 := |c.lam| + |c.η|
    have hM : ∀ V : flow_E, |flow_M c V.1 V.2.2| ≤ K2 * ‖V‖ := fun V => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul]
      have := hg V; have := hm V
      gcongr
    refine ⟨K1 * (2 * K2 + K1), fun V hV => ?_⟩
    have n := norm_nonneg V
    have hK2 : 0 ≤ K2 := by positivity
    have h2 : |2 * flow_M c V.1 V.2.2 + flow_r c V.1 V.2.1 V.2.2| ≤ (2 * K2 + K1) * ‖V‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      have a1 := hM V
      have a2 := hr V
      have a3 : ‖V‖ ^ 2 ≤ ‖V‖ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left a3 hK1]
    rw [abs_mul]
    calc _ ≤ (K1 * ‖V‖ ^ 2) * ((2 * K2 + K1) * ‖V‖) :=
          mul_le_mul (hr V) h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨K, hK⟩ := key
  refine ⟨C + 2 * |c.b'| * K, fun V hV => ?_⟩
  have h0 : |flow_Rz c V.1 V.2.1 V.2.2| ≤ C * ‖V‖ ^ 3 := by
    have := h 1 c hc V hV
    rw [mul_one] at this
    exact ((norm_fst_le (flow_R c V).2).trans (norm_snd_le (flow_R c V))).trans this
  rw [flow_plus_eq]
  have e : flow_Rz c V.1 V.2.1 V.2.2 + 2 * (flow_M c V.1 V.2.2 ^ 2 * c.b' - V.2.2 ^ 2 * c.b)
      + 2 * c.b' * (flow_r c V.1 V.2.1 V.2.2 * (2 * flow_M c V.1 V.2.2 + flow_r c V.1 V.2.1 V.2.2))
      - 2 * (flow_M c V.1 V.2.2 ^ 2 * c.b' - V.2.2 ^ 2 * c.b)
      = flow_Rz c V.1 V.2.1 V.2.2
      + 2 * c.b' * (flow_r c V.1 V.2.1 V.2.2 * (2 * flow_M c V.1 V.2.2 + flow_r c V.1 V.2.1 V.2.2)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2 * c.b'), abs_mul, abs_two, add_mul]
  have := mul_le_mul_of_nonneg_left (hK V hV) (by positivity : 0 ≤ 2 * |c.b'|)
  linarith

/-- **With the printed sign the flow is triangular up to third order exactly in the degenerate case
`lam² b' = b`, `b' η = 0`.** -/
theorem flow_plus_iff (c : flow_Coef ℝ) :
    (∃ C r : ℝ, 0 < r ∧ ∀ V : flow_E, ‖V‖ ≤ r → |flow_Rzplus c V.1 V.2.1 V.2.2| ≤ C * ‖V‖ ^ 3) ↔
      c.lam ^ 2 * c.b' = c.b ∧ c.b' * c.η = 0 := by
  obtain ⟨C0, h0⟩ := flow_plus_second_order c
  constructor
  · rintro ⟨C, r, hr, h⟩
    -- the quadratic form vanishes
    have q0 : ∀ g m : ℝ, flow_M c g m ^ 2 * c.b' - m ^ 2 * c.b = 0 := by
      intro g m
      by_contra hne
      set Q := flow_M c g m ^ 2 * c.b' - m ^ 2 * c.b with hQ
      let W : flow_E := (g, 0, m)
      have lim : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 2 * |Q| ≤ (|C| + |C0|) * ‖W‖ ^ 3 * t := by
        have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t * ‖W‖ < min r 1 := by
          have : Filter.Tendsto (fun t : ℝ => t * ‖W‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * ‖W‖)) :=
            ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
          rw [zero_mul] at this
          exact this.eventually_lt_const (lt_min hr one_pos)
        filter_upwards [ht, self_mem_nhdsWithin] with t ht ht0
        have ht0 : 0 < t := ht0
        have hn : ‖t • W‖ = t * ‖W‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        have a1 := h (t • W) (hn ▸ (ht.le.trans (min_le_left _ _)))
        have a2 := h0 (t • W) (hn ▸ (ht.le.trans (min_le_right _ _)))
        have eQ : flow_M c (t • W).1 (t • W).2.2 ^ 2 * c.b' - (t • W).2.2 ^ 2 * c.b = t ^ 2 * Q := by
          simp only [hQ, W, flow_M, Prod.smul_mk, smul_eq_mul]; ring
        rw [eQ, abs_sub_comm] at a2
        rw [hn] at a1 a2
        have a3 : |2 * (t ^ 2 * Q)| ≤ (C + C0) * (t * ‖W‖) ^ 3 := by
          have := abs_sub_abs_le_abs_sub (2 * (t ^ 2 * Q)) (flow_Rzplus c (t • W).1 (t • W).2.1 (t • W).2.2)
          linarith
        have a4 : |2 * (t ^ 2 * Q)| = t ^ 2 * (2 * |Q|) := by
          rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg t)]; ring
        rw [a4] at a3
        have a5 : (C + C0) * (t * ‖W‖) ^ 3 ≤ t ^ 2 * ((|C| + |C0|) * ‖W‖ ^ 3 * t) := by
          have : (C + C0) * (t * ‖W‖) ^ 3 ≤ (|C| + |C0|) * (t * ‖W‖) ^ 3 := by
            gcongr <;> exact le_abs_self _
          refine this.trans (le_of_eq (by ring))
        exact le_of_mul_le_mul_left (a3.trans a5) (by positivity)
      have : Filter.Tendsto (fun t : ℝ => (|C| + |C0|) * ‖W‖ ^ 3 * t) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((|C| + |C0|) * ‖W‖ ^ 3 * 0)) :=
        ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      have := ge_of_tendsto this lim
      rw [mul_zero] at this
      exact hne (abs_nonpos_iff.1 (by linarith))
    have e1 := q0 0 1
    have e2 := q0 1 0
    simp only [flow_M] at e1 e2
    refine ⟨by linarith, ?_⟩
    have : c.η ^ 2 * c.b' = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rw [pow_eq_zero_iff two_ne_zero |>.1 h, mul_zero]
    · rw [h, zero_mul]
  · rintro ⟨h1, h2⟩
    refine ⟨C0, 1, one_pos, fun V hV => ?_⟩
    have := h0 V hV
    have e : flow_M c V.1 V.2.2 ^ 2 * c.b' - V.2.2 ^ 2 * c.b = 0 := by
      rw [← h1]; simp only [flow_M]
      linear_combination (2 * c.lam * V.2.2 * V.1 + c.η * V.1 ^ 2) * h2
    rwa [e, mul_zero, sub_zero] at this

/-- Explicit witness: no coupling at all (`β = θ = η = ξ = π = 0`), `lam = 1`, `w^(1) = 0`, `w^(**)` changes from `0` to
`2`. The sign PLUS leaves the error `2 μ²`, the sign MINUS no error. -/
theorem flow_plus_witness :
    let c : flow_Coef ℝ := ⟨1, 0, 0, 0, 1, 0, 1 / 3, 0, 0, 0, 0⟩
    ∀ g z μ : ℝ, flow_Rzplus c g z μ = 2 * μ ^ 2 ∧ flow_Rz c g z μ = 0 := by
  intro c g z μ
  constructor
  · simp only [c, flow_Rzplus, flow_Tplus, flow_ptz, flow_ptm, flow_triz, flow_Tg, flow_M, flow_dq]; ring
  · simp only [c, flow_Rz, flow_Tz, flow_ptz, flow_ptm, flow_triz, flow_Tg, flow_M, flow_dq]; ring

end Rg
