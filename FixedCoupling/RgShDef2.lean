import FixedCoupling.RgFlDef
import FixedCoupling.RgConv

/-!
# Short route, part 2: the output of the flow, `sh_One`, `sh_Out`, `sh_OutThm`

Statements only. These are `fl_One`, `fl_Out`, `fl_OutThm` of `flow_draft.lean` under own names, with two changes.
* `rbX`: `C e^{|X|} A(X)` instead of `C^{|X|} A(X)`. The constant `C` is chosen after `ϱ`, so `C^{|X|} A(X)` need not be summable over the polymers;
  the proof gives an absolute base: `e^{δ'⁴|X|/4}` for small fields, `1` otherwise.
* The fields that only the other route (representation and convexity) uses are in `sh_OneMore`, `sh_OutMore`; the short route uses `sh_One`, `sh_Out`.
Units: lattice units; `L^J` is the block side at the stopping scale; `s` the lattice spacing in macroscopic units.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace Rg
open sY_Idx

/-- `𝒱₀(b)`: `G/4` times the quartic function continued by its second-order Taylor polynomial at `|χ| = M`. -/
noncomputable def sh_Qb {L N j : ℕ} [NeZero L] (G M : ℝ) (b : st_Blk L N j) (φ : st_Fld L N) : ℝ := G / 4 * ∑ x ∈ st_bl b, conv_q M (φ x)
/-- `m(b) = min(g³(1+ξ)⁹, g^{3/4})`. -/
noncomputable def sh_m (g ξ : ℝ) : ℝ := min (g ^ 3 * (1 + ξ) ^ 9) (g ^ (3 / 4 : ℝ))
/-- `r_b` of (rb), without the constant. -/
noncomputable def sh_r (c g ξ D : ℝ) : ℝ := min (g ^ 2 * (1 + ξ) ^ 6) (g ^ (1 / 2 : ℝ)) + sh_m g ξ * Real.exp (c * D ^ 2) + g ^ 2 * D ^ 6 +
  min (g * (1 + ξ ^ 2)) (g ^ (1 / 2 : ℝ))
/-- The field size `δ g^{-1/4} / L^J` where the quartic function is continued. -/
noncomputable def sh_M (E : fl_Par) (δ g : ℝ) : ℝ := δ * g ^ (-1 / 4 : ℝ) * ((E.L : ℝ) ^ E.J)⁻¹

/-- What holds for one system (with the lump, or the background) at the stopping scale `J`. `G` is the actual coupling, `g` the reference coupling of the norms;
`w` is the covariance integrated so far. -/
structure sh_One (E : fl_Par) (C B δ g G : ℝ) (w : st_Cov E.L E.N) (V₀ : E.Pot) (V : E.Pot) (K : E.Act E.J) : Prop where
  /-- Exactness, as functions of the external field; and convergence. -/
  int : ∀ φ : E.Fld, Integrable (fun ζ => Complex.exp (-st_VX V₀ univ (φ + WithLp.ofLp ζ))) (st_P w)
  exact : ∃ u : ℂ, u.im = 0 ∧ ∀ φ, st_E w (fun ψ => Complex.exp (-st_VX V₀ univ ψ)) φ = Complex.exp (-u) * st_Z w V K φ
  dom : st_DB E.J g B E.Cp V
  adm : st_Adm K
  real : ∀ X φ, (K X φ).im = 0
  bdK : st_nK E.q 1 g K ≤ ENNReal.ofReal (C * g ^ 3)
  /-- (typ), with all derivatives. -/
  Wl : ∀ (b : E.Blk E.J) φ, E.T E.J (st_WB w V b) φ ≤ ENNReal.ofReal (C * g ^ 2 * (1 + E.ξ b φ) ^ 6)
  Kt : ∀ X, Conn (st_G E.L E.N E.J) X → ∀ φ, E.T E.J (K X) φ ≤
    ENNReal.ofReal (C * g ^ 3 * st_A E.q 1 X * (1 + E.ξX X φ) ^ 9 * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2))
  /-- (rbX), with all derivatives, base `e` per block. -/
  rbX : ∀ X, Conn (st_G E.L E.N E.J) X → ∀ φ, ∃ b ∈ X, (∀ b' ∈ X, E.ξ b' φ ≤ E.ξ b φ) ∧
    E.T E.J (K X) φ * ENNReal.ofReal (Real.exp (∑ b ∈ X, sh_Qb G (sh_M E δ g) b φ)) ≤
      ENNReal.ofReal (C * Real.exp X.card * st_A E.q 1 X * sh_m g (E.ξ b φ) * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2))

/-- Further bounds for one system, used only by the other route. -/
structure sh_OneMore (E : fl_Par) (C c δ g G : ℝ) (w : st_Cov E.L E.N) (V : E.Pot) (K : E.Act E.J) : Prop where
  /-- With the better weight `A^{1+1/10000}`. -/
  bdK' : st_nK E.q (1 + 1 / 10000) g K ≤ ENNReal.ofReal (C * g ^ 3)
  /-- `W` at `𝔥`. -/
  Wh : ∀ (b : E.Blk E.J) φ, E.Th E.J g (st_WB w V b) φ ≤
    ENNReal.ofReal (C * g ^ (1 / 2 : ℝ) * (1 + norm_PhiY (st_h E.q.k₀ E.L E.J g) ((E.L ^ E.J : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) φ) ^ 6)
  /-- (rb), values only. -/
  rb : ∀ (b : E.Blk E.J) φ, ‖st_I w V b φ‖ + ‖K {b} φ‖ ≤ Real.exp (-sh_Qb G (sh_M E δ g) b φ) * (1 + C * sh_r c g (E.ξ b φ) (E.D b φ))
  /-- What holds instead of (rb) for derivatives: no smallness. -/
  rbT : ∀ (b : E.Blk E.J) φ, E.T E.J (st_I w V b) φ ≤
    ENNReal.ofReal (C * Real.exp (-sh_Qb G (sh_M E δ g) b φ) * Real.exp (1 / 2 * E.D b φ ^ 2))

/-- **The output of the flow, input of the last step.** Two systems with the same counterterms: the background `(Vb,Kb)` and the one with the lump `(V,K)`.
`p L^{2J} ω(x) ~ |θ| Λ₀⁻²`; `s L^J = 1/Λ₀`. -/
structure sh_Out (E : fl_Par) (s C B B' δ g G p : ℝ) (t ω : E.Site → ℝ) (Vb0 Vb V : E.Pot) (Kb K : E.Act E.J) : Prop where
  g0 : 0 < g
  p0 : 0 < p
  /-- The initial potential is real. Not in `fl_Out`; without it `Z₁ > 0` does not follow. -/
  real0 : ∀ x S, (Vb0 x S).im = 0
  G_eq : ∀ x, 4 * Vb x four = (G : ℂ)
  G_g : |G - g| ≤ C * g ^ 2 * (1 + |Real.log g|)
  size : ∀ x, p * (E.L : ℝ) ^ (2 * E.J) * ω x ≤ B' * g
  bg : sh_One E C B δ g G (E.w E.J) Vb0 Vb Kb
  sys : sh_One E C B δ g G (E.w E.J) (fl_V0 Vb0 t) V K
  /-- The background is translation invariant, with only `φ⁴`, `φ²`, `φΔφ`, and symmetric. -/
  hom : ∀ x y, Vb x = Vb y
  shape : ∀ x S, S ≠ four → S ≠ two → (∀ q : sY_Pr 4, q.1.1 = q.1.2 → S ≠ dd q) → Vb x S = 0
  symV : ∀ T, st_pres E.L E.N E.J T → st_SymV T Vb Vb
  symK : ∀ T, st_pres E.L E.N E.J T → st_SymK T Kb Kb
  /-- (V0): the counterterm `-3/2 G C₀(x,x) φ²`, with the covariance `C₀ = C - w_J` that is left. -/
  ctr : |(2 * Vb 0 two).re + 3 * G * (cov_C (E.L ^ E.N) E.aD E.a 0 0 - E.w E.J 0 0)| ≤ C * g ^ 2 / (E.L : ℝ) ^ (2 * E.J)
  grad : ∀ x S, S ≠ one → S ≠ two → S ≠ four → st_w E.L E.J (E.ℓ E.J) S * ‖Vb x S‖ ≤ C * g
  /-- (V0): the lump. The errors are bounded by the majorant `ω`, not by `|t|`, which has zeros. -/
  mass : ∀ x, ‖2 * (V x two - Vb x two) - (p * t x : ℝ)‖ ≤ C * (s * (E.L : ℝ) ^ E.J + g) * (p * ω x)
  rest : ∀ x S, S ≠ one → S ≠ two → st_w E.L E.J (E.ℓ E.J) S * ‖V x S - Vb x S‖ ≤ C * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x)

/-- Dependence on the lump, and the further bounds for both systems; used only by the other route. -/
structure sh_OutMore (E : fl_Par) (s C c δ g G p : ℝ) (t ω : E.Site → ℝ) (Vb V : E.Pot) (Kb K : E.Act E.J) : Prop where
  bg' : sh_OneMore E C c δ g G (E.w E.J) Vb Kb
  sys' : sh_OneMore E C c δ g G (E.w E.J) V K
  dW : ∀ (b : E.Blk E.J), ∀ x ∈ st_bl b, ∀ φ, E.T E.J (st_WB (E.w E.J) V b - st_WB (E.w E.J) Vb b) φ ≤
    ENNReal.ofReal (C * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x) * (1 + E.ξ b φ) ^ 6)
  dK : ∀ X, Conn (st_G E.L E.N E.J) X → ∀ x ∈ st_sites X, ∀ φ, E.T E.J (K X - Kb X) φ ≤
    ENNReal.ofReal (C * g ^ 2 * (p * (E.L : ℝ) ^ (2 * E.J) * ω x) * (1 + X.card) ^ 4 * st_A E.q 1 X * (1 + E.ξX X φ) ^ 9 *
      Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2))
  dKh : ∀ X, Conn (st_G E.L E.N E.J) X → ∀ x ∈ st_sites X, ∀ φ, E.Th E.J g (K X - Kb X) φ ≤
    ENNReal.ofReal (C * g ^ (-1 / 4 : ℝ) * (p * (E.L : ℝ) ^ (2 * E.J) * ω x) * (1 + X.card) ^ 4 * st_A E.q 1 X * st_RcG E.q g 1 X φ)

/-- The common frame of the two statements on the output. `L^N` is the side; the background runs to scale `N - 2`, although the lump is stopped at `J`, because the
counterterm is a sum over the later scales; `L^{2J} ≤ g_J L^{2N}` holds because the side is large. -/
def sh_OutFrame (Φ : ∀ (E : fl_Par) (s C c B B' δ g G p : ℝ) (t ω : E.Site → ℝ) (Vb0 Vb V : E.Pot) (Kb K : E.Act E.J), Prop) : Prop :=
  fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc =>
  ∃ δs : ℝ, 0 < δs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δs →
  ∀ Cb Cω B' : ℝ, 1 ≤ Cb → 1 ≤ Cω → 1 ≤ B' → ∃ B C c gs : ℝ, 1 ≤ B ∧ 0 < C ∧ 0 < c ∧ 0 < gs ∧ ∀ (N J : ℕ) (σ aD a : ℝ), J + 2 ≤ N →
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  let E' : fl_Par := ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩
  E'.Ok → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) → a * (L : ℝ) ^ (2 * N) ≤ Cb →
  ∀ (g : ℕ → ℝ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → fl_Bgd E' CR Cb g Vb Kb γ →
    (L : ℝ) ^ (2 * J) ≤ g J * (L : ℝ) ^ (2 * N) →
    ∀ (s : ℝ) (t ω : E.Site → ℝ), fl_Lump E s Cω t ω → (∀ x, E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x ≤ B' * g J) →
    Φ E s C c B B' δ (g J) (4 * Vb J 0 four).re (E.p γ Vb Kb J) t ω (Vb 0) (Vb J) (E.flow γ (fl_V0 (Vb 0) t) J).1 (Kb J)
      (E.flow γ (fl_V0 (Vb 0) t) J).2

/-- **The output of the flow** that the short route needs. -/
def sh_OutThm : Prop := sh_OutFrame fun E s C _ B B' δ g G p t ω Vb0 Vb V Kb K => sh_Out E s C B B' δ g G p t ω Vb0 Vb V Kb K
/-- The further part, for the other route only. -/
def sh_OutMoreThm : Prop := sh_OutFrame fun E s C c _ _ δ g G p t ω _ Vb V Kb K => sh_OutMore E s C c δ g G p t ω Vb V Kb K

/-- **The product of the `m_l`**: `p_j ≍ (g_j/g_0)^{1/3}`. The field `zs` of `bx_Geo` (`z_* = 1/p_J ≍ 𝖫^{1/3}`) needs it, and it is in none of `fl_FlowThm`, `sh_OutThm`.
The upper bound of `z_*` is essential for the short route: `z_* S/r₁²` has only the reserve `𝖫^{-1/6}`. Proof on paper: `flow.md`, section 7(b), from `crit_second` and `flow_prod_third`. -/
def sh_ProdThm : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ Cb : ℝ, 1 ≤ Cb → ∃ C gs : ℝ, 0 < C ∧ 0 < gs ∧ ∀ (N : ℕ) (σ aD a : ℝ), 2 ≤ N →
  let E' : fl_Par := ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩
  E'.Ok → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) → a * (L : ℝ) ^ (2 * N) ≤ Cb →
  ∀ (g : ℕ → ℝ) (Vb : ℕ → E'.Pot) (Kb : ∀ j, E'.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → fl_Bgd E' CR Cb g Vb Kb γ → ∀ j ≤ N - 2,
    C⁻¹ * (g j / g 0) ^ (1 / 3 : ℝ) ≤ E'.p γ Vb Kb j ∧ E'.p γ Vb Kb j ≤ C * (g j / g 0) ^ (1 / 3 : ℝ)

/-! ### Checks of the definitions -/
/-- `m(b) ≥ 0` for `g > 0`, `ξ ≥ 0`, and `m(b) ≤ g^{3/4}`. -/
theorem sh_m_bd {g ξ : ℝ} (hg : 0 < g) (hξ : 0 ≤ ξ) : 0 ≤ sh_m g ξ ∧ sh_m g ξ ≤ g ^ (3 / 4 : ℝ) := by
  unfold sh_m; exact ⟨le_min (by positivity) (by positivity), min_le_right _ _⟩

/-- The new form of (rbX) follows from the old one only if `C ≤ e`; for `C ≥ 1` the old one follows from the new one with the constant `e C`. -/
theorem sh_rbX_old {C : ℝ} (hC : 1 ≤ C) {n : ℕ} (hn : 1 ≤ n) : C * Real.exp n ≤ (C * Real.exp 1) ^ n := by
  rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by omega)) (Real.exp_pos _).le
end Rg
