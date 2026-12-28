import FixedCoupling.RgStSpecU
/-!
# Package 8: analyticity, Cauchy estimates, the linear part, differences (Steps 7 and 8)
Derivatives in complex parameters `z`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
/-- 8a. Analyticity of `(V,K) ↦ V̂, K⁽²⁾` along affine families. -/
def Spec8a : Prop := st_lvl3 fun E _ => ∀ (n : ℕ) (O : Set (Fin n → ℂ)) (l : ℝ) (V : (Fin n → ℂ) → E.Pot) (K : (Fin n → ℂ) → E.Act), IsOpen O →
    (∀ z ∈ O, E.In l (V z) (K z)) → (∀ x S, AnalyticOnNhd ℂ (fun z => V z x S) O) →
    (∀ m x, Conn E.G x → ∀ φ (f : Fin m → E.Fld), AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ m (K z x) φ f) O) →
    (∀ x S, AnalyticOnNhd ℂ (fun z => st_Vh E.w (V z) (K z) x S) O) ∧
    ∀ X, Conn E.G X → ∀ φ, AnalyticOnNhd ℂ (fun z => st_K2 E.w (V z) (K z) X φ) O
/-- 8b. Analyticity of the maps 3 to 6 in `(V̂, K⁽²⁾)`, for any (not only affine) analytic families; so 8j can use it with
`A = V - z₀Q`, `k = z₁ K⁽²⁾(V, z₂k)/z₂` and `st_chain3`. The bound uniform in `z` for the derivative under the integral is 7p (1). -/
def Spec8b : Prop := st_lvl3 fun E _ => ∀ (n : ℕ) (O : Set (Fin n → ℂ)) (l : ℝ) (γ : ℂ) (A : (Fin n → ℂ) → E.Pot) (k : (Fin n → ℂ) → E.Act), IsOpen O →
    (∀ z ∈ O, E.Vok E.c γ (A z) ∧ E.K2ok l (k z)) → (∀ x S, AnalyticOnNhd ℂ (fun z => A z x S) O) →
    (∀ X, Conn E.G X → ∀ φ, AnalyticOnNhd ℂ (fun z => k z X φ) O) → ∀ X, Conn E.Gp X → ∀ φ,
    AnalyticOnNhd ℂ (fun z => E.f3 (A z) (k z) X φ) O ∧ AnalyticOnNhd ℂ (fun z => E.fp γ (A z) (k z) X φ) O
/-- 8c. Cauchy's estimate for families of functions of the field, in the Taylor norm: `n` variables, each derivative of order one.
The derivative is smooth in the field. -/
def Spec8c : Prop := ∀ E : st_Env, E.Ok → ∀ (n : ℕ) (r : Fin n → ℝ) (p : Seminorm ℝ E.Fld) (F : (Fin n → ℂ) → E.Fn) (R : E.Fld → ℝ),
    (∀ i, 0 < r i) → (∀ φ, p φ = 0 → φ = 0) → Continuous R →
    (∀ z, (∀ i, ‖z i‖ < r i) → ContDiff ℝ ∞ (F z) ∧ ∀ φ, norm_T p (F z) φ ≤ ENNReal.ofReal (R φ)) →
    (∀ φ, AnalyticOnNhd ℂ (fun z => F z φ) {z | ∀ i, ‖z i‖ < r i}) →
    ContDiff ℝ ∞ (fun φ => iteratedFDeriv ℂ n (fun z => F z φ) 0 fun i => Pi.single i 1) ∧ ∀ φ,
    norm_T p (fun φ => iteratedFDeriv ℂ n (fun z => F z φ) 0 fun i => Pi.single i 1) φ ≤ ENNReal.ofReal (R φ * ∏ i, (r i)⁻¹)
/-- 8d. **(lin2)**: the derivative of `K⁽²⁾` at `K = 0`. -/
def Spec8d : Prop := ∀ E : st_Env, E.Ok → ∀ V : E.Pot, (∀ b : E.Bk, st_I E.w V b 0 ≠ 0) → ∀ k : E.Act, st_Adm k → ∀ X, Conn E.G X → ∀ φ,
    HasDerivAt (fun t : ℂ => st_K2 E.w V (t • k) X φ) (E.Lin V k X φ) 0
/-- 8e. Contraction of the first part for small `Y`, `j ≥ 1`, in the norms of scale `j+1` and regulators of scale `j`. -/
def Spec8e : Prop := st_lvl0 fun E C => 1 ≤ E.j → ∀ V : E.Pot, E.Gd E.c V → ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 →
    ∀ Y, Small E.G Y → ∀ (s : Bool) (φ : E.Fld), E.Tp s (E.Lin1 V k Y) φ ≤
      ENNReal.ofReal (C * (E.L : ℝ)⁻¹ ^ 5 * E.lam s 1 * (1 + E.php s (st_sq Y) φ) ^ 50 * E.R s 2 Y φ)
/-- 8f. The second part is small. -/
def Spec8f : Prop := st_lvl0 fun E _ => 1 ≤ E.j → ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → E.Gd E.c V →
    ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 → ∀ (b : E.Bk) (s : Bool), E.Ba s (E.lam s 1 * E.g ^ (1 / 2 : ℝ)) 1 {b} (E.Lin2 V k {b})
/-- 8l. The linearised activity `Lin V k` is an activity with the bounds of `K2ok`, so that `t • Lin V k` may be put into 7b, 7c, 7p, 7g to 7i, 8b.
For small `Y` from 3d, 4e (powers of the field at regulator power 1), 4f, and 8f; for the other `Y` it is `k`. -/
def Spec8l : Prop := st_lvl1 fun E C => 1 ≤ E.j → ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → E.Gd E.c V →
    ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 → st_Adm (E.Lin V k) ∧
    ∀ X, Conn E.G X → ∀ s, E.Ba s (C * E.lam s 1 * st_A E.q (1 - 1 / 2500) X) 1 X (E.Lin V k X)
/-- 8g. The linear part of Map 3, with `V̂` fixed: sum over small `Y`, large `Y`, and terms with factors `δI`. -/
def Spec8g : Prop := st_lvl0 fun E C => 1 ≤ E.j → ∀ (γ : ℂ) (V : E.Pot), E.Vok E.c γ V → st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V →
    ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 → ∀ X, Conn E.Gp X →
    ContDiff ℝ ∞ (fun φ => deriv (fun t : ℂ => E.f3 V (t • E.Lin V k) X φ) 0) ∧ ∀ s : Bool,
    E.Bdp s (C * (E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 1250) X) (1 / 2) X (fun φ => deriv (fun t : ℂ => E.f3 V (t • E.Lin V k) X φ) 0)
/-- 8h. Maps 4 to 6 do not change the linear part, up to a power of `g`. -/
def Spec8h : Prop := st_lvl0 fun E C => 1 ≤ E.j → ∀ (γ : ℂ) (V : E.Pot), E.Vok E.c γ V → st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V →
    ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 →
    st_Adm (fun X φ => deriv (fun t : ℂ => E.fp γ V (t • E.Lin V k) X φ) 0) ∧
    st_nK E.q 1 E.gp (fun X φ => deriv (fun t : ℂ => E.fp γ V (t • E.Lin V k) X φ) 0) ≤ ENNReal.ofReal (C * (E.L : ℝ)⁻¹)
/-- 8i. The dependence through `Q`, after the cancellation of second order. -/
def Spec8i : Prop := st_lvl3 fun E _ => 1 ≤ E.j → ∀ (γ : ℂ) (V : E.Pot), ‖γ‖ ≤ E.c * E.g ^ 2 → st_DB E.j E.g E.B E.Cp V →
    ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 →
    st_Adm (fun X φ => deriv (fun t : ℂ => E.fp γ (V - t • st_Q E.w V k) (0 : E.Act) X φ) 0) ∧
    st_nK E.q 1 E.gp (fun X φ => deriv (fun t : ℂ => E.fp γ (V - t • st_Q E.w V k) (0 : E.Act) X φ) 0) ≤ ENNReal.ofReal (E.L : ℝ)⁻¹
/-- 8j. The derivative at `K = 0`. -/
def Spec8j : Prop := st_lvl3 fun E _ => ∀ (γ : ℂ) (V : E.Pot), ‖γ‖ ≤ E.c * E.g ^ 2 → st_DB E.j E.g E.B E.Cp V →
    ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 →
    st_nK E.q 1 E.gp (fun X φ => st_der (m := 0) (n := 1) (fun V K => st_oK E.w E.Γ γ V K X φ) V 0 (fun _ => 0) (fun _ => k))
      ≤ ENNReal.ofReal (1 / 64 * (E.L : ℝ) ^ (-1 / 2 : ℝ))
/-- 8k. Integration along a segment of inputs, in the norm of activities. -/
def Spec8k : Prop := ∀ E : st_Env, E.Ok → ∀ (F : ℝ → E.Actp) (F' : ℝ → E.Actp) (M : ℝ), 0 ≤ M →
    (∀ X, Conn E.Gp X → ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => F t X φ) (F' t X φ) t) →
    (∀ X, Conn E.Gp X → ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ ∞ (F' t X)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, st_Adm (F t) ∧ st_nK E.q 1 E.gp (F' t) ≤ ENNReal.ofReal M) →
    st_nK E.q 1 E.gp (F 1 - F 0) ≤ ENNReal.ofReal M
/-- 8m. The activity-valued form of 8c for the step, in the complex domain: derivatives of `K₊` along affine directions are activities, with the
Cauchy bound for a common bound `M` of `K₊` on the polydisc. `SpecT_bdD` is this with 7j and the radii `e g/(2(m+1))`, `e g^{9/4}/(2(n+1))`. -/
def Spec8m : Prop := ∀ E : st_Env, E.Ok → ∀ (n : ℕ) (r : Fin n → ℝ) (F : (Fin n → ℂ) → E.Actp) (M : ℝ), 0 ≤ M → (∀ i, 0 < r i) →
    (∀ z, (∀ i, ‖z i‖ < r i) → st_Adm (F z) ∧ st_nK E.q 1 E.gp (F z) ≤ ENNReal.ofReal M) →
    (∀ X, Conn E.Gp X → ∀ φ, AnalyticOnNhd ℂ (fun z => F z X φ) {z | ∀ i, ‖z i‖ < r i}) →
    st_Adm (fun X φ => iteratedFDeriv ℂ n (fun z => F z X φ) 0 fun i => Pi.single i 1) ∧
    st_nK E.q 1 E.gp (fun X φ => iteratedFDeriv ℂ n (fun z => F z X φ) 0 fun i => Pi.single i 1) ≤ ENNReal.ofReal (2 * M * ∏ i, (r i)⁻¹)
-- `SpecT_bdK`, `SpecT_bdD`, `SpecT_contr`, `SpecT_dfK` are also proved in this package.
end Rg
