import FixedCoupling.RgStSpecU
/-!
# Package 7: third order, and the rough bound of all maps (Steps 5 and 6)
`ξ = 1/625`. Powers of `A`: `K⁽²⁾` `1-ξ/4 = 1-1/2500`, `K⁽³⁾` `1+ξ/2 = 1+1/1250`, `K⁽⁴⁾` `1+ξ/3 = 1+1/1875`, `K⁽⁵⁾` `1+ξ/5 = 1+1/3125`, `K₊` `1+ξ/16 = 1+1/10000`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
/-- `ϖ(X) = ∑_{B ⊂ X} Ĩ^X ϖ_B(X)`, the `J` of Map 4. -/
noncomputable def st_Env.fJ (E : st_Env) (A : E.Pot) (X : Finset E.Bp) : E.Fn := alg_J (Small E.Gp) (E.fItB A) (st_vpi E.Γ A) X
/-- 7a. Maps 1 and 2: bound of `K⁽²⁾`. -/
def Spec7a : Prop := st_lvl1 fun E C => ∀ (l : ℝ) (V : E.Pot) (K : E.Act), E.In l V K → ({ E with c := C } : st_Env).K2ok l (st_K2 E.w V K)
/-- 7p. **The pointwise majorant** of the integrand of Map 3, with fixed powers `q`, `r`. (1) Jointly smooth, and in the norm of scale `j` at most
`M(φ) · Sup`, with `M` independent of `A`, `k`: the hypothesis of 5c, and a bound uniform in complex parameters for 8b. (2) The sharp bound in the
norm of scale `j+1` at `𝔥₊`. (3) The same at `(ℓ₊,0)`. From 7p: 7b by 5c; 7c by 5a, 5b, 5c, 4i, 5f. -/
def Spec7p : Prop := ∃ q r : ℝ, 1 ≤ q ∧ 0 ≤ r ∧ st_lvl1 fun E C => ∀ (l : ℝ) (Y W : Finset E.Bk), W ⊆ Y →
    (∃ M : E.Fld → ℝ, Continuous M ∧ (∀ φ, 0 ≤ M φ) ∧ ∀ (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k →
      ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => (∏ b ∈ Y \ W, E.dI A b p.1 p.2) * ext E.G k W (p.1 + p.2)) ∧
      ∀ φ ζ, E.T' true (fun ψ => (∏ b ∈ Y \ W, E.dI A b ψ ζ) * ext E.G k W (ψ + ζ)) φ ≤ ENNReal.ofReal (M φ) * E.Sup q r Y φ ζ) ∧
    ∀ (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k →
      (∀ φ ζ, E.Tp true (fun ψ => (∏ b ∈ Y \ W, E.dI A b ψ ζ) * ext E.G k W (ψ + ζ)) φ ≤
        ENNReal.ofReal ((C * E.ep true) ^ (Y \ W).card * (∏ S ∈ comps E.G W, (C * E.lam true l * st_A E.q (1 - 1 / 2500) S)) *
          Real.exp (E.g ^ (1 / 100 : ℝ) * ∑ B ∈ Y.image st_up, E.PB B φ ^ 2)) * E.Sup q r Y φ ζ) ∧
      ∀ ζ, E.Tp false (fun ψ => (∏ b ∈ Y \ W, E.dI A b ψ ζ) * ext E.G k W (ψ + ζ)) 0 ≤
        ENNReal.ofReal ((C * E.ep false) ^ (Y \ W).card * (∏ S ∈ comps E.G W, (C * E.lam false l * st_A E.q (1 - 1 / 2500) S)) *
          ∏ b ∈ Y, (Real.exp (q * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ r * (1 + E.nz (E.j + 1) b ζ) ^ r))
/-- 7b. One term of Map 3: integrable, smooth. -/
def Spec7b : Prop := st_lvl3 fun E _ => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k →
    ∀ (X : Finset E.Bp) (Y W : Finset E.Bk), Y.image st_up = X → W ⊆ Y → ContDiff ℝ ∞ (E.m3 A k X Y W) ∧
    ∀ φ, Integrable (fun ζ => (∏ b ∈ Y \ W, E.dI A b φ (WithLp.ofLp ζ)) * ext E.G k W (φ + WithLp.ofLp ζ)) (st_P E.Γ)
/-- 7c. **(general)**. -/
def Spec7c : Prop := st_lvl1 fun E C => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k →
    ∀ (X : Finset E.Bp) (Y W : Finset E.Bk), Y.image st_up = X → W ⊆ Y → ∀ s : Bool,
    E.Bdp s (C ^ X.card * (C * E.ep s) ^ (Y \ W).card * ∏ S ∈ comps E.G W, (C * E.lam s l * st_A E.q (1 - 1 / 2500) S)) (1 / 2) X (E.m3 A k X Y W)
/-- 7d. **(one)** and **(two)**, summed over a coarse polymer: the exact form of the terms with at most two `δI` and no `K`, as an identity
with a remainder in which every term has at least three small factors. Here only the bound of the difference is stated: **(third)**. -/
def Spec7d : Prop := st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ X, Conn E.Gp X → ∀ s : Bool,
    E.Bdp s (C * E.ep s ^ 3) (1 / 2) X
      (∑ Y ∈ univ.filter (fun Y : Finset E.Bk => Y.image st_up = X ∧ Y.card ≤ 2), E.m3 A (0 : E.Act) X Y ∅ - E.fJ A X)
/-- 7e. `ϖ` and its products with `Ĩ`. -/
def Spec7e : Prop := st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ X, Small E.Gp X → ∀ B ∈ X, ∀ s : Bool,
    E.Bdp s (C * E.ep s ^ 2) (1 / 2) X ((∏ B' ∈ X, E.fItB A B') * st_vpi E.Γ A B X)
/-- 7f. Bound of `K⁽³⁾ - ϖ`. From here to 7j the level is `R`: the constant may depend on `ϱ`, but not on `e`, because each map needs
`C (ε³ + λ_𝔥) ≤ ϱ^{16a}` with the constant `C` of the preceding one, and `λ_𝔥 ≤ e` only (`st_lvlR_e`). -/
def Spec7f : Prop := st_lvlR fun E C => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → ∀ X, Conn E.Gp X → ∀ s : Bool,
    E.Bdp s (C * (E.ep s ^ 3 + E.lam s l) * st_A E.q (1 + 1 / 1250) X) (1 / 2) X (E.f3 A k X - E.fJ A X)
/-- 7g. Map 4. -/
def Spec7g : Prop := st_lvlR fun E C => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → ∀ X, Conn E.Gp X → ∀ s : Bool,
    E.Bdp s (C * (E.ep s ^ 3 + E.lam s l) * st_A E.q (1 + 1 / 1875) X) (1 / 2) X (E.f4 A k X)
/-- 7h. Map 5. -/
def Spec7h : Prop := st_lvlR fun E C => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → ∀ X, Conn E.Gp X → ∀ s : Bool,
    E.Bdp s (C * (E.ep s ^ 3 + E.lam s l) * st_A E.q (1 + 1 / 3125) X) (1 / 2) X (E.f5 A k X)
/-- 7i. **(rough)** in terms of `V̂`, `K⁽²⁾`, with the better weight `A₊^{1+ξ/16}`. Map 6 at `𝔥₊` and at `(ℓ₊,0)`, then the gluing 5g. -/
def Spec7i : Prop := st_lvlR fun E C => ∀ (l : ℝ) (γ : ℂ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k →
    st_nK E.q (1 + 1 / 10000) E.gp (E.fp γ A k) ≤ ENNReal.ofReal (C * ((1 + E.B) ^ 3 * E.g ^ 3 + l))
/-- 7j. **(rough)** in terms of the input. `c` is the constant of 4a. -/
def Spec7j : Prop := st_lvlR fun E C => ∀ (l : ℝ) (γ : ℂ) (V : E.Pot) (K : E.Act), ‖γ‖ ≤ E.c * E.g ^ 2 → E.In l V K →
    st_nK E.q (1 + 1 / 10000) E.gp (st_Kp E.w E.Γ γ V K) ≤ ENNReal.ofReal (C * ((1 + E.B) ^ 3 * E.g ^ 3 + l))
end Rg
