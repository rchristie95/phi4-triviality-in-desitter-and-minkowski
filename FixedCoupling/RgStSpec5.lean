import FixedCoupling.RgStSpecU
/-!
# Package 5: Gaussian integrals of regulated functions, regulators at the next scale (T3, T4 for the model)
`E.Sup q r Y φ ζ` is the majorant with interpolation.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
/-- 5a. The majorant is integrable. The power `q` becomes `8q`; the constant per block does not depend on `L`. -/
def Spec5a : Prop := ∀ q r : ℝ, 1 ≤ q → 0 ≤ r → st_lvl0 fun E C => ∀ (Y : Finset E.Bk) (φ : E.Fld),
    ∫⁻ ζ, E.Sup q r Y φ (WithLp.ofLp ζ) ∂(st_P E.Γ) ≤ ENNReal.ofReal (C ^ Y.card * E.R true (8 * q) Y φ)
/-- 5b. Moments at `ℓ`, for zero external field. -/
def Spec5b : Prop := ∀ q r : ℝ, 0 ≤ q → 0 ≤ r → st_lvl0 fun E C => ∀ Y : Finset E.Bk,
    ∫⁻ ζ, ENNReal.ofReal (∏ b ∈ Y, (Real.exp (q * E.nz E.j b (WithLp.ofLp ζ) ^ 2) * (1 + E.nz E.j b (WithLp.ofLp ζ)) ^ r *
      (1 + E.nz (E.j + 1) b (WithLp.ofLp ζ)) ^ r)) ∂(st_P E.Γ) ≤ ENNReal.ofReal (C ^ Y.card)
/-- 5c. The integral of a jointly smooth function with this majorant is smooth, and every Taylor norm goes under the integral. -/
def Spec5c : Prop := ∀ q r : ℝ, 1 ≤ q → 0 ≤ r → st_lvl0 fun E _ => ∀ (Y : Finset E.Bk) (M : E.Fld → ℝ) (H : E.Fld → E.Fld → ℂ),
    Continuous M → (∀ φ, 0 ≤ M φ) → ContDiff ℝ ∞ (fun p : E.Fld × E.Fld => H p.1 p.2) →
    (∀ φ ζ, E.T' true (fun ψ => H ψ ζ) φ ≤ ENNReal.ofReal (M φ) * E.Sup q r Y φ ζ) →
    (∀ φ, Integrable (fun ζ => H φ (WithLp.ofLp ζ)) (st_P E.Γ)) ∧ ContDiff ℝ ∞ (fun φ => ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ)) ∧
    ∀ (s : Bool) (φ : E.Fld), E.T' s (fun φ => ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ)) φ ≤ ∫⁻ ζ, E.T' s (fun ψ => H ψ (WithLp.ofLp ζ)) φ ∂(st_P E.Γ) ∧
      E.Tp s (fun φ => ∫ ζ, H φ (WithLp.ofLp ζ) ∂(st_P E.Γ)) φ ≤ ∫⁻ ζ, E.Tp s (fun ψ => H ψ (WithLp.ofLp ζ)) φ ∂(st_P E.Γ)
/-- 5d. The noise is symmetric, and invariant under lattice isometries. -/
def Spec5d : Prop := ∀ E : st_Env, E.Ok → ∀ F : E.Fld → ℂ, ∫ ζ, F (-WithLp.ofLp ζ) ∂(st_P E.Γ) = ∫ ζ, F (WithLp.ofLp ζ) ∂(st_P E.Γ) ∧
    ∀ T : sY_Sym 4, ∫ ζ, F (fun x => WithLp.ofLp ζ (st_act T x)) ∂(st_P E.Γ) = ∫ ζ, F (WithLp.ofLp ζ) ∂(st_P E.Γ)
/-- 5e. Factorisation over the components of the closure. -/
def Spec5e : Prop := ∀ E : st_Env, E.Ok → ∀ (X : Finset E.Bp) (F : Finset E.Bp → E.Fld → ℂ),
    (∀ Z ∈ comps E.Gp X, Measurable (F Z) ∧ norm_Dep (F Z) (norm_nbU (st_nb 15) (st_pre Z))) →
    ∫ ζ, ∏ Z ∈ comps E.Gp X, F Z (WithLp.ofLp ζ) ∂(st_P E.Γ) = ∏ Z ∈ comps E.Gp X, ∫ ζ, F Z (WithLp.ofLp ζ) ∂(st_P E.Γ)
/-- 5f. **Lemma `lem:absorb`** with mixed decay: `𝒢_j^{(q)}` on `Y`, the quadratic decay of 4i on the rest of `X`. -/
def Spec5f : Prop := ∀ q : ℝ, 1 ≤ q → st_lvl0 fun E C => ∀ (X : Finset E.Bp) (Y : Finset E.Bk), Y ⊆ st_pre X → ∀ φ : E.Fld,
    Real.exp (C⁻¹ * ∑ B ∈ X, E.PB B φ ^ 2) * Real.exp (-3 * E.q.κ * E.u2 (st_pre X \ Y) φ) * E.R true q Y φ ≤ C ^ X.card * E.Rp true (1 / 2) X φ
/-- 5g. Zero field is enough at `ℓ₊` (gluing at scale `j+1`), with the gain `g^{19/8}`, better than `g^{9/4}`. -/
def Spec5g : Prop := st_lvl0 fun E C => ∀ (X : Finset E.Bp) (F : E.Fn), ContDiff ℝ ∞ F → norm_Dep F (st_sq X) → ∀ M M' γ : ℝ, 0 ≤ M → 0 ≤ M' →
    1 / 2 ≤ γ → γ ≤ 4 → E.Tp false F 0 ≤ ENNReal.ofReal M → E.Bap true M' γ X F → E.Bap false (C * (M + E.g ^ (19 / 8 : ℝ) * M')) γ X F
/-- 5h. Regulators: products over disjoint sets, monotone in the power, at least the decay; norms at scale `j+1` against scale `j`. -/
def Spec5h : Prop := ∀ E : st_Env, E.Ok → (∀ (s : Bool) (q : ℝ) (X Y : Finset E.Bk) φ, Disjoint X Y → E.R s q (X ∪ Y) φ = E.R s q X φ * E.R s q Y φ) ∧
    (∀ (s : Bool) (q : ℝ) (X Y : Finset E.Bp) φ, Disjoint X Y → E.Rp s q (X ∪ Y) φ = E.Rp s q X φ * E.Rp s q Y φ) ∧
    (∀ (s : Bool) (q q' : ℝ) (X : Finset E.Bk) φ, 0 < q → q ≤ q' → E.R s q X φ ≤ E.R s q' X φ) ∧
    (∀ (s : Bool) (q q' : ℝ) (X : Finset E.Bp) φ, 0 < q → q ≤ q' → E.Rp s q X φ ≤ E.Rp s q' X φ) ∧
    (∀ (s : Bool) (F : E.Fn) φ, E.Tp s F φ ≤ E.T' s F φ) ∧
    ∀ (B : E.Bp), ∀ b ∈ st_pre {B}, ∀ φ, st_nb 15 b ⊆ st_nb 15 B ∧ 1 + E.ph true (st_nb 15 b) φ ≤ E.PB B φ
/-- 5i. Powers of `1 + ‖φ‖` cost `½ → 1` in the regulator, with a constant independent of `L`. -/
def Spec5i : Prop := ∀ k : ℕ, st_lvl0 fun E C => ∀ (s : Bool) (X : Finset E.Bp) (B : E.Bp), B ∈ X → ∀ φ,
    (1 + E.php s (st_nb 15 B) φ) ^ k * E.Rp s (1 / 2) X φ ≤ C * E.Rp s 1 X φ
end Rg
