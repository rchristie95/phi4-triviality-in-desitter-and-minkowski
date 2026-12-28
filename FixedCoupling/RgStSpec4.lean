import FixedCoupling.RgStSpecU
/-!
# Package 4: size of the potentials, stability (Steps 3, 4, 4a, first part of 5)
Losses that contain `C_L` or `B` come with a positive power of `g` and are written as a smaller power of `g`, so that the prefactor is of level 0.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
/-- `1 + ‖φ‖_{𝔥,Φ(b^□)}`. -/
noncomputable def st_Env.pf (E : st_Env) (b : E.Bk) (φ : E.Fld) : ℝ := 1 + E.ph true (st_nb 15 b) φ
/-- 4a. The background coefficient is of order `g²`. -/
def Spec4a : Prop := st_lvl1 fun E C => ∀ (γ : ℂ) (Vb : E.Pot) (Kb : E.Act), st_Bg E.q E.g E.Cp (8 * E.r) E.w E.Γ Vb Kb γ → ‖γ‖ ≤ C * E.g ^ 2
/-- 4m. The complex domain consists of good potentials. To be proved first: it depends on nothing and is used by 3g, 3h, 4b, 4f, 8. -/
def Spec4m : Prop := st_lvl1 fun E C => ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → E.Gd C V
/-- 4b. The potentials that occur are good. `c` is the constant of 4a. -/
def Spec4b : Prop := st_lvl1 fun E C => ∀ (l : ℝ) (V : E.Pot) (K : E.Act), E.In l V K → ∀ γ : ℂ, ‖γ‖ ≤ E.c * E.g ^ 2 →
    E.Vok C γ (st_Vh E.w V K) ∧ E.Vok C γ V
/-- 4c. Stability along the segment (Lemma `lem:segment`), for all powers `k` of `p(b,φ_t)`. -/
def Spec4c : Prop := ∀ k : ℕ, st_lvl0 fun E C => ∀ A A' : E.Pot, E.Gd E.c A → E.Gd E.c A' → ∀ (b : E.Bk) (φ ζ : E.Fld) (t : unitInterval),
    ENNReal.ofReal (E.pb b (φ + (t : ℝ) • ζ) ^ k) *
      E.T' true (fun ψ => Complex.exp (-((1 - (t : ℝ) : ℝ) * st_Vb A b ψ + ((t : ℝ) : ℂ) * st_Vb A' b (ψ + ζ)))) φ ≤
    ENNReal.ofReal (C * E.R true 1 {b} (φ + (t : ℝ) • ζ) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) *
      Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2))
/-- 4d. The same at `ℓ` and zero field. -/
def Spec4d : Prop := st_lvl0 fun E C => ∀ A A' : E.Pot, E.Gd E.c A → E.Gd E.c A' → ∀ (b : E.Bk) (ζ : E.Fld) (t : unitInterval),
    E.T' false (fun ψ => Complex.exp (-((1 - (t : ℝ) : ℝ) * st_Vb A b ψ + ((t : ℝ) : ℂ) * st_Vb A' b (ψ + ζ)))) 0 ≤
      ENNReal.ofReal (C * Real.exp (E.g ^ (1 / 2 : ℝ) * E.nz E.j b ζ ^ 2))
/-- 4e. **(stab)** for `I`, `j ≥ 1`, with powers of the field, and for `e^{-V(b)}`. -/
def Spec4e : Prop := ∀ k : ℕ, st_lvl0 fun E C => 1 ≤ E.j → ∀ A : E.Pot, E.Gd E.c A → ∀ (b : E.Bk) (s : Bool) (φ : E.Fld),
    ENNReal.ofReal ((1 + E.ph s (st_nb 15 b) φ) ^ k) *
      (E.T' s (st_I E.w A b) φ + E.T' s (fun ψ => Complex.exp (-st_Vb A b ψ)) φ) ≤ ENNReal.ofReal (C * E.R s 1 {b} φ)
/-- 4n. **(stab) at scale `j+1`**, for `e^{-A(B)}` and `e^{-A(B)}(1+W₊[A](B))`, with room in the regulator. Not an instance of 4e, since `Ok` at `j+1`
would need `j+2 < N`. Prove 4c, 4e, 4n from one core lemma for a scale `i ≤ j+1` with free `κ'`, `l'`; no condition on `j`, as `j+1 ≥ 1`. -/
def Spec4n : Prop := ∀ k : ℕ, st_lvl0 fun E C => ∀ A : E.Pot, E.Gdp E.c A → ∀ (B : E.Bp) (s : Bool) (φ : E.Fld),
    ENNReal.ofReal ((1 + E.php s (st_nb 15 B) φ) ^ k) *
      (E.Tp s (st_I (E.w + E.Γ) A B) φ + E.Tp s (fun ψ => Complex.exp (-st_Vb A B ψ)) φ) ≤ ENNReal.ofReal (C * E.Rp s (1 / 2) {B} φ)
/-- 4f. `I^{-X}` near zero field. -/
def Spec4f : Prop := st_lvl0 fun E C => ∀ A : E.Pot, E.Gd E.c A → ∀ (X : Finset E.Bk) (s : Bool), Small E.G X →
    (∀ b : E.Bk, st_I E.w A b 0 ≠ 0) ∧ E.T' s (fun φ => (∏ b ∈ X, st_I E.w A b φ)⁻¹) 0 ≤ ENNReal.ofReal C
/-- 4g. **(dV)**, with `U = fU A`. -/
def Spec4g : Prop := st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (b : E.Bk) (ζ : E.Fld),
    (∀ (φ : E.Fld) (t : unitInterval), E.T' true (fun ψ => st_Vb A b (ψ + ζ) - st_Vb (E.fU A) b ψ) φ ≤ ENNReal.ofReal
      (C * E.ep true * E.pb b (φ + (t : ℝ) • ζ) ^ 4 * (1 + E.nz E.j b ζ) ^ 4 * Real.exp (E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2))) ∧
    E.T' false (fun ψ => st_Vb A b (ψ + ζ) - st_Vb (E.fU A) b ψ) 0 ≤ ENNReal.ofReal (C * E.ep false * (1 + E.nz E.j b ζ) ^ 4)
/-- 4h. Many factors `W₊[U](b)`, `b ⊂ B` (Lemma `lem:manyW` for the model); each factor of the second product gives `ε(𝔥)`. -/
def Spec4h : Prop := st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (B : E.Bp) (S₁ S₂ : Finset E.Bk),
    S₁ ⊆ st_pre {B} → S₂ ⊆ st_pre {B} → Disjoint S₁ S₂ → ∀ (s : Bool) (φ : E.Fld),
    (∏ b ∈ S₁, (1 + E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ)) * ∏ b ∈ S₂, E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ ≤
      ENNReal.ofReal ((C * E.ep s) ^ S₂.card * Real.exp (E.g ^ (1 / 50 : ℝ) * (1 + E.php s (st_nb 15 B) φ)))
/-- 4i. The product of `Ĩ(b)` over any part of a block `B`, estimated at once: the constant does not depend on `L`,
and the quadratic decay `3κ₀` on that part is kept. At `ℓ₊` for zero field. The same for the product of `e^{-U(b)}` alone (it does not follow,
since `1 + W₊` can vanish); Map 5 needs it. -/
def Spec4i : Prop := st_lvl0 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (B : E.Bp) (S : Finset E.Bk), S ⊆ st_pre {B} →
    (∀ φ, E.Tp true (∏ b ∈ S, E.fIt A b) φ ≤
      ENNReal.ofReal (C * Real.exp (-3 * E.q.κ * E.u2 S φ) * Real.exp (E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2))) ∧
    E.Tp false (∏ b ∈ S, E.fIt A b) 0 ≤ ENNReal.ofReal C ∧
    (∀ φ, E.Tp true (∏ b ∈ S, fun ψ => Complex.exp (-st_Vb (E.fU A) b ψ)) φ ≤
      ENNReal.ofReal (C * Real.exp (-3 * E.q.κ * E.u2 S φ) * Real.exp (E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2))) ∧
    E.Tp false (∏ b ∈ S, fun ψ => Complex.exp (-st_Vb (E.fU A) b ψ)) 0 ≤ ENNReal.ofReal C
/-- 4j. `Ĩ^B`, `I⁺(B)`, `e^{-V₊(B)}`, `I₊(B)` and the difference `Ĩ^B - I⁺(B)` (Map 5) at scale `j+1`. -/
def Spec4j : Prop := (st_lvl0 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (B : E.Bp) (s : Bool),
      E.Bdp s C (1 / 2) {B} (E.fItB A B) ∧ E.Bdp s C (1 / 2) {B} (st_I (E.w + E.Γ) (E.fU A) B) ∧
      E.Bdp s C (1 / 2) {B} (fun φ => Complex.exp (-st_Vb (E.fV γ A) B φ))) ∧
    st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (B : E.Bp) (s : Bool),
      E.Bdp s (C * E.ep s ^ 4) (1 / 2) {B} (fun φ => E.fItB A B φ - st_I (E.w + E.Γ) (E.fU A) B φ)
/-- 4k. **(Dsize)**. -/
def Spec4k : Prop := st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (B : E.Bp) (s : Bool),
    E.Bdp s (C * if s then E.g ^ (3 / 2 : ℝ) else (1 + E.B) * E.g ^ 3) (1 / 2) {B} (E.fD γ A B)
/-- The gain of `e^{δu+γN} - 1`. -/
noncomputable def C_e (E : st_Env) : ℝ := E.g ^ (1 / 2 : ℝ)
/-- 4l. The exponentials of Map 6 cost at most 2 per block and the power `½ → 1` of the regulator. -/
def Spec4l : Prop := st_lvl0 fun E _ => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (X : Finset E.Bp) (F : E.Fn), ContDiff ℝ ∞ F → ∀ (s : Bool) (M : ℝ),
    0 ≤ M → E.Bdp s M (1 / 2) X F →
    E.Bdp s (M * 2 ^ X.card) 1 X (fun φ => Complex.exp (st_VX (st_cst (E.fU A) + st_gN γ) (st_sites X) φ) * F φ) ∧
    E.Bdp s (C_e E * M * X.card * 2 ^ X.card) 1 X
      (fun φ => (Complex.exp (st_VX (st_cst (E.fU A) + st_gN γ) (st_sites X) φ) - 1) * F φ)
-- `SpecT_bdV` and `SpecT_dfV` are also proved in this package.
end Rg
