import FixedCoupling.RgSmDef1
import FixedCoupling.RgNw9

/-!
# From the lattice to the macroscopic torus, part 2: the coarse field and the statements of agent 1 (dictionary, local propagator)

Everything at the exponent `k = 1/2 - 1/100` (`sh_k`). Notation of `annulus.md`: `C = (-Δ+m²)⁻¹`, `C₁ = C - w_{J+m}`, `𝔨 = C₁C⁻¹`, `𝔇 = C₁ - C₁C⁻¹C₁`, `Λ⁻¹ = a L^{J+m}`, `R_b² = 𝖫^{-4e}`,
`A² = 𝖫^{5/8}`, `r₁² = 𝖫`, `η = ĝΛ²`. Matrices are in lattice units, two-point functions and weights in macroscopic units. "Up to powers of `log 𝖫`" is `sm_pl a n = (log 𝖫)^n`.
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped NNReal Matrix
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- `(log 𝖫)^n`. -/
noncomputable def sm_pl (a : ℝ) (n : ℕ) : ℝ := Real.log (bx_LL a) ^ n
/-- `R_b = 𝖫^{-2e}`, `A = 𝖫^{5/16}`. -/
noncomputable def sm_Rb (a : ℝ) : ℝ := √(sh_Rb2 a)
noncomputable def sm_A (a : ℝ) : ℝ := √(sh_A2 a)
/-- The sum over all pairings of the letters `i`, with `H i j` for a pair (symmetrised by `max`). -/
noncomputable def sm_W {n : ℕ} (H : Fin n → Fin n → ℝ) : ℝ := nw_W (Sym2.lift ⟨fun i j => max (H i j) (H j i), fun i j => max_comm _ _⟩) univ

namespace sm_Fam
variable (F : sm_Fam) (a t : ℝ)
/-- The number `m` of scales of the last step. -/
noncomputable def m : ℕ := F.mm sh_k a
/-- `Λ⁻¹`, `Λ` and `η = ĝΛ²`. -/
noncomputable def Li : ℝ := a * (F.L : ℝ) ^ (F.J a + F.m a)
noncomputable def Lam : ℝ := (F.Li a)⁻¹
noncomputable def eta : ℝ := F.G a * F.Lam a ^ 2
/-- The distance on the torus, in macroscopic units (`ℓ¹`). -/
noncomputable def dst (x y : F.Site a) : ℝ := a * cov_len (y - x)
/-- `C`, `C₁`, `𝔨`, `𝔇` in lattice units. -/
noncomputable def C0 : Matrix (F.Site a) (F.Site a) ℝ := cov_C (F.L ^ F.N a) 0 (F.m2 a)
noncomputable def C1 : Matrix (F.Site a) (F.Site a) ℝ := F.C0 a - (F.par a).w (F.J a + F.m a)
noncomputable def kk : Matrix (F.Site a) (F.Site a) ℝ := F.C1 a * (F.C0 a)⁻¹
noncomputable def DD : Matrix (F.Site a) (F.Site a) ℝ := F.C1 a - F.C1 a * (F.C0 a)⁻¹ * F.C1 a
/-- `c = C₁(0)` in macroscopic units. -/
noncomputable def cc : ℝ := F.C1 a 0 0 / a ^ 2
/-- `Z₁` after the last step. -/
noncomputable def Z1 (χ : F.Fld a) : ℝ := sh_Z1 (F.par a) (F.m a) (F.fl a t).1 (F.fl a t).2 χ
/-- **The law of the coarse field `χ`** (lattice units): density `exp(-½ χ C₁⁻¹ χ) Z₁(χ)`. -/
noncomputable def law : Measure (F.Fld a) := sh_coarse (F.C1 a)⁻¹ (F.Z1 a t)
/-- The law of the spins `φ`. -/
noncomputable def mu : Measure (F.Fld a) := (F.T 0).P F.l F.νc a t
/-- `∫ f χ` for a lattice field `χ` and a macroscopic weight `f`. -/
noncomputable def lin (f : F.Site a → ℝ) (χ : F.Fld a) : ℝ := a ^ 3 * ∑ x, f x * χ x
/-- `Ω³`, the weight of `X`. -/
noncomputable def O3 (x : F.Site a) : ℝ := F.Om a x ^ 3
/-- `∫ f`. -/
noncomputable def I (f : F.Site a → ℝ) : ℝ := a ^ 4 * ∑ x, f x
/-- `G(x,y) = ⟨φ'_x φ'_y⟩/a²`. -/
noncomputable def G2 (x y : F.Site a) : ℝ := (∫ φ, φ x * φ y ∂F.mu a t) / (F.ra a * a ^ 2)
/-- `Ḡ = |𝔨| G |𝔨|ᵀ + |𝔇|`. -/
noncomputable def Gb (x y : F.Site a) : ℝ := ∑ u, ∑ v, |F.kk a x u| * F.G2 a t u v * |F.kk a y v| + |F.DD a x y| / a ^ 2
/-- `∬ |f| G |f'|` and `∬ |f| Ḡ |f'|`. -/
noncomputable def GG (f f' : F.Site a → ℝ) : ℝ := a ^ 8 * ∑ x, ∑ y, |f x| * F.G2 a t x y * |f' y|
noncomputable def GGb (f f' : F.Site a → ℝ) : ℝ := a ^ 8 * ∑ x, ∑ y, |f x| * F.Gb a t x y * |f' y|
/-- `𝔨ᵀh` for a lattice weight `h`, and the kernel `|𝔨ᵀh| G |𝔨ᵀh'| + |h 𝔇 h'|` of the linear forms `∑ h χ`, `∑ h' χ` in lattice units. The absolute value is taken AFTER `𝔨`, `𝔇` are applied:
for `h` = a difference of a point mass this keeps the factor `Λ^{|β|}`. -/
noncomputable def kf (h : F.Site a → ℝ) (u : F.Site a) : ℝ := ∑ x, h x * F.kk a x u
noncomputable def GGk (h h' : F.Site a → ℝ) : ℝ := a ^ 2 * (∑ u, ∑ v, |F.kf a h u| * F.G2 a t u v * |F.kf a h' v|) + |∑ x, ∑ y, h x * F.DD a x y * h' y|
/-- `‖f‖_p` for the coarse field. -/
noncomputable def nrm (p : ℝ) (f : F.Fld a → ℝ) : ℝ := (∫ χ, |f χ| ^ p ∂F.law a t) ^ (1 / p)
end sm_Fam

/-! ## 1. The dictionary (agent 1) -/
/-- **Units, the law of the coarse field, the noise, the kernels.** Newman's inequality (N) is not a field any more: it follows from `law` and `pd` (`RgSmNew`): `sm_newk` for arbitrary linear forms of `χ`, so also for
`∇^βχ(y)`, with the kernel `GGk`; `sm_new` for `F.lin` with `F.GGb`. -/
structure sm_Dict (F : sm_Fam) : Prop where
  /-- `C₁` is invertible, so `sh_coarse C₁⁻¹ Z₁` is meaningful and `C₁⁻¹ C₁ f = f`; `𝔇` is a covariance. -/
  pd : ∀ᶠ a in 𝓝[>] 0, (F.C1 a).PosDef ∧ (F.DD a).PosSemidef
  /-- `𝔨`, `𝔇` have range `C/Λ`, `|𝔨| ≤ CΛ⁴`, `|𝔇| ≤ CΛ²` (lattice units: `S = L^{J+m}`). -/
  kb : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, let S := (F.L : ℝ) ^ (F.J a + F.m a); ∀ x y,
    |F.kk a x y| ≤ C / S ^ 4 ∧ (F.kk a x y ≠ 0 → (cov_len (y - x) : ℝ) ≤ C * S) ∧ |F.DD a x y| ≤ C / S ^ 2 ∧ (F.DD a x y ≠ 0 → (cov_len (y - x) : ℝ) ≤ C * S)
  /-- The same with differences in both variables, factor `Λ` each. Theorem J (`sh_J.J1`) contains the fields `∇^βχ`, `|β| ≤ P+6`, and `sh_SmDir` asks for `P` differences of a direction `𝔨g`. -/
  kd : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, let S := (F.L : ℝ) ^ (F.J a + F.m a); ∀ n ≤ 4 * F.q.P + 6, ∀ n' ≤ 4 * F.q.P + 6, ∀ (w : Fin n → Fin 4 × Bool) (w' : Fin n' → Fin 4 × Bool) (x y : F.Site a),
    |norm_diffs w (fun z => F.kk a z y) x| ≤ C / S ^ (4 + n) ∧ |norm_diffs w (fun z => norm_diffs w' (F.DD a z) y) x| ≤ C / S ^ (2 + n + n')
  /-- `|∇ⁿC₁(x)| ≤ C min(Λ,|x|⁻¹)^{2+n}`; `C₁` is translation invariant and symmetric. (`cov_lemma1b_torus` needs `n + 7 ≤ 2 Nc`.) -/
  c1 : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, let S := (F.L : ℝ) ^ (F.J a + F.m a); (∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y) ∧ (F.C1 a).IsSymm ∧
    ∀ n ≤ 8 * F.q.P + 16, ∀ (w : Fin n → Fin 4 × Bool) (x : F.Site a), |norm_diffs w (F.C1 a 0) x| ≤ C / max S (cov_len x : ℝ) ^ (2 + n)
  /-- The normalising integral converges and is positive. (Without this `sh_coarse` is `0`.) -/
  int : ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → Integrable (fun χ : F.Fld a => Real.exp (-(χ ⬝ᵥ (F.C1 a)⁻¹.mulVec χ) / 2) * F.Z1 a t χ) ∧
    0 < ∫ χ : F.Fld a, Real.exp (-(χ ⬝ᵥ (F.C1 a)⁻¹.mulVec χ) / 2) * F.Z1 a t χ
  /-- **The relation of `Z₁` to the spins**: `χ = 𝔨φ' + ξ`, `φ' = φ/√r_a`, `ξ` an independent centred Gaussian field with covariance `𝔇`. -/
  law : ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → IsProbabilityMeasure (F.law a t) ∧
    F.law a t = ((F.mu a t).prod (st_P (F.DD a))).map fun o => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2
  mom : ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → ∀ n : ℕ, Integrable (fun χ => ‖χ‖ ^ n) (F.law a t)

/-! ## 2. The local propagator (agent 1) -/
/-- **Lemma 1 of `annulus.md`**, data: `C₁⁻¹ u_x = δ_x - J_x`, both of range `C R`, `J ≥ 0` of mass `≈ 1`, `|u| ≤ C min(Λ²,|·|⁻²)`. In lattice units, so `J_x(y)/a⁴` and `u_x(y)/a²` are the macroscopic
kernels. (`n + 2 ≤ P` differences of `J` are enough for Prop. S. `u` needs all `n ≤ P`, because it is a direction in Theorem J: `sh_SmDir`; they come from `u = C₁(δ - J)`, all differences on `C₁`.) -/
structure sm_LP (F : sm_Fam) (a R C : ℝ) (J u : F.Site a → F.Site a → ℝ) : Prop where
  eq : ∀ x y, (F.C1 a)⁻¹.mulVec (u x) y = (if y = x then 1 else 0) - J x y
  trJ : ∀ x y z, J (x + z) (y + z) = J x y
  tru : ∀ x y z, u (x + z) (y + z) = u x y
  J0 : ∀ x y, 0 ≤ J x y
  Js : ∀ x y, J x y ≠ 0 → F.dst a x y ≤ C * R
  Jd : ∀ n, n + 2 ≤ F.q.P → ∀ (w : Fin n → Fin 4 × Bool) (x y : F.Site a), |norm_diffs w (J x) y| ≤ C * (a / R) ^ (4 + n)
  Jm : ∀ x, |∑ y, J x y - 1| ≤ C * R ^ 2 / F.side a ^ 2
  /-- `Ω` is almost reproduced. -/
  JO : ∀ x, F.nr a x ≤ bx_LL a → |∑ y, J x y * F.Om a y - F.Om a x| ≤ C * R ^ 2 * F.Om a x ^ 3
  us : ∀ x y, u x y ≠ 0 → F.dst a x y ≤ C * R
  ud : ∀ n ≤ F.q.P, ∀ (w : Fin n → Fin 4 × Bool) (x y : F.Site a), |norm_diffs w (u x) y| ≤ C * (a * F.Lam a) ^ n * a ^ 2 / max (F.Li a) (F.dst a x y) ^ 2
  /-- `∫|Δu| ≤ C`. -/
  ul : ∀ x, ∑ y, |∑ i : Fin 4, (2 * u x y - u x (y + Pi.single i 1) - u x (y - Pi.single i 1))| ≤ C
  /-- `|u(0) - c| ≤ C R⁻²`. -/
  uc : ∀ x, |u x x - F.C1 a 0 0| ≤ C * a ^ 2 / R ^ 2
/-- **Lemma 1**: the local propagator exists for all `R_b ≤ R ≤ 1`, with one constant. -/
def sm_LPex (F : sm_Fam) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] 0, ∀ R, sm_Rb a ≤ R → R ≤ 1 → ∃ J u, sm_LP F a R C J u
end Rg
