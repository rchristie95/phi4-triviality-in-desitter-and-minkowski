import FixedCoupling.RgSmDef2

/-!
# From the lattice to the macroscopic torus, part 3: Props D, L, S, A, the equations (5.1) to (5.3), the other modes, and the packages for three agents

All statements are for one family `F`, one size `K` of the window, uniform for `t` on the path `F.Path K a`, `a → 0`. The weights are functions of the sites in macroscopic units.
`(1+S)^m` replaces `S^m`: `S ≥ c` is not an input, it follows from Prop. A with `m = 0` (done in the glue).
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped NNReal Matrix
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

section
variable (F : sm_Fam) (K : ℝ)

/-! ## 1. Second moments of averages (functions of the spins only) -/
/-- **(IR0), consequence**: at `t = 0` the second moment of the average is bounded. (Start of the path; at `t = 0` the site mass is `≥ μ_c` everywhere.) -/
def sm_S0 (F : sm_Fam) : Prop := ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, F.S a 0 ≤ C

/-- **Prop. D**: averages over balls of radius `1/Λ`, at EVERY place of the torus (this contains the repaired far region `|x| ≥ P/4` and (IR0)). No logarithm: `sm_Ty` needs that. -/
def sm_D : Prop := ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (x : F.Site a) (f : F.Site a → ℝ),
  (∀ y, |f y| ≤ F.Lam a ^ 4 ∧ (f y ≠ 0 → F.dst a x y ≤ F.Li a)) → F.GG a t f f ≤ C * F.Lam a ^ 2
/-- **Prop. D, consequence**: the coarse field is typical. `M` depends on the power `n` of `𝖫`, on `K` and on the power `pw` of the side. -/
def sm_Ty : Prop := ∀ n : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ (bx_LL a ^ n)⁻¹
/-- **(5.1)**: averages over balls of radius `R_b`, everywhere. -/
def sm_51 : Prop := ∃ (C : ℝ) (k : ℕ), ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (x : F.Site a) (f : F.Site a → ℝ),
  (∀ y, |f y| ≤ (sm_Rb a)⁻¹ ^ 4 ∧ (f y ≠ 0 → F.dst a x y ≤ sm_Rb a)) → F.GG a t f f ≤ C * sm_pl a k * (1 + F.S a t + (sm_Rb a)⁻¹ ^ 2)
/-- **(5.2)**: the same with the decay in `|x|`, for `|x| ≤ P/4`. -/
def sm_52 : Prop := ∃ (C : ℝ) (k : ℕ), ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (x : F.Site a) (f : F.Site a → ℝ), F.nr a x ≤ F.side a / 4 →
  (∀ y, |f y| ≤ (sm_Rb a)⁻¹ ^ 4 ∧ (f y ≠ 0 → F.dst a x y ≤ sm_Rb a)) →
    F.GG a t f f ≤ C * sm_pl a k * ((sm_Rb a)⁻¹ ^ 2 + (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4))
/-- **(5.3)**: weights on the shell `R ≤ |y| ≤ 2R`, `A ≤ R ≤ 16A`. -/
def sm_53 : Prop := ∃ (C : ℝ) (k : ℕ), ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (R : ℝ) (f : F.Site a → ℝ), sm_A a ≤ R → R ≤ 16 * sm_A a →
  (∀ y, |f y| ≤ R⁻¹ ^ 4 ∧ (f y ≠ 0 → R ≤ F.nr a y ∧ F.nr a y ≤ 2 * R)) → F.GG a t f f ≤ C * sm_pl a k * (R⁻¹ ^ 2 + F.zs a ^ 2 * (1 + F.S a t) * R⁻¹ ^ 4)
/-- **(decay1)** in the mean over unit balls: `m̄(y) = ⟨φ'(y) X'⟩ ≤ C (1 + z_* S)/(1+|y|²)` and `≤ C (1+S)`, up to logarithms, for `|x| ≤ P/4`. -/
def sm_dec : Prop := ∃ (C : ℝ) (k : ℕ), ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (x : F.Site a) (f : F.Site a → ℝ), F.nr a x ≤ F.side a / 4 →
  (∀ y, |f y| ≤ 1 ∧ (f y ≠ 0 → F.dst a x y ≤ 1)) → F.GG a t f (F.O3 a) ≤ C * sm_pl a k * min (1 + F.S a t) ((1 + F.zs a * F.S a t) / (1 + F.nr a x ^ 2))

/-! ## 2. The local reduction -/
/-- `χ(x)` and `M(x) = ∑ J_x χ` in macroscopic units, and the Wick ordered cube minus `M³`: `(χ³ - 3cχ)(x) - M(x)³`. -/
noncomputable def sm_Mx {F : sm_Fam} {a : ℝ} (J : F.Site a → F.Site a → ℝ) (x : F.Site a) (χ : F.Fld a) : ℝ := (∑ y, J x y * χ y) / a
noncomputable def sm_q3 {F : sm_Fam} {a : ℝ} (J : F.Site a → F.Site a → ℝ) (x : F.Site a) (χ : F.Fld a) : ℝ :=
  (χ x / a) ^ 3 - 3 * F.cc a * (χ x / a) - sm_Mx J x χ ^ 3
/-- **Prop. L, `L^p` form.** `|ĝ⟨(χ³-3cχ-M³)(x) F⟩| ≲ ‖F‖_p (ĝR_b⁻² + η²R_b² + ηR_b²ϑ(x))Λ + ĝΛ² ∫|u_x(y)| ‖δ_yF‖_p dy`, for products `F` of linear functions, `p > 1`, `|x| ≤ 4r₁`. -/
def sm_L : Prop := ∀ (C₀ p : ℝ) (n : ℕ), 0 < C₀ → 1 < p → ∃ (C : ℝ) (k : ℕ), ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ J u, sm_LP F a (sm_Rb a) C₀ J u →
  ∀ (x : F.Site a) (f : Fin n → F.Site a → ℝ), F.nr a x ≤ 4 * √(bx_LL a) →
    |F.G a * ∫ χ, sm_q3 J x χ * ∏ i, F.lin a (f i) χ ∂F.law a t| ≤ C * sm_pl a k *
      (F.nrm a t p (fun χ => ∏ i, F.lin a (f i) χ) * (F.G a * (sm_Rb a)⁻¹ ^ 2 + F.eta a ^ 2 * sm_Rb a ^ 2 + F.eta a * sm_Rb a ^ 2 * F.th a x) * F.Lam a +
        F.G a * F.Lam a ^ 2 * F.I a fun y => |u x y| / a ^ 2 * F.nrm a t p fun χ => ∑ i, f i y * ∏ j ∈ univ.erase i, F.lin a (f j) χ)
/-- **Prop. L, summed against `v`, `|v| ≤ Ω`**, for `F = X₁^{2m+1}`: the only form that Prop. A needs. The worst row is `ηR_b²S`, exponent `-3e`. -/
def sm_Lx : Prop := ∀ (C₀ : ℝ) (m : ℕ), 0 < C₀ → ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ J u, sm_LP F a (sm_Rb a) C₀ J u →
  ∀ v : F.Site a → ℝ, (∀ x, |v x| ≤ F.Om a x ∧ (v x ≠ 0 → F.nr a x ≤ 4 * √(bx_LL a))) →
    |F.I a fun x => v x * (F.G a * ∫ χ, sm_q3 J x χ * F.lin a (F.O3 a) χ ^ (2 * m + 1) ∂F.law a t)| ≤ C * bx_LL a ^ (-2 * sh_e) * (1 + F.S a t) ^ m

/-! ## 3. The field without its average, the equation of the average -/
/-- **Prop. S**: `ψ = χ(b) - α ∫bΩ`, `α = X₁/𝗏`, has `⟨ψ²⟩ ≲ R_b⁻²`, for smooth bumps `b ≥ 0` of scale `R_b` at `|x| ≤ 16A`. (With `b = J_x/a⁴`: `M(x) = αΩ_J(x) + ψ(x)`.) -/
def sm_Sψ : Prop := ∀ C₀ : ℝ, 0 < C₀ → ∃ (C : ℝ) (k : ℕ), ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (x : F.Site a) (b : F.Site a → ℝ), F.nr a x ≤ 16 * sm_A a →
  (∀ y, 0 ≤ b y ∧ (b y ≠ 0 → F.dst a x y ≤ C₀ * sm_Rb a)) →
  (∀ n, n + 2 ≤ F.q.P → ∀ (w : Fin n → Fin 4 × Bool) y, |norm_diffs w b y| ≤ C₀ * (sm_Rb a)⁻¹ ^ 4 * (a / sm_Rb a) ^ n) →
    ∫ χ, (F.lin a b χ - F.lin a (F.O3 a) χ / bx_vv * F.I a fun y => b y * F.Om a y) ^ 2 ∂F.law a t ≤ C * sm_pl a k * (sm_Rb a)⁻¹ ^ 2
/-- `⟨X'^{2m}⟩`, `X' = X/√r_a` the average of the spins in the normalisation of the flow. -/
noncomputable def sm_Fam.Mo (F : sm_Fam) (a t : ℝ) (m : ℕ) : ℝ := (∫ o, ((F.T 0).sys F.l F.νc a t).fld 1 o ^ (2 * m) ∂((F.T 0).sys F.l F.νc a t).P) / F.ra a ^ m
/-- `τ = r_a t/(2 z_*)`. -/
noncomputable def sm_Fam.tau (F : sm_Fam) (a t : ℝ) : ℝ := F.ra a * t / (2 * F.zs a)
/-- **Prop. A**, for the spins (the step from `X₁` back to `X` included): `𝖼⟨X'^{2m+2}⟩ + ĝ𝗏⁻²⟨X'^{2m+4}⟩ = (2m+1)𝗏⟨X'^{2m}⟩ + O(𝖫^{-1/200})(1+S)^m`, `𝖼 = 2(1-τ) + O(𝖫^{-1/4})` ONE number for all `m`.
The exponents of the proof are `-e = -1/100` and `-1/2`, up to logarithms. -/
def sm_Av : Prop := ∃ c : ℝ → ℝ → ℝ, (∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t → |c a t - 2 * (1 - F.tau a t)| ≤ C * bx_LL a ^ (-(1 / 4) : ℝ)) ∧
  ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Path K a t →
    |c a t * F.Mo a t (m + 1) + F.G a / bx_vv ^ 2 * F.Mo a t (m + 2) - (2 * m + 1) * bx_vv * F.Mo a t m| ≤ C * bx_LL a ^ (-(1 / 200) : ℝ) * (1 + F.S a t) ^ m

/-! ## 4. The other modes -/
/-- `S → ∞`: Wick's rule for the modes of mean zero (`sh_SDFacts.modes0`). -/
def sm_M0 : Prop := ∀ h₀, bx_Smooth h₀ → ∫ p, h₀ p ∂area = 0 → ∀ (i k : ℕ) (h : Fin k → C(S4, ℝ)), (∀ j, bx_Smooth (h j) ∧ ∫ p, h j p ∂area = 0) →
  ∀ (a t : ℕ → ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ᶠ n in atTop, F.Path K (a n) (t n)) → Tendsto (fun n => F.S (a n) (t n)) atTop atTop →
  let s := fun n => (F.T 0).sys F.l F.νc (a n) (t n)
  Tendsto (fun n => ∫ o, (s n).fld h₀ o * ((s n).fld 1 o / √(s n).S) ^ i * ∏ j, (s n).fld (h j) o ∂(s n).P
    - F.r * ∑ j, sh_soboB 0 h₀ (h j) * ∫ o, ((s n).fld 1 o / √(s n).S) ^ i * ∏ l ∈ univ.erase j, (s n).fld (h l) o ∂(s n).P) atTop (𝓝 0)
/-- **The bound M1** (first milestone of `route.md`): Wick's rule with the mass `2(1-τ)`, as long as `S ≤ 𝖫^{1/50}`. The proof may use another `k` (`k = 9/20`): `sm_Base.last` holds for all `k < 1/2`. -/
def sm_M1 : Prop := ∀ (τ : ℝ), τ < 1 → ∀ h₀, bx_Smooth h₀ → ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)), (∀ j, bx_Smooth (h j)) →
  ∀ (a t : ℕ → ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → Tendsto (fun n => F.tau (a n) (t n)) atTop (𝓝 τ) →
  (∀ᶠ n in atTop, F.S (a n) (t n) ≤ bx_LL (a n) ^ (1 / 50 : ℝ)) →
  let s := fun n => (F.T 0).sys F.l F.νc (a n) (t n)
  Tendsto (fun n => ∫ o, (s n).fld h₀ o * ∏ j, (s n).fld (h j) o ∂(s n).P
    - F.r * ∑ j, sh_soboB (2 * (1 - τ)) h₀ (h j) * ∫ o, ∏ l ∈ univ.erase j, (s n).fld (h l) o ∂(s n).P) atTop (𝓝 0)
end

/-! ## 5. The packages. Agent 1: `sm_P1`, `sm_P2`, `sm_P3`; agent 2: `sm_P4`, `sm_P5`; agent 3: `sm_P6`, `sm_P7`, `sm_P8` -/
/-- **Agent 1**: the dictionary. Needs only `sm_Base` (`sh_LastStep'.exact`, `pos`, `smooth`; `RgNw*`, `cov_*`). -/
def sm_P1 : Prop := sm_All sm_Dict
/-- **Agent 1**: Lemma 1 of `annulus.md`. Needs `c1`, `kb`, `pd` of `sm_Dict`. -/
def sm_P2 : Prop := sm_All fun F => sm_Dict F → sm_LPex F
/-- **Agent 1**: folding, first-step inequality: (5.2), (5.3), (decay1). Spins only. Needs (5.1) of agent 2 for `|x|² ≤ C z_*`. -/
def sm_P3 : Prop := sm_All fun F => ∀ K, 0 < K → sm_51 F K → sm_52 F K ∧ sm_53 F K ∧ sm_dec F K
/-- **Agent 2**: `S(0) ≤ C`, Prop. D with the far region, typical fields, (5.1). Needs `sm_Dict`, `sm_LPex` of agent 1. -/
def sm_P4 : Prop := sm_All fun F => sm_Dict F → sm_LPex F → sm_S0 F ∧ ∀ K, 0 < K → sm_D F K ∧ sm_Ty F K ∧ sm_51 F K
/-- **Agent 2**: Prop. L in both forms. Needs `sm_Dict` and `sm_dec` of agent 1. -/
def sm_P5 : Prop := sm_All fun F => sm_Dict F → ∀ K, 0 < K → sm_D F K → sm_Ty F K → sm_51 F K → sm_dec F K → sm_L F K ∧ sm_Lx F K
/-- **Agent 3**: Prop. S. Needs everything before. -/
def sm_P6 : Prop := sm_All fun F => sm_Dict F → sm_LPex F → ∀ K, 0 < K → sm_D F K → sm_Ty F K → sm_51 F K → sm_52 F K → sm_53 F K → sm_dec F K → sm_L F K → sm_Sψ F K
/-- **Agent 3**: Prop. A. -/
def sm_P7 : Prop := sm_All fun F => sm_Dict F → sm_LPex F → ∀ K, 0 < K → sm_D F K → sm_Ty F K → sm_51 F K → sm_52 F K → sm_53 F K → sm_dec F K → sm_L F K → sm_Lx F K →
  sm_Sψ F K → sm_Av F K
/-- **Agent 3**: the other modes and M1. -/
def sm_P8 : Prop := sm_All fun F => sm_Dict F → sm_LPex F → (∀ K, 0 < K → sm_D F K ∧ sm_Ty F K ∧ sm_51 F K ∧ sm_52 F K ∧ sm_53 F K ∧ sm_dec F K ∧ sm_L F K ∧ sm_Sψ F K ∧ sm_Av F K) →
  (∀ K, 0 < K → sm_M0 F K) ∧ sm_M1 F
/-- All packages together. -/
structure sm_Parts : Prop where
  P1 : sm_P1
  P2 : sm_P2
  P3 : sm_P3
  P4 : sm_P4
  P5 : sm_P5
  P6 : sm_P6
  P7 : sm_P7
  P8 : sm_P8
end Rg
