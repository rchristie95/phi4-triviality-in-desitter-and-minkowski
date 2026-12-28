import FixedCoupling.RgShDef2
import FixedCoupling.RgMom8

/-!
# Short route, part 3: one more ordinary integration step: `sh_LastStep'`, part (e) `sh_Coef`, Theorem J `sh_J`, and the theorem to be proved `sh_LastThm`

Statements only (`laststep.md`, sections 2, 11, 13). LATTICE units: `r = L^J` side of the small blocks (`1/Λ₀`), `S = L^{J+m}` side of the big blocks (`1/Λ`),
`q = (S/r)² = L^{2m}`, `u² = M log g⁻¹`. Two radii: `h₁ = u/S` (a typical coarse field) and `h₂ = 1/r` (the noise).
Dictionary, macroscopic ↔ here: `ĝ²Λ₀² ↔ g²/L^{2J}`, `Λ⁻²ω² ↔ L^{2(J+m)} (pω)²`, `Λ^{2-d} ↔ S^{d-2}`, `Λ^{-|β|}D^β ↔ S^{|β|}D^β`.

Changes against `LastStep` of `short_draft.lean`: `V₁` is `E_ζ V(χ+ζ)` with its gradient terms; `d1`, `d2` are deleted (the first was false, the second too weak);
`log Z₁` has THREE sums besides `V₁`: the explicit second cumulant `Q2` of `V`, `QW` (the mean of `W`), `Q3` (the other cumulants up to order 11), and the remainder `EY`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
local notation "C∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-! ## 1. The objects -/
/-- `Γ`: the covariance of the noise between the scales `J` and `J+m`, so that `w_{J+m} = w_J + Γ`. -/
noncomputable def sh_Γ (E : fl_Par) (m : ℕ) : st_Cov E.L E.N := ∑ i ∈ Ico E.J (E.J + m), E.Γ i
/-- `Z₁(χ) = E_ζ Z₀(χ+ζ)`, `Z₀ = (I∘K)(Λ)`. -/
noncomputable def sh_Z1 (E : fl_Par) (m : ℕ) (V : E.Pot) (K : E.Act E.J) (χ : E.Fld) : ℝ := (st_E (sh_Γ E m) (st_Z (E.w E.J) V K) χ).re
/-- The coefficients of `V₁ = E_ζ V(χ+ζ)`, without the constant. -/
noncomputable def sh_U (E : fl_Par) (m : ℕ) (V : E.Pot) : E.Pot := st_drop (st_EV (sh_Γ E m) V)
/-- `V₁(χ)`. -/
noncomputable def sh_V1 (E : fl_Par) (m : ℕ) (V : E.Pot) (χ : E.Fld) : ℝ := (st_VX (sh_U E m V) univ χ).re
/-- `Q2(χ) = ½ Var_ζ V(χ+ζ)`, the second cumulant of `V` (Lemma 14). -/
noncomputable def sh_Q2 (E : fl_Par) (m : ℕ) (V : E.Pot) (χ : E.Fld) : ℝ := (st_Cv (sh_Γ E m) (st_VX V univ) (st_VX V univ) χ).re / 2
/-- `∑_b W_b(χ+ζ)` summed over all sites. -/
noncomputable def sh_WS (E : fl_Par) (V : E.Pot) : st_Fn E.L E.N := ∑ b : E.Blk E.J, st_WB (E.w E.J) V b
/-- `𝒜(χ,ζ) = -(V(χ+ζ) - E_ζ V(χ+ζ)) + ∑_b W_b(χ+ζ)`. -/
noncomputable def sh_AA (E : fl_Par) (m : ℕ) (V : E.Pot) (χ ζ : E.Fld) : ℝ :=
  -((st_VX V univ (χ + ζ)).re - (st_E (sh_Γ E m) (st_VX V univ) χ).re) + (sh_WS E V (χ + ζ)).re
/-- The moments of `𝒜` under `ζ`. -/
noncomputable def sh_mom (E : fl_Par) (m : ℕ) (V : E.Pot) (χ : E.Fld) (i : ℕ) : ℝ := ∫ ζ, sh_AA E m V χ (WithLp.ofLp ζ) ^ i ∂(st_P (sh_Γ E m))
/-- Cumulants from moments: `κ_{n+1} = m_{n+1} - ∑_{k<n} C(n,k) κ_{k+1} m_{n-k}`. -/
noncomputable def sh_cum (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => μ (n + 1) - ∑ k : Fin n, (n.choose k : ℝ) * sh_cum μ (k + 1) * μ (n - k)
termination_by n => n
decreasing_by exact Nat.succ_lt_succ k.2

/-- `u = √(M log g⁻¹)`. -/
noncomputable def sh_u (M g : ℝ) : ℝ := √(M * Real.log g⁻¹)
/-- `S = L^{J+m}`. -/
noncomputable def sh_S (E : fl_Par) (m : ℕ) : ℝ := (E.L : ℝ) ^ (E.J + m)
/-- The norm of directions of size `h` that vary on the scale `S`. -/
noncomputable def sh_Ph (E : fl_Par) (m : ℕ) (h : ℝ) : Seminorm ℝ E.Fld := norm_Phi h.toNNReal ((E.L ^ (E.J + m) : ℕ) : ℝ≥0) E.q.P
/-- The Taylor norm of a real function at the radius `h`. -/
noncomputable def sh_T (E : fl_Par) (m : ℕ) (h : ℝ) (F : E.Fld → ℝ) (χ : E.Fld) : ℝ≥0∞ := norm_T (sh_Ph E m h) F χ
/-- Typical coarse fields: `|D^α χ| < u S^{-1-|α|}`, `|α| ≤ P`. An open convex symmetric set. -/
def sh_Typ (E : fl_Par) (m : ℕ) (M g : ℝ) : Set E.Fld := {χ | sh_Ph E m (sh_u M g / sh_S E m) χ < 1}

/-! ## 2. `LastStep'` -/
/-- **The last step.** `V₀` is the initial potential, `(V,K)` the output of the flow. The functions `QW Y`, `Q3 Y`, `EY Y` belong to connected sets `Y` of big blocks. -/
structure sh_LastStep' (E : fl_Par) (m : ℕ) (C M g : ℝ) (V₀ V : E.Pot) (K : E.Act E.J) (QW Q3 EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ) : Prop where
  /-- Exactness: after the step the whole of `w_{J+m}` has been integrated. This connects `Z₁` with the spins. -/
  exact : ∃ c : ℝ, ∀ χ, st_E (E.w (E.J + m)) (fun ψ => Complex.exp (-st_VX V₀ univ ψ)) χ = (Real.exp c * sh_Z1 E m V K χ : ℝ)
  pos : ∀ χ, 0 < sh_Z1 E m V K χ
  smooth : ContDiff ℝ C∞ (sh_Z1 E m V K)
  even : ∀ χ, sh_Z1 E m V K (-χ) = sh_Z1 E m V K χ
  /-- The three sums. -/
  log_eq : ∃ c : ℝ, ∀ χ ∈ sh_Typ E m M g, Real.log (sh_Z1 E m V K χ) = c - sh_V1 E m V χ + (sh_Q2 E m V χ + ∑ Y, QW Y χ + ∑ Y, Q3 Y χ) + ∑ Y, EY Y χ
  supp : ∀ Y, ¬ Conn (st_G E.L E.N (E.J + m)) Y → QW Y = 0 ∧ Q3 Y = 0 ∧ EY Y = 0
  dep : ∀ Y, norm_Dep (QW Y) (norm_nbU (st_nb 1) Y) ∧ norm_Dep (Q3 Y) (norm_nbU (st_nb 1) Y) ∧ norm_Dep (EY Y) (norm_nbU (st_nb 1) Y)
  /-- `QW Y`, `Q3 Y` are even polynomials of degree at most `66`. -/
  poly : ∀ Y, mom_pol 67 (QW Y) ∧ mom_pol 67 (Q3 Y) ∧ ∀ χ, QW Y (-χ) = QW Y χ ∧ Q3 Y (-χ) = Q3 Y χ
  smE : ∀ Y, ContDiffOn ℝ C∞ (EY Y) (sh_Typ E m M g)
  /-- `B = C g²q²` at the radius `h₂ = 1/r`. -/
  bdW : ∀ Y, ∀ χ ∈ sh_Typ E m M g, sh_T E m ((E.L : ℝ) ^ E.J)⁻¹ (QW Y) χ ≤ ENNReal.ofReal (C * g ^ 2 * (E.L : ℝ) ^ (4 * m) * (1 / 10) ^ (5 * Y.card))
  /-- `B = C g³q³u⁶` at the radius `h₁ = u/S`. -/
  bd3 : ∀ Y, ∀ χ ∈ sh_Typ E m M g, sh_T E m (sh_u M g / sh_S E m) (Q3 Y) χ ≤
    ENNReal.ofReal (C * g ^ 3 * (E.L : ℝ) ^ (6 * m) * sh_u M g ^ 6 * (1 / 10) ^ (5 * Y.card))
  /-- `B = C g³q²u⁹` at the radius `h₂ = 1/r`. -/
  bdE : ∀ Y, ∀ χ ∈ sh_Typ E m M g, sh_T E m ((E.L : ℝ) ^ E.J)⁻¹ (EY Y) χ ≤
    ENNReal.ofReal (C * g ^ 3 * (E.L : ℝ) ^ (4 * m) * sh_u M g ^ 9 * (1 / 10) ^ (5 * Y.card))
  /-- `∑ QW` is the mean of `W`. -/
  sumW : ∀ χ, ∑ Y, QW Y χ = (st_E (sh_Γ E m) (sh_WS E V) χ).re
  /-- All of `Q` is the sum of the cumulants of orders `1` to `11`; hence it has the symmetries of `V` and `W`. -/
  sumQ : ∀ χ, sh_Q2 E m V χ + ∑ Y, QW Y χ + ∑ Y, Q3 Y χ = ∑ i ∈ Icc 1 11, sh_cum (sh_mom E m V χ) i / i.factorial

/-- The polynomial part `Q = Q2 + ∑ QW + ∑ Q3`. -/
noncomputable def sh_Q (E : fl_Par) (m : ℕ) (V : E.Pot) (QW Q3 : Finset (E.Blk (E.J + m)) → E.Fld → ℝ) (χ : E.Fld) : ℝ :=
  sh_Q2 E m V χ + ∑ Y, QW Y χ + ∑ Y, Q3 Y χ
/-- The remainder `E = ∑ EY`. -/
noncomputable def sh_EE (E : fl_Par) (m : ℕ) (EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ) (χ : E.Fld) : ℝ := ∑ Y, EY Y χ

/-! ## 3. Part (e): the coefficients of `V₁` -/
/-- `c₁ = C₁(0,0)`, the covariance of the coarse field. -/
noncomputable def sh_c1 (E : fl_Par) (m : ℕ) : ℝ := cov_C (E.L ^ E.N) E.aD E.a 0 0 - E.w (E.J + m) 0 0
/-- **Coefficients of `V₁`**: quartic `G/4`, mass `½(p t_x - 3 G c₁ + ϖ_x)` with a deterministic `ϖ`, gradient `½ z̄ χ(-Δχ)` with ONE number `z̄`; all lump terms by
the majorant `ω`. `ϖ` must stay explicit: it is not small for `S ~ 𝖫^{1/2}`, it moves `κ`. -/
structure sh_Coef (E : fl_Par) (m : ℕ) (s C g G p : ℝ) (t ω : E.Site → ℝ) (V : E.Pot) (ϖ : E.Site → ℝ) (zb : ℝ) : Prop where
  c1 : |sh_c1 E m| ≤ C / sh_S E m ^ 2
  quart : ∀ x, ‖4 * sh_U E m V x four - (G : ℂ)‖ ≤ C * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x)
  mass : ∀ x, 2 * sh_U E m V x two = ((p * t x - 3 * G * sh_c1 E m + ϖ x : ℝ) : ℂ)
  ϖb : ∀ x, |ϖ x| ≤ C * g ^ 2 / (E.L : ℝ) ^ (2 * E.J) + C * (s * (E.L : ℝ) ^ E.J + g) * (p * ω x)
  zbb : |zb| ≤ C * g
  ddiag : ∀ x (i : sY_Pr 4), i.1.1 = i.1.2 → ‖sh_U E m V x (dd i) - ((-zb / 2 : ℝ) : ℂ)‖ ≤ C * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x)
  doff : ∀ x (i : sY_Pr 4), i.1.1 ≠ i.1.2 → ‖sh_U E m V x (dd i)‖ ≤ C * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x)
  dgg : ∀ x (i : sY_Pr 4), ‖sh_U E m V x (gg i)‖ ≤ C * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x)
  done : ∀ x (i : Fin 4), ‖sh_U E m V x (d1 i)‖ ≤ C * g * (p * (E.L : ℝ) ^ (2 * E.J) * ω x) / (E.L : ℝ) ^ E.J

/-! ## 4. Theorem J -/
/-- `f` is smooth on the scale `S`, with the slowly varying majorant `H`. -/
structure sh_SmDir (E : fl_Par) (m : ℕ) (f H : E.Site → ℝ) : Prop where
  slow : ∀ x y, H x ≤ Real.exp (cov_len (x - y) / (100 * sh_S E m)) * H y
  bd : ∀ n ≤ E.q.P, ∀ (w : Fin n → Fin 4 × Bool) (x : E.Site), sh_S E m ^ n * |norm_diffs w f x| ≤ H x

/-- A family of at most `P+6` differences. -/
abbrev sh_Di (P : ℕ) := Σ n : Fin (P + 7), Fin n → Fin 4 × Bool

/-- **Theorem J**, the only thing the propositions L, S, A quote besides `sh_Coef`. `ωQ` is the mass density of `Q`; `Ker i` is the kernel for the part of `Q` of
degree `d = 2i+2`: `x` is the place of the direction, `y` the places of the `d-1 = 2i+1` other fields. `Ker`, `ωQ` do not depend on `χ`, `F`, `f`, `H`. -/
structure sh_J (E : fl_Par) (m : ℕ) (C : ℝ) (c' : ℕ) (M g p : ℝ) (ω : E.Site → ℝ) (Q R : E.Fld → ℝ) (ωQ : E.Site → ℝ)
    (Ker : ∀ i : Fin 33, E.Site → (Fin (2 * i + 1) → E.Site) → ℝ) : Prop where
  ω0 : ∀ x, 0 ≤ ωQ x
  /-- In macroscopic units `ω_Q ≤ C u^{c'} [ĝ²Λ₀² + ĝω + Λ⁻²ω²]`. -/
  ωb : ∀ x, ωQ x ≤ C * sh_u M g ^ c' * (g ^ 2 / (E.L : ℝ) ^ (2 * E.J) + g * (p * ω x) + sh_S E m ^ 2 * (p * ω x) ^ 2)
  k0 : ∀ (i : Fin 33) x y, 0 ≤ Ker i x y
  /-- mass at most `1` in the other variables; -/
  k1 : ∀ (i : Fin 33) x, ∑ y, Ker i x y ≤ 1
  /-- mass at most `C` if one of the other places is fixed; -/
  k2 : ∀ (i : Fin 33) (j : Fin (2 * i + 1)) (z : E.Site), ∑ x, ∑ y, (if y j = z then Ker i x y else 0) ≤ C
  /-- exponential tails on the scale `S`. -/
  k3 : ∀ (i : Fin 33) x (j : Fin (2 * i + 1)), ∑ y, Ker i x y * Real.exp (cov_len (y j - x) / (100 * sh_S E m)) ≤ C
  k4 : ∀ (i : Fin 33) (j : Fin (2 * i + 1)) (z : E.Site), ∑ x, ∑ y, (if y j = z then Ker i x y * Real.exp (cov_len (z - x) / (100 * sh_S E m)) else 0) ≤ C
  /-- **(J1)**: absolute kernels, for every random field and every `F`, no cut-off to typical fields. -/
  J1 : ∀ f H, sh_SmDir E m f H → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (χ : Ω → E.Fld) (F : Ω → ℝ), Measurable χ → Measurable F →
    (∀ n : ℕ, Integrable (fun o => ‖χ o‖ ^ n * |F o|) μ) →
    |∫ o, fderiv ℝ Q (χ o) f * F o ∂μ| ≤ ∑ i : Fin 33, ∑ β : Fin (2 * i + 1) → sh_Di E.q.P, sh_S E m ^ (2 * (i : ℕ)) * ∑ x, ωQ x * H x * ∑ y, Ker i x y *
      |∫ o, (∏ j, sh_S E m ^ ((β j).1 : ℕ) * norm_diffs (β j).2 (χ o) (y j)) * F o ∂μ|
  /-- **(J2)** on typical fields. -/
  J2a : ∀ χ ∈ sh_Typ E m M g, ∀ f H, sh_SmDir E m f H → |fderiv ℝ Q χ f| ≤ sh_u M g / sh_S E m * ∑ x, ωQ x * H x
  J2b : ∀ χ ∈ sh_Typ E m M g, ∀ f H f' H', sh_SmDir E m f H → sh_SmDir E m f' H' → |iteratedFDeriv ℝ 2 Q χ ![f, f']| ≤ ∑ x, ωQ x * H x * H' x
  /-- **(J3)** on typical fields, for the remainder: `ĝ³Λ₀³` and `ĝ³Λ₀²` in macroscopic units. -/
  J3a : ∀ χ ∈ sh_Typ E m M g, ∀ f H, sh_SmDir E m f H → |fderiv ℝ R χ f| ≤ C * sh_u M g ^ 9 * g ^ 3 / (E.L : ℝ) ^ (3 * E.J) * ∑ x, H x
  J3b : ∀ χ ∈ sh_Typ E m M g, ∀ f H f' H', sh_SmDir E m f H → sh_SmDir E m f' H' →
    |iteratedFDeriv ℝ 2 R χ ![f, f']| ≤ C * sh_u M g ^ 9 * g ^ 3 / (E.L : ℝ) ^ (2 * E.J) * ∑ x, H x * H' x

/-! ## 5. The theorem to be proved -/
/-- The conclusion of the last step for one system: `LastStep'`, Theorem J, and the coefficients of `V₁`. -/
def sh_LastOut (E : fl_Par) (m : ℕ) (s C' : ℝ) (c' : ℕ) (M g G p : ℝ) (t ω : E.Site → ℝ) (V₀ V : E.Pot) (K : E.Act E.J) : Prop :=
  (∃ QW Q3 EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ, sh_LastStep' E m C' M g V₀ V K QW Q3 EY ∧
    ∃ ωQ Ker, sh_J E m C' c' M g p ω (sh_Q E m V QW Q3) (sh_EE E m EY) ωQ Ker) ∧
  ∃ ϖ zb, sh_Coef E m s C' g G p t ω V ϖ zb

/-- **Package S4.** Input: `sh_Out` as a hypothesis. `P ≥ 4` is needed (discrete Fubini in four directions). `0 < k < 1/2`; `m` is chosen with
`g^{-k} ≤ q = L^{2m} ≤ L² g^{-k}`. `C'`, `c'`, `gs` depend on the constants of the flow, on `k` and on `M`, not on `N, J, m`, the lump or the fields.
`1 ≤ J`: the Sobolev bound `ξ_b ≤ C(avg_b|φ| + D_b)` of Lemma 5 needs blocks with at least two sites a side; for blocks of one site it is false (affine fields that vanish at the site).
`s L^{J+m} ≤ 1`: the lump varies slowly on the big blocks; `Cb⁻¹ ≤ a L^{2N} ≤ Cb`: the zero mode of the coarse field is not larger than the rest. -/
def sh_LastThm : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => 4 ≤ q.P →
  ∃ δs : ℝ, 0 < δs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δs → ∀ Cb Cω B' B C k M : ℝ, 1 ≤ Cb → 1 ≤ Cω → 1 ≤ B' → 1 ≤ B → 0 < C → 0 < k → k < 1 / 2 → 1 ≤ M →
  ∃ (C' gs : ℝ) (c' : ℕ), 0 < C' ∧ 0 < gs ∧ ∀ (N J m : ℕ) (σ aD a : ℝ), 1 ≤ J → J + m + 2 ≤ N →
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  let E' : fl_Par := ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩
  E'.Ok → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) → a * (L : ℝ) ^ (2 * N) ≤ Cb →
  ∀ (s g G p : ℝ) (t ω : E.Site → ℝ) (Vb0 Vb V : E.Pot) (Kb K : E.Act J), g ≤ gs → fl_Lump E s Cω t ω → s * (L : ℝ) ^ (J + m) ≤ 1 →
    g ^ (-k) ≤ (L : ℝ) ^ (2 * m) → (L : ℝ) ^ (2 * m) ≤ (L : ℝ) ^ 2 * g ^ (-k) →
    sh_Out E s C B B' δ g G p t ω Vb0 Vb V Kb K →
    sh_LastOut E m s C' c' M g G p t ω (fl_V0 Vb0 t) V K

/-! ## 6. Checks of the definitions -/
theorem sh_cum_one (μ : ℕ → ℝ) : sh_cum μ 1 = μ 1 := by rw [sh_cum]; simp
theorem sh_cum_two (μ : ℕ → ℝ) : sh_cum μ 2 = μ 2 - μ 1 ^ 2 := by rw [sh_cum]; simp [sh_cum_one]; ring
theorem sh_cum_three (μ : ℕ → ℝ) : sh_cum μ 3 = μ 3 - 3 * μ 1 * μ 2 + 2 * μ 1 ^ 3 := by
  rw [sh_cum, Fin.sum_univ_two]; simp [sh_cum_one, sh_cum_two]; ring

/-- `w_{J+m} = w_J + Γ`. -/
theorem sh_w_add (E : fl_Par) (m : ℕ) : E.w (E.J + m) = E.w E.J + sh_Γ E m := by
  unfold fl_Par.w sh_Γ st_wj fl_Par.Γ
  rw [sum_range_add_sum_Ico _ (Nat.le_add_right _ _)]

/-- The typical set is open, convex, symmetric, and contains `0`. -/
theorem sh_Typ_ok (E : fl_Par) (m : ℕ) (M g : ℝ) : IsOpen (sh_Typ E m M g) ∧ Convex ℝ (sh_Typ E m M g) ∧ (∀ χ ∈ sh_Typ E m M g, -χ ∈ sh_Typ E m M g) ∧ 0 ∈ sh_Typ E m M g := by
  have e : sh_Typ E m M g = (sh_Ph E m (sh_u M g / sh_S E m)).ball 0 1 := by ext χ; simp [sh_Typ, Seminorm.mem_ball]
  refine ⟨?_, ?_, fun χ h => ?_, ?_⟩
  · exact isOpen_lt ((continuousOn_univ.1 ((sh_Ph E m _).convexOn.continuousOn isOpen_univ))) continuous_const
  · rw [e]; exact Seminorm.convex_ball _ _ _
  · simp only [sh_Typ, Set.mem_ofPred_eq, map_neg_eq_map] at h ⊢; exact h
  · simp [sh_Typ]
end Rg
