import FixedCoupling.RgBxF0

/-!
# Short route, part 1: the main Claim, the torus, the interface `sh_SDInputs`, the window of exponents

Definitions, statements (every `def … : Prop` is a statement, not a claim that it is proved) and a few proved checks. Prefix `sh_`.
The Claim and the torus are those of `RgBxDef` (`bx_MainAt`, `bx_Fam`, `bx_sys` …), so that all packages speak about the same objects.

Changes against `short_draft.lean`:
* `sh_MainAt` contains the words "exactly one" of the text (`excl`); proved to follow from `bx_MainAt` (`sh_main_iff`);
* side of the torus `𝖫^(q+3)` (in `bx_Geo`), and `2 ≤ q` (`sh_Geo`);
* `sh_SDFacts.ra`: `r_a → r`. It was missing; without it `sh_SDFacts` gives no bound of `t1` by `z_*`, and the comparison with the infinite lattice cannot be used;
* the exponents (`sh_window`) are those of `annulus.md` and `route.md`, section 2.
-/

open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality

namespace Rg

/-! ## 1. The main Claim -/

/-- The Claim at one bare coupling, with "exactly one of the three cases, and `M²`, `κ` are determined". -/
structure sh_MainAt (l b r cg : ℝ) : Prop extends bx_MainAt l b r cg where
  excl : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ s : ℕ → bx_Sys,
    (∀ M2, 0 < M2 → bx_Case1 r M2 s → ¬ bx_Case2 r a s ∧ (∀ κ, ¬ bx_Case3 r cg κ a s) ∧ ∀ M2', 0 < M2' → bx_Case1 r M2' s → M2' = M2) ∧
    (∀ κ, bx_Case3 r cg κ a s → ¬ bx_Case2 r a s ∧ ∀ κ', bx_Case3 r cg κ' a s → κ' = κ)

/-- **The main Claim** of `small_coupling_revised.tex`. -/
def sh_MainClaim : Prop := ∃ ls : ℝ, 0 < ls ∧ ∃ Cr : ℝ, ∀ l, 0 < l → l ≤ ls →
  (∃! b, Critical (phiSpin (l / 4) b) 1) ∧ ∀ b, Critical (phiSpin (l / 4) b) 1 → ∃ r cg : ℝ, 0 < r ∧ |r - 1| ≤ Cr * l ∧ 0 < cg ∧ sh_MainAt l b r cg

theorem sh_main_at {l b r cg : ℝ} (r0 : 0 < r) (g0 : 0 < cg) (h : bx_MainAt l b r cg) : sh_MainAt l b r cg :=
  { h with excl := fun _ a0 ha _ => bx_cases_excl r0 g0 a0 ha }

/-- The two forms of the Claim are equivalent. -/
theorem sh_main_iff : sh_MainClaim ↔ bx_MainClaim := by
  constructor
  · rintro ⟨ls, h0, Cr, H⟩
    refine ⟨ls, h0, Cr, fun l hl hls => ⟨(H l hl hls).1, fun b hb => ?_⟩⟩
    obtain ⟨r, cg, r0, r1, g0, h⟩ := (H l hl hls).2 b hb
    exact ⟨r, cg, r0, r1, g0, h.tobx_MainAt⟩
  · rintro ⟨ls, h0, Cr, H⟩
    refine ⟨ls, h0, Cr, fun l hl hls => ⟨(H l hl hls).1, fun b hb => ?_⟩⟩
    obtain ⟨r, cg, r0, r1, g0, h⟩ := (H l hl hls).2 b hb
    exact ⟨r, cg, r0, r1, g0, sh_main_at r0 g0 h⟩

/-! ## 2. The torus -/

/-- Geometry with `ρ = 𝖫^q`, side `𝖫^(q+3)`. `2 ≤ q` is needed for `P ≤ C ρ³` in the flow, and `3 r₁ < ρ`. -/
structure sh_Geo (T : bx_Fam) (q : ℕ) : Prop extends bx_Geo T q where
  two : 2 ≤ q

/-- `Y = (cg/𝖫)^{1/4} X/𝗏`. -/
noncomputable def sh_yS (cg a : ℝ) (s : bx_Sys) (o : s.Ω) : ℝ := (cg / bx_LL a) ^ (1 / 4 : ℝ) / bx_vv * s.fld 1 o
/-- The bilinear form of `(-∇²+M²)⁻¹`, by polarisation. -/
noncomputable def sh_soboB (M2 : ℝ) (h h' : C(S4, ℝ)) : ℝ :=
  (bx_sobo M2 (fun p => h p + h' p) - bx_sobo M2 (fun p => h p) - bx_sobo M2 (fun p => h' p)) / 2

/-- **What the flow, the last step and the propositions L, S, A have to give**, for one torus family and one size `K` of the window.
All moments are those of the spins. `t1` is the point where `S = K 𝖫^{1/2}`. With `P = exp(-𝗏(y⁴/4+κy²/2))` the equation in `avg` is
`⟨(y³+κy) y^{2m+1}⟩ = (2m+1)/𝗏 ⟨y^{2m}⟩`; the error is relative to `⟨y²⟩^m`, so it is useful in all three cases. -/
structure sh_SDFacts (T : bx_Fam) (g νc r cg K : ℝ) : Prop where
  ra : Tendsto T.ra (𝓝[>] 0) (𝓝 r)
  t1 : ∀ᶠ a in 𝓝[>] 0, ∀ t ∈ Set.Icc 0 (T.t1 a), (T.sys g νc a t).S ≤ K * √(bx_LL a)
  t1e : ∀ᶠ a in 𝓝[>] 0, (T.sys g νc a (T.t1 a)).S = K * √(bx_LL a)
  prob : ∀ᶠ a in 𝓝[>] 0, ∀ t, IsProbabilityMeasure (T.P g νc a t)
  avg : ∃ (ε : ℝ → ℝ) (κ : ℝ → ℝ → ℝ), Tendsto ε (𝓝[>] 0) (𝓝 0) ∧ ∀ m : ℕ, ∃ C, ∀ᶠ a in 𝓝[>] 0, ∀ t ∈ Set.Icc 0 (T.t1 a),
    let s := T.sys g νc a t
    |∫ o, sh_yS cg a s o ^ (2 * m + 4) ∂s.P + κ a t * ∫ o, sh_yS cg a s o ^ (2 * m + 2) ∂s.P - (2 * m + 1) / bx_vv * ∫ o, sh_yS cg a s o ^ (2 * m) ∂s.P|
      ≤ C * ε a * (∫ o, sh_yS cg a s o ^ 2 ∂s.P) ^ m
  /-- `h₀` of mean zero, `S → ∞`. -/
  modes0 : ∀ h₀, bx_Smooth h₀ → ∫ p, h₀ p ∂area = 0 → ∀ (i k : ℕ) (h : Fin k → C(S4, ℝ)), (∀ j, bx_Smooth (h j) ∧ ∫ p, h j p ∂area = 0) →
    ∀ (a t : ℕ → ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ∈ Set.Icc 0 (T.t1 (a n))) →
    Tendsto (fun n => (T.sys g νc (a n) (t n)).S) atTop atTop →
    let s := fun n => T.sys g νc (a n) (t n)
    Tendsto (fun n => ∫ o, (s n).fld h₀ o * ((s n).fld 1 o / √(s n).S) ^ i * ∏ j, (s n).fld (h j) o ∂(s n).P
      - r * ∑ j, sh_soboB 0 h₀ (h j) * ∫ o, ((s n).fld 1 o / √(s n).S) ^ i * ∏ l ∈ Finset.univ.erase j, (s n).fld (h l) o ∂(s n).P) atTop (𝓝 0)
  /-- `S` bounded: Wick's rule with the mass `2(1-τ)`. -/
  modesM : ∀ (τ : ℝ), τ < 1 → ∀ h₀, bx_Smooth h₀ → ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)), (∀ j, bx_Smooth (h j)) →
    ∀ (a t : ℕ → ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ) →
    let s := fun n => T.sys g νc (a n) (t n)
    Tendsto (fun n => ∫ o, (s n).fld h₀ o * ∏ j, (s n).fld (h j) o ∂(s n).P
      - r * ∑ j, sh_soboB (2 * (1 - τ)) h₀ (h j) * ∫ o, ∏ l ∈ Finset.univ.erase j, (s n).fld (h l) o ∂(s n).P) atTop (𝓝 0)

/-- The interface at one coupling: one `r`, `cg` for all sizes `K` and all powers `ρ = 𝖫^q`. -/
def sh_InputsAt (l b r cg : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∃ T : bx_Fam, sh_Geo T q ∧ sh_SDFacts T l (2 * b - 8) r cg K
/-- **The interface.** -/
def sh_SDInputs : Prop := ∃ ls : ℝ, 0 < ls ∧ ∃ Cr : ℝ, ∀ l, 0 < l → l ≤ ls → ∀ b, Critical (phiSpin (l / 4) b) 1 →
  ∃ r cg : ℝ, 0 < r ∧ |r - 1| ≤ Cr * l ∧ 0 < cg ∧ sh_InputsAt l b r cg

/-! ## 3. Statements from the interface to the Claim -/

/-- The mixed moments on `ℤ⁴` and on the torus agree up to `𝖫^{-k}`, if one of the two second moments is at most `𝖫^p`. -/
def sh_BoxProp (l b : ℝ) : Prop := ∀ p k m : ℕ, ∀ Cz : ℝ, ∃ q₁ : ℕ, ∀ q, q₁ ≤ q → ∀ T : bx_Fam, sh_Geo T q → ∀ᶠ a in 𝓝[>] 0, ∀ t σ, 0 ≤ t → t ≤ Cz * T.zs a →
  bx_IsSt l b a t σ → ((bx_latSys a σ).S ≤ bx_LL a ^ p ∨ (T.sys l (2 * b - 8) a t).S ≤ bx_LL a ^ p) → ∀ m' ≤ m, ∀ h : Fin m' → C(S4, ℝ), (∀ i x, |h i x| ≤ 1) →
    |∫ φ, (∏ i, (bx_latSys a σ).fld (h i) φ) ∂(bx_latSys a σ).P - ∫ φ, (∏ i, (T.sys l (2 * b - 8) a t).fld (h i) φ) ∂(T.sys l (2 * b - 8) a t).P| ≤ (bx_LL a ^ k)⁻¹

/-- A law whose moments grow like those of a Gaussian law and satisfy all equations is `quartP κ`. -/
def sh_SteinQuartic : Prop := ∀ (P : Measure ℝ) [IsProbabilityMeasure P] (κ A : ℝ),
  (∀ m : ℕ, Integrable (fun y => y ^ m) P ∧ ∫ y, y ^ (2 * m) ∂P ≤ A ^ m * m.factorial) → (∀ m : ℕ, ∫ y, y ^ (2 * m + 1) ∂P = 0) →
  (∀ m : ℕ, ∫ y, y ^ (2 * m + 4) ∂P + κ * ∫ y, y ^ (2 * m + 2) ∂P = (2 * m + 1) / bx_vv * ∫ y, y ^ (2 * m) ∂P) → P = quartP κ

/-- Every sequence on the path has a subsequence in one of the three cases. -/
def sh_TorCases : Prop := ∀ (T : bx_Fam) (q : ℕ) (g νc r cg K : ℝ), 0 < g → 0 < r → 0 < cg → 0 < K → sh_Geo T q → sh_SDFacts T g νc r cg K →
  ∀ a t : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ∈ Set.Icc 0 (T.t1 (a n))) → ∃ j : ℕ → ℕ, StrictMono j ∧
    let s := fun n => T.sys g νc (a (j n)) (t (j n))
    (∃ M2, 0 < M2 ∧ M2 ≤ 2 ∧ bx_Case1 r M2 s) ∨ bx_Case2 r (a ∘ j) s ∨ ∃ κ, bx_Case3 r cg κ (a ∘ j) s

/-- From the torus to the infinite lattice, for small bare coupling. -/
def sh_BoxShort : Prop := ∃ ls : ℝ, 0 < ls ∧ ∀ l, 0 < l → l ≤ ls → ∀ b, Critical (phiSpin (l / 4) b) 1 → ∀ r cg : ℝ, 0 < r → 0 < cg →
  sh_InputsAt l b r cg → bx_MainAt l b r cg
/-- There is exactly one critical site mass. -/
def sh_CritUnique : Prop := ∀ l : ℝ, 0 < l → ∃! b, Critical (phiSpin (l / 4) b) 1

/-- **The Claim follows from the interface and the comparison with the infinite lattice.** (`sh_CritUnique` is proved in `RgShCl`.) -/
theorem sh_of_parts (U : sh_CritUnique) (B : sh_BoxShort) (I : sh_SDInputs) : sh_MainClaim := by
  obtain ⟨ls, h0, Cr, H⟩ := I
  obtain ⟨lb, b0, B⟩ := B
  refine ⟨min ls lb, lt_min h0 b0, Cr, fun l hl hls => ⟨U l hl, fun b hb => ?_⟩⟩
  obtain ⟨r, cg, r0, r1, g0, h⟩ := H l hl (hls.trans (min_le_left _ _)) b hb
  exact ⟨r, cg, r0, r1, g0, sh_main_at r0 g0 (B l hl (hls.trans (min_le_right _ _)) b hb r cg r0 g0 h)⟩

/-! ## 4. The coarse field -/
section fin
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- The density `exp(-½ χ·Kχ) Z(χ)`, normalised. -/
noncomputable def sh_coarse (K : Matrix V V ℝ) (Z : (V → ℝ) → ℝ) : Measure (V → ℝ) :=
  volume.withDensity fun χ => ENNReal.ofReal (Real.exp (-(χ ⬝ᵥ K.mulVec χ) / 2) * Z χ / ∫ ψ, Real.exp (-(ψ ⬝ᵥ K.mulVec ψ) / 2) * Z ψ)
/-- **Score identity** in the direction `u`. `F` contains the smooth cut-off to typical fields, so it has compact support, and no bound on the growth of `Z` is needed. -/
def sh_Score (K : Matrix V V ℝ) (Z : (V → ℝ) → ℝ) : Prop := ∀ (u : V → ℝ) (F : (V → ℝ) → ℝ), ContDiff ℝ 1 F → HasCompactSupport F →
  ∫ χ, (χ ⬝ᵥ K.mulVec u) * F χ ∂sh_coarse K Z = ∫ χ, fderiv ℝ F χ u ∂sh_coarse K Z + ∫ χ, F χ * (fderiv ℝ Z χ u / Z χ) ∂sh_coarse K Z
end fin
/-- The statement for package S2', for any finite index type (it is used for the sites of the torus). Proved: `sh_score` in `RgShSc`. -/
def sh_ScoreThm : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Matrix V V ℝ), K.IsSymm → ∀ Z : (V → ℝ) → ℝ, (∀ χ, 0 < Z χ) → ContDiff ℝ 1 Z → sh_Score K Z

/-! ## 5. The window: exponents of `𝖫`

`ĝ : -1`, `Λ₀² : 1`, `η = ĝΛ² : -k`, `k = 1/2 - e`, `Λ² : 1 - k`, `q = Λ₀²/Λ² : k`, `R_b² : -4e` (`s = 2e`), `A² : 5/8`, `r₁² : 1`, `S : 1/2`, `z_* : 1/3`. -/

/-- The exponent `e` that is used. -/
noncomputable def sh_e : ℝ := 1 / 100
/-- `k = 1/2 - e`: the last step goes from `Λ₀²` to `Λ² = Λ₀²/𝖫^k`. -/
noncomputable def sh_k : ℝ := 1 / 2 - sh_e
/-- `R_b² = 𝖫^{-4e}`, the range of the local propagator. -/
noncomputable def sh_Rb2 (a : ℝ) : ℝ := bx_LL a ^ (-4 * sh_e)
/-- `A² = 𝖫^{5/8}`. -/
noncomputable def sh_A2 (a : ℝ) : ℝ := bx_LL a ^ (5 / 8 : ℝ)
/-- `r₁² = 𝖫`, the cut of the test function of the average. -/
noncomputable def sh_r12 (a : ℝ) : ℝ := bx_LL a

/-- **All rows of the tables of `annulus.md` and `route.md` are negative** (up to powers of `log 𝖫`), for every `0 < e < 1/72`; `e = 1/100` is used. -/
theorem sh_window {e : ℝ} (e0 : 0 < e) (e1 : e < 1 / 72) : let k := 1 / 2 - e; let L2 := 1 - k; let Rb := -4 * e; let A2 := (5 / 8 : ℝ); let S := (1 / 2 : ℝ); let z := (1 / 3 : ℝ);
    -- last step: stability `ĝq²`, expansion `ĝq^{3/2}`, density `(ĝq)³Λ²` below `𝖫^{-1}`, remainder `ε₂^{12} ≤ g³q²`
    (2 * k - 1 < 0 ∧ 3 * k / 2 - 1 < 0 ∧ 3 * (k - 1) + L2 ≤ -1 ∧ 16 * k - 9 < 0) ∧
    -- average: shell `z_*S/r₁²`; linear `(ĝ/R_b² + η²)z_*S`; `η²R_b²z_*S`; lump `ηR_b²S`; `S/Λ²`; `Q` with density `𝖫^{-1}`; `ĝS`; `E`; `E` inside Prop. L
    (z + S - 1 < 0 ∧ -1 - Rb + z + S < 0 ∧ -2 * k + z + S < 0 ∧ -2 * k + Rb + z + S < 0 ∧ -k + Rb + S < 0 ∧ S - L2 < 0 ∧ -1 + z + S < 0 ∧ -1 + S < 0 ∧
      -3 / 2 + 1 + S / 2 < 0 ∧ -k + Rb - 3 / 2 + 1 + S / 2 < 0) ∧
    -- cubic term, far: `ĝR_b^{-2}z_*S`, `ĝz_*³S²A^{-4}`; near: `α³`, `α²ψ`, `αψ²`, `ψ³`
    (-1 - Rb + z + S < 0 ∧ -1 + 3 * z + 2 * S - 2 * A2 < 0 ∧ -1 + 2 * S + Rb < 0 ∧ -1 + 3 * S / 2 - Rb / 2 < 0 ∧ -1 + S - Rb < 0 ∧
      -1 + S / 2 + A2 - 3 * Rb / 2 < 0 ∧ -1 + S + z - Rb < 0) ∧
    -- the deterministic mass `ϖ`: `ĝ^{1/2}SR_b²`, `ĝ^{1/2}S^{1/2}R_b^{-1}`
    (-1 / 2 + S + Rb < 0 ∧ -1 / 2 + S / 2 - Rb / 2 < 0) ∧
    -- Prop. S: (5.2) at `A`; Prop. L in `L²`; lump; `Q`; `E`; `ϖ`; cubic
    (2 * z + S - 2 * A2 < 0 ∧ A2 + L2 / 2 - 1 - Rb < 0 ∧ A2 + L2 / 2 - 2 * k + Rb < 0 ∧ -k + Rb + L2 / 2 < 0 ∧ A2 + L2 / 2 - 1 < 0 ∧ -L2 / 2 < 0 ∧ A2 - 3 / 2 < 0 ∧
      -1 / 2 + L2 / 2 < 0 ∧ -1 + 3 * S / 2 < 0 ∧ -1 + S / 2 - Rb / 2 < 0 ∧ -1 + A2 - Rb < 0 ∧ -1 + S + z < 0) ∧
    -- other modes: shell (5.3), square root
    (-A2 < 0 ∧ (2 * z + S - 2 * A2) / 2 < 0 ∧ -1 + A2 - 3 * Rb / 2 < 0) := by
  intro k L2 Rb A2 S z
  simp only [k, L2, Rb, A2, S, z]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The margins that decide, at `e = 1/100`: `Λ^{-2}S`, `ηR_b²S`, `ĝq²`, linear terms, `Q`, the crude bound of `Q` (which fails). -/
theorem sh_window_num : let k := sh_k; let S := (1 / 2 : ℝ); let z := (1 / 3 : ℝ);
    S - (1 - k) = -1 / 100 ∧ -k - 4 * sh_e + S = -3 / 100 ∧ 2 * k - 1 = -1 / 50 ∧ -1 + 4 * sh_e + z + S = -19 / 150 ∧ -1 + z + S = -1 / 6 ∧ k - 1 + z + S = 97 / 300 := by
  intro k S z; simp only [k, S, z, sh_k, sh_e]; norm_num

/-- The far region: with the distance `ρ𝖫^d`, `d = 23/10`, side `ρ𝖫³` and correlation length `ρ𝖫^{5/6}` (no published bound used): `d - 5/6 > 1` for the far part,
`z_* (𝖫^d/𝖫³)⁴ S 𝖫^e → 0` for the near part, and side over correlation length `𝖫^{13/6}`. With the side `ρ𝖫²` no `d` exists. -/
theorem sh_far {e : ℝ} (e1 : e < 1 / 72) : (1 < 23 / 10 - (5 / 6 : ℝ) ∧ 1 / 3 + 4 * (23 / 10 - 3) + 1 / 2 + e < 0 ∧ 3 - 5 / 6 = (13 / 6 : ℝ)) ∧
    ∀ d : ℝ, 0 < e → 1 < d - 5 / 6 → 0 < 1 / 3 + 4 * (d - 2) + 1 / 2 + e := by
  refine ⟨⟨by norm_num, by linarith, by norm_num⟩, fun d _ h => by linarith⟩

/-- The first milestone M1, `S ≤ 𝖫^{1/50}`, `k = 9/20`: cubic term, stability, crude `Q`, shell, `E`. No Lemma 14, 15, Prop. L, S is needed. -/
theorem sh_window_M1 : let k := (9 / 20 : ℝ); let S := (1 / 50 : ℝ); let z := (1 / 3 : ℝ);
    -k + z + S = -29 / 300 ∧ 2 * k - 1 = -1 / 10 ∧ k - 1 + z + S = -59 / 300 ∧ z + S - 1 = -97 / 150 ∧ -3 / 2 + 1 + S / 2 = -49 / 100 := by
  intro k S z; simp only [k, S, z]; norm_num

end Rg
