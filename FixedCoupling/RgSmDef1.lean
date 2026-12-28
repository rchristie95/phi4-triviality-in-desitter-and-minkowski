import FixedCoupling.RgShUse
import FixedCoupling.RgCrDef2
import FixedCoupling.RgShDef

/-!
# From the lattice to the macroscopic torus, part 1: one family of tori with its flows, `sm_Fam`, and what is known about it, `sm_Base`

Definitions and statements only. For every spacing `a` the family contains the torus of side `L^{N(a)}` with `a L^N ≍ 𝖫^{pw+3}`, the critical flow on it (`σ = 1`, `m² = L^{-2N}`), the scale `J(a)` where
the flow with the lump stops, `a² L^{2J} ≍ ĝ`, and the length `m(k,a)` of the last step, `L^{2m} ≍ ĝ^{-k}`.

**Dictionary.** `φ`: spins (law `bx_torP l ν_x`). `φ' = φ/√r_a`, `r_a = 1 + z₀`: the field of the flow. `ν_x r_a = m² + ν₀ + t_x`, `t_x` the lump in lattice units (`sm_Fam.tl`).
`z_* = 1/p_J`. So `p_J t_x = a² θ_x`, `θ = -2τΩ² + r_a 𝗆' + O(P⁻²𝖫³)`, `τ = r_a t/(2 z_*)`. The macroscopic field is `φ'(x)/a`, integrals are `a⁴ ∑`, `X = ∫Ω³φ = a³ ∑ Ω³ φ_x`.
`cg = lim ĝ 𝖫 / r² = 8π²/(9 r²)`.

**Correction to `sh_FlowLast`.** There the smallness of `g₀`, hence of the bare coupling `l`, depends on the size `M` of the typical fields. But `M` has to be chosen after the power `pw` of the side and after
the order of the moments (the torus has `𝖫^{4 pw + ..}` blocks), while `l` is fixed before. `sm_FlowLast` has the smallness that depends on `k`, `M` only on `g_J`, and `g_J → 0` for each `l`. It follows
from the same three theorems (`sm_flow_last`).
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped NNReal
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- The flow and the last step together, with `k`, `M` chosen after the bound of `g₀`. -/
def sm_FlowLast : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => 4 ≤ q.P →
  ∃ δ : ℝ, 0 < δ ∧ ∀ Cb Cω B' : ℝ, 1 ≤ Cb → 1 ≤ Cω → 1 ≤ B' →
  ∃ B C Cz gs : ℝ, 1 ≤ B ∧ 0 < C ∧ 0 < Cz ∧ 0 < gs ∧ ∀ k M : ℝ, 0 < k → k < 1 / 2 → 1 ≤ M →
  ∃ (C' g1 : ℝ) (c' : ℕ), 0 < C' ∧ 0 < g1 ∧ ∀ (N J m : ℕ) (σ aD a : ℝ), 1 ≤ J → J + m + 2 ≤ N →
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  let E' : fl_Par := ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩
  E'.Ok → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) → a * (L : ℝ) ^ (2 * N) ≤ Cb →
  ∀ (g : ℕ → ℝ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → g J ≤ g1 → fl_Bgd E' CR Cb g Vb Kb γ →
    (L : ℝ) ^ (2 * J) ≤ g J * (L : ℝ) ^ (2 * N) →
    (Cz⁻¹ * (g J / g 0) ^ (1 / 3 : ℝ) ≤ E.p γ Vb Kb J ∧ E.p γ Vb Kb J ≤ Cz * (g J / g 0) ^ (1 / 3 : ℝ)) ∧
    ∀ (s : ℝ) (t ω : E.Site → ℝ), fl_Lump E s Cω t ω → (∀ x, E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x ≤ B' * g J) → s * (L : ℝ) ^ (J + m) ≤ 1 →
    g J ^ (-k) ≤ (L : ℝ) ^ (2 * m) → (L : ℝ) ^ (2 * m) ≤ (L : ℝ) ^ 2 * g J ^ (-k) →
    let F := E.flow γ (fl_V0 (Vb 0) t) J
    sh_Out E s C B B' δ (g J) (4 * Vb J 0 four).re (E.p γ Vb Kb J) t ω (Vb 0) (Vb J) F.1 (Kb J) F.2 ∧
    sh_LastOut E m s C' c' M (g J) (4 * Vb J 0 four).re (E.p γ Vb Kb J) t ω (fl_V0 (Vb 0) t) F.1 F.2

/-- One family of tori with its flows; all data are functions of the spacing `a`. -/
structure sm_Fam where
  (Nc L : ℕ)
  ne : NeZero L
  q : st_Prm
  /-- constants of the step and of `crit_Good` -/
  (Cp CR Cg : ℝ)
  /-- bare coupling, critical site mass, normalisation of the field in the limit, constant of the majorant of the lump -/
  (l νc r Ct : ℝ)
  /-- `ρ = 𝖫^pw`, side `≍ 𝖫^{pw+3}` -/
  pw : ℕ
  (N J : ℝ → ℕ)
  /-- the length `m(k,a)` of the last step -/
  mm : ℝ → ℝ → ℕ
  gb : ℝ → ℕ → ℝ
  V : ℝ → ℕ → ℝ × ℝ × ℝ
  K : ∀ a j, st_Act L (N a) j
attribute [instance] sm_Fam.ne

namespace sm_Fam
variable (F : sm_Fam) (a t : ℝ)
abbrev Site := norm_Site 4 (F.L ^ F.N a)
abbrev Fld := F.Site a → ℝ
/-- `m² = L^{-2N}`. -/
noncomputable def m2 : ℝ := ((F.L : ℝ) ^ (2 * F.N a))⁻¹
/-- The parameters of the flow. -/
noncomputable abbrev par : fl_Par := crit_par F.Nc F.L (F.N a) (F.J a) F.q F.Cp 1 (F.m2 a)
/-- The counterterms `γ̄_j`. -/
noncomputable def γ (j : ℕ) : ℂ := crit_gam (crit_w F.Nc F.L (F.N a) j 1 (F.m2 a)) (crit_G F.Nc F.L (F.N a) j 1 (F.m2 a)) (crit_V (F.V a j)) (F.K a j)
/-- The background potentials. -/
noncomputable def Vb (j : ℕ) : (F.par a).Pot := crit_V (F.V a j)
/-- `p_J`. -/
noncomputable def p : ℝ := (F.par a).p (F.γ a) (F.Vb a) (F.K a) (F.J a)
/-- `r_a = 1 + z₀`. -/
noncomputable def ra : ℝ := 1 + (F.V a 0).2.1
/-- `z_* = 1/p_J`. -/
noncomputable def zs : ℝ := (F.p a)⁻¹
/-- `ḡ_J`, the reference coupling of the norms, and `ĝ = g_J`, the actual one. -/
noncomputable def g : ℝ := F.gb a (F.J a)
noncomputable def G : ℝ := (F.V a (F.J a)).1
/-- `P`, the side in macroscopic units. -/
noncomputable def side : ℝ := a * (F.L : ℝ) ^ F.N a
/-- `|x|`, and `Ω(x)`. -/
noncomputable def nr (x : F.Site a) : ℝ := bx_nr (bx_torY a x)
noncomputable def Om (x : F.Site a) : ℝ := conf (bx_torY a x)
/-- The added mass `w = z_* 𝗆`: `z_* ρ⁻²` times a piecewise linear function, `0` for `|x| ≤ ρ`, `1` for `|x| ≥ 3ρ/2`. No smoothness is needed: `fl_Lump` asks for a Lipschitz bound only. -/
noncomputable def w (x : F.Site a) : ℝ := F.zs a * (bx_LL a ^ (2 * F.pw))⁻¹ * min 1 (max 0 (2 * F.nr a x / bx_LL a ^ F.pw - 2))
/-- The torus family of `RgBxDef`, with a given end `t1` of the path. The lump is not cut near the faces (`u = 1`): `|x|` is Lipschitz on the torus. -/
noncomputable def T (t1 : ℝ → ℝ) : bx_Fam where
  n a := F.L ^ F.N a
  n0 a := inferInstance
  zs := F.zs
  ra := F.ra
  u _ _ := 1
  w := F.w
  t1 := t1
/-- The lump in lattice units, for the field `φ'`. -/
noncomputable def tl (x : F.Site a) : ℝ := F.ra a * ((F.T 0).mass F.νc a t x - crit_nu (F.m2 a) (F.V a 0))
/-- `ϑ`, the majorant of the lump in macroscopic units. (`P⁻²𝖫³` instead of `P⁻²𝖫^{8/3}`: then the constant does not depend on `l`.) -/
noncomputable def th (x : F.Site a) : ℝ := F.Om a x ^ 2 + (bx_LL a ^ (2 * F.pw))⁻¹ * min 1 (F.nr a x / bx_LL a ^ F.pw) ^ 4 + bx_LL a ^ 3 / F.side a ^ 2
/-- The majorant in lattice units. -/
noncomputable def om (x : F.Site a) : ℝ := F.Ct * F.zs a * a ^ 2 * F.th a x
/-- The potential and the activity at the scale `J`, with the lump. -/
noncomputable def fl : (F.par a).Pot × (F.par a).Act (F.J a) := (F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) (F.tl a t)) (F.J a)
/-- The values of `t` for which the flow is controlled: `0 ≤ τ ≤ 3/2`. -/
def Rng : Prop := 0 ≤ t ∧ F.ra a * t ≤ 3 * F.zs a
/-- `S = ⟨X²⟩` of the spins. -/
noncomputable def S : ℝ := ((F.T 0).sys F.l F.νc a t).S
/-- **The path**: `0 ≤ τ ≤ 3/2` and `S ≤ K 𝖫^{1/2}`. -/
def Path (K a t : ℝ) : Prop := F.Rng a t ∧ F.S a t ≤ K * √(bx_LL a)
end sm_Fam

/-- **What the critical flow, the flow with the lump and the last step give for the family.** Proved from `crit_a`, `crit_c`, `crit_lim`, `crit_asy`, `sm_FlowLast` in `RgSmGl*`. -/
structure sm_Base (F : sm_Fam) : Prop where
  P8 : 8 ≤ F.q.P
  /-- More than prop:step needs (`2P+15`): two letters `∇^βχ`, `|β| ≤ P+6`, of Theorem J need `2P+12` differences of the covariance, and `cov_*` gives `n + 7 ≤ 2 Nc`. -/
  Nc : 8 * F.q.P + 24 ≤ 2 * F.Nc
  L1 : 81 ≤ F.L
  L2 : 80 + 2 * F.q.P < F.L
  pw : 10 ≤ F.pw
  l0 : 0 < F.l
  l1 : F.l ≤ 1
  r0 : 1 / 2 ≤ F.r ∧ F.r ≤ 2
  Ct : 0 < F.Ct
  /-- `νc` is the critical site mass. -/
  crit : Critical (crit_rho F.l F.νc) 1
  side : ∀ᶠ a in 𝓝[>] 0, bx_LL a ^ (F.pw + 3) ≤ F.side a ∧ F.side a ≤ F.L * bx_LL a ^ (F.pw + 3)
  good : ∀ᶠ a in 𝓝[>] 0, crit_Good F.Nc F.L (F.N a) F.q F.Cp F.CR F.Cg F.l 1 (F.m2 a) (F.gb a) (F.V a) (F.K a)
  ra : Tendsto F.ra (𝓝[>] 0) (𝓝 F.r)
  /-- `|ν - μ_c|` for the site mass `ν` of the background. -/
  cr : ∃ C, ∀ᶠ a in 𝓝[>] 0, |crit_nu (F.m2 a) (F.V a 0) - F.νc| ≤ C * (F.N a : ℝ) ^ 3 / (F.L : ℝ) ^ (2 * F.N a)
  /-- `ĝ 𝖫 → 8π²/9`, for both couplings. -/
  g : Tendsto (fun a => F.g a * bx_LL a) (𝓝[>] 0) (𝓝 (8 * Real.pi ^ 2 / 9))
  G : Tendsto (fun a => F.G a * bx_LL a) (𝓝[>] 0) (𝓝 (8 * Real.pi ^ 2 / 9))
  /-- `Λ₀⁻² = a² L^{2J} ≍ ĝ`. -/
  J : ∀ᶠ a in 𝓝[>] 0, 1 ≤ F.J a ∧ F.J a + 2 ≤ F.N a ∧ a ^ 2 * (F.L : ℝ) ^ (2 * F.J a) ≤ F.g a ∧ F.g a ≤ 2 * F.L ^ 2 * (a ^ 2 * (F.L : ℝ) ^ (2 * F.J a))
  mm : ∀ k, 0 < k → k < 1 / 2 → ∀ᶠ a in 𝓝[>] 0, F.J a + F.mm k a + 2 ≤ F.N a ∧ a * (F.L : ℝ) ^ (F.J a + F.mm k a) ≤ 1 ∧
    F.g a ^ (-k) ≤ (F.L : ℝ) ^ (2 * F.mm k a) ∧ (F.L : ℝ) ^ (2 * F.mm k a) ≤ (F.L : ℝ) ^ 2 * F.g a ^ (-k)
  zs : ∃ c C, 0 < c ∧ ∀ᶠ a in 𝓝[>] 0, c * bx_LL a ^ (1 / 3 : ℝ) ≤ F.zs a ∧ F.zs a ≤ C * bx_LL a ^ (1 / 3 : ℝ)
  lump : ∃ Cω, ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → fl_Lump (F.par a) a Cω (F.tl a t) (F.om a)
  out : ∃ δ B C B', 0 < δ ∧ ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → sh_Out (F.par a) a C B B' δ (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) (F.Vb a 0) (F.Vb a (F.J a)) (F.fl a t).1 (F.K a (F.J a)) (F.fl a t).2
  /-- The last step, for every `k < 1/2` and every size `M` of the typical fields. -/
  last : ∀ k M, 0 < k → k < 1 / 2 → 1 ≤ M → ∃ (C' : ℝ) (c' : ℕ), 0 < C' ∧ ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t →
    sh_LastOut (F.par a) (F.mm k a) a C' c' M (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) (fl_V0 (F.Vb a 0) (F.tl a t)) (F.fl a t).1 (F.fl a t).2

/-- `Φ` holds for all families with `sm_Base`, if the bare coupling is small; the bound may depend on the constants of the flow (`L`, …, `Ct`), not on `a`, `pw`, `l`. -/
def sm_All (Φ : sm_Fam → Prop) : Prop := ∀ (Nc L : ℕ) (q : st_Prm) (Cp CR Cg Ct : ℝ), ∃ ls : ℝ, 0 < ls ∧ ∀ F : sm_Fam,
  F.Nc = Nc → F.L = L → F.q = q → F.Cp = Cp → F.CR = CR → F.Cg = Cg → F.Ct = Ct → F.l ≤ ls → sm_Base F → Φ F

theorem sm_flow_last (h1 : sh_OutThm) (h3 : sh_ProdThm) (h2 : sh_LastThm) : sm_FlowLast := by
  unfold sh_OutThm sh_OutFrame at h1; unfold sh_LastThm at h2; unfold sh_ProdThm at h3; unfold sm_FlowLast
  refine fl_mono (fl_and (fl_and h1 h3) h2) ?_
  intro Nc L _ q Cp CL CR Cc Mc _ _ _ _ _ H hP
  obtain ⟨⟨⟨δ1, d1, H1⟩, H3⟩, H2⟩ := H
  obtain ⟨δ2, d2, H2⟩ := H2 hP
  refine ⟨min δ1 δ2, lt_min d1 d2, fun Cb Cω B' b1 b2 b3 => ?_⟩
  obtain ⟨B, C, c, g1, B1, C0, c0, p1, H1⟩ := H1 _ (lt_min d1 d2) (min_le_left _ _) Cb Cω B' b1 b2 b3
  obtain ⟨Cz, g3, z0, p3, H3⟩ := H3 Cb b1
  refine ⟨B, C, Cz, min g1 g3, B1, C0, z0, lt_min p1 p3, fun k M k0 k1 M1 => ?_⟩
  obtain ⟨C', g2, c', C0', p2, H2⟩ := H2 _ (lt_min d1 d2) (min_le_right _ _) Cb Cω B' B C k M b1 b2 b3 B1 C0 k0 k1 M1
  refine ⟨C', g2, c', C0', p2, ?_⟩
  intro N J m σ aD a hJ1 hN E E' ok a1 a2 g Vb Kb γ hg hgJ bg hJ
  have Q := H3 N σ aD a (by omega) ok a1 a2 g Vb Kb γ (hg.trans (min_le_right _ _)) bg J (by omega)
  have e : fl_Par.p ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩ γ Vb Kb J = E.p γ Vb Kb J := by
    unfold fl_Par.p; exact congrArg (fun v : st_Pot L N × st_Act L N J => (2 * v.1 0 two).re) (sh_lin_J γ Vb Kb J)
  rw [e] at Q
  refine ⟨Q, fun s t ω lu sz sS q1 q2 => ?_⟩
  have O := H1 N J σ aD a (by omega) ok a1 a2 g Vb Kb γ (hg.trans (min_le_left _ _)) bg hJ s t ω lu sz
  exact ⟨O, H2 N J m σ aD a hJ1 hN ok a1 a2 s (g J) _ _ t ω (Vb 0) (Vb J) _ (Kb J) _ hgJ lu sS q1 q2 O⟩

end Rg
