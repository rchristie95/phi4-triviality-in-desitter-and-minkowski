import FixedCoupling.RgCrDef
import FixedCoupling.RgFlDef
/-!
# The critical flow: statements that involve the constants of prop:step

All statements have the form `fl_Pre2` of `RgFlDef`, so they hold together with those of the other parts, with one choice of constants. `C_s ≤ C_D'`
bounds `z̄_j/ḡ_j`, `μ̄_j/ḡ_j`; `C_r ≤ C_RG` is for the strict inequality in (A3).

Differences from `plan/crit_draft.lean`:
* `crit_Good.recur` is new: `ḡ_{j+1} = ḡ_j - β_j ḡ_j²`. Without it `ḡ` is fixed only up to `C ḡ²|log ḡ|`, and `crit_asy` is false: with
  `1/ḡ_j` changed by `c min(j, |log λ|)` all other clauses still hold (with a larger `C`), and at `j ~ |log λ|` the error is `c j`, for every `λ`;
* `crit_lim` is uniform for `σ ≥ σ₀`, for every `σ₀ > 1/L`, and not for all `σ > 1/L` at once: its proof uses compactness in `σ`, and `mom_Scale` excludes
  `σ = 1/L`. The limits do not depend on `σ₀`;
* `ct_Pt` is for sequences in which the reference coupling `g` of the norms varies too, as it does along a sequence of critical flows;
* `ct_Trans` needs only `st_Adm`.
-/
open Finset MeasureTheory Filter Topology
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-! ### The map with its own `γ`, in the coordinates `(g, z, ν)` -/
section
variable {L N j : ℕ} [NeZero L]
/-- `K₊` of the map with the pair's own `γ`. -/
noncomputable def ct_K (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Act L N (j + 1) := st_oK w Γ (crit_gam w Γ V K) V K
/-- `V₊` of the map with the pair's own `γ`. -/
noncomputable def ct_V (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Pot L N := st_oV w Γ (crit_gam w Γ V K) V K
/-- The coordinates `(g, z, ν)` of a potential, read at the site `0`; `ν` is unscaled. Left inverse of `crit_V`. -/
noncomputable def ct_crd (V : st_Pot L N) : ℝ × ℝ × ℝ :=
  ((4 * V 0 four).re, (-2 * V 0 (dd ⟨(0, 0), le_rfl⟩)).re, (2 * V 0 two).re)
omit [NeZero L] in
theorem ct_crd_V (v : ℝ × ℝ × ℝ) : ct_crd (crit_V v : st_Pot L N) = v := by
  obtain ⟨g, z, ν⟩ := v
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [ct_crd, crit_V] <;> ring

/-- The pair is an admissible background with its own `γ`, and real. The norm is that with the coupling `g`; `r` is `8 C_RG` in prop:step. -/
def crit_Ad (q : st_Prm) (g Cp r : ℝ) (w Γ : st_Cov L N) (V : ℝ × ℝ × ℝ) (K : st_Act L N j) : Prop :=
  st_Bg q g Cp r w Γ (crit_V V) K (crit_gam w Γ (crit_V V) K) ∧ ∀ X φ, (K X φ).im = 0
omit [NeZero L] in
theorem crit_V_four (g : ℝ) : (crit_V (g, 0, 0) : st_Pot L N) = st_V4 g := by
  funext x S; cases S <;> simp [crit_V, st_V4]
/-- The condition can be met: `V = (g, 0, 0)`, `K = 0`. -/
theorem crit_Ad_inhab (q : st_Prm) {g Cp r : ℝ} (hg : 0 < g) (hC : 0 ≤ Cp) (w Γ : st_Cov L N) : crit_Ad q g Cp r w Γ (g, 0, 0) (0 : st_Act L N j) := by
  refine ⟨?_, fun _ _ => rfl⟩
  unfold crit_gam
  rw [crit_V_four]
  exact st_Bg_inhab q hg hC w Γ
/-- A larger `r` is allowed: the domain `4 C_RG` of `crit_own` lies in the domain `8 C_RG` of prop:step. -/
theorem crit_Ad.mono {q : st_Prm} {g Cp r r' : ℝ} {w Γ : st_Cov L N} {V : ℝ × ℝ × ℝ} {K : st_Act L N j} (h : crit_Ad q g Cp r w Γ V K) (hg : 0 ≤ g)
    (hr : r ≤ r') : crit_Ad q g Cp r' w Γ V K :=
  ⟨{ h.1 with small := h.1.small.trans (ENNReal.ofReal_le_ofReal (by gcongr)) }, h.2⟩
end

/-- The flow in terms of `ct_K`, `ct_V`, `ct_crd`. -/
theorem crit_Flow.step {Nc L N : ℕ} [NeZero L] {σ m2 : ℝ} {V : ℕ → ℝ × ℝ × ℝ} {K : ∀ j, st_Act L N j} (h : crit_Flow Nc L N σ m2 V K) {j : ℕ}
    (hj : j + 1 < N) : K (j + 1) = ct_K (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (V j)) (K j) ∧
      V (j + 1) = ct_crd (ct_V (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (V j)) (K j)) :=
  ⟨h.hK j hj, by rw [ct_V, ← h.hV j hj, ct_crd_V]⟩

/-! ### (a) -/
/-- The critical flow on the torus of side `L^N`, with reference couplings `ḡ_j`. Everything is for `j < N`, steps are for `j + 1 < N`. -/
structure crit_Good (Nc L N : ℕ) [NeZero L] (q : st_Prm) (Cp CR C lam σ m2 : ℝ) (gb : ℕ → ℝ) (V : ℕ → ℝ × ℝ × ℝ) (K : ∀ j, st_Act L N j) :
    Prop where
  flow : crit_Flow Nc L N σ m2 V K
  start : gb 0 = (V 0).1 ∧ (V 0).1 = lam * (1 + (V 0).2.1) ^ 2
  real : ∀ j, j < N → ∀ X φ, (K j X φ).im = 0
  pos : ∀ j, j < N → 0 < gb j
  ratio : ∀ j, j + 1 < N → gb j / 2 ≤ gb (j + 1) ∧ gb (j + 1) ≤ gb j
  /-- `ḡ` is the exact quadratic flow, with the coefficient of the actual map. -/
  recur : ∀ j, j + 1 < N → gb (j + 1) = gb j - (crit_coef Nc L N j σ m2).β * gb j ^ 2
  /-- The flow is an admissible background of prop:step at every step, in the norm with `ḡ_j`. -/
  bg : ∀ j, j + 1 < N → st_Bg q (gb j) Cp (8 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (V j)) (K j)
    (crit_gam (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (V j)) (K j))
  g_near : ∀ j, j < N → |(V j).1 - gb j| ≤ C * (gb j ^ 2 * |Real.log (gb j)|)
  g_step : ∀ j, j + 1 < N → |(V (j + 1)).1 - (V j).1| ≤ C * gb j ^ 2
  /-- The second bound leaves room in `𝒟_B` for a lump: the coefficient of `φΔφ` in `crit_V` is `-z/2`. -/
  z_le : ∀ j, j < N → |(V j).2.1| ≤ C * gb j ∧ |(V j).2.1| ≤ Cp * gb j
  nu_le : ∀ j, j < N → |(V j).2.2| ≤ C * gb j / (L : ℝ) ^ (2 * j)
  K_dom : ∀ j, j < N → st_DB j (gb j) 1 Cp (crit_V (V j) : st_Pot L N) ∧ st_Adm (K j)
  K_le : ∀ j, j < N → st_nK q 1 (gb j) (K j) ≤ ENNReal.ofReal (C * gb j ^ 3)
  /-- Rough growth; the exact constant is `crit_asy`. -/
  asy : ∀ j, j < N → (j : ℝ) / C - C ≤ 1 / gb j - 1 / lam ∧ 1 / gb j - 1 / lam ≤ C * (j + 1)

/-- The constant may be enlarged. So the statements "for all `C`" below can be applied to flows with different constants together, and
to an arbitrary flow together with one of `crit_a`. -/
theorem crit_Good.mono {Nc L N : ℕ} [NeZero L] {q : st_Prm} {Cp CR C C' lam σ m2 : ℝ} {gb : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} {K : ∀ j, st_Act L N j}
    (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (hC : 0 < C) (hCC : C ≤ C') : crit_Good Nc L N q Cp CR C' lam σ m2 gb V K :=
  { h with
    g_near := fun j hj => (h.g_near j hj).trans (by gcongr)
    g_step := fun j hj => (h.g_step j hj).trans (by gcongr)
    z_le := fun j hj => ⟨(h.z_le j hj).1.trans (by have := (h.pos j hj).le; gcongr), (h.z_le j hj).2⟩
    nu_le := fun j hj => (h.nu_le j hj).trans (by have := (h.pos j hj).le; gcongr)
    K_le := fun j hj => (h.K_le j hj).trans (ENNReal.ofReal_le_ofReal (by have := (h.pos j hj).le; gcongr))
    asy := fun j hj => by
      have a : (j : ℝ) / C' ≤ j / C := by gcongr
      have b : C * ((j : ℝ) + 1) ≤ C' * (j + 1) := by gcongr
      exact ⟨by linarith [(h.asy j hj).1], (h.asy j hj).2.trans b⟩ }

/-- **(a)**: existence, uniformly in `N`, `σ`, `m²`, `lam`. -/
def crit_a : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∃ C ls : ℝ, 0 < C ∧ 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls → ∀ N : ℕ, 2 ≤ N →
  ∀ σ m2 : ℝ, (L : ℝ)⁻¹ < σ → σ ≤ 1 → 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∃ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K

/-- `ḡ_j ~ 1/(β' j)`, uniformly in `N`, `σ`, `m²`, `lam`. For the actual coupling use `g_near`: `1/g_j - 1/ḡ_j = O(|log ḡ_j|)`. -/
def crit_asy : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ C : ℝ, 0 < C → ∃ ls : ℝ, 0 < ls ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ,
  ∀ lam : ℝ, 0 < lam → lam ≤ ls → ∀ N : ℕ, 2 ≤ N → ∀ σ m2 : ℝ, (L : ℝ)⁻¹ < σ → σ ≤ 1 → 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ →
  ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → ∀ j < N, |1 / gb j - 1 / lam - crit_bt L * j| ≤ ε * j + T

/-- **(a), the limits** `z₀ → r - 1`, `ν₀ → (critical mass) r`, for EVERY flow with the bounds of (a) (they are not unique on a finite torus), uniformly
in `m²` and in `σ ≥ σ₀`, with limits that depend neither on `σ` nor on `σ₀`. -/
def crit_lim : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ C : ℝ, 0 < C → ∃ ls : ℝ, 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls →
  ∃ zi νi : ℝ, |zi| ≤ C * (2 * lam) ∧ ∀ σ₀ : ℝ, (L : ℝ)⁻¹ < σ₀ → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ σ m2 : ℝ, σ₀ ≤ σ → σ ≤ 1 → 0 ≤ m2 →
    m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → |(V 0).2.1 - zi| ≤ ε ∧ |(V 0).2.2 - νi| ≤ ε

/-! ### (b) -/
/-- **(b)** on one torus: at the site mass of the flow the two-point function at the lowest momenta is that of the covariance `(1+z₀)(-Δ+m²)⁻¹`, up to a
relative error `O(ḡ_{N-1})`. -/
def crit_b : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ C : ℝ, 0 < C → ∃ C' ls : ℝ, 0 < C' ∧ 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls →
  ∀ N : ℕ, 2 ≤ N → ∀ σ m2 : ℝ, (L : ℝ)⁻¹ < σ → σ ≤ 1 → ((L : ℝ) ^ (2 * N + 2))⁻¹ ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ →
  ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → ∀ k : Fin 4 → ℤ, (∀ μ, |k μ| ≤ 1) →
    |(crit_sy (L ^ N) k + m2) / (1 + (V 0).2.1) * crit_S (L ^ N) lam (crit_nu m2 (V 0)) k - 1| ≤ C' * gb (N - 1)

/-- **(b), the critical point**: replaces `μ_c(0) = μ_c` and (mucdiff). `C'` does not depend on `lam` and `N`. -/
def crit_c : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ C : ℝ, 0 < C → ∃ C' ls : ℝ, 0 < C' ∧ 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls →
  ∃ nc : ℝ, FlatTriviality.Critical (crit_rho lam nc) 1 ∧ (∀ nu, FlatTriviality.Subcrit (crit_rho lam nu) 1 ↔ nc < nu) ∧
  ∀ N : ℕ, 2 ≤ N → ∀ σ m2 : ℝ, (L : ℝ)⁻¹ < σ → σ ≤ 1 → ((L : ℝ) ^ (2 * N + 2))⁻¹ ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ →
  ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → |crit_nu m2 (V 0) - nc| ≤ C' * (N : ℝ) ^ 3 / (L : ℝ) ^ (2 * N)

/-! ### (A3) for the map with its own `γ` -/
/-- `R = C_RG`, `κ' = 1/16`, on the domain `‖K‖ ≤ 4 C_RG g³`; to be used with `a_* = 2 C_RG`, `a = 4 C_RG`. `V` in the coordinates `(g, z, ν)`. -/
def crit_own : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∃ M gs : ℝ, 0 < M ∧ 0 < gs ∧ ∀ (N j : ℕ) (σ m2 : ℝ),
  mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1 → ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ g →
  let w := crit_w Nc L N j σ m2; let Γ := crit_G Nc L N j σ m2
  let ad := fun (V : ℝ × ℝ × ℝ) (K : st_Act L N j) => crit_Ad q g Cp (4 * CR) w Γ V K
  let kp := fun (V : ℝ × ℝ × ℝ) (K : st_Act L N j) => ct_K w Γ (crit_V V) K
  let vp := fun (V : ℝ × ℝ × ℝ) (K : st_Act L N j) => ct_V w Γ (crit_V V) K
  let nv := fun V : st_Pot L N => st_nV j (mom_l q.l₀ L j) V
  (∀ V, ad V 0 → st_nK q 1 gp (kp V 0) ≤ ENNReal.ofReal (CR * gp ^ 3)) ∧
  (∀ V K, ad V K → vp V K = crit_V (ct_crd (vp V K))) ∧
  (∀ V K V' K', ad V K → ad V' K' →
    st_nK q 1 gp (kp V K - kp V' K') ≤ ENNReal.ofReal (1 / 16) * st_nK q 1 g (K - K') + ENNReal.ofReal (M * g ^ 2 * nv (crit_V V - crit_V V')) ∧
    nv ((vp V K - vp V 0) - (vp V' K' - vp V' 0)) ≤ M * ((st_nK q 1 g (K - K')).toReal + g ^ 2 * nv (crit_V V - crit_V V')))

/-! ### Continuity and transport on finite tori (the part `contin`, minimal version) -/
/-- **Pointwise continuity of one step** on one torus, in `(σ, m², T)`, the input and the coupling `g` of the norms, along sequences. The limit is assumed
to be admissible too. Convergence of the field derivatives of `K` follows from the uniform bounds. -/
def ct_Pt : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∃ gs : ℝ, 0 < gs ∧ ∀ N j : ℕ,
  let ok := fun (σ m2 T g : ℝ) (v : ℝ × ℝ × ℝ) (K : st_Act L N j) =>
    mom_Scale q.P L N j j σ 0 m2 T 1 ∧ 0 < g ∧ g ≤ gs ∧ crit_Ad q g Cp (8 * CR) (crit_w Nc L N j σ m2) (st_Gam Nc L N j σ 0 m2 T) v K
  ∀ (σ m2 T g : ℕ → ℝ) (v : ℕ → ℝ × ℝ × ℝ) (K : ℕ → st_Act L N j) (σ₀ m₀ T₀ g₀ : ℝ) (v₀ : ℝ × ℝ × ℝ) (K₀ : st_Act L N j),
    (∀ n, ok (σ n) (m2 n) (T n) (g n) (v n) (K n)) → ok σ₀ m₀ T₀ g₀ v₀ K₀ →
    Tendsto σ atTop (𝓝 σ₀) → Tendsto m2 atTop (𝓝 m₀) → Tendsto T atTop (𝓝 T₀) → Tendsto v atTop (𝓝 v₀) →
    (∀ X, Conn (st_G L N j) X → ∀ φ, Tendsto (fun n => K n X φ) atTop (𝓝 (K₀ X φ))) →
  Tendsto (fun n => ct_crd (ct_V (crit_w Nc L N j (σ n) (m2 n)) (st_Gam Nc L N j (σ n) 0 (m2 n) (T n)) (crit_V (v n)) (K n))) atTop
    (𝓝 (ct_crd (ct_V (crit_w Nc L N j σ₀ m₀) (st_Gam Nc L N j σ₀ 0 m₀ T₀) (crit_V v₀) K₀))) ∧
  ∀ X, Conn (st_G L N (j + 1)) X → ∀ φ,
    Tendsto (fun n => ct_K (crit_w Nc L N j (σ n) (m2 n)) (st_Gam Nc L N j (σ n) 0 (m2 n) (T n)) (crit_V (v n)) (K n) X φ) atTop
      (𝓝 (ct_K (crit_w Nc L N j σ₀ m₀) (st_Gam Nc L N j σ₀ 0 m₀ T₀) (crit_V v₀) K₀ X φ))

/-- A finite set of blocks of `ℤ⁴`, projected to the torus `N`. -/
def ct_prX (L j N : ℕ) (Y : Finset (Fin 4 → ℤ)) : Finset (st_Blk L N j) := Y.image fun c i => (c i : ZMod (L ^ (N - j)))
/-- Two activities on two tori agree on the connected polymers of diameter at most `r` blocks,
for fields that agree near them: `Y` is a common lift of the two polymers. For `N = N'`, `K = K'` this is locality, not translation invariance. -/
def ct_Agr (L j N N' : ℕ) [NeZero L] (r : ℤ) (K : st_Act L N j) (K' : st_Act L N' j) : Prop :=
  ∀ Y : Finset (Fin 4 → ℤ), (∀ c ∈ Y, ∀ c' ∈ Y, ∀ i, |c i - c' i| ≤ r) → Conn (st_G L N j) (ct_prX L j N Y) → Conn (st_G L N' j) (ct_prX L j N' Y) →
  ∀ (φ : st_Fld L N) (φ' : st_Fld L N'), (∀ x : Fin 4 → ℤ, (∃ c ∈ Y, ∀ μ, |x μ - (L : ℤ) ^ j * c μ| ≤ 16 * (L : ℤ) ^ j) →
    φ (fun μ => (x μ : ZMod (L ^ N))) = φ' (fun μ => (x μ : ZMod (L ^ N')))) → K (ct_prX L j N Y) φ = K' (ct_prX L j N' Y) φ'
/-- **Transport between two tori.** No norm, no smallness; integrals that diverge do so on both tori. `N = N'` is locality on one torus.
`3 ≤ P` as in prop:step, so that its lemmas apply. -/
def ct_Trans : Prop := ∀ (P Nc L N N' j : ℕ) [NeZero L] (σ aD a T : ℝ), 3 ≤ P → 2 * P + 15 ≤ 2 * Nc → mom_Scale P L N j j σ aD a T 1 →
  mom_Scale P L N' j j σ aD a T 1 → ∀ (v : ℝ × ℝ × ℝ) (K : st_Act L N j) (K' : st_Act L N' j), st_Adm K → st_Adm K' →
  ∀ r r' : ℤ, 0 ≤ r' → (L : ℤ) * (r' + 10) ≤ r → r + 40 ≤ (L : ℤ) ^ (N - j) → r + 40 ≤ (L : ℤ) ^ (N' - j) → ct_Agr L j N N' r K K' →
  let w := fun n => st_wj Nc L n j σ aD a; let Γ := fun n => st_Gam Nc L n j σ aD a T
  ct_crd (ct_V (w N) (Γ N) (crit_V v) K) = ct_crd (ct_V (w N') (Γ N') (crit_V v) K') ∧
  ct_Agr L (j + 1) N N' r' (ct_K (w N) (Γ N) (crit_V v) K) (ct_K (w N') (Γ N') (crit_V v) K')

/-! ### Interface to the part `flow` -/
/-- The parameters of the part `flow` for a critical flow: `a_Δ = 0`, `a_∅ = m²`. -/
abbrev crit_par (Nc L N J : ℕ) [NeZero L] (q : st_Prm) (Cp σ m2 : ℝ) : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, 0, m2⟩

section bridge
variable {Nc L N J : ℕ} [NeZero L] {q : st_Prm} {Cp CR C Cb lam σ m2 : ℝ} {gb : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} {K : ∀ j, st_Act L N j}

/-- The conditions of prop:step at all scales that are used. -/
theorem crit_ok (hJ : J + 2 ≤ N) (h1 : 81 ≤ L) (h2 : 80 + 2 * q.P < L) (hσ : (L : ℝ)⁻¹ < σ) (hσ1 : σ ≤ 1) (h0 : 0 ≤ m2)
    (hm : m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹) : (crit_par Nc L N J q Cp σ m2).Ok where
  sc j hj := by
    have hj' : j ≤ J := hj
    have hL : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    refine ⟨h1, h2, by show j + 1 < N; omega, hσ, hσ1, by norm_num, h0, hm.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL)),
      fun h => absurd h (lt_irrefl _), ?_, zero_le_one, by simp⟩
    show cov_Tj L σ (j + 1) ≤ _
    rw [cov_Tj, ite_eq_right (Nat.succ_ne_zero j)]
    have : (0 : ℝ) < (L : ℝ) ^ (j + 1) := by positivity
    nlinarith

theorem crit_Good.C0 (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (hN : 0 < N) : 0 ≤ C := by
  have h1 := (abs_nonneg _).trans (h.z_le 0 hN).1
  exact nonneg_of_mul_nonneg_left h1 (h.pos 0 hN)

/-- The first coupling is small with `lam`. -/
theorem crit_Good.g0 (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (hN : 0 < N) (hl : 0 < lam) (hs : 2 * C * lam ≤ 1) : gb 0 ≤ 2 * lam := by
  have h1 := (h.asy 0 hN).1
  have hg := h.pos 0 hN
  have h2 : C ≤ 1 / (2 * lam) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : 1 / lam = 1 / (2 * lam) + 1 / (2 * lam) := by field_simp; norm_num
  have h4 : 1 / (2 * lam) ≤ 1 / gb 0 := by
    have : ((0 : ℕ) : ℝ) / C = 0 := by simp
    linarith
  exact (one_div_le_one_div (by positivity) hg).1 h4

/-- `ḡ` decreases, and the actual coupling changes slowly. -/
theorem crit_Good.near (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (i n : ℕ) (hn : i + n < N) :
    gb (i + n) ≤ gb i ∧ |(V i).1 - (V (i + n)).1| ≤ C * n * gb i ^ 2 := by
  have hC := h.C0 (by omega)
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have hp := h.pos (i + n) (by omega)
    have s := h.g_step (i + n) hn
    have r := (h.ratio (i + n) hn).2
    refine ⟨r.trans a, ?_⟩
    have e : C * gb (i + n) ^ 2 ≤ C * gb i ^ 2 := by gcongr
    have t := abs_sub_le (V i).1 (V (i + n)).1 (V (i + n + 1)).1
    rw [abs_sub_comm (V (i + n)).1] at t
    show |(V i).1 - (V (i + n + 1)).1| ≤ _
    push_cast
    linarith

/-- **The critical flow is a background for the part `flow`**, up to every scale `J ≤ N - 2`, in particular `J = N - 2`; `C_b` is any number `≥ C`. -/
theorem crit_bgd (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (hJ : J + 2 ≤ N) (hC : C ≤ Cb) :
    fl_Bgd (crit_par Nc L N J q Cp σ m2) CR Cb gb (fun j => crit_V (V j)) K
      (fun j => crit_gam (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (V j)) (K j)) where
  K0 := h.flow.K0
  Vs j hj := h.flow.hV j (by have : j < J := hj; omega)
  Ks j hj := h.flow.hK j (by have : j < J := hj; omega)
  g0 j hj := h.pos j (by have : j ≤ J := hj; omega)
  gr j hj := h.ratio j (by have : j < J := hj; omega)
  gl i j hij hj := by
    have hj' : j ≤ J := hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    have := (h.near i n (by omega)).2
    have e : ∀ k, (4 * (crit_V (V k) : st_Pot L N) 0 four).re = (V k).1 := fun k => congrArg Prod.fst (ct_crd_V (L := L) (N := N) (V k))
    show |(4 * (crit_V (V i) : st_Pot L N) 0 four).re - (4 * (crit_V (V (i + n)) : st_Pot L N) 0 four).re| ≤ _
    rw [e, e]
    refine this.trans ?_
    push_cast
    rw [add_sub_cancel_left]
    gcongr
  bg j hj := h.bg j (by have : j ≤ J := hj; omega)
  gV j hj := by
    have hj' : j < N := by have : j ≤ J := hj; omega
    have e : (4 * (crit_V (V j) : st_Pot L N) 0 four).re = (V j).1 := congrArg Prod.fst (ct_crd_V (L := L) (N := N) (V j))
    show |(4 * (crit_V (V j) : st_Pot L N) 0 four).re - gb j| ≤ _
    rw [e]
    have hC0 := (h.C0 (by omega)).trans hC
    calc _ ≤ C * (gb j ^ 2 * |Real.log (gb j)|) := h.g_near j hj'
      _ ≤ Cb * (gb j ^ 2 * |Real.log (gb j)|) := by gcongr
      _ = Cb * gb j ^ 2 * |Real.log (gb j)| := by ring
      _ ≤ _ := by gcongr; linarith
  zV j hj := by
    have := (h.z_le j (by have : j ≤ J := hj; omega)).2
    show ‖(crit_V (V j) : st_Pot L N) 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ Cp / 2 * gb j
    have e : (crit_V (V j) : st_Pot L N) 0 (dd ⟨(0, 0), le_rfl⟩) = ((-(V j).2.1 / 2 : ℝ) : ℂ) := by simp [crit_V]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_two]
    linarith
  νV j hj := by
    have hj' : j < N := by have : j ≤ J := hj; omega
    show ‖2 * (crit_V (V j) : st_Pot L N) 0 two‖ ≤ Cb * gb j / (L : ℝ) ^ (2 * j)
    have e : 2 * (crit_V (V j) : st_Pot L N) 0 two = (((V j).2.2 : ℝ) : ℂ) := by simp only [crit_V]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have := (h.pos j hj').le
    exact (h.nu_le j hj').trans (by gcongr)
  bdK j hj := by
    have hj' : j < N := by have : j ≤ J := hj; omega
    have := (h.pos j hj').le
    exact (h.K_le j hj').trans (ENNReal.ofReal_le_ofReal (by gcongr))
  real j hj := h.real j (by have : j ≤ J := hj; omega)

/-- The masses of `crit_b`, `crit_c` satisfy the two-sided condition `C_b⁻¹ L^(-2N) ≤ m² ≤ C_b L^(-2N)` with `C_b = L²`. -/
theorem crit_mass (h : ((L : ℝ) ^ (2 * N + 2))⁻¹ ≤ m2) (h' : m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹) :
    ((L : ℝ) ^ 2)⁻¹ ≤ m2 * (L : ℝ) ^ (2 * N) ∧ m2 * (L : ℝ) ^ (2 * N) ≤ 1 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hp : (0 : ℝ) < (L : ℝ) ^ (2 * N) := by positivity
  constructor
  · calc ((L : ℝ) ^ 2)⁻¹ = ((L : ℝ) ^ (2 * N + 2))⁻¹ * (L : ℝ) ^ (2 * N) := by rw [pow_add]; field_simp
      _ ≤ _ := by gcongr
  · calc _ ≤ ((L : ℝ) ^ (2 * N))⁻¹ * (L : ℝ) ^ (2 * N) := by gcongr
      _ = 1 := inv_mul_cancel₀ hp.ne'
end bridge
end Rg
