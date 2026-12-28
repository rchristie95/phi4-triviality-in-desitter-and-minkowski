import FixedCoupling.RgStH8f
/-!
# Package 8, file 8g: the derivatives of Maps 4, 5, 6 at `k = 0` in the direction `Lin V k`, against the derivative of the map before (`stH_err`)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
/-- `d/dt` at `0` of `G (t F) X`. -/
noncomputable def stH_d (G : E.Act → E.Actp) (F : E.Act) : E.Actp := fun X φ => deriv (fun t : ℂ => G (t • F) X φ) 0
/-- The conclusion: the derivatives of the Maps 4, 5, 6 differ by a small multiple of `λ_h`. -/
structure stH_Er (E : st_Env) (γ : ℂ) (V : E.Pot) (F : E.Act) : Prop where
  adm : (∀ X, Conn E.Gp X → ContDiff ℝ ∞ (stH_d (E.fp γ V) F X)) → st_Adm (stH_d (E.fp γ V) F)
  s4 : ∀ X, Conn E.Gp X → ContDiff ℝ ∞ (stH_d (E.f4 V) F X - stH_d (E.f3 V) F X) ∧ ∀ s, E.Bdp s ((E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 1875) X) (1 / 2) X (stH_d (E.f4 V) F X - stH_d (E.f3 V) F X)
  s5 : ∀ X, Conn E.Gp X → ContDiff ℝ ∞ (stH_d (E.f5 V) F X - stH_d (E.f4 V) F X) ∧ ∀ s, E.Bdp s ((E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 3125) X) (1 / 2) X (stH_d (E.f5 V) F X - stH_d (E.f4 V) F X)
  sK : ∀ X φ, stH_d (E.fKt γ V) F X φ = Complex.exp (st_VX (st_cst (E.fU V) + st_gN γ) (st_sites X) φ) * stH_d (E.f5 V) F X φ
  s6 : ∀ X, Conn E.Gp X → ContDiff ℝ ∞ (stH_d (E.fp γ V) F X - stH_d (E.fKt γ V) F X) ∧ ∀ s, E.Bdp s ((E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 10000) X) 1 X (stH_d (E.fp γ V) F X - stH_d (E.fKt γ V) F X)
/-- One map: `G - G' - c` is small, with `c` independent of `t`. -/
theorem stH_d_step (hE : E.Ok) (hle : E.Hp false ≤ E.Hp true) {G G' : E.Act → E.Actp} {F : E.Act} {c : E.Fn} {r q b : ℝ} {m : Bool → ℝ} (hr : 0 < r) {X : Finset E.Bp}
    (hc : ContDiff ℝ ∞ c) (sG : ∀ z : ℂ, ‖z‖ < r → ContDiff ℝ ∞ (G (z • F) X) ∧ ContDiff ℝ ∞ (G' (z • F) X))
    (dG : ∀ φ, DifferentiableOn ℂ (fun t : ℂ => G (t • F) X φ) (Metric.ball 0 r) ∧ DifferentiableOn ℂ (fun t : ℂ => G' (t • F) X φ) (Metric.ball 0 r))
    (h : ∀ z : ℂ, ‖z‖ < r → ∀ s, E.Bdp s (m s * st_A E.q b X) q X (G (z • F) X - G' (z • F) X - c))
    (hm : ∀ s, m s * r⁻¹ ≤ (E.L : ℝ)⁻¹ * E.lam s 1) :
    ContDiff ℝ ∞ (stH_d G F X - stH_d G' F X) ∧ ∀ s, E.Bdp s ((E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q b X) q X (stH_d G F X - stH_d G' F X) := by
  have key := fun s => stH_Bdp_der hE hle (F := fun z => G (z • F) X - G' (z • F) X - c) (M := m s * st_A E.q b X) (M' := m true * st_A E.q b X) (q := q) hr (X := X) s
    (fun z hz => ⟨((sG z hz).1.sub (sG z hz).2).sub hc, h z hz true, h z hz s⟩) (fun φ => ((dG φ).1.sub (dG φ).2).sub (differentiableOn_const _))
  have e : (fun φ => deriv (fun z : ℂ => (G (z • F) X - G' (z • F) X - c) φ) 0) = stH_d G F X - stH_d G' F X := by
    funext φ
    have h1 := ((dG φ).1.differentiableAt (Metric.ball_mem_nhds 0 hr)).hasDerivAt
    have h2 := ((dG φ).2.differentiableAt (Metric.ball_mem_nhds 0 hr)).hasDerivAt
    exact ((h1.sub h2).sub_const (c φ)).deriv
  rw [e] at key
  refine ⟨(key true).1, fun s => stG_Bdp_mono ?_ (key s).2⟩
  have := (stG_A_pos (q := E.q) hE.ρ0 b X).le
  calc m s * st_A E.q b X * r⁻¹ = m s * r⁻¹ * st_A E.q b X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm s) this

theorem stH_adm_der (hE : E.Ok) {f : ℂ → E.Actp} {r : ℝ} (hr : 0 < r) (hs : ∀ X, Conn E.Gp X → ContDiff ℝ ∞ (fun φ => deriv (fun t => f t X φ) 0)) (h : ∀ z : ℂ, ‖z‖ < r → st_Adm (f z)) :
    st_Adm (fun X φ => deriv (fun t => f t X φ) 0) := by
  have ev : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < r := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz; simpa using hz
  refine ⟨hs, fun X hX φ => ?_, fun X hX φ φ' hφ => ?_⟩
  · exact Filter.EventuallyEq.deriv_eq (ev.mono fun z hz => (h z hz).even X hX φ)
  · exact Filter.EventuallyEq.deriv_eq (ev.mono fun z hz => (h z hz).dep X hX φ φ' hφ)
/-- Constants that give everything for one environment. -/
structure stH_Dt (E : st_Env) (C : ℝ) (γ : ℂ) : Prop where
  hle : E.Hp false ≤ E.Hp true
  an : ∀ (V : E.Pot) (k : ℂ → E.Act) (l r : ℝ), E.Vok E.c γ V → (∀ z : ℂ, ‖z‖ < r → E.K2ok l (k z)) →
    (∀ X, Conn E.G X → ∀ φ, AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => k (z 0) X φ) {z | ∀ i, ‖z i‖ < r}) →
    ∀ X, Conn E.Gp X → ∀ φ, AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => E.f3 V (k (z 0)) X φ) {z | ∀ i, ‖z i‖ < r}
  adm : ∀ (l : ℝ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → st_Adm (E.f3 A k) ∧ st_Adm (E.f4 A k) ∧ st_Adm (E.f5 A k) ∧ st_Adm (E.fKt γ A k) ∧ st_Adm (E.fp γ A k)
  b4 : ∀ (l : ℝ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → ∀ X, Conn E.Gp X → ∀ s : Bool,
    E.Bdp s (C * (E.ep s ^ 3 + E.ep s * E.lam s l) * st_A E.q (1 + 1 / 1875) X) (1 / 2) X (E.f4 A k X - (E.f3 A k X - E.fJ A X))
  b5 : ∀ (l : ℝ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → ∀ X, Conn E.Gp X → ∀ s : Bool,
    E.Bdp s (C * (E.ep s ^ 3 + E.lam s l) ^ (3 / 2 : ℝ) * st_A E.q (1 + 1 / 3125) X) (1 / 2) X
      (E.f5 A k X - E.f4 A k X - if X.card = 1 then ∏ B ∈ X, (E.fItB A B - st_I (E.w + E.Γ) (E.fU A) B) else 0)
  b6 : ∀ (l : ℝ) (A : E.Pot) (k : E.Act), E.Vok E.c γ A → E.K2ok l k → ∀ X, Conn E.Gp X → ∀ s : Bool,
    E.Bdp s (C * (E.ep s ^ 3 + E.lam s l) ^ (3 / 2 : ℝ) * st_A E.q (1 + 1 / 10000) X) 1 X
      (E.fp γ A k X - E.fKt γ A k X - if X.card = 1 then ∏ B ∈ X, E.fD γ A B else 0)
/-- What the three steps have in common. -/
structure stH_Pr (E : st_Env) (γ : ℂ) (V : E.Pot) (F : E.Act) (r : ℝ) : Prop where
  ok : ∀ z : ℂ, ‖z‖ < r → E.K2ok r (z • F)
  sm : ∀ z : ℂ, ‖z‖ < r → st_Adm (E.f3 V (z • F)) ∧ st_Adm (E.f4 V (z • F)) ∧ st_Adm (E.f5 V (z • F)) ∧ st_Adm (E.fKt γ V (z • F)) ∧ st_Adm (E.fp γ V (z • F))
  d3 : ∀ X, Conn E.Gp X → ∀ φ, DifferentiableOn ℂ (fun t : ℂ => E.f3 V (t • F) X φ) (Metric.ball 0 r)
  d4 : ∀ X φ, DifferentiableOn ℂ (fun t : ℂ => E.f4 V (t • F) X φ) (Metric.ball 0 r)
  d5 : ∀ X φ, DifferentiableOn ℂ (fun t : ℂ => E.f5 V (t • F) X φ) (Metric.ball 0 r)
  dK : ∀ X φ, DifferentiableOn ℂ (fun t : ℂ => E.fKt γ V (t • F) X φ) (Metric.ball 0 r)
  dp : ∀ X φ, DifferentiableOn ℂ (fun t : ℂ => E.fp γ V (t • F) X φ) (Metric.ball 0 r)
theorem stH_Dt.pr (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) (hj : 1 ≤ E.j) {C : ℝ} {γ : ℂ} (H : stH_Dt E C γ)
    {r : ℝ} (hr : r ≤ E.e * E.g ^ (9 / 4 : ℝ)) {V : E.Pot} (hV : E.Vok E.c γ V) {F : E.Act} (hF : st_Adm F)
    (hb : ∀ X, Conn E.G X → ∀ s, E.Ba s (E.c * E.lam s 1 * st_A E.q (1 - 1 / 2500) X) 1 X (F X)) : stH_Pr E γ V F r := by
  have ok : ∀ z : ℂ, ‖z‖ < r → E.K2ok r (z • F) := fun z hz => stH_K2ok_l hE (stH_Lin_ok hE hj hF hb (hz.le.trans hr)) hz.le hr
  have aF : ∀ X, Conn E.G X → ∀ φ, AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => (z 0 • F : E.Act) X φ) {z | ∀ i, ‖z i‖ < r} := fun X _ φ z _ => by
    change AnalyticAt ℂ (fun z : Fin 1 → ℂ => z 0 * F X φ) z
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z).mul analyticAt_const
  have a3 : ∀ X, Conn E.Gp X → ∀ φ, AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => E.f3 V ((fun t : ℂ => t • F) (z 0)) X φ) {z | ∀ i, ‖z i‖ < r} := H.an V (fun t : ℂ => t • F) r r hV ok aF
  have df := fun X φ => stH_line_diff h1a h1g h2a h2e hE (γ := γ) (V := V) (k := fun t : ℂ => t • F) (r := r) a3 X φ
  exact ⟨ok, fun z hz => H.adm _ V _ hV (ok z hz), fun X hX φ => (df X φ).1 hX, fun X φ => (df X φ).2.1, fun X φ => (df X φ).2.2.1, fun X φ => (df X φ).2.2.2.1, fun X φ => (df X φ).2.2.2.2⟩
section steps
variable {C : ℝ} {γ : ℂ} (H : stH_Dt E C γ) {V : E.Pot} (hV : E.Vok E.c γ V) {F : E.Act}
include H hV
theorem stH_Dt.s4 (h6f : Spec6f) (hE : E.Ok) (r0 : 0 < stH_r E) (P : stH_Pr E γ V F (stH_r E))
    (hn : ∀ s, C * (E.ep s ^ 3 + E.ep s * E.lam s (stH_r E)) * (stH_r E)⁻¹ ≤ (E.L : ℝ)⁻¹ * E.lam s 1) {X} (hX : Conn E.Gp X) :
    ContDiff ℝ ∞ (stH_d (E.f4 V) F X - stH_d (E.f3 V) F X) ∧ ∀ s, E.Bdp s ((E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 1875) X) (1 / 2) X (stH_d (E.f4 V) F X - stH_d (E.f3 V) F X) := by
  refine stH_d_step hE H.hle (c := -E.fJ V X) (m := fun s => C * (E.ep s ^ 3 + E.ep s * E.lam s (stH_r E))) r0 (stG_fJ_smooth h6f hE V X).neg
    (fun z hz => ⟨(P.sm z hz).2.1.smooth X hX, (P.sm z hz).1.smooth X hX⟩) (fun φ => ⟨P.d4 X φ, P.d3 X hX φ⟩) (fun z hz s => ?_) hn
  have := H.b4 _ V _ hV (P.ok z hz) X hX s
  rwa [show E.f4 V (z • F) X - (E.f3 V (z • F) X - E.fJ V X) = E.f4 V (z • F) X - E.f3 V (z • F) X - -E.fJ V X by ring] at this
theorem stH_Dt.s5 (h6f : Spec6f) (hE : E.Ok) (r0 : 0 < stH_r E) (P : stH_Pr E γ V F (stH_r E))
    (hn : ∀ s, C * (E.ep s ^ 3 + E.lam s (stH_r E)) ^ (3 / 2 : ℝ) * (stH_r E)⁻¹ ≤ (E.L : ℝ)⁻¹ * E.lam s 1) {X} (hX : Conn E.Gp X) :
    ContDiff ℝ ∞ (stH_d (E.f5 V) F X - stH_d (E.f4 V) F X) ∧ ∀ s, E.Bdp s ((E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 3125) X) (1 / 2) X (stH_d (E.f5 V) F X - stH_d (E.f4 V) F X) := by
  refine stH_d_step hE H.hle (m := fun s => C * (E.ep s ^ 3 + E.lam s (stH_r E)) ^ (3 / 2 : ℝ)) r0 ?_
    (fun z hz => ⟨(P.sm z hz).2.2.1.smooth X hX, (P.sm z hz).2.1.smooth X hX⟩) (fun φ => ⟨P.d5 X φ, P.d4 X φ⟩) (fun z hz s => H.b5 _ V _ hV (P.ok z hz) X hX s) hn
  split_ifs
  · exact stG_prod_smooth _ fun B _ => (h6f E hE γ V B).2.1.smooth.sub (h6f E hE γ V B).2.2.1.smooth
  · exact contDiff_const
theorem stH_Dt.s6 (h6f : Spec6f) (hE : E.Ok) (r0 : 0 < stH_r E) (P : stH_Pr E γ V F (stH_r E))
    (hn : ∀ s, C * (E.ep s ^ 3 + E.lam s (stH_r E)) ^ (3 / 2 : ℝ) * (stH_r E)⁻¹ ≤ (E.L : ℝ)⁻¹ * E.lam s 1) {X} (hX : Conn E.Gp X) :
    ContDiff ℝ ∞ (stH_d (E.fp γ V) F X - stH_d (E.fKt γ V) F X) ∧ ∀ s, E.Bdp s ((E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 10000) X) 1 X (stH_d (E.fp γ V) F X - stH_d (E.fKt γ V) F X) := by
  refine stH_d_step hE H.hle (m := fun s => C * (E.ep s ^ 3 + E.lam s (stH_r E)) ^ (3 / 2 : ℝ)) r0 ?_
    (fun z hz => ⟨(P.sm z hz).2.2.2.2.smooth X hX, (P.sm z hz).2.2.2.1.smooth X hX⟩) (fun φ => ⟨P.dp X φ, P.dK X φ⟩) (fun z hz s => H.b6 _ V _ hV (P.ok z hz) X hX s) hn
  split_ifs
  · exact stG_prod_smooth _ fun B _ => (h6f E hE γ V B).2.2.2.1.smooth
  · exact contDiff_const
end steps
theorem stH_Dt.er (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h6f : Spec6f) (hE : E.Ok) (hj : 1 ≤ E.j) {C : ℝ} (hC : 1 ≤ C) {γ : ℂ} (H : stH_Dt E C γ)
    (hg : E.g ≤ stH_dh C E.q E.L E.Cp E.c E.e E.r E.B) {V : E.Pot} (hV : E.Vok E.c γ V) {F : E.Act} (hF : st_Adm F)
    (hb : ∀ X, Conn E.G X → ∀ s, E.Ba s (E.c * E.lam s 1 * st_A E.q (1 - 1 / 2500) X) 1 X (F X)) : stH_Er E γ V F := by
  obtain ⟨hr, hn⟩ := stH_dh_use hE hC hg
  have r0 : 0 < stH_r E := by have h0 := hE.g0; unfold stH_r; positivity
  have P := H.pr h1a h1g h2a h2e hE hj hr hV hF hb
  refine ⟨fun hs => stH_adm_der hE r0 hs fun z hz => (P.sm z hz).2.2.2.2, fun X hX => H.s4 hV h6f hE r0 P (fun s => (hn s).1) hX, fun X hX => H.s5 hV h6f hE r0 P (fun s => (hn s).2) hX, fun X φ => ?_,
    fun X hX => H.s6 hV h6f hE r0 P (fun s => (hn s).2) hX⟩
  exact deriv_const_mul _ ((P.d5 X φ).differentiableAt (Metric.ball_mem_nhds 0 r0))
end Rg
