import FixedCoupling.RgFlC9
import FixedCoupling.RgFlC10
/-!
# Packages F3, F4, part 11: the state of the flow with a lump (F4)
`X = e ω(x)`, `ε = s L^j`, `d = s |y - x|`. The bounds are: `mR` (the mass follows `t(x) v_j`), `mr` (the other coefficients), `K1` (the activities), `K2` (the
activities follow `t(x) k_j`). In `mR` the coefficient of `ε` is one: so the constants can be chosen in order. `K1`, `K2` are bounds on a set `U` of blocks,
with the largest weight on `U`; so no factor is lost in the sum of the two norms.
-/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
/-- The constants of the flow with a lump. -/
structure flC_Cs where
  (lam Cω B' Mr Mk Mq Ml : ℝ)
/-- The distance in macroscopic units. -/
noncomputable def flC_d {E : fl_Par} (s : ℝ) (x y : E.Site) : ℝ := s * cov_len (y - x)

structure flC_X (E : fl_Par) (j : ℕ) (c : flC_Cs) (s : ℝ) (t ω : E.Site → ℝ) (CR B g p : ℝ) (Vb : E.Pot) (Kb : E.Act j) (v : E.Pot) (k : E.Act j)
    (V : E.Pot) (K : E.Act j) : Prop where
  dom : st_DB j g B E.Cp V
  aK : st_Adm K
  nK : st_nK E.q 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3)
  rK : ∀ X φ, (K X φ).im = 0
  mR : ∀ x, flC_P E j (V - Vb - (t x : ℂ) • v) x ((s * (E.L : ℝ) ^ j + c.Mq * (p * (E.L : ℝ) ^ (2 * j) * ω x)) * (p * (E.L : ℝ) ^ (2 * j) * ω x))
  mr : ∀ x S, S ≠ one → S ≠ two → st_w E.L j (E.ℓ j) S * ‖(V - Vb) x S‖ ≤ c.Mr * g * (p * (E.L : ℝ) ^ (2 * j) * ω x)
  K1 : ∀ x (U : Finset (E.Blk j)) m, 0 < m → (∀ y, st_bk j y ∈ U → (1 + flC_d s x y) ^ 4 ≤ m) →
    st_nK E.q 1 g (flC_tK U (K - Kb)) ≤ ENNReal.ofReal (c.Mk * g ^ 2 * m * (p * (E.L : ℝ) ^ (2 * j) * ω x))
  K2 : ∀ x (U : Finset (E.Blk j)) m, 0 < m → (∀ y, st_bk j y ∈ U →
      (s * (E.L : ℝ) ^ j + p * (E.L : ℝ) ^ (2 * j) * ω x + flC_d s x y) * (1 + flC_d s x y) ^ 8 ≤ m) →
    st_nK E.q 1 g (flC_tK U (K - Kb - (t x : ℂ) • k)) ≤ ENNReal.ofReal (c.Ml * g * m * (p * (E.L : ℝ) ^ (2 * j) * ω x))

/-! ### Distances -/
section dist
variable {E : fl_Par} {j : ℕ} {s : ℝ}
theorem flC_d0 (hs : 0 < s) (x y : E.Site) : 0 ≤ flC_d s x y := by unfold flC_d; positivity
theorem flC_dN (hs : 0 < s) (hj : j + 1 ≤ E.N) {U : Finset (E.Blk (j + 1))} (x : E.Site) {y : E.Site} (hy : st_bk j y ∈ flC_N U) :
    ∃ z : E.Site, st_bk (j + 1) z ∈ U ∧ flC_d s x y ≤ flC_d s x z + 24 * (s * (E.L : ℝ) ^ (j + 1)) := by
  obtain ⟨z, h1, h2⟩ := flC_near hj hy
  refine ⟨z, h1, ?_⟩
  have h3 := (flC_len_tri x y z).trans (Nat.add_le_add_right h2 _)
  have h4 : (cov_len (y - x) : ℝ) ≤ 24 * (E.L : ℝ) ^ (j + 1) + cov_len (z - x) := by exact_mod_cast h3
  unfold flC_d; nlinarith
theorem flC_dN1 (hs : 0 < s) (hj : j + 1 ≤ E.N) (x : E.Site) {y : E.Site} (hy : st_bk j y ∈ flC_N {(st_bk (j + 1) x : E.Blk (j + 1))}) :
    flC_d s x y ≤ 24 * (s * (E.L : ℝ) ^ (j + 1)) := by
  have h4 : (cov_len (y - x) : ℝ) ≤ 24 * (E.L : ℝ) ^ (j + 1) := by exact_mod_cast flC_near1 hj x hy
  unfold flC_d; nlinarith
end dist

section bounds
variable {E : fl_Par} {j : ℕ} {c : flC_Cs} {s : ℝ} {t ω : E.Site → ℝ} {CR B g p M₁ M₂ : ℝ} {Vb : E.Pot} {Kb : E.Act j} {v : E.Pot} {k : E.Act j} {V : E.Pot} {K : E.Act j}

/-- The crude bound of `V'`, and the bound by `ω(x)` at another site. -/
theorem flC_X.P1 (h : flC_X E j c s t ω CR B g p Vb Kb v k V K) (hv : flC_L E j M₁ M₂ g p v k) (hs : M₁ * g ≤ (E.q.l₀ : ℝ) ^ 2)
    (hlam : c.lam = (E.q.l₀ : ℝ) ^ 2) (l1 : 1 ≤ c.lam) {Cω : ℝ} (hL : fl_Lump E s Cω t ω) (hε : s * (E.L : ℝ) ^ j ≤ 1) (hMq : 0 ≤ c.Mq)
    (y : E.Site) (hX : c.Mq * (p * (E.L : ℝ) ^ (2 * j) * ω y) ≤ 1) : flC_P E j (V - Vb) y (4 * c.lam * (p * (E.L : ℝ) ^ (2 * j) * ω y)) := by
  have hp := hv.p0
  have L0 : (0 : ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have h1 := (h.mR y).add ((hv.P hs y).smul (t y : ℂ))
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, ← hlam] at h1
  refine h1.mono ?_
  have w0 := hL.ω0 y
  have e0 : 0 < p * (E.L : ℝ) ^ (2 * j) := by positivity
  have h2 : |t y| * (2 * c.lam * (p * (E.L : ℝ) ^ (2 * j))) ≤ ω y * (2 * c.lam * (p * (E.L : ℝ) ^ (2 * j))) := by gcongr; exact hL.le y
  have h3 : (s * (E.L : ℝ) ^ j + c.Mq * (p * (E.L : ℝ) ^ (2 * j) * ω y)) * (p * (E.L : ℝ) ^ (2 * j) * ω y) ≤ 2 * (p * (E.L : ℝ) ^ (2 * j) * ω y) := by
    gcongr; linarith
  have h4 : 0 ≤ p * (E.L : ℝ) ^ (2 * j) * ω y := by positivity
  nlinarith

/-- `V'` lies in the domain, from the bounds of the coefficients. -/
theorem flC_dom (h : flC_S E j) (hg : 0 < g) {r : ℝ} {w Γ : st_Cov E.L E.N} {γ : ℂ} (hb : st_Bg E.q g E.Cp r w Γ Vb Kb γ)
    (h4 : |(4 * Vb 0 four).re - g| ≤ g / 2) (hz : ‖Vb 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g) (hr : ∀ x S, (V x S).im = 0) (h1 : ∀ x, V x one = 0)
    (hlam : c.lam = (E.q.l₀ : ℝ) ^ 2) (hX : ∀ x, p * (E.L : ℝ) ^ (2 * j) * ω x ≤ c.B' * g)
    (hP : ∀ x, flC_P E j (V - Vb) x (4 * c.lam * (p * (E.L : ℝ) ^ (2 * j) * ω x))) (hMr : 0 ≤ c.Mr) (hs : c.Mr * c.B' * g ≤ 1 / 4) (hB' : 0 ≤ c.B')
    (hm : ∀ x S, S ≠ one → S ≠ two → st_w E.L j (E.ℓ j) S * ‖(V - Vb) x S‖ ≤ c.Mr * g * (p * (E.L : ℝ) ^ (2 * j) * ω x)) (hB : B = 1 + 4 * c.B') :
    st_DB j g B E.Cp V := by
  have L0 : (0 : ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have l1 : 1 ≤ c.lam := by rw [hlam]; exact one_le_pow₀ h.l1
  have hC := h.Q.Cp1
  have := flC_room (B := B) h hg hb h4 hz (V' := V - Vb) (fun x S => by simp [hr, hb.dom.real]) (fun x => by simp [h1, hb.dom.u]) (fun x => ?_) (fun x S s1 s2 => ?_)
  · rwa [add_sub_cancel] at this
  · have h2 := hP x two (by decide)
    rw [flC_w2, ← hlam] at h2
    rw [le_div_iff₀ (by positivity), norm_mul, Complex.norm_ofNat, hB]
    have h5 : c.lam * (2 * ‖(V - Vb) x two‖ * (E.L : ℝ) ^ (2 * j)) ≤ c.lam * (4 * (c.B' * g)) := by
      have := mul_le_mul_of_nonneg_left (hX x) (by linarith : 0 ≤ 4 * c.lam); linarith
    have h6 := le_of_mul_le_mul_left h5 (by linarith)
    have h7 : 0 ≤ c.B' * g := by positivity
    nlinarith
  · refine (hm x S s1 s2).trans ?_
    have h7 : 0 ≤ c.Mr * g := by positivity
    calc _ ≤ c.Mr * g * (c.B' * g) := mul_le_mul_of_nonneg_left (hX x) h7
      _ = c.Mr * c.B' * g * g := by ring
      _ ≤ 1 / 4 * g := by gcongr
      _ = _ := by ring
end bounds
end Rg
