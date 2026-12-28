import FixedCoupling.RgFlC12
/-!
# Packages F3, F4, part 13: one step of the flow with a lump: the potential, and the step as a whole
-/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- The crude bound of `V'` from the bound of the mass. -/
theorem flC_P1 {E : fl_Par} {j : ℕ} {c : flC_Cs} {s : ℝ} {t ω : E.Site → ℝ} {g p M₁ M₂ : ℝ} {Vb v V : E.Pot} {k : E.Act j} (hv : flC_L E j M₁ M₂ g p v k)
    (hs : M₁ * g ≤ (E.q.l₀ : ℝ) ^ 2) (hlam : c.lam = (E.q.l₀ : ℝ) ^ 2) (l1 : 1 ≤ c.lam) {Cω : ℝ} (hL : fl_Lump E s Cω t ω) (hε : s * (E.L : ℝ) ^ j ≤ 1)
    (y : E.Site) (hX : c.Mq * (p * (E.L : ℝ) ^ (2 * j) * ω y) ≤ 1)
    (mR : flC_P E j (V - Vb - (t y : ℂ) • v) y ((s * (E.L : ℝ) ^ j + c.Mq * (p * (E.L : ℝ) ^ (2 * j) * ω y)) * (p * (E.L : ℝ) ^ (2 * j) * ω y))) :
    flC_P E j (V - Vb) y (4 * c.lam * (p * (E.L : ℝ) ^ (2 * j) * ω y)) := by
  have hp := hv.p0
  have L0 : (0 : ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have h1 := mR.add ((hv.P hs y).smul (t y : ℂ))
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, ← hlam] at h1
  refine h1.mono ?_
  have w0 := hL.ω0 y
  have e0 : 0 < p * (E.L : ℝ) ^ (2 * j) := by positivity
  have h2 : |t y| * (2 * c.lam * (p * (E.L : ℝ) ^ (2 * j))) ≤ ω y * (2 * c.lam * (p * (E.L : ℝ) ^ (2 * j))) := by gcongr; exact hL.le y
  have h3 : (s * (E.L : ℝ) ^ j + c.Mq * (p * (E.L : ℝ) ^ (2 * j) * ω y)) * (p * (E.L : ℝ) ^ (2 * j) * ω y) ≤ 2 * (p * (E.L : ℝ) ^ (2 * j) * ω y) := by
    gcongr; linarith
  have h4 : 0 ≤ p * (E.L : ℝ) ^ (2 * j) * ω y := by positivity
  nlinarith

namespace flC_Ctx
variable {E : fl_Par} {j : ℕ} {c : flC_Cs} {s : ℝ} {t ω : E.Site → ℝ} {CL CR CB CB1 : ℝ} {Mc : ℕ → ℕ → ℝ} {B C g gp p : ℝ} {γ : ℂ} {Vb : E.Pot}
  {Kb : E.Act j} {v : E.Pot} {k : E.Act j} {V : E.Pot} {K : E.Act j}
variable (T : flC_Ctx E j c s t ω CL CR CB CB1 Mc B C g gp p γ Vb Kb v k V K)
include T

/-- The bounds near `x`. -/
theorem loc (x y) (hy : st_bk j y ∈ flC_N {(st_bk (j + 1) x : E.Blk (j + 1))}) : (1 + flC_d s x y) ^ 4 ≤ 25 ^ 4 ∧ flC_d s x y ≤ 24 * (E.L * (s * (E.L : ℝ) ^ j)) := by
  have h := flC_dN1 T.Lu.s0 T.H.S.hj x hy
  have h0 := flC_d0 T.Lu.s0 x y
  have h1 := T.ε1
  refine ⟨by gcongr; linarith, ?_⟩
  rwa [← T.ε0.2.2]

theorem mr' {p' : ℝ} (hp' : p / 2 ≤ p') (x S) (hS : S ≠ one) (h2 : S ≠ two) :
    st_w E.L (j + 1) (E.ℓ (j + 1)) S * ‖(E.oV j γ V K - E.oV j γ Vb Kb) x S‖ ≤ c.Mr * gp * (p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x) := by
  have hc := T.Cc
  have l1 := hc.l1; have w1 := hc.w1; have cB := hc.cB; have b1 := hc.b1
  have hg := T.H.g0; have hgp := T.hgp; have gp0 := T.H.gp0
  have X0 := T.X0 x
  have up := T.up hp' x
  have XB := T.XB x
  have L81 := hc.hL'
  set X := p * (E.L : ℝ) ^ (2 * j) * ω x with hX
  set A := 25 ^ 4 * (4 * c.lam * c.Cω) with hA
  have A0 : 0 < A := by positivity
  have mk0 : 0 < c.Mk := lt_of_lt_of_le (by positivity) hc.cmk
  have mr0 : 0 < c.Mr := lt_of_lt_of_le (by positivity) hc.cmr
  have n := T.H.N1 T.inp {(st_bk (j + 1) x : E.Blk (j + 1))} (a := A * X) (b := g * X) (by positivity) (by positivity)
    (fun y hy => (T.PV x y).mono (by
      have := (T.loc x y hy).1
      calc _ ≤ 4 * c.lam * c.Cω * 25 ^ 4 * X := by gcongr
        _ = _ := by rw [hA]; ring))
    (flC_ofR (by
      have h := mul_le_mul_of_nonneg_right hc.sB (by positivity : 0 ≤ g * X)
      calc _ = 25 ^ 4 * c.Mk * g * (g * X) := by ring
        _ ≤ _ := by linarith) (T.X.K1 x _ (25 ^ 4) (by positivity) fun y hy => (T.loc x y hy).1)) (mem_singleton_self _) S hS
  rw [Pi.sub_apply, Pi.sub_apply, (flC_EVeq T.H.S (V - Vb) x).1 S hS h2] at n
  have r1 := T.X.mr x S hS h2
  have w0 := flC_wn E j S
  have r3 : st_w E.L j (E.ℓ j) S * ‖(E.oV j γ V K - E.oV j γ Vb Kb) x S‖ ≤ 2 * c.Mr * (g * X) := by
    have : (E.oV j γ V K - E.oV j γ Vb Kb) x S = ((E.oV j γ V K - E.oV j γ Vb Kb) x S - (V - Vb) x S) + (V - Vb) x S := by ring
    rw [this]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) w0).trans ?_
    rw [mul_add]
    have q1 : (A * X) ^ 2 ≤ A ^ 2 * c.B' * (g * X) := by
      calc _ = A ^ 2 * X * X := by ring
        _ ≤ A ^ 2 * (c.B' * g) * X := by gcongr
        _ = _ := by ring
    have q2 := mul_le_mul_of_nonneg_right hc.cmr (by positivity : 0 ≤ g * X)
    have q3 := mul_le_mul_of_nonneg_left q1 cB.le
    have q4 : CB * (g * (A * X) + (A * X) ^ 2 + g * X) ≤ c.Mr * (g * X) := by
      calc _ ≤ CB * (g * (A * X)) + CB * (A ^ 2 * c.B' * (g * X)) + CB * (g * X) := by linarith
        _ = CB * (A + A ^ 2 * c.B' + 1) * (g * X) := by ring
        _ ≤ _ := q2
    have r1' : st_w E.L j (E.ℓ j) S * ‖(V - Vb) x S‖ ≤ c.Mr * (g * X) := r1.trans (le_of_eq (by ring))
    linarith
  refine (mul_le_mul_of_nonneg_right ((flC_wup T.H.S S hS).2 h2) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  have t3 : g / 2 * ((E.L : ℝ) ^ 2 / 2 * X) ≤ gp * (p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x) := by gcongr
  have LL : 8 * (E.L : ℝ) ≤ (E.L : ℝ) ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right LL (by positivity : 0 ≤ c.Mr * (g * X))
  calc _ ≤ (E.L : ℝ) * (2 * c.Mr * (g * X)) := by gcongr
    _ ≤ c.Mr * (g / 2 * ((E.L : ℝ) ^ 2 / 2 * X)) := by linarith
    _ ≤ c.Mr * (gp * (p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem mR' {p' : ℝ} (hp' : p / 2 ≤ p') (x) :
    flC_P E (j + 1) (E.oV j γ V K - E.oV j γ Vb Kb - (t x : ℂ) • (E.dstep j γ Vb Kb v k).1) x
      ((s * (E.L : ℝ) ^ (j + 1) + c.Mq * (p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x)) * (p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x)) := by
  have hc := T.Cc
  have l1 := hc.l1; have w1 := hc.w1; have cB := hc.cB; have b1 := hc.b1; have mq := hc.mq1
  have hg := T.H.g0
  have X0 := T.X0 x
  have up := T.up hp' x
  have L81 := hc.hL'
  obtain ⟨e0, -, e2⟩ := T.ε0
  set X := p * (E.L : ℝ) ^ (2 * j) * ω x with hX
  set X' := p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x with hX'
  rw [e2]
  set ε := s * (E.L : ℝ) ^ j with hε
  set A := 25 ^ 4 * (4 * c.lam * c.Cω) with hA
  have hcE := hc.sE
  rw [← hA] at hcE
  have hg1 := hc.g1
  set O := 25 ^ 4 * c.Cω with hO
  have A0 : 0 < A := by positivity
  have O0 : 0 < O := by positivity
  have mk0 : 0 < c.Mk := lt_of_lt_of_le (by positivity) hc.cmk
  have ml0 : 0 < c.Ml := lt_of_lt_of_le (by have := hc.c20; have := hc.c11; have := hc.c02; positivity) hc.cml
  set a' := ((O + 48 * c.lam * O * E.L) * ε + c.Mq * O ^ 2 * X) * X with ha'
  set b' := c.Ml * g * (25 ^ 9 * E.L * (ε + X)) * X with hb'
  have mR := T.X.mR x
  have n := T.H.N2 (by have := T.HB.B1; linarith) T.h4 T.hz T.inp T.Lv.r T.Lv.o T.Lv.dk (t x) {(st_bk (j + 1) x : E.Blk (j + 1))} (a := A * X) (b := g * X)
    (a' := a') (b' := b') (by positivity) (by positivity) (by positivity) (by positivity)
    (fun y hy => (T.PV x y).mono (by
      have := (T.loc x y hy).1
      calc _ ≤ 4 * c.lam * c.Cω * 25 ^ 4 * X := by gcongr
        _ = _ := by rw [hA]; ring))
    (flC_ofR (by
      have h := mul_le_mul_of_nonneg_right hc.sB (by positivity : 0 ≤ g * X)
      calc _ = 25 ^ 4 * c.Mk * g * (g * X) := by ring
        _ ≤ _ := by linarith) (T.X.K1 x _ (25 ^ 4) (by positivity) fun y hy => (T.loc x y hy).1))
    (fun y hy => (T.PR x y).mono (by
      obtain ⟨h1, h2⟩ := T.loc x y hy
      have dy := flC_d0 T.Lu.s0 x y
      calc _ ≤ (ε + c.Mq * (c.Cω * 25 ^ 4 * X) + 2 * c.lam * (24 * (E.L * ε))) * (c.Cω * 25 ^ 4 * X) := by gcongr
        _ = _ := by rw [ha', hO]; ring))
    (T.X.K2 x _ (25 ^ 9 * E.L * (ε + X)) (by positivity) fun y hy => by
      obtain ⟨-, h2⟩ := T.loc x y hy
      have dy := flC_d0 T.Lu.s0 x y
      have h3 := T.ε1
      rw [e2] at h3
      have h5 : ε ≤ E.L * ε := le_mul_of_one_le_left e0.le (by linarith)
      have h6 : X ≤ E.L * X := le_mul_of_one_le_left X0.le (by linarith)
      calc _ ≤ (25 * (E.L * (ε + X))) * 25 ^ 8 := by gcongr <;> linarith
        _ = _ := by ring) (mem_singleton_self _)
  have r := n.add (T.hE (V - Vb - (t x : ℂ) • v) x _ (by positivity) mR)
  rw [sub_add_cancel] at r
  -- the numbers
  have q1 : CB * (g * a' + b') ≤ (ε + X) * X := by
    set D := O + 48 * c.lam * O * E.L + c.Mq * O ^ 2 + c.Ml * (25 ^ 9 * E.L) with hD
    have sD : CB * D * g ≤ 1 := hc.sD
    have u1 : g * a' + b' = g * X * (((O + 48 * c.lam * O * E.L) * ε + c.Mq * O ^ 2 * X) + c.Ml * (25 ^ 9 * E.L) * (ε + X)) := by rw [ha', hb']; ring
    have u2 : ((O + 48 * c.lam * O * E.L) * ε + c.Mq * O ^ 2 * X) + c.Ml * (25 ^ 9 * E.L) * (ε + X) ≤ D * (ε + X) := by
      have v1 : 0 ≤ (O + 48 * c.lam * O * E.L) * X := by positivity
      have v2 : 0 ≤ c.Mq * O ^ 2 * ε := by positivity
      rw [hD]; linarith
    calc _ ≤ CB * (g * X * (D * (ε + X))) := by rw [u1]; gcongr
      _ = CB * D * g * ((ε + X) * X) := by ring
      _ ≤ 1 * ((ε + X) * X) := by gcongr
      _ = _ := one_mul _
  have q2 : CB * ((A * X) ^ 2 + A * X * (g * X) + (g * X) ^ 2) ≤ c.Mq * X * X := by
    have u1 : (A * X) ^ 2 + A * X * (g * X) + (g * X) ^ 2 = (A ^ 2 + A * g + g ^ 2) * X ^ 2 := by ring
    have u2 : A ^ 2 + A * g + g ^ 2 ≤ A ^ 2 + 1 := by nlinarith
    calc _ ≤ CB * ((A ^ 2 + 1) * X ^ 2) := by rw [u1]; gcongr
      _ = CB * (A ^ 2 + 1) * X ^ 2 := by ring
      _ ≤ c.Mq * X ^ 2 := by gcongr; exact hc.cmq
      _ = _ := by ring
  have r' := r.mono (show _ ≤ (3 * ε + 4 * c.Mq * X) * X by
    have u : X * X ≤ c.Mq * X * X := by
      have : 0 ≤ X * X := by positivity
      nlinarith
    linarith)
  intro S hS
  refine (mul_le_mul_of_nonneg_right (flC_wup T.H.S S hS).1 (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (r' S hS) (by positivity)).trans ?_
  have L2 : 16 ≤ (E.L : ℝ) ^ 2 := by nlinarith
  have X'0 : 0 < X' := lt_of_lt_of_le (by positivity) up
  have z1 : (E.L * ε + c.Mq * ((E.L : ℝ) ^ 2 / 2 * X)) * ((E.L : ℝ) ^ 2 / 2 * X) ≤ (E.L * ε + c.Mq * X') * X' := by gcongr
  refine le_trans ?_ z1
  have z2 : 3 * ε + 4 * c.Mq * X ≤ (E.L * ε + c.Mq * ((E.L : ℝ) ^ 2 / 2 * X)) / 2 := by
    have y1 : 6 * ε ≤ E.L * ε := by gcongr; linarith
    have y2 := mul_le_mul_of_nonneg_right L2 (by positivity : 0 ≤ c.Mq * X)
    linarith
  calc _ ≤ (E.L : ℝ) ^ 2 * ((E.L * ε + c.Mq * ((E.L : ℝ) ^ 2 / 2 * X)) / 2 * X) := by gcongr
    _ = _ := by ring
end flC_Ctx
end Rg
