import FixedCoupling.RgFlC11
/-!
# Packages F3, F4, part 12: one step of the flow with a lump: the activities, `K1` and `K2`
-/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
/-- The relations between the constants; `25 = 1 + 24`, and `24 L^{j+1}` bounds the distances in `flC_N`. -/
structure flC_Cc (c : flC_Cs) (L CB C C10 C20 C11 C02 g : ℝ) : Prop where
  l1 : 1 ≤ c.lam
  w1 : 1 ≤ c.Cω
  b1 : 1 ≤ c.B'
  c1 : 1 ≤ C
  c10 : 0 ≤ C10
  c20 : 0 ≤ C20
  c11 : 0 ≤ C11
  c02 : 0 ≤ C02
  cB : 0 < CB
  cmk : CB * (4 * c.lam * c.Cω) ≤ c.Mk
  cmr : CB * (25 ^ 4 * (4 * c.lam * c.Cω) + (25 ^ 4 * (4 * c.lam * c.Cω)) ^ 2 * c.B' + 1) ≤ c.Mr
  cmq : CB * ((25 ^ 4 * (4 * c.lam * c.Cω)) ^ 2 + 1) ≤ c.Mq
  mq1 : 1 ≤ c.Mq
  cml : 2 * (1 + C20 * (4 * c.lam * c.Cω) ^ 2 + 2 * C11 * (4 * c.lam * c.Cω) * c.Mk + C02 * c.Mk ^ 2) ≤ c.Ml
  hL : 4 * 25 ^ 9 ≤ L ^ 2
  hL' : 81 ≤ L
  sA : c.Mq * c.B' * g ≤ 1
  sB : 25 ^ 4 * c.Mk * g ≤ 1
  sC : C10 * (c.Cω * (c.Mq * c.Cω + 2 * c.lam)) * g ≤ 1
  sD : CB * (25 ^ 4 * c.Cω + 48 * c.lam * (25 ^ 4 * c.Cω) * L + c.Mq * (25 ^ 4 * c.Cω) ^ 2 + c.Ml * (25 ^ 9 * L)) * g ≤ 1
  sE : 25 ^ 4 * (4 * c.lam * c.Cω) * g ≤ 1 / 2
  sF : 18 * C * c.lam * g ≤ 1
  g1 : g ≤ 1 / 2

/-- Everything known at scale `j`. -/
structure flC_Ctx (E : fl_Par) (j : ℕ) (c : flC_Cs) (s : ℝ) (t ω : E.Site → ℝ) (CL CR CB CB1 : ℝ) (Mc : ℕ → ℕ → ℝ) (B C g gp p : ℝ) (γ : ℂ) (Vb : E.Pot)
    (Kb : E.Act j) (v : E.Pot) (k : E.Act j) (V : E.Pot) (K : E.Act j) : Prop where
  H : flC_St E j CL CR CB Mc (2 * B + 1) g gp γ Vb Kb
  HB : flC_St E j CL CR CB1 Mc B g gp γ Vb Kb
  Cc : flC_Cc c E.L CB C (|Mc 1 0| * (1 + (2 * B + 1)) ^ 3) (|Mc 2 0| * (1 + (2 * B + 1)) ^ 3) |Mc 1 1| |Mc 0 2| g
  hE : flC_EVb E j
  h4 : |(4 * Vb 0 four).re - g| ≤ g / 2
  hz : ‖Vb 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g
  lam : c.lam = (E.q.l₀ : ℝ) ^ 2
  Lv : flC_L E j (3 * C * c.lam) (2 * C * c.lam) g p v k
  X : flC_X E j c s t ω CR B g p Vb Kb v k V K
  Lu : fl_Lump E s c.Cω t ω
  ε1 : s * (E.L : ℝ) ^ (j + 1) ≤ 1
  XB : ∀ x, p * (E.L : ℝ) ^ (2 * j) * ω x ≤ c.B' * g
  hgp : g / 2 ≤ gp

theorem flC_DBmono {E : fl_Par} {j : ℕ} {B B' g : ℝ} (hB : B ≤ B') (hg : 0 < g) (hC : 0 ≤ E.Cp) {V : E.Pot} (h : st_DB j g B E.Cp V) : st_DB j g B' E.Cp V :=
  ⟨h.real, h.u, h.g_lo, h.g_hi, fun x => (h.ν x).trans (by gcongr), h.grad⟩

theorem flC_g74 {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : g ^ 4 * g ^ (-9 / 4 : ℝ) ≤ g := by
  have h1 : g ^ 4 * g ^ (-9 / 4 : ℝ) = g ^ (7 / 4 : ℝ) := by rw [← Real.rpow_natCast g 4, ← Real.rpow_add hg]; norm_num
  rw [h1]
  calc _ ≤ g ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
    _ = g := Real.rpow_one g

namespace flC_Ctx
variable {E : fl_Par} {j : ℕ} {c : flC_Cs} {s : ℝ} {t ω : E.Site → ℝ} {CL CR CB CB1 : ℝ} {Mc : ℕ → ℕ → ℝ} {B C g gp p : ℝ} {γ : ℂ} {Vb : E.Pot}
  {Kb : E.Act j} {v : E.Pot} {k : E.Act j} {V : E.Pot} {K : E.Act j}
variable (T : flC_Ctx E j c s t ω CL CR CB CB1 Mc B C g gp p γ Vb Kb v k V K)
include T

theorem inp : flC_In E j CR (2 * B + 1) g Vb Kb V K := by
  have hB := T.HB.B1; have hg := T.H.g0; have hR := T.H.CR0
  refine ⟨flC_DBmono (by linarith) hg (by have := T.H.S.Q.Cp1; linarith) T.X.dom, T.X.aK, ?_⟩
  have h1 : st_nK E.q 1 g (K - Kb) ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) + ENNReal.ofReal (8 * CR * g ^ 3) := by
    have := stH_nK_add (a := 1) (g := g) T.H.S.Q.ρ0 T.X.aK (stH_adm_smul (-1) T.H.bg.adm)
    rw [neg_one_smul, ← sub_eq_add_neg, stH_nK_neg] at this
    exact this.trans (add_le_add T.X.nK T.H.bg.small)
  refine (add_le_add T.H.bg.small h1).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (1 + (2 * B + 1)) ^ 3 = 8 * (1 + B) ^ 3 := by ring
  have h2 : (2 : ℝ) ^ 3 ≤ (1 + B) ^ 3 := by gcongr; linarith
  have h3 : 0 ≤ CR * g ^ 3 := by positivity
  rw [e]; nlinarith
theorem X0 (x) : 0 < p * (E.L : ℝ) ^ (2 * j) * ω x := by
  have := T.Lv.p0; have := T.Lu.ω0 x
  have L0 : (0 : ℝ) < E.L := by have := T.H.S.L0; linarith
  positivity
theorem ε0 : 0 < s * (E.L : ℝ) ^ j ∧ s * (E.L : ℝ) ^ j ≤ s * (E.L : ℝ) ^ (j + 1) ∧ s * (E.L : ℝ) ^ (j + 1) = E.L * (s * (E.L : ℝ) ^ j) := by
  have L1 : (1 : ℝ) ≤ E.L := by have := T.H.S.L0; linarith
  have := T.Lu.s0
  have L0 : (0 : ℝ) < E.L := by linarith
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ L1 (Nat.le_succ j)) this.le, by ring⟩
/-- `V'` at `y`, by `ω(x)`. -/
theorem PV (x y) : flC_P E j (V - Vb) y (4 * c.lam * c.Cω * (1 + flC_d s x y) ^ 4 * (p * (E.L : ℝ) ^ (2 * j) * ω x)) := by
  have hc := T.Cc
  have l1 := hc.l1
  have h1 := T.X.P1 T.Lv (by rw [← T.lam]; nlinarith [hc.sF, hc.c1, T.H.g0]) T.lam l1 T.Lu (T.ε0.2.1.trans T.ε1) (by linarith [hc.mq1]) y (by
    have := mul_le_mul_of_nonneg_left (T.XB y) (by linarith [hc.mq1] : 0 ≤ c.Mq); linarith [hc.sA])
  refine h1.mono ?_
  have h2 := T.Lu.slow x y
  have e0 : 0 < p * (E.L : ℝ) ^ (2 * j) := by
    have := T.Lv.p0; have L0 : (0 : ℝ) < E.L := by have := T.H.S.L0; linarith
    positivity
  unfold flC_d
  calc _ = 4 * c.lam * (p * (E.L : ℝ) ^ (2 * j)) * ω y := by ring
    _ ≤ 4 * c.lam * (p * (E.L : ℝ) ^ (2 * j)) * (c.Cω * (1 + s * cov_len (y - x)) ^ 4 * ω x) := by gcongr
    _ = _ := by ring
/-- `V' - t(x) v` at `y`. -/
theorem PR (x y) : flC_P E j (V - Vb - (t x : ℂ) • v) y ((s * (E.L : ℝ) ^ j + c.Mq * (c.Cω * (1 + flC_d s x y) ^ 4 * (p * (E.L : ℝ) ^ (2 * j) * ω x)) +
    2 * c.lam * flC_d s x y) * (c.Cω * (1 + flC_d s x y) ^ 4 * (p * (E.L : ℝ) ^ (2 * j) * ω x))) := by
  have hc := T.Cc
  have l1 := hc.l1
  have w1 := hc.w1
  have h1 := (T.X.mR y).add ((T.Lv.P (by rw [← T.lam]; nlinarith [hc.sF, hc.c1, T.H.g0]) y).smul ((t y - t x : ℝ) : ℂ))
  rw [Complex.norm_real, Real.norm_eq_abs, ← T.lam] at h1
  have e : V - Vb - (t y : ℂ) • v + ((t y - t x : ℝ) : ℂ) • v = V - Vb - (t x : ℂ) • v := by push_cast; module
  rw [e] at h1
  refine h1.mono ?_
  have h2 := T.Lu.slow x y
  have h3 := T.Lu.lip x y
  have e0 : 0 < p * (E.L : ℝ) ^ (2 * j) := by
    have := T.Lv.p0; have L0 : (0 : ℝ) < E.L := by have := T.H.S.L0; linarith
    positivity
  have wx := T.Lu.ω0 x; have wy := T.Lu.ω0 y
  have d0 := flC_d0 T.Lu.s0 x y
  have ε0 := T.ε0.1
  have mq := hc.mq1
  have hy : p * (E.L : ℝ) ^ (2 * j) * ω y ≤ c.Cω * (1 + flC_d s x y) ^ 4 * (p * (E.L : ℝ) ^ (2 * j) * ω x) := by
    calc _ ≤ p * (E.L : ℝ) ^ (2 * j) * (c.Cω * (1 + s * cov_len (y - x)) ^ 4 * ω x) := by gcongr
      _ = _ := by unfold flC_d; ring
  have hy0 : 0 < p * (E.L : ℝ) ^ (2 * j) * ω y := by positivity
  rw [add_mul _ (2 * c.lam * flC_d s x y)]
  refine add_le_add ?_ ?_
  · gcongr
  · calc _ ≤ (c.Cω * (s * cov_len (y - x)) * (1 + s * cov_len (y - x)) ^ 4 * ω x) * (2 * c.lam * (p * (E.L : ℝ) ^ (2 * j))) := by gcongr
      _ = _ := by unfold flC_d; ring

/-- The growth of `X`. `p'` is the next `p`. -/
theorem up {p' : ℝ} (hp' : p / 2 ≤ p') (x) : (E.L : ℝ) ^ 2 / 2 * (p * (E.L : ℝ) ^ (2 * j) * ω x) ≤ p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x := by
  have wx := T.Lu.ω0 x
  have : 0 ≤ (E.L : ℝ) ^ 2 * (E.L : ℝ) ^ (2 * j) * ω x := by positivity
  have e : (E.L : ℝ) ^ (2 * (j + 1)) = (E.L : ℝ) ^ 2 * (E.L : ℝ) ^ (2 * j) := by ring
  rw [e]; nlinarith

theorem K1' {p' : ℝ} (hp' : p / 2 ≤ p') (x) (U : Finset (E.Blk (j + 1))) (m : ℝ) (hm : 0 < m) (hU : ∀ y, st_bk (j + 1) y ∈ U → (1 + flC_d s x y) ^ 4 ≤ m) :
    st_nK E.q 1 gp (flC_tK U (E.oK j γ V K - E.oK j γ Vb Kb)) ≤ ENNReal.ofReal (c.Mk * gp ^ 2 * m * (p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x)) := by
  have hc := T.Cc
  have l1 := hc.l1; have w1 := hc.w1; have cB := hc.cB
  have hg := T.H.g0
  have X0 := T.X0 x
  set X := p * (E.L : ℝ) ^ (2 * j) * ω x with hX
  have A0 : 0 < 4 * c.lam * c.Cω := by positivity
  have mk0 : 0 < c.Mk := lt_of_lt_of_le (by positivity) hc.cmk
  have hN : ∀ y, st_bk j y ∈ flC_N U → (1 + flC_d s x y) ^ 4 ≤ 25 ^ 4 * m := fun y hy => by
    obtain ⟨z, h1, h2⟩ := flC_dN T.Lu.s0 T.H.S.hj x hy
    have dz := flC_d0 T.Lu.s0 x z; have dy := flC_d0 T.Lu.s0 x y
    have := T.ε1
    calc _ ≤ (25 * (1 + flC_d s x z)) ^ 4 := by gcongr; linarith
      _ = 25 ^ 4 * (1 + flC_d s x z) ^ 4 := by ring
      _ ≤ _ := by gcongr; exact hU z h1
  have n := T.H.N3 T.inp U (a := 4 * c.lam * c.Cω * (25 ^ 4 * m) * X) (b := c.Mk * g ^ 2 * (25 ^ 4 * m) * X) (by positivity) (by positivity)
    (fun y hy => (T.PV x y).mono (by gcongr; exact hN y hy)) (T.X.K1 x _ _ (by positivity) hN)
  refine flC_ofR ?_ n
  have h1 := T.up hp' x
  have h2 : (g / 2) ^ 2 * m * ((E.L : ℝ) ^ 2 / 2 * X) ≤ gp ^ 2 * m * (p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x) := by
    have := T.hgp; gcongr
  have h3 := mul_le_mul_of_nonneg_left h2 mk0.le
  have h4 : 0 ≤ g ^ 2 * m * X := by positivity
  have h5 := mul_le_mul_of_nonneg_right hc.cmk h4
  have h6 := mul_le_mul_of_nonneg_right hc.hL (by positivity : 0 ≤ c.Mk * (g ^ 2 * m * X))
  nlinarith

set_option maxHeartbeats 1000000 in
theorem K2' {p' : ℝ} (hp' : p / 2 ≤ p') (x) (U : Finset (E.Blk (j + 1))) (m : ℝ) (hm : 0 < m) (hU : ∀ y, st_bk (j + 1) y ∈ U →
      (s * (E.L : ℝ) ^ (j + 1) + p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x + flC_d s x y) * (1 + flC_d s x y) ^ 8 ≤ m) :
    st_nK E.q 1 gp (flC_tK U (E.oK j γ V K - E.oK j γ Vb Kb - (t x : ℂ) • (E.dstep j γ Vb Kb v k).2)) ≤
      ENNReal.ofReal (c.Ml * gp * m * (p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x)) := by
  have hc := T.Cc
  have l1 := hc.l1; have w1 := hc.w1; have cB := hc.cB; have mq := hc.mq1
  have hg := T.H.g0; have g1 : g ≤ 1 := by linarith [hc.g1]
  have X0 := T.X0 x
  have h1 := T.up hp' x
  have hL := hc.hL
  set X := p * (E.L : ℝ) ^ (2 * j) * ω x with hX
  set X' := p' * (E.L : ℝ) ^ (2 * (j + 1)) * ω x with hX'
  set ε := s * (E.L : ℝ) ^ j with hε
  obtain ⟨e0, e1, -⟩ := T.ε0
  rw [← hε] at e0 e1
  have XX : X ≤ X' := by nlinarith
  set A := 4 * c.lam * c.Cω with hA
  have A0 : 0 < A := by positivity
  have mk0 : 0 < c.Mk := lt_of_lt_of_le (by positivity) hc.cmk
  set n := 25 ^ 9 * m with hn
  have n0 : 0 < n := by positivity
  have hN : ∀ y, st_bk j y ∈ flC_N U → (ε + X + flC_d s x y) * (1 + flC_d s x y) ^ 8 ≤ n := fun y hy => by
    obtain ⟨z, h1, h2⟩ := flC_dN T.Lu.s0 T.H.S.hj x hy
    have dz := flC_d0 T.Lu.s0 x z; have dy := flC_d0 T.Lu.s0 x y
    have h3 := T.ε1
    calc _ ≤ (25 * (s * (E.L : ℝ) ^ (j + 1) + X' + flC_d s x z)) * (25 * (1 + flC_d s x z)) ^ 8 := by
          gcongr <;> linarith
      _ = 25 ^ 9 * ((s * (E.L : ℝ) ^ (j + 1) + X' + flC_d s x z) * (1 + flC_d s x z) ^ 8) := by ring
      _ ≤ _ := by rw [hn]; gcongr; exact hU z h1
  -- the root
  set r := Real.sqrt (n * X) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : r ^ 2 = n * X := Real.sq_sqrt (by positivity)
  have hN' : ∀ y, st_bk j y ∈ flC_N U → (1 + flC_d s x y) ^ 4 ≤ r / X := fun y hy => by
    have dy := flC_d0 T.Lu.s0 x y
    rw [le_div_iff₀ X0]
    refine le_of_sq_le_sq ?_ r0.le
    rw [r2]
    have : X * (1 + flC_d s x y) ^ 8 ≤ n := (by gcongr; linarith : X * (1 + flC_d s x y) ^ 8 ≤ (ε + X + flC_d s x y) * (1 + flC_d s x y) ^ 8).trans (hN y hy)
    calc _ = X * (1 + flC_d s x y) ^ 8 * X := by ring
      _ ≤ _ := by gcongr
  have c30 : 0 < c.Cω * (c.Mq * c.Cω + 2 * c.lam) := by positivity
  have ml0 : 0 < c.Ml := lt_of_lt_of_le (by have := hc.c20; have := hc.c11; have := hc.c02; positivity) hc.cml
  have fin := T.H.N4 T.inp T.Lv.dk T.Lv.o (t x) U (a := A * r) (b := c.Mk * g ^ 2 * r) (a' := c.Cω * (c.Mq * c.Cω + 2 * c.lam) * n * X)
    (b' := c.Ml * g * n * X) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun y hy => (T.PV x y).mono (by
      calc _ ≤ A * (r / X) * X := by gcongr; exact hN' y hy
        _ = _ := by field_simp))
    (flC_ofR (le_of_eq (by rw [← hX]; field_simp)) (T.X.K1 x _ (r / X) (by positivity) hN'))
    (fun y hy => (T.PR x y).mono (by
      have dy := flC_d0 T.Lu.s0 x y
      have q1 : 1 ≤ (1 + flC_d s x y) ^ 4 := one_le_pow₀ (by linarith)
      have q2 : ε + c.Mq * (c.Cω * (1 + flC_d s x y) ^ 4 * X) + 2 * c.lam * flC_d s x y ≤ (c.Mq * c.Cω + 2 * c.lam) * ((ε + X + flC_d s x y) * (1 + flC_d s x y) ^ 4) := by
        have z1 : 1 ≤ c.Mq * c.Cω := one_le_mul_of_one_le_of_one_le mq w1
        have z2 : ε ≤ c.Mq * c.Cω * (ε * (1 + flC_d s x y) ^ 4) := (le_mul_of_one_le_right e0.le q1).trans (le_mul_of_one_le_left (by positivity) z1)
        have z3 : 2 * c.lam * flC_d s x y ≤ 2 * c.lam * (flC_d s x y * (1 + flC_d s x y) ^ 4) := by gcongr; exact le_mul_of_one_le_right dy q1
        have z4 : 0 ≤ c.Mq * c.Cω * (flC_d s x y * (1 + flC_d s x y) ^ 4) := by positivity
        have z5 : 0 ≤ 2 * c.lam * ((ε + X) * (1 + flC_d s x y) ^ 4) := by positivity
        nlinarith
      calc _ ≤ ((c.Mq * c.Cω + 2 * c.lam) * ((ε + X + flC_d s x y) * (1 + flC_d s x y) ^ 4)) * (c.Cω * (1 + flC_d s x y) ^ 4 * X) := by gcongr
        _ = c.Cω * (c.Mq * c.Cω + 2 * c.lam) * ((ε + X + flC_d s x y) * (1 + flC_d s x y) ^ 8) * X := by ring
        _ ≤ _ := by gcongr; exact hN y hy))
    (T.X.K2 x _ n n0 hN)
  refine flC_ofR ?_ fin
  set C10 := |Mc 1 0| * (1 + (2 * B + 1)) ^ 3
  set C20 := |Mc 2 0| * (1 + (2 * B + 1)) ^ 3
  have hC20 := hc.c20; have hC11 := hc.c11; have hC02 := hc.c02
  have s1 : C10 * g ^ 2 * (c.Cω * (c.Mq * c.Cω + 2 * c.lam) * n * X) ≤ g * n * X := by
    calc _ = C10 * (c.Cω * (c.Mq * c.Cω + 2 * c.lam)) * g * (g * n * X) := by ring
      _ ≤ 1 * (g * n * X) := by gcongr; exact hc.sC
      _ = _ := one_mul _
  have s2 : (A * r) ^ 2 * (C20 * g) = C20 * A ^ 2 * (g * n * X) := by rw [mul_pow, r2]; ring
  have s3 : 2 * (A * r) * (c.Mk * g ^ 2 * r) * (|Mc 1 1| * g⁻¹) = 2 * |Mc 1 1| * A * c.Mk * (g * n * X) := by
    calc _ = 2 * |Mc 1 1| * A * c.Mk * (g ^ 2 * g⁻¹) * r ^ 2 := by ring
      _ = _ := by rw [r2, show g ^ 2 * g⁻¹ = g by field_simp]; ring
  have s4 : (c.Mk * g ^ 2 * r) ^ 2 * (|Mc 0 2| * g ^ (-9 / 4 : ℝ)) ≤ |Mc 0 2| * c.Mk ^ 2 * (g * n * X) := by
    calc _ = |Mc 0 2| * c.Mk ^ 2 * (g ^ 4 * g ^ (-9 / 4 : ℝ)) * r ^ 2 := by ring
      _ ≤ |Mc 0 2| * c.Mk ^ 2 * g * r ^ 2 := by gcongr; exact flC_g74 hg g1
      _ = _ := by rw [r2]; ring
  have G0 : 0 < g * n * X := by positivity
  have s5 := mul_le_mul_of_nonneg_right hc.cml G0.le
  have s6 : c.Ml * (g / 2) * m * ((E.L : ℝ) ^ 2 / 2 * X) ≤ c.Ml * gp * m * X' := by have := T.hgp; have := T.H.gp0; gcongr
  have s7 := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ c.Ml * g * m * X)
  have s8 : c.Ml * (g * n * X) = 25 ^ 9 * (c.Ml * g * m * X) := by rw [hn]; ring
  rw [s2, s3]
  change _ + C10 * g ^ 2 * _ + _ ≤ _
  linarith
end flC_Ctx
end Rg
