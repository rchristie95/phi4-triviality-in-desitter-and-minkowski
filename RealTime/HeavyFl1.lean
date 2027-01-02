import FixedCoupling.RgFlC17
/-!
# The flow with a large lump, part 1: two phases

`Rg.flC_core` controls the flow with a lump of size `B' g_J` at the last scale `J`, if the first coupling `g_0` is below a bound that depends on `B'`.  Here this bound does not depend on `B'`; only the LAST coupling `g_J` has to be
small, depending on `B'` (`core2`).  Reason: one scale earlier the lump is smaller by the factor `2/L²`.  At the scales `i ≤ J - n`, `(2/L²)^n B' ≤ 1`, it is at most `g_i`, and the constants for `B' = 1` are good.  For the last `n`
scales the constants depend on `B'`, but there `g_i ≤ 2^n g_J`.
-/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RealTime.Heavy
open Rg Rg.sY_Idx

/-- **The constants** for a size `B'`, all larger than given ones. -/
theorem choose2 {lam Cω B' CB C C10 C20 C11 C02 L : ℝ} (c0 : flC_Cs) (k00 : 0 < c0.Mk) (r00 : 0 < c0.Mr) (q00 : 0 < c0.Mq) (m00 : 0 < c0.Ml)
    (l1 : 1 ≤ lam) (w1 : 1 ≤ Cω) (b1 : 1 ≤ B') (c1 : 1 ≤ C) (c10 : 0 ≤ C10) (c20 : 0 ≤ C20) (c11 : 0 ≤ C11)
    (c02 : 0 ≤ C02) (cB : 0 < CB) (hL : 4 * 25 ^ 9 ≤ L ^ 2) (hL' : 81 ≤ L) : ∃ c : flC_Cs, ∃ g0 : ℝ, 0 < g0 ∧ c.lam = lam ∧ c.Cω = Cω ∧ c.B' = B' ∧
      c0.Mk ≤ c.Mk ∧ c0.Mr ≤ c.Mr ∧ c0.Mq ≤ c.Mq ∧ c0.Ml ≤ c.Ml ∧ ∀ g, 0 < g → g ≤ g0 → flC_Cc c L CB C C10 C20 C11 C02 g ∧ c.Mr * c.B' * g ≤ 1 / 4 := by
  set A0 := 4 * lam * Cω with hA0
  have A00 : 0 < A0 := by positivity
  set A := 25 ^ 4 * A0 with hA
  have AA : 0 < A := by positivity
  set Mk := CB * A0 + c0.Mk with hMk
  set Mr := CB * (A + A ^ 2 * B' + 1) + c0.Mr with hMr
  set Mq := CB * (A ^ 2 + 1) + 1 + c0.Mq with hMq
  have k0 : 0 < Mk := by positivity
  set Ml := 2 * (1 + C20 * A0 ^ 2 + 2 * C11 * A0 * Mk + C02 * Mk ^ 2) + c0.Ml with hMl
  have r0 : 0 < Mr := by positivity
  have q0 : 0 < Mq := by positivity
  have m0 : 0 < Ml := by positivity
  have L0 : 0 < L := by linarith
  set z1 := Mq * B' with hz1
  set z2 := 25 ^ 4 * Mk with hz2
  set z3 := C10 * (Cω * (Mq * Cω + 2 * lam)) with hz3
  set z4 := CB * (25 ^ 4 * Cω + 48 * lam * (25 ^ 4 * Cω) * L + Mq * (25 ^ 4 * Cω) ^ 2 + Ml * (25 ^ 9 * L)) with hz4
  set z5 := 2 * A with hz5
  set z6 := 18 * C * lam with hz6
  set z7 := 4 * (Mr * B') with hz7
  have p1 : 0 ≤ z1 := by positivity
  have p2 : 0 ≤ z2 := by positivity
  have p3 : 0 ≤ z3 := by positivity
  have p4 : 0 ≤ z4 := by positivity
  have p5 : 0 ≤ z5 := by positivity
  have p6 : 0 ≤ z6 := by positivity
  have p7 : 0 ≤ z7 := by positivity
  set Z := z1 + z2 + z3 + z4 + z5 + z6 + z7 + 2 with hZ
  have Z0 : 0 < Z := by positivity
  have hAA : 0 ≤ CB * (A ^ 2 + 1) := by positivity
  have hBB : 0 ≤ CB * (A + A ^ 2 * B' + 1) := by positivity
  have hCC : 0 ≤ CB * A0 := by positivity
  have hDD : 0 ≤ 2 * (1 + C20 * A0 ^ 2 + 2 * C11 * A0 * Mk + C02 * Mk ^ 2) := by positivity
  refine ⟨⟨lam, Cω, B', Mr, Mk, Mq, Ml⟩, 1 / Z, by positivity, rfl, rfl, rfl, by show c0.Mk ≤ Mk; linarith, by show c0.Mr ≤ Mr; linarith, by show c0.Mq ≤ Mq; linarith,
    by show c0.Ml ≤ Ml; linarith, fun g hg hgZ => ?_⟩
  rw [le_div_iff₀ Z0] at hgZ
  have b : ∀ z, z ≤ Z → z * g ≤ 1 := fun z hz => (mul_le_mul_of_nonneg_right hz hg.le).trans (by linarith)
  have b5 := b z5 (by linarith)
  have b2 := b 2 (by linarith)
  have b7 := b z7 (by linarith)
  refine ⟨⟨l1, w1, b1, c1, c10, c20, c11, c02, cB, ?_, ?_, ?_, ?_, ?_, hL, hL', b z1 (by linarith), b z2 (by linarith), b z3 (by linarith), b z4 (by linarith), ?_,
    b z6 (by linarith), by linarith⟩, ?_⟩
  · show CB * A0 ≤ Mk; linarith
  · show CB * (A + A ^ 2 * B' + 1) ≤ Mr; linarith
  · show CB * (A ^ 2 + 1) ≤ Mq; linarith
  · show 1 ≤ Mq; linarith
  · show 2 * (1 + C20 * A0 ^ 2 + 2 * C11 * A0 * Mk + C02 * Mk ^ 2) ≤ Ml; linarith
  · show A * g ≤ 1 / 2; rw [hz5] at b5; linarith
  · show Mr * B' * g ≤ 1 / 4; rw [hz7] at b7; linarith

/-- The state with larger constants. -/
theorem X_mono {E : fl_Par} {j : ℕ} {c c' : flC_Cs} {s : ℝ} {t ω : E.Site → ℝ} {CR B B₂ g p : ℝ} {Vb : E.Pot} {Kb : E.Act j} {v : E.Pot} {k : E.Act j} {V : E.Pot} {K : E.Act j}
    (h : flC_X E j c s t ω CR B g p Vb Kb v k V K) (hg : 0 < g) (hp : 0 < p) (Cp0 : 0 ≤ E.Cp) (CR0 : 0 < CR) (B0 : 0 ≤ B) (hB : B ≤ B₂) (w0 : ∀ x, 0 < ω x)
    (hk : c.Mk ≤ c'.Mk) (hr : c.Mr ≤ c'.Mr) (hq : c.Mq ≤ c'.Mq) (hl : c.Ml ≤ c'.Ml) : flC_X E j c' s t ω CR B₂ g p Vb Kb v k V K := by
  have X0 : ∀ x, 0 ≤ p * (E.L : ℝ) ^ (2 * j) * ω x := fun x => by have := w0 x; positivity
  refine ⟨flC_DBmono hB hg Cp0 h.dom, h.aK, h.nK.trans (ENNReal.ofReal_le_ofReal (by gcongr)), h.rK, fun x => (h.mR x).mono ?_, fun x S h1 h2 => (h.mr x S h1 h2).trans ?_,
    fun x U m hm hy => (h.K1 x U m hm hy).trans (ENNReal.ofReal_le_ofReal ?_), fun x U m hm hy => (h.K2 x U m hm hy).trans (ENNReal.ofReal_le_ofReal ?_)⟩ <;> have := X0 x <;> gcongr

/-- **The induction over a range of scales** `i₀ ≤ j ≤ j₁`. -/
theorem phase {E : fl_Par} {i₀ j₁ : ℕ} {c : flC_Cs} {s : ℝ} {t ω : E.Site → ℝ} {CL CR CB CB1 C Cb : ℝ} {Mc : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {Vb : ℕ → E.Pot} {Kb : ∀ j, E.Act j} {γ : ℕ → ℂ}
    (hj : j₁ ≤ E.J) (S : ∀ j ≤ E.J, flC_S E j) (hE : ∀ j ≤ E.J, flC_EVb E j) (hb : fl_Bgd E CR Cb g Vb Kb γ)
    (h4 : ∀ j ≤ E.J, |(4 * Vb j 0 four).re - g j| ≤ g j / 2)
    (H4 : ∀ j, i₀ ≤ j → j < j₁ → flC_St E j CL CR CB Mc (2 * (1 + 4 * c.B') + 1) (g j) (g (j + 1)) (γ j) (Vb j) (Kb j))
    (H3 : ∀ j, i₀ ≤ j → j < j₁ → flC_St E j CL CR CB1 Mc (1 + 4 * c.B') (g j) (g (j + 1)) (γ j) (Vb j) (Kb j))
    (cc : ∀ j, i₀ ≤ j → j < j₁ → flC_Cc c E.L CB C (|Mc 1 0| * (1 + (2 * (1 + 4 * c.B') + 1)) ^ 3) (|Mc 2 0| * (1 + (2 * (1 + 4 * c.B') + 1)) ^ 3) |Mc 1 1| |Mc 0 2| (g j) ∧ c.Mr * c.B' * g j ≤ 1 / 4)
    (ec1 : c.lam = (E.q.l₀ : ℝ) ^ 2) (LL : ∀ j ≤ E.J, flC_L E j (3 * C * c.lam) (2 * C * c.lam) (g j) (E.p γ Vb Kb j) (E.lin γ Vb Kb j).1 (E.lin γ Vb Kb j).2)
    (PH : ∀ j < E.J, E.p γ Vb Kb j / 2 ≤ E.p γ Vb Kb (j + 1)) (hLu : fl_Lump E s c.Cω t ω) (L1 : 1 ≤ (E.L : ℝ))
    (XB : ∀ j ≤ j₁, ∀ x, E.p γ Vb Kb j * (E.L : ℝ) ^ (2 * j) * ω x ≤ c.B' * g j)
    (start : flC_X E i₀ c s t ω CR (1 + 4 * c.B') (g i₀) (E.p γ Vb Kb i₀) (Vb i₀) (Kb i₀) (E.lin γ Vb Kb i₀).1 (E.lin γ Vb Kb i₀).2
      (E.flow γ (fl_V0 (Vb 0) t) i₀).1 (E.flow γ (fl_V0 (Vb 0) t) i₀).2) :
    ∀ j, i₀ ≤ j → j ≤ j₁ → flC_X E j c s t ω CR (1 + 4 * c.B') (g j) (E.p γ Vb Kb j) (Vb j) (Kb j) (E.lin γ Vb Kb j).1 (E.lin γ Vb Kb j).2
      (E.flow γ (fl_V0 (Vb 0) t) j).1 (E.flow γ (fl_V0 (Vb 0) t) j).2 := by
  have hγ : ∀ j ≤ E.J, (γ j).im = 0 := fun j hj => by
    rw [(hb.bg j hj).gam]; exact st_real_gam (hb.bg j hj).dom.real (hb.real j hj) _ _
  have εB : ∀ i ≤ E.J, s * (E.L : ℝ) ^ i ≤ 1 := fun i hi =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ L1 hi) hLu.s0.le).trans hLu.stop
  intro j h0
  induction j, h0 using Nat.le_induction with
  | base => exact fun _ => start
  | succ j h0 ih =>
    intro hj1
    have hj' : j < j₁ := hj1
    have hJ : j < E.J := by omega
    have T : flC_Ctx E j c s t ω CL CR CB CB1 Mc (1 + 4 * c.B') C (g j) (g (j + 1)) (E.p γ Vb Kb j) (γ j) (Vb j) (Kb j) (E.lin γ Vb Kb j).1 (E.lin γ Vb Kb j).2
        (E.flow γ (fl_V0 (Vb 0) t) j).1 (E.flow γ (fl_V0 (Vb 0) t) j).2 :=
      ⟨H4 j h0 hj', H3 j h0 hj', (cc j h0 hj').1, hE j hJ.le, h4 j hJ.le, hb.zV j hJ.le, ec1, LL j hJ.le, ih hj'.le, hLu, εB (j + 1) hJ, XB j hj'.le, (hb.gr j hJ).1⟩
    have b1 := hb.bg (j + 1) hJ
    have e1 := h4 (j + 1) hJ
    have e2 := hb.zV (j + 1) hJ
    have vs : Vb (j + 1) = E.oV j (γ j) (Vb j) (Kb j) := hb.Vs j hJ
    have ks : Kb (j + 1) = E.oK j (γ j) (Vb j) (Kb j) := hb.Ks j hJ
    rw [vs, ks] at b1
    rw [vs] at e1 e2
    rw [vs, ks]
    exact T.next (hγ j hJ.le) rfl (hb.gr j hJ).2 (cc j h0 hj').2 (PH j hJ) (S (j + 1) hJ) b1 e1 e2 (LL (j + 1) hJ) (XB (j + 1) hj1)
end RealTime.Heavy
