import FixedCoupling.RgFlC8
/-!
# Packages F3, F4, part 9: the linear flow `(v_j, k_j)` along the background (F3)
One step of the induction. `λ = ℓ₀²`, `e = p_j L^{2j}`. The constants: `C` from the linear step with `B = 2`; `v_j` away from `φ²` is at most `3Cλ g e`,
`‖k_j‖ ≤ 2Cλ g² e`, and `|p_{j+1} - p_j| ≤ 9Cλ g p_j`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
variable {E : fl_Par} {j : ℕ} {CL CR CB B g gp : ℝ} {Mc : ℕ → ℕ → ℝ} {γ : ℂ} {Vb : E.Pot} {Kb : E.Act j}

theorem flC_w2 (E : fl_Par) (j : ℕ) : st_w E.L j (E.ℓ j) two = 2 * (E.q.l₀ : ℝ) ^ 2 * (E.L : ℝ) ^ (2 * j) := (flC_w E.L E.q.l₀ j).2.1
theorem flC_wn (E : fl_Par) (j : ℕ) (S) : 0 ≤ st_w E.L j (E.ℓ j) S := stD_w_nonneg E.L j (E.ℓ j).2 S

/-- The `φ⁴` part feeds `φ²`. -/
theorem flC_EV4 (h : flC_S E j) (hE : flC_EVb E j) (V : E.Pot) (x) {a : ℝ} (ha : 0 ≤ a) (hV : st_w E.L j (E.ℓ j) four * ‖V x four‖ ≤ a) :
    st_w E.L j (E.ℓ j) two * ‖6 * (E.Γ j x x : ℂ) * V x four‖ ≤ 2 * a := by
  let A : E.Pot := fun x S => if S = four then V x four else 0
  have := hE A x a ha (fun S _ => by
    by_cases h4 : S = four
    · subst h4; simpa [A] using hV
    · simp [A, h4, ha]) two (by decide)
  rw [(flC_EVeq h A x).2] at this
  simpa [A] using this

/-- The state of the linear flow. -/
structure flC_L (E : fl_Par) (j : ℕ) (M₁ M₂ g p : ℝ) (v : E.Pot) (k : E.Act j) : Prop where
  c : ∀ x y, v x = v y
  r : ∀ x S, (v x S).im = 0
  o : ∀ x, v x one = 0
  ak : st_Adm k
  rk : ∀ X φ, (k X φ).im = 0
  sk : flC_Sy k
  p0 : 0 < p
  pe : p = (2 * v 0 two).re
  rest : ∀ x S, S ≠ one → S ≠ two → st_w E.L j (E.ℓ j) S * ‖v x S‖ ≤ M₁ * g * (p * (E.L : ℝ) ^ (2 * j))
  nk : st_nK E.q 1 g k ≤ ENNReal.ofReal (M₂ * g ^ 2 * (p * (E.L : ℝ) ^ (2 * j)))

theorem flC_L.tw {M₁ M₂ g p : ℝ} {v : E.Pot} {k : E.Act j} (h : flC_L E j M₁ M₂ g p v k) (x) : 2 * v x two = (p : ℂ) := by
  rw [h.c x 0, h.pe]
  refine Complex.ext (by simp) ?_
  have := h.r 0 two; simp [this]
theorem flC_L.dk {M₁ M₂ g p : ℝ} {v : E.Pot} {k : E.Act j} (h : flC_L E j M₁ M₂ g p v k) : flC_Dir E.q g k := flC_dirK h.ak h.nk
theorem flC_L.wtwo {M₁ M₂ g p : ℝ} {v : E.Pot} {k : E.Act j} (h : flC_L E j M₁ M₂ g p v k) (x) :
    st_w E.L j (E.ℓ j) two * ‖v x two‖ = (E.q.l₀ : ℝ) ^ 2 * (p * (E.L : ℝ) ^ (2 * j)) := by
  have e : v x two = ((p / 2 : ℝ) : ℂ) := by have := h.tw x; push_cast; rw [← this]; ring
  rw [flC_w2, e, Complex.norm_real, Real.norm_of_nonneg (by have := h.p0; positivity)]; ring
theorem flC_L.P {M₁ M₂ g p : ℝ} {v : E.Pot} {k : E.Act j} (h : flC_L E j M₁ M₂ g p v k) (hs : M₁ * g ≤ (E.q.l₀ : ℝ) ^ 2) (x) :
    flC_P E j v x (2 * (E.q.l₀ : ℝ) ^ 2 * (p * (E.L : ℝ) ^ (2 * j))) := fun S hS => by
  have hp := h.p0
  have e0 : 0 ≤ p * (E.L : ℝ) ^ (2 * j) := by positivity
  have := mul_le_mul_of_nonneg_right hs e0
  have l0 : 0 ≤ (E.q.l₀ : ℝ) ^ 2 * (p * (E.L : ℝ) ^ (2 * j)) := by positivity
  by_cases h2 : S = two
  · subst h2; rw [h.wtwo]; linarith
  · exact (h.rest x S hS h2).trans (by linarith)

set_option maxHeartbeats 1000000 in
theorem flC_Lstep (H : flC_St E j CL CR CB Mc B g gp γ Vb Kb) (hE : flC_EVb E j) (hB : 2 ≤ B) (h4 : |(4 * Vb 0 four).re - g| ≤ g / 2)
    (hz : ‖Vb 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g) (hgp : g / 2 ≤ gp) (hγ : γ.im = 0) (hKr : ∀ X φ, (Kb X φ).im = 0) {C lam p : ℝ}
    (hlam : lam = (E.q.l₀ : ℝ) ^ 2) (hC : 1 ≤ C) (c1 : CB ≤ C) (c2 : |Mc 1 0| * (1 + B) ^ 3 ≤ C) (hs : 18 * C * lam * g ≤ 1)
    {v : E.Pot} {k : E.Act j} (h : flC_L E j (3 * C * lam) (2 * C * lam) g p v k) :
    let D := E.dstep j γ Vb Kb v k
    let p' := (2 * D.1 0 two).re
    |p' - p| ≤ 9 * C * lam * g * p ∧ flC_L E (j + 1) (3 * C * lam) (2 * C * lam) gp p' D.1 D.2 := by
  intro D p'
  have hg := H.g0
  have l1 : 1 ≤ lam := by rw [hlam]; exact one_le_pow₀ H.S.l1
  have L81 := H.S.L0
  have gp0 := H.gp0
  have LL : 8 * (E.L : ℝ) ≤ (E.L : ℝ) ^ 2 := by nlinarith
  have C0 : 0 < C := by linarith
  have lam0 : 0 < lam := by linarith
  have hp := h.p0
  set X := (E.L : ℝ) ^ (2 * j) with hX
  have X0 : 0 < X := by positivity
  set e := p * X with he
  have e0 : 0 < e := by positivity
  have Cl : 1 ≤ C * lam := one_le_mul_of_one_le_of_one_le hC l1
  have s1 : 3 * C * lam * g ≤ lam := by nlinarith
  have s2 : 2 * C * lam * g ≤ 1 := by nlinarith
  have cb : ∀ x y, Vb x = Vb y := H.bg.const
  have hv := h.P (by rw [← hlam]; exact s1)
  rw [← hlam] at hv
  have a0 : 0 < 2 * lam * e := by positivity
  have b0 : 0 < 2 * C * lam * g ^ 2 * e := by positivity
  have nv : st_nV j (E.ℓ j) v ≤ 2 * lam * e := flC_P.nV a0.le h.o hv
  -- `V`
  have LV : ∀ x, flC_P E j (D.1 - st_EV (E.Γ j) v) x (3 * C * lam * g * e) := fun x => by
    refine (H.LV0 hB h4 hz a0.le b0.le h.r h.o nv h.ak h.nk x).mono ?_
    have t1 : g * (2 * lam * e) + 2 * C * lam * g ^ 2 * e = (2 * lam + 2 * C * lam * g) * (g * e) := by ring
    have ge : 0 ≤ g * e := by positivity
    calc _ ≤ C * ((2 * lam + 2 * C * lam * g) * (g * e)) := by rw [t1]; gcongr
      _ ≤ C * ((2 * lam + lam) * (g * e)) := by gcongr; linarith
      _ = _ := by ring
  -- `K`
  obtain ⟨aK, nK⟩ := H.LK0 a0 b0 nv h.ak h.nk
  have nK' : st_nK E.q 1 gp D.2 ≤ ENNReal.ofReal (3 * (C * lam) * g ^ 2 * e) := flC_ofR (by
    have : |Mc 1 0| * (1 + B) ^ 3 * g ^ 2 * (2 * lam * e) ≤ C * g ^ 2 * (2 * lam * e) := by gcongr
    nlinarith) nK
  -- the mass
  have m1 : st_w E.L j (E.ℓ j) two * ‖D.1 0 two - v 0 two‖ ≤ 9 * C * lam * g * e := by
    have r4 := flC_EV4 H.S hE v 0 (by positivity) (h.rest 0 four (by decide) (by decide))
    have r2 := LV 0 two (by decide)
    rw [Pi.sub_apply, Pi.sub_apply, (flC_EVeq H.S v 0).2] at r2
    have e2 : D.1 0 two - v 0 two = (D.1 0 two - (v 0 two + 6 * (E.Γ j 0 0 : ℂ) * v 0 four)) + 6 * (E.Γ j 0 0 : ℂ) * v 0 four := by ring
    rw [e2]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (flC_wn E j two)).trans ?_
    rw [mul_add]
    refine (add_le_add r2 r4).trans (le_of_eq ?_); ring
  have m2 : |p' - p| ≤ 9 * C * lam * g * p := by
    have e3 : p' - p = (2 * (D.1 0 two - v 0 two)).re := by rw [h.pe]; simp only [p', mul_sub, Complex.sub_re]
    rw [e3]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    rw [flC_w2, ← hlam, ← hX] at m1
    have : lam * X * (2 * ‖D.1 0 two - v 0 two‖) ≤ X * (9 * C * lam * g * p) := by rw [he] at m1; linarith
    have t2 : X * (2 * ‖D.1 0 two - v 0 two‖) ≤ lam * (X * (2 * ‖D.1 0 two - v 0 two‖)) := le_mul_of_one_le_left (by positivity) l1
    exact le_of_mul_le_mul_left (by linarith) X0
  have m3 : p / 2 ≤ p' := by have := (abs_le.1 m2).1; nlinarith
  have hp' : 0 < p' := by linarith
  have eX : (E.L : ℝ) ^ (2 * (j + 1)) = E.L ^ 2 * X := by rw [hX]; ring
  have e' : (E.L : ℝ) ^ 2 / 2 * e ≤ p' * (E.L : ℝ) ^ (2 * (j + 1)) := by
    rw [eX, he]
    have : 0 ≤ (E.L : ℝ) ^ 2 * X := by positivity
    nlinarith
  refine ⟨m2, ?_⟩
  have rr := flC_dreal (v := v) (k := k) hγ H.bg.dom.real hKr h.r h.rk
  refine ⟨flC_dconst H.S H.bg.adm H.sy cb h.c h.dk h.sk, rr.1, fun x => flC_done H.S H.bg.adm h.dk x, aK, rr.2, flC_dsym H.S H.bg.adm H.sy cb h.c H.bdDb h.dk h.sk,
    hp', rfl, fun x S s1 s2 => ?_, flC_ofR ?_ nK'⟩
  · have r2 := LV x S s1
    rw [Pi.sub_apply, Pi.sub_apply, (flC_EVeq H.S v x).1 S s1 s2] at r2
    have r1 := h.rest x S s1 s2
    have r3 : st_w E.L j (E.ℓ j) S * ‖D.1 x S‖ ≤ 6 * C * lam * g * e := by
      have : D.1 x S = (D.1 x S - v x S) + v x S := by ring
      rw [this]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (flC_wn E j S)).trans ?_
      rw [mul_add]; refine (add_le_add r2 r1).trans (le_of_eq ?_); ring
    refine (mul_le_mul_of_nonneg_right ((flC_wup H.S S s1).2 s2) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    have t3 : g / 2 * ((E.L : ℝ) ^ 2 / 2 * e) ≤ gp * (p' * (E.L : ℝ) ^ (2 * (j + 1))) := by gcongr
    have ge : 0 ≤ C * lam * g * e := by positivity
    calc _ ≤ (E.L : ℝ) * (6 * C * lam * g * e) := by gcongr
      _ ≤ 3 * C * lam * (g / 2 * ((E.L : ℝ) ^ 2 / 2 * e)) := by have := mul_le_mul_of_nonneg_right LL ge; linarith
      _ ≤ 3 * C * lam * (gp * (p' * (E.L : ℝ) ^ (2 * (j + 1)))) := by gcongr
      _ = _ := by ring
  · have t3 : (g / 2) ^ 2 * ((E.L : ℝ) ^ 2 / 2 * e) ≤ gp ^ 2 * (p' * (E.L : ℝ) ^ (2 * (j + 1))) := by gcongr
    have ge : 0 ≤ C * lam * g ^ 2 * e := by positivity
    calc _ ≤ 2 * C * lam * ((g / 2) ^ 2 * ((E.L : ℝ) ^ 2 / 2 * e)) := by have := mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ (E.L : ℝ) ^ 2 by nlinarith) ge; linarith
      _ ≤ 2 * C * lam * (gp ^ 2 * (p' * (E.L : ℝ) ^ (2 * (j + 1)))) := by gcongr
      _ = _ := by ring
end Rg
