import FixedCoupling.RgFlC14
/-!
# Packages F3, F4, part 15: from the state to `fl_AtScale`; the choice of the constants
-/
open Finset MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

theorem flC_X.at {E : fl_Par} {i : ℕ} {c : flC_Cs} {s : ℝ} {t ω : E.Site → ℝ} {CR B C g p M₁ M₂ Cω : ℝ} {Vb : E.Pot} {Kb : E.Act i} {v : E.Pot} {k : E.Act i}
    {V : E.Pot} {K : E.Act i} (h : flC_X E i c s t ω CR B g p Vb Kb v k V K) (S : flC_S E i) (hv : flC_L E i M₁ M₂ g p v k) (hg : 0 < g)
    (hL : fl_Lump E s Cω t ω) (hlam : c.lam = (E.q.l₀ : ℝ) ^ 2) (hε : s * (E.L : ℝ) ^ i ≤ 1) (hMk : 0 < c.Mk) (hMq : 1 ≤ c.Mq) (hMr : 0 < c.Mr)
    (c1 : CR * (1 + B) ^ 3 ≤ C) (c2 : c.Mq ≤ C) (c3 : c.Mr ≤ C) (c4 : 8 ^ 4 * c.Mk ≤ C) :
    fl_AtScale E s C B g (p * (E.L : ℝ) ^ (2 * i)) p i t ω Vb Kb V K := by
  have L0 : (0 : ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have hp := hv.p0
  have s0 := hL.s0
  have l1 : 1 ≤ c.lam := by rw [hlam]; exact one_le_pow₀ S.l1
  have C0 : 0 < C := by linarith
  have key : ∀ X, Conn (st_G E.L E.N i) X → ∀ x ∈ st_sites X, st_nK E.q 1 g (flC_tK X (K - Kb)) ≤
      ENNReal.ofReal (C * g ^ 2 * (p * (E.L : ℝ) ^ (2 * i) * ω x) * (1 + X.card) ^ 4) := fun X hX x hx => by
    have hx' : (st_bk i x : E.Blk i) ∈ X := (mem_filter.1 hx).2
    have wx := hL.ω0 x
    refine flC_ofR ?_ (h.K1 x X (8 ^ 4 * (1 + X.card) ^ 4) (by positivity) fun y hy => ?_)
    · calc _ = 8 ^ 4 * c.Mk * (g ^ 2 * (p * (E.L : ℝ) ^ (2 * i) * ω x) * (1 + X.card) ^ 4) := by ring
        _ ≤ C * (g ^ 2 * (p * (E.L : ℝ) ^ (2 * i) * ω x) * (1 + X.card) ^ 4) := by gcongr
        _ = _ := by ring
    · have h1 : (cov_len (y - x) : ℝ) ≤ 8 * (X.card * (E.L : ℝ) ^ i) := by exact_mod_cast flC_conn (by have := S.hj; omega) hX hx' hy
      have h0 := flC_d0 s0 x y
      have h2 : flC_d s x y ≤ 8 * X.card := by
        unfold flC_d
        calc _ ≤ s * (8 * (X.card * (E.L : ℝ) ^ i)) := by gcongr
          _ = 8 * X.card * (s * (E.L : ℝ) ^ i) := by ring
          _ ≤ 8 * X.card * 1 := by gcongr
          _ = _ := mul_one _
      calc _ ≤ (8 * (1 + (X.card : ℝ))) ^ 4 := by gcongr; linarith
        _ = _ := by ring
  refine ⟨h.dom, h.aK, flC_ofR (by gcongr) h.nK, fun x => ?_, fun x S' h1 h2 => ?_, fun X hX x hx φ => ?_, fun X hX x hx φ => ?_⟩
  · have wx := hL.ω0 x
    have h1 := h.mR x two (by decide)
    rw [flC_w2, ← hlam] at h1
    have e : 2 * (V x two - Vb x two) - ((p * t x : ℝ) : ℂ) = 2 * (V - Vb - (t x : ℂ) • v) x two := by
      have := hv.tw x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; linear_combination (t x : ℂ) * this
    rw [e, norm_mul, Complex.norm_ofNat]
    set n := ‖(V - Vb - (t x : ℂ) • v) x two‖
    have Lp : 0 < (E.L : ℝ) ^ (2 * i) := by positivity
    have h2 : c.lam * (2 * n) * (E.L : ℝ) ^ (2 * i) ≤ (s * (E.L : ℝ) ^ i + c.Mq * (p * (E.L : ℝ) ^ (2 * i) * ω x)) * (p * ω x) * (E.L : ℝ) ^ (2 * i) := by linarith
    have h3 := le_of_mul_le_mul_right h2 Lp
    have h4 : 2 * n ≤ c.lam * (2 * n) := le_mul_of_one_le_left (by positivity) l1
    refine (h4.trans h3).trans ?_
    have h5 : s * (E.L : ℝ) ^ i ≤ C * (s * (E.L : ℝ) ^ i) := le_mul_of_one_le_left (by positivity) (hMq.trans c2)
    have h6 : c.Mq * (p * (E.L : ℝ) ^ (2 * i) * ω x) ≤ C * (p * (E.L : ℝ) ^ (2 * i) * ω x) := by gcongr
    have : 0 ≤ p * ω x := by positivity
    calc _ ≤ (C * (s * (E.L : ℝ) ^ i) + C * (p * (E.L : ℝ) ^ (2 * i) * ω x)) * (p * ω x) := by gcongr
      _ = _ := by ring
  · have wx := hL.ω0 x
    exact (h.mr x S' h1 h2).trans (by gcongr)
  · have wx := hL.ω0 x
    have := (stH_nK_ge S.Q.ρ0 hg (by positivity) (key X hX x hx) hX φ).1
    rw [flC_tK_in _ subset_rfl] at this
    exact flC_ofR (le_of_eq (by ring)) this
  · have wx := hL.ω0 x
    have := (stH_nK_ge S.Q.ρ0 hg (by positivity) (key X hX x hx) hX φ).2
    rw [flC_tK_in _ subset_rfl] at this
    refine flC_ofR (le_of_eq ?_) this
    have e : g ^ (-1 / 4 : ℝ) = g ^ (-(9 / 4) : ℝ) * g ^ 2 := by rw [← Real.rpow_natCast g 2, ← Real.rpow_add hg]; norm_num
    rw [e]; ring

/-- The coupling is small with its logarithm. -/
theorem flC_log {Cb g : ℝ} (hC : 1 ≤ Cb) (hg : 0 < g) (h : g * (36 * Cb ^ 2) ≤ 1) : Cb * g ^ 2 * (1 + |Real.log g|) ≤ g / 2 := by
  have g1 : g ≤ 1 := by nlinarith
  set r := Real.sqrt g with hr
  have r0 : 0 < r := Real.sqrt_pos.2 hg
  have r2 : r ^ 2 = g := Real.sq_sqrt hg.le
  have r1 : r ≤ 1 := Real.sqrt_le_one.2 g1
  have h1 := Real.abs_log_mul_self_lt r r0 r1
  have h2 : |Real.log g| * r ≤ 2 := by
    rw [abs_mul, abs_of_pos r0] at h1
    rw [← r2, Real.log_pow, abs_mul]; norm_num; linarith
  have h3 : 6 * Cb * r ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    calc _ = r ^ 2 * (36 * Cb ^ 2) := by ring
      _ ≤ _ := by rw [r2]; linarith
  have h4 : r * (1 + |Real.log g|) ≤ 3 := by linarith
  calc _ = Cb * r * (r * (1 + |Real.log g|)) * g := by rw [← r2]; ring
    _ ≤ Cb * r * 3 * g := by gcongr
    _ ≤ _ := by nlinarith

/-- **The constants**, in order; `g` last. -/
theorem flC_choose {lam Cω B' CB C C10 C20 C11 C02 L : ℝ} (l1 : 1 ≤ lam) (w1 : 1 ≤ Cω) (b1 : 1 ≤ B') (c1 : 1 ≤ C) (c10 : 0 ≤ C10) (c20 : 0 ≤ C20) (c11 : 0 ≤ C11)
    (c02 : 0 ≤ C02) (cB : 0 < CB) (hL : 4 * 25 ^ 9 ≤ L ^ 2) (hL' : 81 ≤ L) : ∃ c : flC_Cs, ∃ g0 : ℝ, 0 < g0 ∧ c.lam = lam ∧ c.Cω = Cω ∧ c.B' = B' ∧
      0 < c.Mk ∧ 0 < c.Mr ∧ 0 < c.Ml ∧ ∀ g, 0 < g → g ≤ g0 → flC_Cc c L CB C C10 C20 C11 C02 g ∧ c.Mr * c.B' * g ≤ 1 / 4 := by
  set A0 := 4 * lam * Cω with hA0
  have A00 : 0 < A0 := by positivity
  set A := 25 ^ 4 * A0 with hA
  have AA : 0 < A := by positivity
  set Mk := CB * A0 with hMk
  set Mr := CB * (A + A ^ 2 * B' + 1) with hMr
  set Mq := CB * (A ^ 2 + 1) + 1 with hMq
  set Ml := 2 * (1 + C20 * A0 ^ 2 + 2 * C11 * A0 * Mk + C02 * Mk ^ 2) with hMl
  have k0 : 0 < Mk := by positivity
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
  refine ⟨⟨lam, Cω, B', Mr, Mk, Mq, Ml⟩, 1 / Z, by positivity, rfl, rfl, rfl, k0, r0, m0, fun g hg hgZ => ?_⟩
  rw [le_div_iff₀ Z0] at hgZ
  have b : ∀ z, z ≤ Z → z * g ≤ 1 := fun z hz => (mul_le_mul_of_nonneg_right hz hg.le).trans (by linarith)
  have b5 := b z5 (by linarith)
  have b2 := b 2 (by linarith)
  have b7 := b z7 (by linarith)
  refine ⟨⟨l1, w1, b1, c1, c10, c20, c11, c02, cB, le_rfl, le_rfl, ?_, ?_, le_rfl, hL, hL', b z1 (by linarith), b z2 (by linarith), b z3 (by linarith), b z4 (by linarith), ?_,
    b z6 (by linarith), by linarith⟩, ?_⟩
  · show CB * (A ^ 2 + 1) ≤ Mq; linarith
  · show 1 ≤ Mq; have : 0 ≤ CB * (A ^ 2 + 1) := by positivity
    linarith
  · show A * g ≤ 1 / 2; rw [hz5] at b5; linarith
  · show Mr * B' * g ≤ 1 / 4; rw [hz7] at b7; linarith
end Rg
