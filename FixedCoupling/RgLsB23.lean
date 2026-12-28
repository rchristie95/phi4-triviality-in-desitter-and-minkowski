import FixedCoupling.RgLsB21
import FixedCoupling.RgLsB22
/-!
Package S4b (second half), part 23: assembly. `lsB_StepThm` is `sh_LastThm` with `sh_LastStep'` as the only conclusion; `lsB_main : lsB_StepThm → sh_LastThm`.
-/
open Finset MeasureTheory
open scoped NNReal
namespace Rg

/-- **What remains of `sh_LastThm`**: the same frame, the conclusion is `sh_LastStep'` alone. -/
def lsB_StepThm : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => 4 ≤ q.P →
  ∃ δs : ℝ, 0 < δs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δs → ∀ Cb Cω B' B C k M : ℝ, 1 ≤ Cb → 1 ≤ Cω → 1 ≤ B' → 1 ≤ B → 0 < C → 0 < k → k < 1 / 2 → 1 ≤ M →
  ∃ C' gs : ℝ, 0 < C' ∧ 0 < gs ∧ ∀ (N J m : ℕ) (σ aD a : ℝ), 1 ≤ J → J + m + 2 ≤ N →
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  let E' : fl_Par := ⟨Nc, L, N, N - 2, inferInstance, q, Cp, σ, aD, a⟩
  E'.Ok → Cb⁻¹ ≤ a * (L : ℝ) ^ (2 * N) → a * (L : ℝ) ^ (2 * N) ≤ Cb →
  ∀ (s g G p : ℝ) (t ω : E.Site → ℝ) (Vb0 Vb V : E.Pot) (Kb K : E.Act J), g ≤ gs → fl_Lump E s Cω t ω → s * (L : ℝ) ^ (J + m) ≤ 1 →
    g ^ (-k) ≤ (L : ℝ) ^ (2 * m) → (L : ℝ) ^ (2 * m) ≤ (L : ℝ) ^ 2 * g ^ (-k) →
    sh_Out E s C B B' δ g G p t ω Vb0 Vb V Kb K →
    ∃ QW Q3 EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ, sh_LastStep' E m C' M g (fl_V0 Vb0 t) V K QW Q3 EY

lemma lsB_small {k M g L : ℝ} {J m : ℕ} (L1 : 1 ≤ L) (g0 : 0 < g) (hg : g ≤ Real.exp (-1)) (k0 : 0 < k) (k1 : k < 1/2) (M1 : 1 ≤ M)
    (h : L ^ (2 * m) ≤ L ^ 2 * g ^ (-k)) : g ≤ 1 ∧ 1 ≤ sh_u M g ∧ 1 + Real.log (L ^ (J + m) / L ^ J) ≤ (2 + Real.log L) * sh_u M g ^ 2 ∧
      g * L ^ (4 * m) ≤ L ^ 4 := by
  have L0 : 0 < L := by linarith
  have g1 : g ≤ 1 := hg.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hl : 1 ≤ Real.log g⁻¹ := by rw [Real.log_inv]; have := (Real.log_le_iff_le_exp g0).2 hg; linarith
  have hM : Real.log g⁻¹ ≤ M * Real.log g⁻¹ := le_mul_of_one_le_left (by linarith) M1
  have hu2 : sh_u M g ^ 2 = M * Real.log g⁻¹ := Real.sq_sqrt (by linarith)
  have hu : 1 ≤ sh_u M g := Real.one_le_sqrt.2 (by linarith)
  have lL : 0 ≤ Real.log L := Real.log_nonneg L1
  refine ⟨g1, hu, ?_, ?_⟩
  · have e : L ^ (J + m) / L ^ J = L ^ m := by rw [pow_add]; field_simp
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_rpow g0] at h1
    rw [e, Real.log_pow, hu2]
    rw [Real.log_inv] at hl hM ⊢
    push_cast at h1
    have h2 : k * -Real.log g ≤ 1 / 2 * -Real.log g := mul_le_mul_of_nonneg_right k1.le (by linarith)
    have h3 : Real.log L * 1 ≤ Real.log L * (M * -Real.log g) := mul_le_mul_of_nonneg_left (by linarith) lL
    nlinarith
  · have h1 : (g ^ (-k)) ^ 2 ≤ g⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul g0.le, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge g0 g1 (by push_cast; linarith)
    have h2 : L ^ (4 * m) = (L ^ (2 * m)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    rw [h2]
    calc _ ≤ g * (L ^ 2 * g ^ (-k)) ^ 2 := by gcongr
      _ = g * L ^ 4 * (g ^ (-k)) ^ 2 := by ring
      _ ≤ g * L ^ 4 * g⁻¹ := by gcongr
      _ = _ := by field_simp

lemma lsB_G {G g C : ℝ} (g0 : 0 < g) (g1 : g ≤ 1) (C0 : 0 ≤ C) (h : |G - g| ≤ C * g ^ 2 * (1 + |Real.log g|)) : |G| ≤ (1 + 2 * C) * g := by
  have h1 : g * |Real.log g| ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 g0)
    rw [Real.log_inv] at this
    rw [abs_of_nonpos (Real.log_nonpos g0.le g1)]
    calc g * -Real.log g ≤ g * g⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ g0.ne'
  have h2 : C * g ^ 2 * (1 + |Real.log g|) ≤ 2 * C * g := by
    calc _ = C * g * (g + g * |Real.log g|) := by ring
      _ ≤ C * g * (1 + 1) := by gcongr
      _ = _ := by ring
  have h3 := abs_add_le (G - g) g
  rw [sub_add_cancel, abs_of_pos g0] at h3
  linarith

variable {E : fl_Par} {m : ℕ}
lemma lsB_slow {s Cω : ℝ} {t ω : E.Site → ℝ} (H : fl_Lump E s Cω t ω) (h : s * (E.L : ℝ) ^ (E.J + m) ≤ 1) (hC : 1 ≤ Cω) (x y : E.Site)
    (hxy : (cov_len (y - x) : ℝ) ≤ 5 * sh_S E m) : ω x ≤ Cω * 6 ^ 4 * ω y ∧ ω y ≤ Cω * 6 ^ 4 * ω x := by
  have a : ∀ x y : E.Site, (cov_len (y - x) : ℝ) ≤ 5 * sh_S E m → ω y ≤ Cω * 6 ^ 4 * ω x := fun x y hxy => by
    refine (H.slow x y).trans ?_
    have h0 := (H.ω0 x).le
    have hs := H.s0
    have h1 : 1 + s * cov_len (y - x) ≤ 6 := by
      have : s * cov_len (y - x) ≤ s * (5 * sh_S E m) := by gcongr
      have e : s * (5 * sh_S E m) = 5 * (s * (E.L : ℝ) ^ (E.J + m)) := by unfold sh_S; ring
      linarith
    gcongr
  refine ⟨a y x ?_, a x y hxy⟩
  rw [cov_len_ok.symm x y]; exact hxy

/-- One system. All constants are explicit; `Kc`, `AQ` are the expressions of parts 21. -/
theorem lsB_sys {s C B B' δ g G p k M C1 A0 Cg AJ A2 Cω : ℝ} {t ω : E.Site → ℝ} {Vb0 Vb V : E.Pot} {Kb K : E.Act E.J}
    (hM : 3 ≤ E.L ^ E.N) (hN : E.J + m ≤ E.N) (hP : 2 ≤ E.q.P) (hl : 1 ≤ E.q.l₀) (hΓ : (sh_Γ E m).PosSemidef) (hsy : ∀ x y, sh_Γ E m y x = sh_Γ E m x y)
    {γ : ℝ} (hγ : ∀ x, sh_Γ E m x x = γ) (hγb : |γ| ≤ A0 / (E.L : ℝ) ^ (2 * E.J)) (hc1 : |sh_c1 E m| ≤ A0 / sh_S E m ^ 2) (A00 : 0 ≤ A0)
    (Cg1 : 1 ≤ Cg) (Gd : lsB_Gd (sh_Γ E m) (sh_S E m) Cg 5 (lsB_lam (sh_u M g) (sh_S E m) ((E.L : ℝ) ^ E.J)))
    (hJ : lsB_FJ E.q.P E.L AJ) (AJ0 : 0 < AJ) (h2 : lsB_F2 E.q.P A2) (A20 : 0 < A2)
    (hg : g ≤ Real.exp (-1)) (k0 : 0 < k) (k1 : k < 1/2) (M1 : 1 ≤ M) (hq : (E.L : ℝ) ^ (2 * m) ≤ (E.L : ℝ) ^ 2 * g ^ (-k))
    (C0 : 0 ≤ C) (B0 : 0 ≤ B') (hCω : 1 ≤ Cω) (HL : fl_Lump E s Cω t ω) (hs : s * (E.L : ℝ) ^ (E.J + m) ≤ 1) (O : sh_Out E s C B B' δ g G p t ω Vb0 Vb V Kb K)
    (C10 : 0 < C1) {V₀ : E.Pot} {QW Q3 EY} (H : sh_LastStep' E m C1 M g V₀ V K QW Q3 EY) {Ce Kc AQ C' : ℝ} (hCe : Ce = 2 * C + A0 + 12 * C * A0)
    (hKc : Kc = 1 + 2 * Ce + 3 * (1 + 2 * C) * Ce + (1 + 2 * C) + Ce * B')
    (hAQ : AQ = (4 + 6 * Fintype.card (sY_Idx 4 × Fin 4) + 4 * Fintype.card (sY_Idx 4 × Fin 4) ^ 2) *
      (5000 * Real.exp (|(5:ℝ)| / 100) * (96 * (9 * (E.L : ℝ) ^ 4 * (Kc * (Cω * 6 ^ 4)) ^ 2) * Cg ^ 3)))
    (hC' : C' = 1 + C1 + Ce + AQ + C1 * (E.L : ℝ) ^ 4 * AJ + C1 * (E.L : ℝ) ^ 4 * AJ + A2 * C1) :
    sh_LastOut E m s C' 6 M g G p t ω V₀ V K := by
  have L1 : (1 : ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have L0 : (0 : ℝ) < E.L := by linarith
  have L4 : 1 ≤ (E.L : ℝ) ^ 4 := one_le_pow₀ L1
  have g0 := O.g0
  have p0 := O.p0
  obtain ⟨g1, hu, -, hC3⟩ := lsB_small (J := E.J) L1 g0 hg k0 k1 M1 hq
  have Ce0 : 0 ≤ Ce := by rw [hCe]; positivity
  have Kc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have AQ0 : 0 ≤ AQ := by rw [hAQ]; positivity
  have x1 : 0 ≤ C1 * (E.L : ℝ) ^ 4 * AJ := by positivity
  have x2 : 0 ≤ A2 * C1 := by positivity
  have ω0 : ∀ x, 0 ≤ ω x := fun x => (HL.ω0 x).le
  have hs0 := HL.s0.le
  refine ⟨⟨QW, Q3, EY, lsB_LS_mono H (by linarith) g0.le, ?_⟩, lsB_coef O C0 hM hl ω0 hs0 hΓ hγ hγb hc1 (by linarith)⟩
  obtain ⟨ϖ, zb, Co⟩ := lsB_coef O C0 hM hl ω0 hs0 hΓ hγ hγb hc1 (le_of_eq hCe.symm)
  have r1 : 1 ≤ (E.L : ℝ) ^ E.J := one_le_pow₀ L1
  have r0 : 0 < (E.L : ℝ) ^ E.J := by linarith
  have hrS : (E.L : ℝ) ^ E.J ≤ sh_S E m := pow_le_pow_right₀ L1 (Nat.le_add_right _ _)
  have w0 : ∀ x, 0 ≤ p * ω x := fun x => mul_nonneg p0.le (ω0 x)
  have hcf := lsB_cf Co Ce0 g0 g1 (lsB_G g0 g1 C0 O.G_g) B0 p0 ω0 HL.le O.size HL.stop r1
  rw [← hKc] at hcf
  have hQ : g ^ 2 * sh_S E m ^ 2 ≤ (E.L : ℝ) ^ 4 * ((E.L : ℝ) ^ E.J) ^ 2 := by
    have e : sh_S E m ^ 2 = ((E.L : ℝ) ^ E.J) ^ 2 * (E.L : ℝ) ^ (2 * m) := by unfold sh_S; rw [pow_add]; ring
    have h1 : (E.L : ℝ) ^ (2 * m) ≤ (E.L : ℝ) ^ (4 * m) := pow_le_pow_right₀ L1 (by omega)
    have h2 : g ^ 2 ≤ g := by rw [pow_two]; exact mul_le_of_le_one_left g0.le g1
    rw [e]
    calc _ ≤ g * (((E.L : ℝ) ^ E.J) ^ 2 * (E.L : ℝ) ^ (4 * m)) := by gcongr
      _ = g * (E.L : ℝ) ^ (4 * m) * ((E.L : ℝ) ^ E.J) ^ 2 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨kQ, h1⟩ := lsB_Q2 hM hP hΓ hsy O.sys.dom.real hu Cg1 Gd g0 g1 L4 hQ Kc0 (one_le_mul_of_one_le_of_one_le hCω (by norm_num)) p0 ω0 (lsB_slow HL hs hCω) hcf
  rw [← hAQ] at h1
  have u0 : 0 < sh_u M g := by linarith
  have ω00 : ∀ x, 0 ≤ sh_u M g ^ 6 * lsB_DD g (sh_S E m) ((E.L : ℝ) ^ E.J) (p * ω x) := fun x => mul_nonneg (by positivity) (lsB_DD_nn g0 r1 hrS (w0 x))
  obtain ⟨⟨kW, hW⟩, k3, h3⟩ := lsB_poly H C10.le g0 hu hN hJ L4 hC3 (OM := fun x => sh_u M g ^ 6 * lsB_DD g (sh_S E m) ((E.L : ℝ) ^ E.J) (p * ω x))
    fun x => mul_le_mul_of_nonneg_left (lsB_DD_ge g0 r1 hrS (w0 x)).1 (by positivity)
  obtain ⟨J3a, J3b⟩ := lsB_EYb H C10.le g0 hu hN h2 (C' := C') (by linarith)
  refine ⟨_, _, lsB_J (A := C') (by linarith) le_rfl u0 ω00 (fun x => le_of_eq ?_) (((h1.add hW).add h3).mono (by linarith) ω00) J3a J3b⟩
  rw [lsB_DD, ← pow_mul, mul_comm E.J 2]
end Rg
