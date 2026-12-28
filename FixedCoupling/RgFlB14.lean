import FixedCoupling.RgFlB13
import FixedCoupling.RgFlB3
/-!
# Package F5c in the form `fl_Pre2`, and the lump with the constant term `P⁻² ℒ^{8/3}`

* `flB_WS`: `‖W_V(b)‖_ℓ ≤ C ‖V‖_ℓ² (1+ξ_b)⁶` for EVERY potential, no domain;
* `flB_F5c`: `flB_Typ` for every pair `(V, K)` with the bounds of the coefficients and of the norm of `K`, at `1 ≤ j`;
* `flB_VB_of`: the bounds of the coefficients from the domain `𝒟_B` and `|4V(four) - G| ≤ C₁ g²`;
* `flB_lump_log`: package F8 with the corrected majorant.
-/
open Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- The coefficients in the norm at `ℓ`. -/
theorem flB_VB_nV {L N : ℕ} [NeZero L] {q : st_Prm} {j : ℕ} {g G C₁ : ℝ} {V : st_Pot L N} (hC : 1 ≤ C₁) (hg : 0 < g) (hgs : C₁ * g ≤ 1) (hG0 : 0 ≤ G) (hG : G ≤ 4 * g)
    (H : flB_VB q j g G C₁ V) : st_nV j (mom_l q.l₀ L j) V ≤ (C₁ + 5 * (q.l₀ : ℝ) ^ 4) * g := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  refine stD_nV_le (mom_l q.l₀ L j).2 (by positivity) fun x S => ?_
  by_cases h : S = four
  · subst h
    have h1 := norm_add_le (4 * V x four - (G : ℂ)) (G : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hG0] at h1
    have h2 := H.g4 x
    have h3 : C₁ * g ^ 2 ≤ 1 * g := by nlinarith
    have h4 : ‖4 * V x four‖ ≤ 5 * g := by linarith
    calc st_w L j (mom_l q.l₀ L j) four * ‖V x four‖ = (q.l₀ : ℝ) ^ 4 * ‖4 * V x four‖ := by
          rw [norm_mul]; simp only [st_w, st_fac, sY_deg, sY_dif]; rw [flB_l_eq]; norm_num; field_simp; ring
      _ ≤ (q.l₀ : ℝ) ^ 4 * (5 * g) := by gcongr
      _ ≤ _ := by have : 0 ≤ C₁ * g := by positivity
                  linarith
  · refine (H.rest x S h).trans ?_
    have : 0 ≤ 5 * (q.l₀ : ℝ) ^ 4 * g := by positivity
    linarith

theorem flB_WS : ∀ P : ℕ, 3 ≤ P → ∀ Nc : ℕ, 2 * P + 15 ≤ 2 * Nc → ∀ k₀ : ℝ, 0 < k₀ → k₀ ≤ 1 → ∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
    ∃ Ls : ℕ, ∀ (L : ℕ) [NeZero L], Ls ≤ L → ∀ l₀ : ℝ≥0, (L : ℝ) ^ (2 * P + 9) ≤ l₀ → ∃ C ρs : ℝ, 1 ≤ C ∧ 0 < ρs ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρs → ∃ gs : ℝ, 0 < gs ∧
    ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale P L N j j σ aD a T 1 → ∀ g : ℝ, 0 < g → g ≤ gs → ∀ (V : st_Pot L N) (b : st_Blk L N j),
      ContDiff ℝ ∞ (st_WB (st_wj Nc L N j σ aD a) V b) ∧ ∀ φ, norm_T (st_Ph ⟨P, l₀, k₀, κ, ρ⟩ N j (mom_l l₀ L j)) (st_WB (st_wj Nc L N j σ aD a) V b) φ ≤
        ENNReal.ofReal (C * st_nV j (mom_l l₀ L j) V ^ 2 * (1 + flB_ξ ⟨P, l₀, k₀, κ, ρ⟩ b φ) ^ 6) := by
  have h2e : Spec2e := st_2e st_1a st_1b st_1c st_1d
  have h2f : Spec2f := st_2f st_1a st_1c st_1e (st_2d st_1a st_1b st_1c st_1d st_1e st_1f st_1h (st_2c st_1a st_1b st_1d st_1j)
    (st_2i st_1a st_1b st_1e st_1j st_3j) st_3f st_3j) h2e
  have h6f : Spec6f := st_6f st_1a st_2a h2e st_5d
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, A⟩ := h2f P Nc k₀
  refine ⟨κa, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, A⟩ := A κ hκ'
  refine ⟨La, fun L _ hL l₀ hl₀ => ?_⟩
  obtain ⟨C, hC, ρa, a2, A⟩ := A L hL l₀ 1 1
  refine ⟨C, min ρa (1 / 2), hC, lt_min a2 (by norm_num), fun ρ hρ hρ' => ?_⟩
  obtain ⟨ea, a3, A⟩ := A ρ (hρ'.trans (min_le_left _ _))
  have e0 : 0 < min ea 1 := lt_min a3 one_pos
  obtain ⟨ga, a4, A⟩ := A (min ea 1) (min_le_left _ _) 1 1
  refine ⟨min ga 1, lt_min a4 one_pos, ?_⟩
  intro N j σ aD a T hsc g hg hgs V b
  let E : st_Env := ⟨Nc, L, N, j, inferInstance, ⟨P, l₀, k₀, κ, ρ⟩, 1, 1, min ea 1, 1, 1, g, g, σ, aD, a, T⟩
  have hOk : E.Ok := ⟨hP, hNc, hk, hk1, hκ, hsc, hl₀, le_rfl, le_rfl, hρ, lt_of_le_of_lt (hρ'.trans (min_le_right _ _)) (by norm_num), e0,
    min_le_right _ _, one_pos, le_rfl, hg, hgs.trans (min_le_right _ _), by show g / 2 ≤ g; linarith, by show g ≤ 2 * g; linarith⟩
  have A := A E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans (min_le_left _ _)⟩
  refine ⟨stG_WB_smooth h6f hOk V b, fun φ => ((A false V V φ).1 b).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [stB_ra_false hOk]
  have h1 : E.ph false (st_nb 15 b) φ ≤ flB_ξ E.q b φ := sob_PhiY_mono _ _ _ (stD_nb_mono b (by norm_num)) φ
  have h2 : 0 ≤ E.ph false (st_nb 15 b) φ := apply_nonneg _ _
  have h3 : 0 ≤ E.nv false V := stD_nV_nonneg _ _ _
  calc C * 1 * E.nv false V * E.nv false V * (1 + E.ph false (st_nb 15 b) φ) ^ 6 ≤ C * 1 * E.nv false V * E.nv false V * (1 + flB_ξ E.q b φ) ^ 6 := by gcongr
    _ = C * E.nv false V ^ 2 * (1 + flB_ξ E.q b φ) ^ 6 := by ring

/-- **Package F5c.** The step (`fl_StepOK`) is not used. -/
theorem flB_F5c : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ C₁ : ℝ, 1 ≤ C₁ → ∃ gs C : ℝ, 0 < gs ∧ 1 ≤ C ∧ ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale q.P L N j j σ aD a T 1 →
    1 ≤ j → ∀ g G δ : ℝ, 0 < g → g ≤ gs → g / 4 ≤ G → G ≤ 4 * g → 0 < δ → δ ≤ 1 → 6 * δ ^ 2 * q.k₀ ^ 2 ≤ q.κ → ∀ (V : st_Pot L N) (K : st_Act L N j),
    flB_VB q j g G C₁ V → st_Adm K → st_nK q 1 g K ≤ ENNReal.ofReal (C₁ * g ^ 3) → flB_Typ q g G δ C (st_wj Nc L N j σ aD a) V K := by
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, A⟩ := flB_WS P hP Nc hNc k₀ hk hk1
  refine ⟨κa, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, A⟩ := A κ hκ hκ'
  refine ⟨La, fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  obtain ⟨CW, ρa, hCW, a2, A⟩ := A L hL l₀ hl₀
  refine ⟨ρa, a2, fun ρ hρ hρ' => ⟨1, one_pos, fun CL CR Cc _ _ _ Mc _ C₁ hC₁ => ?_⟩⟩
  obtain ⟨ga, a4, A⟩ := A ρ hρ hρ'
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have l1 : 1 ≤ l₀ := by exact_mod_cast (one_le_pow₀ L1).trans hl₀
  set C₂ := max C₁ (CW * (C₁ + 5 * (l₀ : ℝ) ^ 4) ^ 2) with hC₂
  have c12 : C₁ ≤ C₂ := le_max_left _ _
  obtain ⟨C, gb, c1, g0, g1, H⟩ := flB_typ ⟨P, l₀, k₀, κ, ρ⟩ (by show 2 ≤ P; omega) l1 hk hρ (hC₁.trans c12)
  refine ⟨min (min ga gb) (1 / C₁), C, by positivity, c1, ?_⟩
  intro N j σ aD a T hsc hj g G δ hg hgs hG hG' hδ hδ1 hκδ V K hV hK hKn
  have gc : C₁ * g ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (hgs.trans (min_le_right _ _)); linarith
  have hsc' := hsc
  have hV' : flB_VB (L := L) (N := N) ⟨P, l₀, k₀, κ, ρ⟩ j g G C₂ V := ⟨fun x => (hV.g4 x).trans (by gcongr), fun x S h => (hV.rest x S h).trans (by gcongr)⟩
  refine H L N j (by have := hsc'.hL; omega) hj hsc'.hj _ V K g G δ hg (hgs.trans ((min_le_left _ _).trans (min_le_right _ _))) hG hG' hδ hδ1 hκδ hV' hK
    (hKn.trans (ENNReal.ofReal_le_ofReal (by gcongr))) fun b => ?_
  obtain ⟨s, B⟩ := A N j σ aD a T hsc g hg (hgs.trans ((min_le_left _ _).trans (min_le_left _ _))) V b
  refine ⟨s, fun φ => (B φ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have ξ0 : 0 ≤ flB_ξ (L := L) (N := N) ⟨P, l₀, k₀, κ, ρ⟩ b φ := apply_nonneg _ _
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have n0 := stD_nV_nonneg j (mom_l l₀ L j : ℝ) V
  calc CW * st_nV j (mom_l l₀ L j) V ^ 2 ≤ CW * ((C₁ + 5 * (l₀ : ℝ) ^ 4) * g) ^ 2 := by
        gcongr; exact flB_VB_nV (q := ⟨P, l₀, k₀, κ, ρ⟩) hC₁ hg gc (by linarith) hG' hV
    _ = CW * (C₁ + 5 * (l₀ : ℝ) ^ 4) ^ 2 * g ^ 2 := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- From the domain. -/
theorem flB_VB_of {L N : ℕ} [NeZero L] {q : st_Prm} {j : ℕ} {g B Cp : ℝ} (hg : 0 < g) (hB : 1 ≤ B) (hCp : 1 ≤ Cp) (hl : 1 ≤ q.l₀) {V : st_Pot L N} (H : st_DB j g B Cp V)
    {G C₀ : ℝ} (hC₀ : 0 ≤ C₀) (h4 : ∀ x, ‖4 * V x four - (G : ℂ)‖ ≤ C₀ * g ^ 2) : flB_VB q j g G (C₀ + B * Cp * (q.l₀ : ℝ) ^ 2) V := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hl' : (0 : ℝ) < q.l₀ := by positivity
  have hp : 0 ≤ B * Cp * (q.l₀ : ℝ) ^ 2 := by positivity
  have hBC : Cp ≤ B * Cp := le_mul_of_one_le_left (by linarith) hB
  refine ⟨fun x => (h4 x).trans (by gcongr; linarith), fun x S h => ?_⟩
  suffices st_w L j (mom_l q.l₀ L j) S * ‖V x S‖ ≤ B * Cp * (q.l₀ : ℝ) ^ 2 * g from this.trans (by gcongr; linarith)
  by_cases h1 : S = one
  · subst h1; rw [H.u, norm_zero, mul_zero]; positivity
  have e : (L : ℝ) ^ (2 * j) = ((L : ℝ) ^ j) ^ 2 := by ring
  have e4 : (L : ℝ) ^ (4 * j) = ((L : ℝ) ^ j) ^ 4 := by ring
  by_cases h2 : S = two
  · subst h2
    have k := H.ν x
    rw [norm_mul, Complex.norm_ofNat, e] at k
    calc st_w L j (mom_l q.l₀ L j) two * ‖V x two‖ = ((L : ℝ) ^ j) ^ 2 * (q.l₀ : ℝ) ^ 2 * (2 * ‖V x two‖) := by
          simp only [st_w, st_fac, sY_deg, sY_dif]; rw [flB_l_eq, e4]; field_simp
      _ ≤ ((L : ℝ) ^ j) ^ 2 * (q.l₀ : ℝ) ^ 2 * (B * Cp * g / ((L : ℝ) ^ j) ^ 2) := by gcongr
      _ = _ := by field_simp
  · have k := H.grad x S h1 h2 h
    have f : st_fac S = 1 := by cases S <;> simp_all [st_fac]
    have p : sY_deg S = 2 := by cases S <;> simp_all [sY_deg]
    rw [e, zpow_natCast] at k
    calc st_w L j (mom_l q.l₀ L j) S * ‖V x S‖ ≤ st_w L j (mom_l q.l₀ L j) S * (Cp * g * ((L : ℝ) ^ j) ^ sY_dif S / ((L : ℝ) ^ j) ^ 2) :=
          mul_le_mul_of_nonneg_left k (stD_w_nonneg L j (mom_l q.l₀ L j).2 S)
      _ = Cp * (q.l₀ : ℝ) ^ 2 * g := by rw [st_w, f, p, flB_l_eq, e4]; field_simp
      _ ≤ _ := by gcongr

/-- **Package F8 with the majorant `C s² z (τΩ² + ρ⁻² min(1, r/ρ)⁴ + P⁻² ℒ^{8/3})`**, `ℒ = log(1/a)` at least 1, for a difference of the critical masses up to
`C P⁻² ℒ^{8/3}`, any sign. `D` are the data without the constant. -/
theorem flB_lump_log (E : fl_Par) {s z τ ρ P ℒ C CP q d₀ : ℝ} {U m : E.Site → ℝ} (hs : 0 < s) (hz : 0 < z) (hτ : 0 ≤ τ) (hρ : 1 ≤ ρ) (hℒ : 1 ≤ ℒ)
    (hP : ℒ ^ (4 / 3 : ℝ) ≤ P) (hC : 1 ≤ C) (hPρ : P ≤ CP * ρ ^ 3 * ℒ ^ (4 / 3 : ℝ)) (hJ : s * (E.L : ℝ) ^ E.J ≤ 1) (D : flB_Data s ρ P C q 0 U m)
    (hd : |d₀| ≤ C * ((P ^ 2)⁻¹ * ℒ ^ (8 / 3 : ℝ))) :
    fl_Lump E s (21 + C + 16 * CP ^ 2) (flB_t s z τ q d₀ U m)
      (fun x => C * (s ^ 2 * z) * (τ * flB_Om (flB_r s x) + (ρ ^ 2)⁻¹ * min 1 (flB_r s x / ρ) ^ 4 + (P ^ 2)⁻¹ * ℒ ^ (8 / 3 : ℝ))) := by
  have y0 : 0 < ℒ ^ (4 / 3 : ℝ) := by positivity
  have P0 : 0 < P := y0.trans_le hP
  have e : ((P / ℒ ^ (4 / 3 : ℝ)) ^ 2)⁻¹ = (P ^ 2)⁻¹ * ℒ ^ (8 / 3 : ℝ) := by
    have : ℒ ^ (8 / 3 : ℝ) = (ℒ ^ (4 / 3 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [this, div_pow, inv_div, div_eq_inv_mul]
  have := flB_lump E (P := P / ℒ ^ (4 / 3 : ℝ)) (d₀ := d₀) (CP := CP) hs hz hτ hρ ((one_le_div y0).2 hP) hC ((div_le_iff₀ y0).2 hPρ) hJ
    ⟨D.q0, D.q1, D.U0, D.U1, D.Ul, D.m0, D.m1, D.mr, D.ml, by rw [e]; exact hd⟩
  unfold flB_w flB_om at this
  rw [e] at this
  exact this

/-- `P` of order `ρ ℒ³` with `ρ = ℒ^p`, `p ≥ 5/6`, is allowed. -/
theorem flB_side_log {p ℒ C : ℝ} (hp : 5 / 6 ≤ p) (hℒ : 1 ≤ ℒ) (hC : 0 ≤ C) : C * (ℒ ^ p * ℒ ^ 3) ≤ C * (ℒ ^ p) ^ 3 * ℒ ^ (4 / 3 : ℝ) := by
  have h0 : 0 < ℒ := by linarith
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le hℒ (by push_cast; linarith)
end Rg
