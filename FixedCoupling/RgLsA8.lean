import FixedCoupling.RgFlB11
import FixedCoupling.RgFlB12
import FixedCoupling.RgFlDef
/-!
Package S4b (first half), part 8: **Lemma 5** of `laststep.md`, stability without a constant per block. `s_b = ∑_{x ∈ b} φ_x⁴`.
* `lsA_eV`: `‖e^{-V_b}‖_T ≤ exp(-g s_b/64 + C g (1 + D_b²))`;
* `lsA_sob1`: `ξ_b ≤ C₅ (Λ + D_b)` with the `L¹` average `Λ`, `Λ⁴ ≤ s_b` and `𝒱(b) ≥ c min(g Λ⁴, 1)`.
-/
open Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- `D_b`. -/
noncomputable def lsA_D {L N j : ℕ} [NeZero L] (q : st_Prm) (b : st_Blk L N j) (φ : st_Fld L N) : ℝ :=
  norm_PhiA (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b) (st_cht b) φ

/-- The Taylor norm at `ℓ_j`. -/
noncomputable def lsA_T {L N : ℕ} [NeZero L] (q : st_Prm) (j : ℕ) (F : st_Fn L N) (φ : st_Fld L N) : ℝ≥0∞ := norm_T (st_Ph q N j (mom_l q.l₀ L j)) F φ

lemma lsA_D0 {L N j : ℕ} [NeZero L] (q : st_Prm) (b : st_Blk L N j) (φ : st_Fld L N) : 0 ≤ lsA_D q b φ := apply_nonneg _ _

/-- The size of the field: `ξ ≤ C₅ (Λ + D)`, `Λ` the average of `|φ|/ℓ`. -/
theorem lsA_sob1 (P : ℕ) : ∃ C₅ : ℝ, 1 ≤ C₅ ∧ ∀ (L N j : ℕ) [NeZero L] (q : st_Prm), q.P = P → 1 ≤ q.l₀ → 34 ≤ L → 1 ≤ j → j + 1 < N → ∀ (b : st_Blk L N j) (φ : st_Fld L N),
    ∃ Λ : ℝ, 0 ≤ Λ ∧ Λ ^ 4 ≤ ∑ x ∈ st_bl b, φ x ^ 4 ∧ flB_ξ q b φ ≤ C₅ * (Λ + lsA_D q b φ) ∧
      ∀ g G δ : ℝ, 0 < g → g / 2 ≤ G → 0 < δ → δ ≤ 1 → δ ^ 4 / 8 * min (g * Λ ^ 4) 1 ≤ flB_Q G (flB_M0 δ g L j) b φ := by
  obtain ⟨C, hC, H⟩ := sob_lemma5 4 P 16
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro L N j _ q hP hl hL hj hN b φ
  have hR : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by exact_mod_cast (by omega : 0 < L)) j
  have hl0 : mom_l q.l₀ L j ≠ 0 := mom_l_ne (by positivity) (NeZero.ne L) j
  have hl1 : (1:ℝ) ≤ q.l₀ := by exact_mod_cast hl
  have hl' : (0:ℝ) < q.l₀ := by linarith
  have h2 : 2 ≤ L ^ j := (by omega : 2 ≤ L).trans (Nat.le_self_pow (by omega) L)
  have h3 : (2 * 16 + 2) * L ^ j ≤ L ^ N := by
    calc (2 * 16 + 2) * L ^ j ≤ L * L ^ j := by gcongr
      _ = L ^ (j + 1) := by ring
      _ ≤ L ^ N := Nat.pow_le_pow_right (by omega) hN.le
  have h := H (L ^ N) (L ^ j) h2 h3 (st_co b) (mom_l q.l₀ L j) hl0 1 le_rfl φ
  subst hP
  set Λ := sob_Lq (sob_bl (st_co b) (L ^ j)) (mom_l q.l₀ L j) 1 φ with hΛ
  have hcard : ((st_bl b).card : ℝ) = ((L:ℝ) ^ j) ^ 4 := by rw [stD_card (by omega)]; push_cast; rfl
  have hc0 : 0 < ((st_bl b).card : ℝ) := by rw [hcard]; positivity
  have ha : (mom_l q.l₀ L j : ℝ) = q.l₀ * ((L:ℝ) ^ j)⁻¹ := flB_l_eq
  have ha0 : (0:ℝ) < mom_l q.l₀ L j := by rw [ha]; positivity
  -- the average of `|φ|`
  set A := (∑ x ∈ st_bl b, |φ x|) / (st_bl b).card with hA
  have A0 : 0 ≤ A := by positivity
  have hΛA : Λ = A / mom_l q.l₀ L j := by
    rw [hΛ, sob_Lq, div_one, Real.rpow_one]
    change (∑ x ∈ st_bl b, |φ x / mom_l q.l₀ L j| ^ (1:ℝ)) / (st_bl b).card = _
    simp only [Real.rpow_one, abs_div, abs_of_pos ha0]
    rw [← sum_div, hA]; ring
  have L0 : 0 ≤ Λ := by rw [hΛA]; positivity
  -- Jensen
  have J : ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → f A * (st_bl b).card ≤ ∑ x ∈ st_bl b, f |φ x| := by
    intro f hf
    have := hf.map_sum_le (t := st_bl b) (w := fun _ => ((st_bl b).card : ℝ)⁻¹) (p := fun x => |φ x|) (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc0.ne']) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← mul_sum] at this
    rw [inv_mul_eq_div, inv_mul_eq_div, le_div_iff₀ hc0] at this
    exact this
  have hAΛ : A = q.l₀ * Λ * ((L:ℝ) ^ j)⁻¹ := by rw [hΛA, ha]; field_simp
  refine ⟨Λ, L0, ?_, h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg L0 (apply_nonneg _ _))), ?_⟩
  · have h4 := J (fun x => x ^ 4) (Even.convexOn_pow (by decide))
    simp only [flB_x4] at h4
    refine le_trans ?_ h4
    rw [hcard, hAΛ, mul_pow, mul_pow]
    have : (1:ℝ) ≤ (q.l₀ : ℝ) ^ 4 := one_le_pow₀ hl1
    calc Λ ^ 4 ≤ (q.l₀ : ℝ) ^ 4 * Λ ^ 4 := le_mul_of_one_le_left (by positivity) this
      _ = _ := by field_simp
  · intro g G δ hg hG hδ hδ1
    have hM : 0 < flB_M0 δ g L j := by unfold flB_M0; positivity
    have hM4 : flB_M0 δ g L j ^ 4 * ((L:ℝ) ^ j) ^ 4 = δ ^ 4 * g⁻¹ := by unfold flB_M0; rw [mul_pow, mul_pow, flB_g4 hg]; field_simp
    have h4 := J _ (conv_q_convex hM)
    simp only [conv_q_abs hM.le] at h4
    have hδ4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le hδ1
    have key : δ ^ 4 * min (g * Λ ^ 4) 1 ≤ g * (conv_q (flB_M0 δ g L j) A * (st_bl b).card) := by
      rw [hcard]
      rcases le_total A (flB_M0 δ g L j) with h5 | h5
      · rw [conv_q_mid (by rwa [abs_of_nonneg A0]), hAΛ, mul_pow, mul_pow]
        have : (1:ℝ) ≤ (q.l₀ : ℝ) ^ 4 := one_le_pow₀ hl1
        calc δ ^ 4 * min (g * Λ ^ 4) 1 ≤ 1 * (g * Λ ^ 4) := mul_le_mul hδ4 (min_le_left _ _) (by positivity) zero_le_one
          _ ≤ g * ((q.l₀ : ℝ) ^ 4 * Λ ^ 4) := by rw [one_mul]; gcongr; exact le_mul_of_one_le_left (by positivity) this
          _ = _ := by field_simp
      · have h6 : flB_M0 δ g L j ^ 4 ≤ conv_q (flB_M0 δ g L j) A := by
          rw [conv_q_out hM.le (by rwa [abs_of_nonneg A0]), abs_of_nonneg A0]
          set M := flB_M0 δ g L j
          have : M ^ 2 * (6 * A ^ 2 - 8 * M * A + 2 * M ^ 2) ≥ 0 := mul_nonneg (by positivity) (by nlinarith)
          nlinarith
        calc δ ^ 4 * min (g * Λ ^ 4) 1 ≤ δ ^ 4 * 1 := by gcongr; exact min_le_right _ _
          _ = g * (flB_M0 δ g L j ^ 4 * ((L:ℝ) ^ j) ^ 4) := by rw [hM4]; field_simp
          _ ≤ _ := by gcongr
    unfold flB_Q
    have h7 : 0 ≤ ∑ x ∈ st_bl b, conv_q (flB_M0 δ g L j) (φ x) := sum_nonneg fun x _ => conv_q_nonneg _ _
    calc δ ^ 4 / 8 * min (g * Λ ^ 4) 1 = 1 / 8 * (δ ^ 4 * min (g * Λ ^ 4) 1) := by ring
      _ ≤ 1 / 8 * (g * (conv_q (flB_M0 δ g L j) A * (st_bl b).card)) := by gcongr
      _ ≤ 1 / 8 * (g * ∑ x ∈ st_bl b, conv_q (flB_M0 δ g L j) (φ x)) := by gcongr
      _ = (g / 2) / 4 * ∑ x ∈ st_bl b, conv_q (flB_M0 δ g L j) (φ x) := by ring
      _ ≤ _ := by gcongr

/-- The coefficient bound of the gradient part. -/
lemma lsA_grad {L N j : ℕ} [NeZero L] {q : st_Prm} (hP : 2 ≤ q.P) (hl : 1 ≤ q.l₀) {g B Cp : ℝ} (hg : 0 < g) (hCp : 0 ≤ Cp) {V : st_Pot L N}
    (hV : st_DB j g B Cp V) (hj : j ≤ N) (b : st_Blk L N j) :
    ContDiff ℝ ∞ (stD_Gr V (st_bl b)) ∧ ∀ χ, lsA_T q j (stD_Gr V (st_bl b)) χ ≤ ENNReal.ofReal (24 * (Cp * g * q.l₀ ^ 2) * (1 + flB_ξ q b χ) ^ 2) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hN : NeZero (L ^ N) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  have hl' : (0:ℝ) < q.l₀ := by positivity
  refine stD_T_Gr (R := ((L ^ j : ℕ) : ℝ≥0)) (mom_l_ne (by positivity) (NeZero.ne L) j) (by exact_mod_cast pow_ne_zero j (NeZero.ne L)) hP (Y := st_nb 16 b) (s := st_bl b)
    (fun x hx => stD_near_nb hx (by norm_num)) (A := V) (n := ((L : ℝ) ^ j) ^ 4) (m := Cp * g * q.l₀ ^ 2) (by positivity) (by rw [stD_card hj]; push_cast; exact le_rfl)
    (by positivity) fun x _ S h1 h2 h4 => ?_
  have h := hV.grad x S h1 h2 h4
  rw [zpow_natCast, show (L:ℝ) ^ (2 * j) = ((L:ℝ) ^ j) ^ 2 by rw [← pow_mul, mul_comm]] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  rw [flB_l_eq]; push_cast; field_simp

/-- **Lemma 5 (i).** -/
theorem lsA_eV (P : ℕ) (hP2 : 2 ≤ P) (l₀ : ℝ≥0) (hl : 1 ≤ l₀) (B Cp : ℝ) (hB : 0 ≤ B) (hCp : 0 ≤ Cp) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (L N j : ℕ) [NeZero L] (q : st_Prm), q.P = P → q.l₀ = l₀ → 34 ≤ L → 1 ≤ j → j + 1 < N → ∀ (g : ℝ), 0 < g → g ≤ 1 → ∀ (V : st_Pot L N), st_DB j g B Cp V →
    ∀ (b : st_Blk L N j) (φ : st_Fld L N),
      lsA_T q j (fun ψ => Complex.exp (-st_Vb V b ψ)) φ ≤ ENNReal.ofReal (Real.exp (-(g / 64) * ∑ x ∈ st_bl b, φ x ^ 4 + C * g * (1 + lsA_D q b φ ^ 2))) := by
  obtain ⟨C₅, hC5, S⟩ := lsA_sob1 P
  have hl' : (1:ℝ) ≤ l₀ := by exact_mod_cast hl
  -- constants
  set a := 72 * (Cp * (l₀:ℝ) ^ 2) + 2 * (B * Cp * (l₀:ℝ) ^ 2) with ha
  have a0 : 0 ≤ a := by positivity
  refine ⟨5000 * (l₀:ℝ) ^ 4 + 3 * a * (1 + C₅ ^ 2) + 16 * (3 * a * C₅ ^ 2) ^ 2 + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro L N j _ q hP hlq hL hj hN g hg hg1 V hV b φ
  subst hlq
  have hLp : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hl0 : mom_l q.l₀ L j ≠ 0 := mom_l_ne (by positivity) (NeZero.ne L) j
  obtain ⟨Λ, L0, L4, Lξ, -⟩ := S L N j q hP hl hL hj hN b φ
  set ξ := flB_ξ q b φ with hξ
  have ξ0 : 0 ≤ ξ := apply_nonneg _ _
  have D0 := lsA_D0 q b φ
  set D := lsA_D q b φ with hD
  set s := ∑ x ∈ st_bl b, φ x ^ 4 with hs
  have gr := lsA_grad (q := q) (by omega) hl hg hCp hV (by omega) b
  set R := (L:ℝ) ^ j with hR
  have R0 : 0 < R := by positivity
  have hle : (mom_l q.l₀ L j : ℝ) = q.l₀ * R⁻¹ := flB_l_eq
  -- one site
  have hsite : ∀ x ∈ st_bl b, lat_Ex (st_Ph q N j (mom_l q.l₀ L j)) φ (lat_V 0 (4 * V x four) (2 * V x two) x 0)
      (-(g / 32) * φ x ^ 4 + (5000 * g * (q.l₀:ℝ) ^ 4 + B * Cp * g * (q.l₀:ℝ) ^ 2 * (2 * ξ ^ 2 + 1)) * (R ^ 4)⁻¹) := by
    intro x hx
    have him : (4 * V x four).im = 0 := by simp [hV.real x four]
    have e1 : ‖4 * V x four‖ = (4 * V x four).re := by
      have h1 : 4 * V x four = (((4 * V x four).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
      have h2 : 0 ≤ (4 * V x four).re := by linarith [hV.g_lo x]
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by simpa using h2), Complex.ofReal_re]
    have glo := hV.g_lo x
    have ghi := hV.g_hi x
    refine lat_Ex.mono (e := _) ⟨lat_V_smooth _ _ _ _ _, _, by positivity, lat_V_norm hl0 q.P _ _ _ x 0 φ,
      lat_V_exponent _ _ _ (by rw [e1]; linarith) x 0 φ⟩ ?_
    rw [add_zero, norm_zero, e1]
    have b1 : ‖2 * V x two‖ ≤ B * Cp * g / R ^ 2 := by
      have := hV.ν x; rwa [show (L:ℝ) ^ (2 * j) = R ^ 2 by rw [hR, ← pow_mul, mul_comm]] at this
    have b2 : φ x ^ 2 ≤ (q.l₀ * R⁻¹ * ξ) ^ 2 := by
      rw [← sq_abs, ← hle]; gcongr; exact flB_fld (by positivity) b φ hx
    have b3 : ‖2 * V x two‖ * (2 * φ x ^ 2 + (mom_l q.l₀ L j : ℝ) ^ 2) ≤ B * Cp * g / R ^ 2 * (2 * (q.l₀ * R⁻¹ * ξ) ^ 2 + (q.l₀ * R⁻¹) ^ 2) := by
      rw [hle]; gcongr
    have b4 : B * Cp * g / R ^ 2 * (2 * (q.l₀ * R⁻¹ * ξ) ^ 2 + (q.l₀ * R⁻¹) ^ 2) = B * Cp * g * (q.l₀:ℝ) ^ 2 * (2 * ξ ^ 2 + 1) * (R ^ 4)⁻¹ := by field_simp
    have x4 : 0 ≤ φ x ^ 4 := by positivity
    have b5 : 1250 * (4 * V x four).re * (mom_l q.l₀ L j : ℝ) ^ 4 ≤ 5000 * g * (q.l₀:ℝ) ^ 4 * (R ^ 4)⁻¹ := by
      calc _ ≤ 1250 * (4 * g) * (mom_l q.l₀ L j : ℝ) ^ 4 := by gcongr
        _ = _ := by rw [hle]; field_simp; ring
    have b6 : g / 4 * φ x ^ 4 ≤ (4 * V x four).re * φ x ^ 4 := by gcongr
    nlinarith
  have E1 := (lat_Ex.sum (st_bl b) hsite).add (lat_Ex_of_norm gr.1 (by positivity) (gr.2 φ))
  have e : (fun ψ : st_Fld L N => Complex.exp (-st_Vb V b ψ)) = fun ψ => Complex.exp (-(∑ x ∈ st_bl b, lat_V 0 (4 * V x four) (2 * V x two) x 0 ψ + stD_Gr V (st_bl b) ψ)) := by
    funext ψ; rw [st_Vb, stD_VX_eq, lat_U]; simp only [lat_V, hV.u, add_zero]
  rw [lsA_T, e]
  refine E1.exp.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  rw [sum_add_distrib, ← mul_sum, ← hs, sum_const, stD_card (by omega), nsmul_eq_mul]
  have c1 : (((L ^ j) ^ 4 : ℕ) : ℝ) * ((5000 * g * (q.l₀:ℝ) ^ 4 + B * Cp * g * (q.l₀:ℝ) ^ 2 * (2 * ξ ^ 2 + 1)) * (R ^ 4)⁻¹) =
      5000 * g * (q.l₀:ℝ) ^ 4 + B * Cp * g * (q.l₀:ℝ) ^ 2 * (2 * ξ ^ 2 + 1) := by push_cast; rw [← hR]; field_simp
  rw [c1]
  have c2 : 5000 * g * (q.l₀:ℝ) ^ 4 + B * Cp * g * (q.l₀:ℝ) ^ 2 * (2 * ξ ^ 2 + 1) + 3 * (24 * (Cp * g * (q.l₀:ℝ) ^ 2) * (1 + ξ) ^ 2) ≤ g * (5000 * (q.l₀:ℝ) ^ 4 + a * (1 + ξ) ^ 2) := by
    have : B * Cp * g * (q.l₀:ℝ) ^ 2 * (2 * ξ ^ 2 + 1) ≤ B * Cp * g * (q.l₀:ℝ) ^ 2 * (2 * (1 + ξ) ^ 2) := by gcongr; nlinarith
    rw [ha]; linarith
  have c3 : (1 + ξ) ^ 2 ≤ 3 * (1 + C₅ ^ 2 * Λ ^ 2 + C₅ ^ 2 * D ^ 2) := by
    calc (1 + ξ) ^ 2 ≤ (1 + C₅ * Λ + C₅ * D) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ _ := (flB_sq3 _ _ _).trans (le_of_eq (by ring))
  have c4 : 3 * a * C₅ ^ 2 * Λ ^ 2 ≤ s / 64 + 16 * (3 * a * C₅ ^ 2) ^ 2 := by nlinarith [sq_nonneg (Λ ^ 2 / 8 - 4 * (3 * a * C₅ ^ 2))]
  have c5 : a * (1 + ξ) ^ 2 ≤ s / 64 + 16 * (3 * a * C₅ ^ 2) ^ 2 + 3 * a + 3 * a * C₅ ^ 2 * D ^ 2 := by
    have := mul_le_mul_of_nonneg_left c3 a0; linarith
  have c6 := mul_le_mul_of_nonneg_left c5 hg.le
  have c7 : 0 ≤ D ^ 2 * (5000 * (q.l₀:ℝ) ^ 4 + 3 * a + 16 * (3 * a * C₅ ^ 2) ^ 2 + 1) + 3 * a * C₅ ^ 2 + 1 := by positivity
  have c8 := mul_nonneg hg.le c7
  linarith
end Rg
