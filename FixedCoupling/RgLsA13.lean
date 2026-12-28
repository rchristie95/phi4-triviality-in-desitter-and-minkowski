import FixedCoupling.RgLsA5
import FixedCoupling.RgLsA8
import FixedCoupling.RgLnP6
/-!
Package S4b (first half), part 13: moments of the noise on one small block.
* `lsA_Dec`: the wide covariance has the decay `ln_Dec Γ C (L^J) 4`, `C` depends on `L`;
* `lsA_site`-moments `E ζ_x^{2n} ≤ M (C/r²)^n`; `lsA_xi`: all moments of `1 + ξ_b(φ+ζ)` are bounded if `ξ_b(φ) ≤ 1`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

theorem lsA_Dec {P Nc : ℕ} (hP : 2 ≤ P) (hNc : 2 * P + 15 ≤ 2 * Nc) (L : ℕ) [NeZero L] (hL : 50 ≤ L) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (N J m : ℕ) (σ aD a : ℝ), 1 ≤ J → J + m + 2 ≤ N → (∀ j < N - 1, mom_Scale P L N j j σ aD a (cov_Tj L σ (j + 1)) 1) →
      (lsA_Gam Nc L N J m σ aD a).PosSemidef ∧ ln_Dec (lsA_Gam Nc L N J m σ aD a) C ((L : ℝ) ^ J) 4 := by
  obtain ⟨CE, hCE, h3⟩ := ln_cov_dec (cov_cut_f0 (N := Nc) (by omega)) (cov_f0_zero Nc) (K := 4) (by omega)
  refine ⟨CE * (2 * L) ^ 6 + 1, by have : 0 ≤ CE * (2 * (L:ℝ)) ^ 6 := by positivity
                                   linarith, fun N J m σ aD a hJ hN hsc => ⟨?_, fun l l' hl x x' => ?_⟩⟩
  · rw [← lsA_cov (by omega) (hsc J (by omega)).σ0.le]; exact lsA_psd (by omega) fun j hj => hsc j (by omega)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have K := hsc J (by omega)
  have hσ : 0 ≤ σ := K.σ0.le
  set R := (L:ℝ) ^ J with hR
  have hR0 : 0 < R := by positivity
  set T1 := cov_Tj L σ J with hT1
  have hT1e : T1 = σ * R / 2 := by rw [hT1, cov_Tj, ite_eq_right (by omega)]
  have hT1R : R / (2 * L) ≤ T1 := by
    rw [hT1e, div_le_iff₀ (by positivity)]
    have := K.hσ
    rw [inv_lt_iff_one_lt_mul₀ hL0] at this
    nlinarith
  have hLR : (L : ℝ) ≤ R := le_self_pow₀ hL1 (by omega)
  have hT1h : 1/2 ≤ T1 := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hT1R
  have hT2 : cov_Tj L σ (J + m) ≤ (L : ℝ) ^ (J + m) / 2 := by
    rw [cov_Tj, ite_eq_right (by omega)]
    have := K.hσ1; have : (0:ℝ) < (L:ℝ) ^ (J + m) := by positivity
    nlinarith
  have hn2 : 2 * (((4 : ℕ) : ℝ) + cov_Tj L σ (J + m)) < (L ^ N : ℕ) := by
    have h4 : (L : ℝ) ^ (J + m + 2) ≤ (L : ℝ) ^ N := pow_le_pow_right₀ hL1 hN
    have h6 : (L : ℝ) ≤ (L : ℝ) ^ (J + m) := le_self_pow₀ hL1 (by omega)
    have h7 : (50 : ℝ) ≤ L := by exact_mod_cast hL
    have h8 : (L : ℝ) ^ (J + m + 2) = (L : ℝ) ^ (J + m) * (L * L) := by ring
    push_cast
    have h9 : 2 < (L : ℝ) * L := by nlinarith
    have h10 := mul_lt_mul_of_pos_left h9 (by linarith : (0:ℝ) < (L : ℝ) ^ (J + m))
    linarith
  refine (h3 (L ^ N) aD a T1 _ K.hD K.ha K.ha1 hT1h l l' hl hn2 x x').trans ?_
  set d : ℝ := ((cov_len (x' - x) : ℕ) : ℝ) with hd
  have hd0 : 0 ≤ d := by positivity
  set k := l.length + l'.length + 2 with hk
  have h4 : (R + d) / (2 * L) ≤ T1 + d := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hT1R
    nlinarith
  calc CE * ((T1 + d) ^ k)⁻¹ ≤ CE * (((R + d) / (2 * L)) ^ k)⁻¹ := by gcongr
    _ = CE * (2 * (L : ℝ)) ^ k * ((R + d) ^ k)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]; ring
    _ ≤ CE * (2 * (L : ℝ)) ^ 6 * ((R + d) ^ k)⁻¹ := by gcongr <;> first | linarith | omega
    _ ≤ _ := by gcongr; linarith

section site
variable {n : ℕ} [NeZero n] {Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ}
/-- One site: `‖ζ_x‖_q ≤ √(C/r²) m_q`. -/
lemma lsA_site_Lp (hΓ : Γ.PosSemidef) {C r : ℝ} (hr : 0 < r) (hD : ln_Dec Γ C r 4) (q : ℝ) (x : norm_Site 4 n) :
    eLpNorm (fun ζ : norm_Site 4 n → ℝ => ζ x) (ENNReal.ofReal q) (mom_ga Γ) ≤ ENNReal.ofReal √(C * (r ^ 2)⁻¹) * ln_m q := by
  set A : (norm_Site 4 n → ℝ) →L[ℝ] ℝ := ln_ev [] x
  have e : (fun ζ : norm_Site 4 n → ℝ => ζ x) = A := by funext ζ; simp [A, mom_D]
  rw [e, ← ln_sq_map, eLpNorm_map_measure A.continuous.aestronglyMeasurable (by fun_prop)]
  refine (le_of_eq (ln_lin_moment (A.comp (ln_sq Γ)) q)).trans ?_
  refine mul_le_mul_left ?_ _
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  have h1 : ‖A.comp (ln_sq Γ)‖ = ‖ln_vec Γ A‖ := (LinearIsometryEquiv.norm_map _ _).symm
  rw [h1, ← real_inner_self_eq_norm_sq, ln_vec_inner]
  have h2 := hD [] [] (by simp) x x
  have h3 := ln_ev_cov hΓ [] [] x x
  refine (le_of_eq h3).trans ((le_abs_self _).trans (h2.trans (le_of_eq ?_)))
  simp [cov_len]

/-- `E ζ_x^{2k} ≤ M (C/r²)^k`. -/
lemma lsA_site_mom (hΓ : Γ.PosSemidef) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hD : ln_Dec Γ C r 4) {k : ℕ} (hk : 1 ≤ k) (x : norm_Site 4 n) :
    ∫⁻ ζ, ENNReal.ofReal (ζ x ^ (2 * k)) ∂(mom_ga Γ) ≤ ENNReal.ofReal ((C * (r ^ 2)⁻¹) ^ k) * ln_m (2 * k : ℕ) ^ (2 * k) := by
  have h := lsA_site_Lp hΓ hr hD ((2 * k : ℕ) : ℝ) x
  have hk0 : (0:ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have hp : ENNReal.ofReal ((2 * k : ℕ) : ℝ) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hk0
  have hm : AEStronglyMeasurable (fun ζ : norm_Site 4 n → ℝ => ζ x) (mom_ga Γ) := (measurable_pi_apply x).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hk0.le] at h
  have h1 := pow_le_pow_left' h (2 * k)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hk0.ne', ENNReal.rpow_one, mul_pow] at h1
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · refine lintegral_congr fun ζ => ?_
    rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, Even.pow_abs ⟨k, by ring⟩]
  · congr 1
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), pow_mul, Real.sq_sqrt (by positivity)]
end site

/-- **Moments of `ξ_b`.** -/
theorem lsA_xi (P : ℕ) (C : ℝ) (hC : 1 ≤ C) (n : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (L N j : ℕ) [NeZero L] (q : st_Prm), q.P = P → 1 ≤ q.l₀ → 34 ≤ L → 1 ≤ j → j + 1 < N →
    ∀ (Γ : st_Cov L N), Γ.PosSemidef → ln_Dec Γ C ((L:ℝ) ^ j) 4 → ∀ b : st_Blk L N j,
      ∫⁻ ζ, ENNReal.ofReal (Real.exp (lsA_D q b ζ ^ 2)) ∂(mom_ga Γ) ≤ ENNReal.ofReal (Real.exp 1) →
      ∀ φ, flB_ξ q b φ ≤ 1 → ∫⁻ ζ, ENNReal.ofReal ((1 + flB_ξ q b (φ + ζ)) ^ n) ∂(mom_ga Γ) ≤ ENNReal.ofReal M := by
  obtain ⟨C₅, hC5, S⟩ := lsA_sob1 P
  set k := n + 1 with hk
  set K := (2 * C₅ * 3) ^ (4 * k) with hK
  have K1 : 1 ≤ K := one_le_pow₀ (by linarith)
  set m0 := (ln_m (2 * (2 * k) : ℕ) ^ (2 * (2 * k))).toReal with hm0
  have m1 : ln_m (2 * (2 * k) : ℕ) ^ (2 * (2 * k)) = ENNReal.ofReal m0 := (ENNReal.ofReal_toReal (ENNReal.pow_ne_top (ln_m_ne _))).symm
  have m2 : 0 ≤ m0 := ENNReal.toReal_nonneg
  refine ⟨K * (1 + C ^ (2 * k) * m0 + (2 * k).factorial * Real.exp 1), ?_, ?_⟩
  · have : 0 ≤ C ^ (2 * k) * m0 + (2 * k).factorial * Real.exp 1 := by positivity
    nlinarith
  intro L N j _ q hP hl hL hj hN Γ hΓ hD b hDm φ hφ
  have : NeZero (L ^ N) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  set R := (L:ℝ) ^ j with hR
  have R0 : 0 < R := by have := Nat.pos_of_ne_zero (NeZero.ne L); positivity
  have hcard : ((st_bl b).card : ℝ) = R ^ 4 := by rw [stD_card (by omega)]; push_cast; rfl
  have pt : ∀ ζ : st_Fld L N, (1 + flB_ξ q b (φ + ζ)) ^ n ≤ K * (1 + (R ^ 4) ^ n * ∑ x ∈ st_bl b, ζ x ^ (2 * (2 * k)) + (2 * k).factorial * Real.exp (lsA_D q b ζ ^ 2)) := by
    intro ζ
    obtain ⟨Λ, L0, L4, Lξ, -⟩ := S L N j q hP hl hL hj hN b ζ
    have D0 := lsA_D0 q b ζ
    set D := lsA_D q b ζ
    have x0 : 0 ≤ flB_ξ q b (φ + ζ) := apply_nonneg _ _
    have x1 : 1 + flB_ξ q b (φ + ζ) ≤ 2 * C₅ * (1 + Λ + D) := by
      have := map_add_le_add (norm_PhiY (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16 b)) φ ζ
      have t : flB_ξ q b (φ + ζ) ≤ flB_ξ q b φ + flB_ξ q b ζ := this
      nlinarith [mul_nonneg (by linarith : 0 ≤ C₅) (add_nonneg L0 D0)]
    have x2 : (1 + Λ + D) ^ (4 * k) ≤ 3 ^ (4 * k) * (1 + Λ ^ (4 * k) + D ^ (4 * k)) := by
      have a1 : 0 ≤ Λ ^ (4 * k) := by positivity
      have a2 : 0 ≤ D ^ (4 * k) := by positivity
      have key : ∀ c : ℝ, 0 ≤ c → 1 + Λ + D ≤ 3 * c → c ^ (4 * k) ≤ 1 + Λ ^ (4 * k) + D ^ (4 * k) → (1 + Λ + D) ^ (4 * k) ≤ 3 ^ (4 * k) * (1 + Λ ^ (4 * k) + D ^ (4 * k)) :=
        fun c h0 h h' => by
          calc (1 + Λ + D) ^ (4 * k) ≤ (3 * c) ^ (4 * k) := pow_le_pow_left₀ (by positivity) h _
            _ = 3 ^ (4 * k) * c ^ (4 * k) := mul_pow _ _ _
            _ ≤ _ := by gcongr
      rcases le_total Λ D with h | h
      · rcases le_total 1 D with h' | h'
        · exact key D D0 (by linarith) (by linarith)
        · exact key 1 zero_le_one (by linarith) (by rw [one_pow]; linarith)
      · rcases le_total 1 Λ with h' | h'
        · exact key Λ L0 (by linarith) (by linarith)
        · exact key 1 zero_le_one (by linarith) (by rw [one_pow]; linarith)
    have x3 : Λ ^ (4 * k) ≤ (R ^ 4) ^ n * ∑ x ∈ st_bl b, ζ x ^ (2 * (2 * k)) := by
      have h := pow_sum_div_card_le_sum_pow (s := st_bl b) (f := fun x => ζ x ^ 4) (fun x _ => by positivity) n
      rw [hcard, div_le_iff₀ (by positivity)] at h
      calc Λ ^ (4 * k) = (Λ ^ 4) ^ k := pow_mul _ _ _
        _ ≤ (∑ x ∈ st_bl b, ζ x ^ 4) ^ (n + 1) := by gcongr
        _ ≤ _ := h.trans (le_of_eq (by rw [mul_comm]; congr 1; exact sum_congr rfl fun x _ => by rw [← pow_mul]; congr 1; rw [hk]; ring))
    have x4 : D ^ (4 * k) ≤ (2 * k).factorial * Real.exp (D ^ 2) := by
      have := Real.pow_div_factorial_le_exp (D ^ 2) (by positivity) (2 * k)
      rw [div_le_iff₀ (by positivity), ← pow_mul] at this
      calc D ^ (4 * k) = D ^ (2 * (2 * k)) := by congr 1; ring
        _ ≤ _ := this
        _ = _ := by ring
    calc (1 + flB_ξ q b (φ + ζ)) ^ n ≤ (1 + flB_ξ q b (φ + ζ)) ^ (4 * k) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (2 * C₅ * (1 + Λ + D)) ^ (4 * k) := pow_le_pow_left₀ (by linarith) x1 _
      _ = (2 * C₅) ^ (4 * k) * (1 + Λ + D) ^ (4 * k) := mul_pow _ _ _
      _ ≤ (2 * C₅) ^ (4 * k) * (3 ^ (4 * k) * (1 + Λ ^ (4 * k) + D ^ (4 * k))) := by gcongr
      _ = K * (1 + Λ ^ (4 * k) + D ^ (4 * k)) := by rw [hK, mul_pow _ (3:ℝ)]; ring
      _ ≤ _ := by gcongr
  refine (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (pt ζ)).trans ?_
  have K0 : 0 ≤ K := by linarith
  have me : Measurable fun ζ : st_Fld L N => ENNReal.ofReal ((R ^ 4) ^ n * ∑ x ∈ st_bl b, ζ x ^ (2 * (2 * k))) := by fun_prop
  calc _ = ENNReal.ofReal K * (1 + ∫⁻ ζ : st_Fld L N, ENNReal.ofReal ((R ^ 4) ^ n * ∑ x ∈ st_bl b, ζ x ^ (2 * (2 * k))) ∂(mom_ga Γ) +
        ENNReal.ofReal ((2 * k).factorial) * ∫⁻ ζ, ENNReal.ofReal (Real.exp (lsA_D q b ζ ^ 2)) ∂(mom_ga Γ)) := by
        have e : ∀ ζ : st_Fld L N, ENNReal.ofReal (K * (1 + (R ^ 4) ^ n * ∑ x ∈ st_bl b, ζ x ^ (2 * (2 * k)) + (2 * k).factorial * Real.exp (lsA_D q b ζ ^ 2))) =
            ENNReal.ofReal K * ((1 + ENNReal.ofReal ((R ^ 4) ^ n * ∑ x ∈ st_bl b, ζ x ^ (2 * (2 * k)))) + ENNReal.ofReal ((2 * k).factorial) * ENNReal.ofReal (Real.exp (lsA_D q b ζ ^ 2))) := fun ζ => by
          have : 0 ≤ ∑ x ∈ st_bl b, ζ x ^ (2 * (2 * k)) := sum_nonneg fun x _ => by rw [pow_mul]; positivity
          rw [ENNReal.ofReal_mul K0, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (2 * k).factorial)]
        simp only [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop), lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp
    _ ≤ ENNReal.ofReal K * (1 + ENNReal.ofReal (C ^ (2 * k) * m0) + ENNReal.ofReal ((2 * k).factorial) * ENNReal.ofReal (Real.exp 1)) := by
        gcongr
        have e : ∀ ζ : st_Fld L N, ENNReal.ofReal ((R ^ 4) ^ n * ∑ x ∈ st_bl b, ζ x ^ (2 * (2 * k))) = ENNReal.ofReal ((R ^ 4) ^ n) * ∑ x ∈ st_bl b, ENNReal.ofReal (ζ x ^ (2 * (2 * k))) := fun ζ => by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun x _ => by rw [pow_mul]; positivity]
        simp only [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun x _ => by fun_prop]
        refine (mul_le_mul_right (sum_le_sum fun x _ => lsA_site_mom hΓ (by linarith) R0 hD (by omega) x) _).trans ?_
        rw [m1, sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hcard, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have e2 : (R ^ 4) ^ n * R ^ 4 = (R ^ 2) ^ (2 * k) := by rw [hk]; ring
        rw [mul_pow, inv_pow, ← mul_assoc, ← mul_assoc, e2]; field_simp
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul K0]
end Rg
