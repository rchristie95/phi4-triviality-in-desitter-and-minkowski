import FixedCoupling.RgSmcB18
import FixedCoupling.RgSmcC2
/-!
# The other modes, part C44: a smooth bump above the kernel `J_y`
`ψ(z) = κ R⁻⁴ ∑_{|w - y| ≤ C₁R} J(w, z)`.
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- Second differences. -/
lemma smc_H_diffs {n : ℕ} [NeZero n] (f : norm_Site 4 n → ℝ) (z : norm_Site 4 n) : smc_H f z = ((n : ℝ) ^ 2)⁻¹ * norm_diffs (Fin.elim0 : Fin 0 → Fin 4 × Bool) f z + ∑ i : Fin 4, norm_diffs (![(i, true), (i, false)] : Fin 2 → Fin 4 × Bool) f z := by
  unfold smc_H
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [norm_diffs, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, LinearMap.comp_apply, LinearMap.id_apply, norm_diff, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one]
  simp only [if_true, Bool.false_eq_true, if_false, Pi.single_neg, ← sub_eq_add_neg, add_sub_cancel_right]
  ring

/-- The bump. -/
noncomputable def smc_ψ (F : sm_Fam) (a κ ρ : ℝ) (J : F.Site a → F.Site a → ℝ) (y z : F.Site a) : ℝ := κ * (sm_Rb a)⁻¹ ^ 4 * ∑ w ∈ univ.filter (fun w : F.Site a => smc_d a y w ≤ ρ), J w z

theorem smc_ψ_ok {CL κ m0 : ℝ} (CL1 : 0 < CL) (κ0 : 0 ≤ κ) (hκ : 2 * m0 ≤ κ) (m00 : 0 ≤ m0) {J u : F.Site a → F.Site a → ℝ} (a0 : 0 < a) (hR : 0 < sm_Rb a) (R1 : sm_Rb a ≤ 1) (aR : a ≤ sm_Rb a) (sd : 1 ≤ F.side a) (sd2 : 2 * CL ≤ F.side a ^ 2) (h : sm_LP F a (sm_Rb a) CL J u) (y : F.Site a) :
    (∀ z, 0 ≤ smc_ψ F a κ ((2 * CL + 1) * sm_Rb a) J y z ∧ (smc_ψ F a κ ((2 * CL + 1) * sm_Rb a) J y z ≠ 0 → F.dst a y z ≤ (3 * CL + 1) * sm_Rb a)) ∧
    (∀ n, n + 2 ≤ F.q.P → ∀ (w : Fin n → Fin 4 × Bool) z, |norm_diffs w (smc_ψ F a κ ((2 * CL + 1) * sm_Rb a) J y) z| ≤ κ * CL * (81 * (2 * CL + 1) ^ 4) * (sm_Rb a)⁻¹ ^ 4 * (a / sm_Rb a) ^ n) ∧
    (∀ z, F.dst a y z ≤ (CL + 1) * sm_Rb a → m0 * (sm_Rb a)⁻¹ ^ 4 ≤ smc_ψ F a κ ((2 * CL + 1) * sm_Rb a) J y z) := by
  classical
  set R := sm_Rb a with hRd
  set T := univ.filter (fun w : F.Site a => smc_d a y w ≤ (2 * CL + 1) * R) with hT
  have Ri : 0 < R⁻¹ ^ 4 := by positivity
  have cn := smc_cnt a0 (show a ≤ (2 * CL + 1) * R by nlinarith) y
  rw [← hT] at cn
  refine ⟨fun z => ⟨mul_nonneg (by positivity) (sum_nonneg fun w _ => h.J0 w z), fun hz => ?_⟩, fun n hn w z => ?_, fun z hz => ?_⟩
  · have : ∑ w ∈ T, J w z ≠ 0 := fun e => hz (by unfold smc_ψ; rw [← hT, e, mul_zero])
    obtain ⟨w, hw, hw'⟩ := exists_ne_zero_of_sum_ne_zero this
    have h1 := (mem_filter.1 hw).2
    have h2 := h.Js w z hw'
    have h3 := smc_d_tri a0.le y w z
    change smc_d a y z ≤ _; change smc_d a w z ≤ _ at h2
    linarith
  · have e : smc_ψ F a κ ((2 * CL + 1) * R) J y = (κ * R⁻¹ ^ 4) • ∑ w ∈ T, J w := by
      funext z; unfold smc_ψ; rw [← hT, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [e, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ * R⁻¹ ^ 4)]
    have s : |∑ w' ∈ T, norm_diffs w (J w') z| ≤ T.card * (CL * (a / R) ^ (4 + n)) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w' _ => h.Jd n hn w w' z).trans (le_of_eq ?_))
      rw [sum_const, nsmul_eq_mul]
    calc _ ≤ κ * R⁻¹ ^ 4 * (T.card * (CL * (a / R) ^ (4 + n))) := mul_le_mul_of_nonneg_left s (by positivity)
      _ = κ * CL * (a ^ 4 * T.card) * (R⁻¹ ^ 4 * R⁻¹ ^ 4) * (a / R) ^ n := by rw [pow_add, div_eq_mul_inv, mul_pow a R⁻¹ 4]; ring
      _ ≤ κ * CL * (81 * ((2 * CL + 1) * R) ^ 4) * (R⁻¹ ^ 4 * R⁻¹ ^ 4) * (a / R) ^ n := by gcongr
      _ = _ := by field_simp
  · have s : ∑ w ∈ T, J w z = ∑ w, J w z := by
      refine sum_subset (subset_univ _) fun w _ hw => ?_
      by_contra hne
      have h2 := h.Js w z hne
      have h3 := smc_d_tri a0.le y z w
      change smc_d a w z ≤ _ at h2; change smc_d a y z ≤ _ at hz
      rw [smc_d_symm] at h2
      exact hw (mem_filter.2 ⟨mem_univ _, by linarith⟩)
    have s2 : ∑ w, J w z = ∑ v, J 0 v := by
      rw [← Equiv.sum_comp (Equiv.subLeft z)]
      refine sum_congr rfl fun v _ => ?_
      have := h.trJ 0 v (z - v)
      rw [zero_add, add_sub_cancel] at this
      exact this
    have m := abs_le.1 (h.Jm 0)
    have q : CL * R ^ 2 / F.side a ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : R ^ 2 ≤ 1 := pow_le_one₀ hR.le R1
      nlinarith
    unfold smc_ψ
    rw [← hT, s, s2]
    calc m0 * R⁻¹ ^ 4 = 2 * m0 * R⁻¹ ^ 4 * (1 / 2) := by ring
      _ ≤ κ * R⁻¹ ^ 4 * ∑ v, J 0 v := mul_le_mul (mul_le_mul_of_nonneg_right hκ Ri.le) (by linarith) (by norm_num) (by positivity)

/-- `𝔨ᵀψ - ψ` is small. -/
theorem smc_ψ_kf (B : sm_Base F) (ok : sma_Ok F a) (a0 : 0 < a) (s1 : 1 ≤ smb_s F a) (tr : ∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y) {K : ℝ} (K0 : 0 ≤ K)
    (hW : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0)
    (hR : 0 < sm_Rb a) (sd : sm_Rb a ≤ F.side a) (as : a * smb_s F a ≤ sm_Rb a) {ψ : F.Site a → ℝ} {c ρ : ℝ} (c0 : 0 ≤ c) {y : F.Site a} (hs : ∀ z, ψ z ≠ 0 → F.dst a y z ≤ ρ)
    (hd : ∀ n, n + 2 ≤ F.q.P → ∀ (w : Fin n → Fin 4 × Bool) z, |norm_diffs w ψ z| ≤ c * (sm_Rb a)⁻¹ ^ 4 * (a / sm_Rb a) ^ n) (v : F.Site a) :
    |F.kf a ψ v - ψ v| ≤ 5000 * K * c * (a * smb_s F a / sm_Rb a) ^ 2 * (sm_Rb a)⁻¹ ^ 4 := by
  have P8 := B.P8
  set R := sm_Rb a with hRd
  have n0 : (0 : ℝ) < ((F.L ^ F.N a : ℕ) : ℝ) := by have := NeZero.pos (F.L ^ F.N a); exact_mod_cast this
  have es : F.side a = a * ((F.L ^ F.N a : ℕ) : ℝ) := by unfold sm_Fam.side; push_cast; rfl
  have b : ∀ z, |smc_H ψ z| ≤ 5 * (c * R⁻¹ ^ 4 * (a / R) ^ 2) := fun z => by
    rw [smc_H_diffs]
    have h0 := hd 0 (by omega) Fin.elim0 z
    rw [pow_zero, mul_one] at h0
    have h2 := fun i : Fin 4 => hd 2 (by omega) ![(i, true), (i, false)] z
    have t1 : |(((F.L ^ F.N a : ℕ) : ℝ) ^ 2)⁻¹ * norm_diffs (Fin.elim0 : Fin 0 → Fin 4 × Bool) ψ z| ≤ (a / R) ^ 2 * (c * R⁻¹ ^ 4) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul ?_ h0 (abs_nonneg _) (by positivity)
      rw [div_pow, inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by positivity)]
      calc R ^ 2 ≤ F.side a ^ 2 := pow_le_pow_left₀ hR.le sd 2
        _ = _ := by rw [es]; ring
    have t2 : |∑ i : Fin 4, norm_diffs (![(i, true), (i, false)] : Fin 2 → Fin 4 × Bool) ψ z| ≤ 4 * (c * R⁻¹ ^ 4 * (a / R) ^ 2) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_))
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq (by ring)))
  rw [smc_kf_eq B ok a0 tr, sub_sub_cancel_left, abs_neg]
  refine (smc_W_slow a0 s1 K0 hW (by positivity) fun z _ => b z).trans (le_of_eq ?_)
  rw [div_pow, div_pow]; ring
end Rg
