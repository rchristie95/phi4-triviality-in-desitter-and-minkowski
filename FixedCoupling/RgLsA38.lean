import FixedCoupling.RgLsA37
/-!
Package S4b (first half), part 38: `‖k_V‖₂` (M4).
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} {C a₀ s δ g G lam A₁ τ₀ : ℝ}
/-- `k_V` as a function of the noise. -/
noncomputable def lsA_k (E : fl_Par) (m : ℕ) (C a₀ s δ g G lam D₀ g' : ℝ) (χ : E.Fld) (U : Finset (E.Blk (E.J + m))) (ζ : E.Fld) : ℝ≥0∞ :=
  lsA_kV (st_G E.L E.N E.J) (lsA_up m) (ENNReal.ofReal lam) (fun _ => ENNReal.ofReal D₀) (fun b => ENNReal.ofReal (lsA_Ih E a₀ δ g G b (χ + ζ)))
    (fun Y => ENNReal.ofReal (lsA_Kh E C a₀ s δ g G Y (χ + ζ))) (fun X => ENNReal.ofReal (lsA_K1 E C g' X (χ + ζ))) U
lemma lsA_Kh_cont (X : Finset (E.Blk E.J)) : Continuous (lsA_Kh E C a₀ s δ g G X) := by
  have h1 := fun b => lsA_Q_cont (E := E) (δ := δ) (g := g) (G := G) b
  have h2 := fun b => lsA_D_cont (E := E) b
  unfold lsA_Kh; fun_prop
lemma lsA_K1_cont (g' : ℝ) (X : Finset (E.Blk E.J)) : Continuous (lsA_K1 E C g' X) := by
  have h1 := fun b => lsA_ξ_cont (E := E) b
  have h2 := fun b => lsA_D_cont (E := E) b
  unfold lsA_K1; fun_prop
lemma lsA_shm {f : E.Fld → ℝ} (hf : Continuous f) (χ : E.Fld) : Measurable fun ζ => ENNReal.ofReal (f (χ + ζ)) :=
  ENNReal.measurable_ofReal.comp (hf.comp (continuous_const.add continuous_id)).measurable
lemma lsA_k_m (D₀ g' : ℝ) (χ : E.Fld) (U : Finset (E.Blk (E.J + m))) : Measurable (lsA_k E m C a₀ s δ g G lam D₀ g' χ U) := by
  unfold lsA_k lsA_kV circ ext
  refine Measurable.const_mul (Measurable.const_mul (Finset.measurable_fun_sum _ fun X _ => ((lsA_shm (lsA_K1_cont g' X) χ).const_mul _).mul (Finset.measurable_fun_sum _ fun Y _ => ?_)) _) _
  exact (Finset.measurable_fun_prod _ fun b _ => lsA_shm (lsA_Ih_cont b) χ).mul (Finset.measurable_fun_prod _ fun Z _ => (lsA_shm (lsA_Kh_cont Z) χ).const_mul _)

/-- The sum over the polymers of a set. -/
lemma lsA_Bd.sumP (H : lsA_Bd E m V K C a₀ s δ g G lam A₁ τ₀) (B : Finset (E.Blk E.J)) :
    ∑ X ∈ (open Classical in B.powerset.filter (Conn (st_G E.L E.N E.J))), lsA_al E C lam X * Real.exp (9 * X.card) ≤ B.card * A₁ := by
  classical
  have t0 : ∀ X, 0 ≤ lsA_al E C lam X * Real.exp (9 * X.card) := fun X => mul_nonneg (H.al0 X) (Real.exp_pos _).le
  calc _ ≤ ∑ X ∈ B.powerset.filter (Conn (st_G E.L E.N E.J)), ∑ b ∈ B, if b ∈ X then lsA_al E C lam X * Real.exp (9 * X.card) else 0 := by
        refine sum_le_sum fun X hX => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 hX
        obtain ⟨b, hb⟩ := ((alg_conn_iff X).1 h2).1
        refine le_trans (le_of_eq (if_pos hb).symm) (single_le_sum (f := fun b => if b ∈ X then lsA_al E C lam X * Real.exp (9 * X.card) else 0) (fun c _ => ?_) (mem_powerset.1 h1 hb))
        split_ifs; exacts [t0 X, le_rfl]
    _ = ∑ b ∈ B, ∑ X ∈ B.powerset.filter (fun Y => Conn (st_G E.L E.N E.J) Y ∧ b ∈ Y), lsA_al E C lam X * Real.exp (9 * X.card) := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_filter, filter_filter]
    _ ≤ ∑ _b ∈ B, A₁ := sum_le_sum fun b _ => H.bA' B b
    _ = _ := by simp

theorem lsA_k_mom (H : lsA_Bd E m V K C a₀ s δ g G lam A₁ τ₀) {χ : E.Fld} (hD : ∀ b : E.Blk E.J, E.D b χ ≤ 1) {g' : ℝ} (g0 : 0 < g') (hτ : 16 * 4 ≤ τ₀) {M : ℝ} (hM : 1 ≤ M)
    (hξ : ∀ b : E.Blk E.J, ∫⁻ ζ, ENNReal.ofReal ((1 + E.ξ b (χ + ζ)) ^ 72) ∂(mom_ga (sh_Γ E m)) ≤ ENNReal.ofReal M) (A0 : 0 ≤ A₁)
    (ha : (1 + Real.exp 9 + A₁) * a₀ * (E.L : ℝ) ^ (4 * m) ≤ 1) {D₀ θ : ℝ} (d0 : 0 ≤ D₀) (hθ : 2 * Real.exp 1 * D₀ / lam ≤ θ) (U : Finset (E.Blk (E.J + m))) :
    lsA_N (mom_ga (sh_Γ E m)) 2 (lsA_k E m C a₀ s δ g G lam D₀ g' χ U) ≤ ENNReal.ofReal (g' ^ 3 * M * A₁ * (E.L : ℝ) ^ (4 * m)) * ENNReal.ofReal θ ^ U.card := by
  classical
  have l0 : 0 < lam := by linarith [H.lam1]
  have a00 := H.a0
  have L0 : (0:ℝ) ≤ E.L := by positivity
  set B := lsA_pre (lsA_up (L := E.L) (N := E.N) (J := E.J) m) U with hB
  have cB : (B.card : ℝ) = (E.L : ℝ) ^ (4 * m) * U.card := by rw [hB, lsA_card_preT H.pr.hj]; push_cast; rfl
  have h1 : ∀ ζ, lsA_k E m C a₀ s δ g G lam D₀ g' χ U ζ ≤ ENNReal.ofReal ((D₀ / lam) ^ U.card) * ∑ X ∈ B.powerset.filter (Conn (st_G E.L E.N E.J)),
      ENNReal.ofReal (lam ^ X.card) * (ENNReal.ofReal (lsA_K1 E C g' X (χ + ζ)) * ENNReal.ofReal (lsA_M (st_G E.L E.N E.J) a₀ 1 (lsA_al E C lam) (B \ X) fun b => E.D b ζ)) := fun ζ => by
    unfold lsA_k lsA_kV
    rw [← mul_assoc, prod_const]
    refine mul_le_mul' (le_of_eq ?_) (le_of_eq_of_le (sum_congr (by ext; simp [hB]) fun _ _ => rfl) (sum_le_sum fun X _ => ?_))
    · rw [← ENNReal.ofReal_inv_of_pos l0, ← mul_pow, ← ENNReal.ofReal_mul d0, ← ENNReal.ofReal_pow (by positivity), div_eq_mul_inv]
    · rw [ENNReal.ofReal_pow l0.le, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (lsA_circ_bd H hD ζ _) _) _
  have mM : ∀ B' : Finset (E.Blk E.J), Measurable fun ζ => ENNReal.ofReal (lsA_M (st_G E.L E.N E.J) a₀ 1 (lsA_al E C lam) B' fun b => E.D b ζ) := fun B' => by
    have := fun b : E.Blk E.J => (lsA_D_cont b).measurable
    unfold lsA_M; fun_prop
  have mK : ∀ X, Measurable fun ζ => ENNReal.ofReal (lsA_K1 E C g' X (χ + ζ)) := fun X => lsA_shm (lsA_K1_cont g' X) χ
  refine (lsA_N_mono (by norm_num) h1).trans ?_
  rw [lsA_N_const_mul (by norm_num) ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lsA_N_sum (by norm_num) _ fun X => ((mK X).mul (mM _)).const_mul _) _).trans ?_
  have key : ∀ X ∈ B.powerset.filter (Conn (st_G E.L E.N E.J)), lsA_N (mom_ga (sh_Γ E m)) 2 (fun ζ => ENNReal.ofReal (lam ^ X.card) * (ENNReal.ofReal (lsA_K1 E C g' X (χ + ζ)) *
      ENNReal.ofReal (lsA_M (st_G E.L E.N E.J) a₀ 1 (lsA_al E C lam) (B \ X) fun b => E.D b ζ))) ≤ ENNReal.ofReal (g' ^ 3 * M * Real.exp U.card * (lsA_al E C lam X * Real.exp (9 * X.card))) := fun X hX => by
    rw [lsA_N_const_mul (by norm_num) ENNReal.ofReal_ne_top]
    have n1 := lsA_K1_mom H hD g0 (by linarith) hM hξ X
    have n2 := lsA_M_bd H (p := 4) (by norm_num) hτ (B \ X)
    have n3 := lsA_N_mulQ (p := 2) (by norm_num) (mK X) (mM (B \ X)) (by norm_num at *; exact n1) (by norm_num at *; exact n2)
    refine (mul_le_mul_right n3 _).trans ?_
    have Ap := (lsA_A0 (q := E.q) H.ρ0 1 X).le
    have C0 := H.C0
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (1 + Real.exp 9 + A₁) * a₀ * ((B \ X).card : ℝ) ≤ U.card := by
      have : ((B \ X).card : ℝ) ≤ B.card := by exact_mod_cast card_le_card sdiff_subset
      calc _ ≤ (1 + Real.exp 9 + A₁) * a₀ * (B.card : ℝ) := by gcongr
        _ = ((1 + Real.exp 9 + A₁) * a₀ * (E.L : ℝ) ^ (4 * m)) * U.card := by rw [cB]; ring
        _ ≤ 1 * U.card := by gcongr
        _ = _ := one_mul _
    have e2 : Real.exp (4 * X.card) ≤ Real.exp X.card * Real.exp (9 * X.card) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have : (0:ℝ) ≤ X.card := by positivity
      linarith
    calc _ ≤ lam ^ X.card * (C * st_A E.q 1 X * g' ^ 3 * M * (Real.exp X.card * Real.exp (9 * X.card)) * Real.exp U.card) := by gcongr
      _ = _ := by unfold lsA_al; ring
  refine (mul_le_mul_right (sum_le_sum key) _).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun X _ => by have := H.al0 X; positivity, ← mul_sum, ← ENNReal.ofReal_mul (by positivity)]
  have θ0 : 0 ≤ 2 * Real.exp 1 * D₀ / lam := by positivity
  rw [← ENNReal.ofReal_pow (θ0.trans hθ), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs := H.sumP B
  rw [cB] at hs
  have c2 : (U.card : ℝ) ≤ 2 ^ U.card := by exact_mod_cast Nat.lt_two_pow_self.le
  have e3 : Real.exp U.card = Real.exp 1 ^ U.card := by rw [← Real.exp_nat_mul, mul_one]
  calc _ ≤ (D₀ / lam) ^ U.card * (g' ^ 3 * M * Real.exp U.card * ((E.L : ℝ) ^ (4 * m) * 2 ^ U.card * A₁)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs.trans ?_) (by positivity)) (by positivity)
        gcongr
    _ = g' ^ 3 * M * A₁ * (E.L : ℝ) ^ (4 * m) * (2 * Real.exp 1 * D₀ / lam) ^ U.card := by rw [e3, div_pow, div_pow, mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr
end Rg
