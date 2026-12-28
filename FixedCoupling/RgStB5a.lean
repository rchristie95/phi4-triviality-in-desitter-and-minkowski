import FixedCoupling.RgStB4c
/-!
# Package 2, part 5a: `W` on blocks (Spec2f), `ϖ` as a covariance (Spec2h)
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-- A sum over sites of polynomials of degree `≤ 6`: from zero field to all fields. -/
theorem stB_sites {L N : ℕ} [NeZero L] (h R : ℝ≥0) (P : ℕ) {ι : Type*} (S : Finset ι) {F : ι → st_Fn L N} {Y : Set (norm_Site 4 (L ^ N))} (hF : ∀ x ∈ S, mom_pol 7 (F x))
    (dF : ∀ x ∈ S, st_Reg (F x) Y) {M n : ℝ} (hM : 0 ≤ M) (hn : (S.card : ℝ) ≤ n) (hb : ∀ x ∈ S, norm_T (norm_Phi h R P) (F x) 0 ≤ ENNReal.ofReal M) (φ) :
    norm_T (norm_Phi h R P) (∑ x ∈ S, F x) φ ≤ ENNReal.ofReal (n * M * (1 + norm_PhiY h R P Y φ) ^ 6) := by
  have p : mom_pol 7 (∑ x ∈ S, F x) := stA_pol_sum _ hF
  have d := (stB_reg_sum S dF).dep
  have n0 : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have q0 : 0 ≤ norm_PhiY h R P Y φ := apply_nonneg _ _
  refine (norm_poly_Y h R P (k := 6) p.1 p.2 d φ).trans ?_
  have z : norm_T (norm_Phi h R P) (∑ x ∈ S, F x) 0 ≤ ENNReal.ofReal (n * M) := by
    refine (stB_T_sum _ 0 S fun x hx => (hF x hx).1).trans ((sum_le_card_nsmul _ _ _ hb).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn hM)
  refine (mul_le_mul_left z _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (p := n * M) (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one q0, ENNReal.ofReal_one]

theorem stB_card {L N i : ℕ} [NeZero L] (hi : i ≤ N) (b : st_Blk L N i) : ((st_bl b).card : ℝ) = (L : ℝ) ^ (4 * i) := by
  rw [st_bl_eq, sob_blk_card hi]; push_cast; ring

section W
variable {E : st_Env}
theorem stB_Wb_sum (h1a : Spec1a) (h1c : Spec1c) (h1e : Spec1e) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) (A A' : E.Pot) (x) :
    st_Wb C A A' x = (1 / 2 : ℂ) • ∑ y, st_oml x (st_FC C (st_Vx A x) (st_Vx A' y)) := by
  rw [st_Wb, stB_FC_sum h1a h1c hE hC (h1a E hE A x).1, stB_oml_sum h1e hE x _ fun y => (stB_FC_pol hC (h1a E hE A x).1 (h1a E hE A' y).1).1]
theorem stB_half {p : Seminorm ℝ E.Fld} {F : E.Fn} (hF : ContDiff ℝ ∞ F) (φ) : norm_T p ((1 / 2 : ℂ) • F) φ ≤ norm_T p F φ := by
  rw [stB_T_smul p hF]
  have : ‖(1 / 2 : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; norm_num
  exact mul_le_of_le_one_left' this
theorem stB_Wb_T (h1a : Spec1a) (h1c : Spec1c) (h1e : Spec1e) (hE : E.Ok) (p : Seminorm ℝ E.Fld) {C : st_Cov E.L E.N} (hC : C.PosSemidef) (A A' : E.Pot) (x φ) :
    norm_T p (st_Wb C A A' x) φ ≤ ∑ y, norm_T p (st_oml x (st_FC C (st_Vx A x) (st_Vx A' y))) φ := by
  have sm : ∀ y, ContDiff ℝ ∞ (st_oml x (st_FC C (st_Vx A x) (st_Vx A' y))) := fun y =>
    (stB_oml_pol h1a hE (k := 7) (by norm_num) (stB_FC_pol hC (h1a E hE A x).1 (h1a E hE A' y).1) x).1
  rw [stB_Wb_sum h1a h1c h1e hE hC]
  refine (stB_half ?_ φ).trans (stB_T_sum p φ univ fun y _ => sm y)
  rw [show (∑ y, st_oml x (st_FC C (st_Vx A x) (st_Vx A' y))) = fun φ => ∑ y, st_oml x (st_FC C (st_Vx A x) (st_Vx A' y)) φ by funext φ; simp]
  exact ContDiff.sum fun y _ => sm y
end W

theorem st_2f (h1a : Spec1a) (h1c : Spec1c) (h1e : Spec1e) (h2d : Spec2d) (h2e : Spec2e) : Spec2f := by
  refine st_lvl1_mono (fun _ _ _ _ L _ _ _ C => (1 + (L : ℝ) ^ 4) * C) (fun _ _ _ _ L _ _ _ C h => ?_) ?_ h2d
  · have : (0:ℝ) ≤ (L:ℝ) ^ 4 := by positivity
    nlinarith
  rintro E hE C hC h s A A' φ
  obtain ⟨hΓ, hw, -⟩ := st_2a E hE
  have hN := stB_hjN hE
  have hj : E.j ≤ E.N := by omega
  have L0 := stB_Lpos hE
  have r0 := stB_ra_pos hE s
  have C0 : 0 ≤ C := by linarith
  have n1 := stB_nV_nonneg (E.j + 1) (E.Hp s) A
  have n2 := stB_nV_nonneg (E.j + 1) (E.Hp s) A'
  have n3 := stB_nV_nonneg E.j (E.H s) A
  have n4 := stB_nV_nonneg E.j (E.H s) A'
  have b1 : ∀ x, norm_T (st_Ph E.q E.N E.j (E.H s)) (st_Wb E.w A A' x) 0 ≤ ENNReal.ofReal (C * E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A * E.nv s A') := fun x =>
    (stB_Wb_T h1a h1c h1e hE _ hw A A' x 0).trans (h s A A' x).1
  have b2 : ∀ x, norm_T (st_Ph E.q E.N (E.j + 1) (E.Hp s)) (st_Wb (E.w + E.Γ) A A' x) 0 ≤
      ENNReal.ofReal (C * E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nvp s A * E.nvp s A') := fun x =>
    (stB_Wb_T h1a h1c h1e hE _ (hw.add hΓ) A A' x 0).trans (h s A A' x).2
  have L4 : (0:ℝ) ≤ (E.L : ℝ) ^ 4 := by positivity
  have L4j : (E.L : ℝ) ^ (4 * E.j) ≠ 0 := by positivity
  refine ⟨fun b => ?_, fun b => ?_, fun B => ?_⟩
  · refine (stB_sites _ _ _ (st_bl b) (Y := st_nb 15 b) (fun x _ => (h2e E hE A A' x).1) (fun x hx => ?_) (by positivity) (stB_card hj b).le (fun x _ => b1 x) φ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have := (h2e E hE A A' x).2.2.1; rwa [(st_mem_bl hj).1 hx] at this
    · have q0 : 0 ≤ E.ph s (st_nb 15 b) φ := apply_nonneg _ _
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc _ = C * E.ra s * E.nv s A * E.nv s A' := by field_simp
        _ ≤ _ := by gcongr; nlinarith
  · refine (stB_sites _ _ _ (st_bl b) (Y := st_nb 15 (st_up b)) (fun x _ => (h2e E hE A A' x).2.1) (fun x hx => ?_) (by positivity) (stB_card hj b).le (fun x _ => b2 x) φ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have := (h2e E hE A A' x).2.2.2; rwa [← st_up_bk hN, (st_mem_bl hj).1 hx] at this
    · have q0 : 0 ≤ E.php s (st_nb 15 (st_up b)) φ := apply_nonneg _ _
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc _ = C * E.ra s * E.nvp s A * E.nvp s A' := by field_simp
        _ ≤ _ := by gcongr; nlinarith
  · refine (stB_sites _ _ _ (st_bl B) (Y := st_nb 15 B) (fun x _ => (h2e E hE A A' x).2.1) (fun x hx => ?_) (by positivity) (stB_card hN B).le (fun x _ => b2 x) φ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have := (h2e E hE A A' x).2.2.2; rwa [(st_mem_bl hN).1 hx] at this
    · have q0 : 0 ≤ E.php s (st_nb 15 B) φ := apply_nonneg _ _
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc _ = (E.L : ℝ) ^ 4 * C * E.ra s * E.nvp s A * E.nvp s A' := by rw [show 4 * (E.j + 1) = 4 * E.j + 4 by ring, pow_add]; field_simp
        _ ≤ _ := by gcongr; nlinarith

/-! ### Covariances of potentials -/
section cv
variable {E : st_Env}
theorem stB_heat_VX (h1a : Spec1a) (h1c : Spec1c) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) (c : ℝ) (A : E.Pot) (S : Finset E.Site) :
    st_heat c C (st_VX A S) = ∑ x ∈ S, st_heat c C (st_Vx A x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have := (h1c E hE C hC c 1 0 0 0 (stA_pol_z _) (stA_pol_z _)).1
    simp only [st_VX, sum_empty]
    simpa using this
  | insert i s hi ih =>
    have := (h1c E hE C hC c 1 (st_Vx A i) (st_VX A s) 0 (stA_pol_mono (by norm_num) (h1a E hE A i).1) (stA_pol_mono (by norm_num) (stB_VX_pol h1a hE A s))).1
    simp only [one_smul] at this
    rw [sum_insert hi, ← ih, ← this, st_VX, sum_insert hi]; rfl
theorem stB_E_VX (h1a : Spec1a) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (hE : E.Ok) (A : E.Pot) (S : Finset E.Site) :
    st_E E.Γ (st_VX A S) = st_VX (st_EV E.Γ A) S := by
  obtain ⟨hΓ, -, iΓ, -⟩ := st_2a E hE
  have p5 := stB_VX_pol h1a hE A S
  rw [(h1d E hE E.Γ hΓ).1 _ (stA_pol_mono (by norm_num) p5), stB_heat_VX h1a h1c hE hΓ]
  refine sum_congr rfl fun x _ => ?_
  rw [(h1f E hE E.Γ hΓ iΓ A x).2.1, (h1d E hE E.Γ hΓ).1 _ (stA_pol_mono (by norm_num) (h1a E hE A x).1)]
/-- `Cov[θA(S);θA'(T)]` as a double sum. -/
theorem stB_Cv_sum (h1a : Spec1a) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (hE : E.Ok) (A A' : E.Pot) (S T : Finset E.Site) :
    st_Cv E.Γ (st_VX A S) (st_VX A' T) = ∑ x ∈ S, ∑ y ∈ T, st_FC E.Γ (st_Vx (st_EV E.Γ A) x) (st_Vx (st_EV E.Γ A') y) := by
  have hΓ := (st_2a E hE).1
  rw [(h1d E hE E.Γ hΓ).2 _ _ (stB_VX_pol h1a hE A S) (stB_VX_pol h1a hE A' T), stB_E_VX h1a h1c h1d h1f hE, stB_E_VX h1a h1c h1d h1f hE,
    stB_FC_sum' h1a h1c hE hΓ (stB_VX_pol h1a hE _ T)]
  exact sum_congr rfl fun x _ => stB_FC_sum h1a h1c hE hΓ (h1a E hE _ x).1 _ _
end cv
theorem stB_nvEV (h1a : Spec1a) (h1d : Spec1d) (h2i : Spec2i) : st_lvl0 fun E _ => E.Ok ∧ ∀ (s : Bool) (A : E.Pot), E.nv s (st_EV E.Γ A) ≤ 2 * E.nv s A := by
  refine stB_lvl0_imp ?_ h2i
  rintro E hE C hC h
  refine ⟨hE, fun s A => ?_⟩
  have := (h s _ (Or.inl rfl)).1 A
  rwa [show (fun x => st_locx x (st_heat (1 / 2) E.Γ (st_Vx A x))) = st_EV E.Γ A from funext fun x => by
    rw [st_EV, (h1d E hE E.Γ (st_2a E hE).1).1 _ (stA_pol_mono (by norm_num) (h1a E hE A x).1)]] at this

theorem st_2h (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (h2c : Spec2c) (h2i : Spec2i) : Spec2h := by
  refine st_lvl1_mono (fun _ _ _ _ L _ _ _ C => (1 + 4 * (L : ℝ) ^ 4) * C) (fun _ _ _ _ L _ _ _ C h => ?_) ?_ (st_lvl1_and h2c (st_lvl01 (stB_nvEV h1a h1d h2i)))
  · have : (0:ℝ) ≤ (L:ℝ) ^ 4 := by positivity
    nlinarith
  rintro E hE C hC ⟨⟨C₁, l1, c1, h⟩, C₂, -, -, -, h2⟩ s A B T φ
  obtain ⟨hΓ, -, -, -, R, -⟩ := st_2a E hE
  have hN := stB_hjN hE
  let A₁ := st_EV E.Γ A
  let F : E.Site → E.Fn := fun x => ∑ y ∈ T, st_FC E.Γ (st_Vx A₁ x) (st_Vx A₁ y)
  have e : st_Cv E.Γ (st_Vb A B) (st_VX A T) = ∑ x ∈ st_bl B, F x := stB_Cv_sum h1a h1c h1d h1f hE A A _ _
  have p : ∀ x y, mom_pol 7 (st_FC E.Γ (st_Vx A₁ x) (st_Vx A₁ y)) := fun x y => stB_FC_pol hΓ (h1a E hE A₁ x).1 (h1a E hE A₁ y).1
  have rF : ∀ x ∈ st_bl B, st_Reg (F x) (st_nb 15 B) := fun x hx => by
    have := stB_reg_sum T (F := fun y => st_FC E.Γ (st_Vx A₁ x) (st_Vx A₁ y)) fun y _ => (stB_FC1_nb h1a h1b h1d hE hΓ hN R A₁ A₁ x y).1
    rwa [(st_mem_bl hN).1 hx] at this
  rw [e]
  refine ⟨stB_reg_sum _ rF, ?_⟩
  have L0 := stB_Lpos hE
  have r0 := stB_ra_pos hE s
  have C0 : 0 ≤ C := by linarith
  have n1 := stB_nV_nonneg E.j (E.H s) A
  have n2 := stB_nV_nonneg E.j (E.H s) A₁
  have n3 : E.nv s A₁ ≤ 2 * E.nv s A := h2 s A
  have L4j : (E.L : ℝ) ^ (4 * E.j) ≠ 0 := by positivity
  have L4 : (0:ℝ) ≤ (E.L : ℝ) ^ 4 := by positivity
  refine (stB_sites _ _ _ (st_bl B) (Y := st_nb 15 B) (M := C * E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * (2 * E.nv s A) * (2 * E.nv s A)) (fun x _ => stA_pol_sum _ fun y _ => p x y) rF (by positivity) (stB_card hN B).le (fun x _ => ?_) φ).trans
      (ENNReal.ofReal_le_ofReal ?_)
  · refine (stB_Tp_le hE s (F x) 0).trans ((stB_T_sum _ 0 T fun y _ => (p x y).1).trans ?_)
    refine (sum_le_sum_of_subset (subset_univ T)).trans ((h s A₁ A₁ x).trans (ENNReal.ofReal_le_ofReal ?_))
    gcongr
  · have q0 : 0 ≤ E.php s (st_nb 15 B) φ := apply_nonneg _ _
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc _ = 4 * (E.L : ℝ) ^ 4 * C * E.ra s * E.nv s A * E.nv s A := by rw [mul_add, pow_add]; field_simp; ring
      _ ≤ _ := by gcongr; linarith
end Rg
