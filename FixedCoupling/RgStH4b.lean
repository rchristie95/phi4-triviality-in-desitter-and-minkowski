import FixedCoupling.RgStH4
/-!
# Package 8, file 4b: 8e
-/
open Finset
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
/-- `∏_b (1 + ‖φ‖_{Φ(b^□)})`. -/
noncomputable def stH_Pi (s : Bool) (Y : Finset E.Bk) (φ : E.Fld) : ℝ := ∏ b ∈ Y, (1 + E.ph s (st_nb 15 b) φ)
theorem stH_ph_nn (s : Bool) (Y) (φ : E.Fld) : 0 ≤ E.ph s Y φ := apply_nonneg _ _
theorem stH_ph_seg (s : Bool) (Y) (φ : E.Fld) (t : unitInterval) : E.ph s Y ((t : ℝ) • φ) ≤ E.ph s Y φ := stH_semi_le _ t φ
theorem stH_Pi_one (s : Bool) (Y : Finset E.Bk) (φ : E.Fld) : 1 ≤ stH_Pi s Y φ :=
  one_le_prod₀ fun b _ => by linarith [stH_ph_nn (E := E) s (st_nb 15 b) φ]
theorem stH_Pi_seg (s : Bool) (Y : Finset E.Bk) (φ : E.Fld) (t : unitInterval) : stH_Pi s Y ((t : ℝ) • φ) ≤ stH_Pi s Y φ :=
  prod_le_prod₀ (fun b _ => by linarith [stH_ph_nn (E := E) s (st_nb 15 b) ((t : ℝ) • φ)]) fun b _ => by linarith [stH_ph_seg (E := E) s (st_nb 15 b) φ t]
theorem stH_le_Pi (s : Bool) {Y : Finset E.Bk} {b} (hb : b ∈ Y) (φ : E.Fld) : 1 + E.ph s (st_nb 15 b) φ ≤ stH_Pi s Y φ := by
  classical
  rw [stH_Pi, ← mul_prod_erase Y _ hb]
  exact le_mul_of_one_le_right (by linarith [stH_ph_nn (E := E) s (st_nb 15 b) φ]) (one_le_prod₀ fun b _ => by linarith [stH_ph_nn (E := E) s (st_nb 15 b) φ])
/-- Sum of `V(b)` over a small polymer. -/
theorem stH_T_sumb {s : Bool} {φ : E.Fld} {Y : Finset E.Bk} (hY : Y.card ≤ 16) {f : E.Bk → E.Fn} (hf : ∀ b ∈ Y, ContDiff ℝ ∞ (f b)) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ b ∈ Y, E.T' s (f b) φ ≤ ENNReal.ofReal (D * (1 + E.ph s (st_nb 15 b) φ) ^ 4)) :
    E.T' s (fun ψ => ∑ b ∈ Y, f b ψ) φ ≤ ENNReal.ofReal (16 * D * stH_Pi s Y φ ^ 4) := by
  have hp : ∀ b : E.Bk, 0 ≤ 1 + E.ph s (st_nb 15 b) φ := fun b => by linarith [stH_ph_nn (E := E) s (st_nb 15 b) φ]
  refine (stH_T_sum Y hf (fun b _ => mul_nonneg hD (pow_nonneg (hp b) 4)) h).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (sum_le_card_nsmul Y _ (D * stH_Pi s Y φ ^ 4) fun b hb => ?_).trans ?_
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp b) (stH_le_Pi s hb φ) 4) hD
  · have : (Y.card : ℝ) ≤ 16 := by exact_mod_cast hY
    have h2 : 0 ≤ D * stH_Pi s Y φ ^ 4 := mul_nonneg hD (by positivity)
    rw [nsmul_eq_mul]; nlinarith
/-- The bounds of `β` and of `I^Y`. -/
theorem stH_be_T (h1a : Spec1a) (hE : E.Ok) {V : E.Pot} {s : Bool} {C₁ : ℝ} (hC : 1 ≤ C₁)
    (F1 : ∀ (b : E.Bk) φ, E.T' s (st_Vb (st_drop V) b) φ ≤ ENNReal.ofReal (C₁ * (1 + E.ph s (st_nb 15 b) φ) ^ 4))
    {Y : Finset E.Bk} (hY : Y.card ≤ 16) (φ : E.Fld) : E.T' s (stH_be V Y) φ ≤ ENNReal.ofReal ((1 + 16 * C₁) ^ 2 * stH_Pi s Y φ ^ 8) := by
  have rv := stH_v_reg h1a hE V Y
  have hP := stH_Pi_one s Y φ
  have bv : E.T' s (stH_v V Y) φ ≤ ENNReal.ofReal (16 * C₁ * stH_Pi s Y φ ^ 4) := by
    have e : stH_v V Y = fun ψ => ∑ b ∈ Y, st_Vb (st_drop V) b ψ := by funext ψ; simp [stH_v]
    rw [e]
    exact stH_T_sumb hY (fun b _ => (stF_Vb_reg h1a hE (stC_ok hE).1 _ b).smooth) (by linarith) fun b _ => F1 b φ
  set x := 16 * C₁ * stH_Pi s Y φ ^ 4 with hx
  have x0 : 0 ≤ x := by positivity
  have b1 : E.T' s (fun ψ => (1 / 2 : ℂ) * (stH_v V Y ψ * stH_v V Y ψ)) φ ≤ ENNReal.ofReal (‖(1 / 2 : ℂ)‖ * (x * x)) :=
    stH_T_cmul (rv.smooth.mul rv.smooth) _ (stH_T_mul rv.smooth.contDiffAt rv.smooth.contDiffAt x0 bv bv)
  have b2 : E.T' s (fun ψ => (1 : ℂ) + stH_v V Y ψ) φ ≤ ENNReal.ofReal (1 + x) :=
    stH_T_add contDiff_const rv.smooth zero_le_one x0 (by rw [stH_T_const, norm_one]) bv
  have e : stH_be V Y = fun ψ => ((1 : ℂ) + stH_v V Y ψ) + (1 / 2 : ℂ) * (stH_v V Y ψ * stH_v V Y ψ) := by funext ψ; simp only [stH_be]; ring
  rw [e]
  refine (stH_T_add (contDiff_const.add rv.smooth) (contDiff_const.mul (rv.smooth.mul rv.smooth)) (by positivity) (by positivity) b2 b1).trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 : 1 ≤ stH_Pi s Y φ ^ 4 := one_le_pow₀ hP
  have : 1 + x ≤ (1 + 16 * C₁) * stH_Pi s Y φ ^ 4 := by rw [hx]; nlinarith
  calc _ ≤ (1 + x) ^ 2 := by norm_num; nlinarith
    _ ≤ ((1 + 16 * C₁) * stH_Pi s Y φ ^ 4) ^ 2 := by gcongr
    _ = _ := by ring
theorem stH_IY_T (h1a : Spec1a) (h2e : Spec2e) (hE : E.Ok) {V : E.Pot} {s : Bool} {C₂ : ℝ} (hC : 1 ≤ C₂)
    (F2 : ∀ (b : E.Bk) φ, ENNReal.ofReal ((1 + E.ph s (st_nb 15 b) φ) ^ 8) * E.T' s (st_I E.w (st_drop V) b) φ ≤ ENNReal.ofReal (C₂ * E.R s 1 {b} φ))
    {Y : Finset E.Bk} (hY : Y.card ≤ 16) (φ : E.Fld) :
    ENNReal.ofReal (stH_Pi s Y φ ^ 8) * E.T' s (stH_IY V Y) φ ≤ ENNReal.ofReal (C₂ ^ 16 * E.R s 1 Y φ) := by
  have e : stH_IY V Y = fun ψ => ∏ b ∈ Y, st_I E.w (st_drop V) b ψ := by funext ψ; simp [stH_IY]
  rw [e, stH_Pi, ← prod_pow]
  refine (stH_T_prod Y (fun b _ => (stF_Iw_reg h1a h2e hE _ b).smooth) (fun b _ => by positivity) (fun b _ => mul_nonneg (by linarith) (stH_R_pos s 1 {b} φ).le)
    fun b _ => F2 b φ).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [prod_mul_distrib, prod_const, ← stH_R_prod]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hY) (stH_R_pos s 1 Y φ).le
/-- Cancel a weight `≥ 0`. -/
theorem stH_ofR_mul {x c a : ℝ} (hc : 0 ≤ c) {I B : ℝ≥0∞} (hI : ENNReal.ofReal x * I ≤ ENNReal.ofReal a) (hB : B ≤ ENNReal.ofReal (c * x)) :
    I * B ≤ ENNReal.ofReal (c * a) := by
  calc I * B ≤ I * ENNReal.ofReal (c * x) := by gcongr
    _ = ENNReal.ofReal c * (ENNReal.ofReal x * I) := by rw [ENNReal.ofReal_mul hc]; ring
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal a := by gcongr
    _ = _ := (ENNReal.ofReal_mul hc).symm

theorem stH_Tp_mul0 (s : Bool) {F G : E.Fn} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (φ : E.Fld) : E.Tp s (F * G) φ ≤ E.Tp s F φ * E.Tp s G φ := by
  unfold st_Env.Tp; exact norm_T_mul_le _ hF hG φ
theorem stH_Tp_mul (hE : E.Ok) (s : Bool) {F G : E.Fn} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (φ : E.Fld) : E.Tp s (F * G) φ ≤ E.T' s F φ * E.Tp s G φ :=
  (stH_Tp_mul0 s hF hG φ).trans (mul_le_mul_left ((st_5h E hE).2.2.2.2.1 s F φ) _)
theorem stH_Tp_add (s : Bool) {F G : E.Fn} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (φ : E.Fld) : E.Tp s (F + G) φ ≤ E.Tp s F φ + E.Tp s G φ := by
  unfold st_Env.Tp; exact norm_T_add_le _ hF hG φ
set_option maxHeartbeats 300000 in
/-- 8e for one environment. -/
theorem stH_8e (h1a : Spec1a) (h1g : Spec1g) (h1k : Spec1k) (h2a : Spec2a) (h2e : Spec2e) (h3b : Spec3b) (h3c : Spec3c) (hE : E.Ok) {V : E.Pot} {k : E.Act}
    (hk : st_Adm k) (hkn : st_nK E.q 1 E.g k ≤ 1) {Y : Finset E.Bk} (hY : Small E.G Y) (s : Bool) {C₁ C₂ C₃ : ℝ} (hC1 : 1 ≤ C₁) (hC2 : 1 ≤ C₂) (hC3 : 1 ≤ C₃)
    (F1 : ∀ (b : E.Bk) φ, E.T' s (st_Vb (st_drop V) b) φ ≤ ENNReal.ofReal (C₁ * (1 + E.ph s (st_nb 15 b) φ) ^ 4))
    (F2 : ∀ (b : E.Bk) φ, ENNReal.ofReal ((1 + E.ph s (st_nb 15 b) φ) ^ 8) * E.T' s (st_I E.w (st_drop V) b) φ ≤ ENNReal.ofReal (C₂ * E.R s 1 {b} φ))
    (F3 : ∀ F : E.Fn, st_Reg F (st_sq Y) → ∀ φ, E.Tp s (F - st_VX (st_LocX Y F) (st_sites Y)) φ ≤
      ENNReal.ofReal (C₃ * (E.L : ℝ)⁻¹ ^ 5 * (1 + E.php s (st_sq Y) φ) ^ 5) * ⨆ t : unitInterval, E.T' s F ((t : ℝ) • φ)) (φ : E.Fld) :
    E.Tp s (E.Lin1 V k Y) φ ≤ ENNReal.ofReal (3 * C₃ * ((1 + 16 * C₁) ^ 2 * C₂ ^ 16) * (E.L : ℝ)⁻¹ ^ 5 * E.lam s 1 * (1 + E.php s (st_sq Y) φ) ^ 50 * E.R s 2 Y φ) := by
  have rI := stH_IY_reg h1a h2e hE V Y
  have rb := stH_be_reg h1a hE V Y
  have rk : st_Reg (k Y) (st_sq Y) := stF_adm_reg hk hY.1
  have hlam := stH_lam_nn hE s zero_le_one
  have hkT : ∀ φ, E.T' s (k Y) φ ≤ ENNReal.ofReal (E.lam s 1 * E.R s 1 Y φ) := fun φ => by
    have := stH_k_T hE zero_le_one (by rwa [ENNReal.ofReal_one]) hY.1 s φ
    rwa [stH_A_small 1 hY, mul_one] at this
  have bI := stH_IY_T h1a h2e hE hC2 F2 hY.2
  have bb := stH_be_T h1a hE hC1 F1 hY.2
  set D := (1 + 16 * C₁) ^ 2 with hD
  have D1 : 1 ≤ D := one_le_pow₀ (by linarith)
  have G1 := stH_Gr_one s Y φ
  have R1 := stH_R_pos s 1 Y φ
  have hL : 0 ≤ (E.L : ℝ)⁻¹ := by positivity
  have hp : 0 ≤ E.php s (st_sq Y) φ := apply_nonneg _ _
  have C16 : 1 ≤ C₂ ^ 16 := one_le_pow₀ hC2
  set Z := C₃ * (E.L : ℝ)⁻¹ ^ 5 * (1 + E.php s (st_sq Y) φ) ^ 5 with hZ
  have Z0 : 0 ≤ Z := by positivity
  -- first function
  have rA : st_Reg (1 - stH_IY V Y * stH_be V Y) (st_sq Y) := stF_Reg_sub stF_Reg_one (stF_Reg_mul rI rb)
  have sA : ∀ t : unitInterval, E.T' s (1 - stH_IY V Y * stH_be V Y) ((t : ℝ) • φ) ≤ ENNReal.ofReal (2 * (D * C₂ ^ 16) * stH_Gr E s Y φ) := fun t => by
    have h1 : E.T' s (stH_IY V Y * stH_be V Y) ((t : ℝ) • φ) ≤ ENNReal.ofReal (D * (C₂ ^ 16 * E.R s 1 Y ((t : ℝ) • φ))) :=
      (norm_T_mul_le _ rI.smooth rb.smooth _).trans (stH_ofR_mul (by positivity) (bI _) (bb _))
    have h2 := stH_R_seg hE s Y φ t
    refine (stH_T_sub (contDiff_const (c := (1 : ℂ))) (rI.smooth.mul rb.smooth) zero_le_one (mul_nonneg (by linarith) (mul_nonneg (by linarith) (stH_R_pos _ _ _ _).le))
      ((stH_T_const (1 : ℂ)).trans (by rw [norm_one])).le h1).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : D * (C₂ ^ 16 * E.R s 1 Y ((t : ℝ) • φ)) ≤ D * (C₂ ^ 16 * stH_Gr E s Y φ) := by gcongr
    have h4 : 1 ≤ D * C₂ ^ 16 * stH_Gr E s Y φ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le D1 C16) G1
    linarith
  have tA : E.Tp s ((1 - stH_IY V Y * stH_be V Y) - st_VX (st_LocX Y (1 - stH_IY V Y * stH_be V Y)) (st_sites Y)) φ ≤
      ENNReal.ofReal (Z * (2 * (D * C₂ ^ 16) * stH_Gr E s Y φ)) := by
    rw [ENNReal.ofReal_mul Z0]; exact (F3 _ rA φ).trans (mul_le_mul_right (iSup_le sA) _)
  -- second function
  have rB : st_Reg (stH_be V Y * k Y) (st_sq Y) := stF_Reg_mul rb rk
  have sB : ∀ t : unitInterval, E.T' s (stH_be V Y * k Y) ((t : ℝ) • φ) ≤ ENNReal.ofReal (D * stH_Pi s Y φ ^ 8 * (E.lam s 1 * stH_Gr E s Y φ)) := fun t => by
    refine (stH_T_mul rb.smooth.contDiffAt rk.smooth.contDiffAt (by have := stH_Pi_one s Y ((t : ℝ) • φ); positivity) (bb _) (hkT _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := stH_R_seg hE s Y φ t
    have h3 := stH_Pi_seg s Y φ t
    have h4 := stH_Pi_one s Y ((t : ℝ) • φ)
    have h5 := stH_R_pos s 1 Y ((t : ℝ) • φ)
    gcongr
  have tB : E.Tp s ((stH_be V Y * k Y) - st_VX (st_LocX Y (stH_be V Y * k Y)) (st_sites Y)) φ ≤
      ENNReal.ofReal (Z * D * E.lam s 1 * stH_Gr E s Y φ * stH_Pi s Y φ ^ 8) := by
    refine (F3 _ rB φ).trans ((mul_le_mul_right (iSup_le sB) _).trans ?_)
    rw [← ENNReal.ofReal_mul Z0]; exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have sm : ∀ F : E.Fn, st_Reg F (st_sq Y) → ContDiff ℝ ∞ (F - st_VX (st_LocX Y F) (st_sites Y)) := fun F hF =>
    hF.smooth.sub (by
      rw [st_VX_sites (stC_ok hE).1]
      exact (stF_Reg_sum (Y := Set.univ) Y _ fun b _ => stF_Reg_mono (stF_Vb_reg h1a hE (stC_ok hE).1 _ b) (Set.subset_univ _)).smooth)
  have P1 := (stH_Tp_mul hE s rk.smooth (sm _ rA) φ).trans (mul_le_mul' (hkT φ) tA)
  have P2 := (stH_Tp_mul hE s rI.smooth (sm _ rB) φ).trans (stH_ofR_mul (by positivity) (bI φ) tB)
  rw [← stH_Lin1_drop h1g h1k h2a h2e hE V hk hY, stH_Lin1_split h1a h2e h3b h3c hE V hk hY]
  refine (stH_Tp_add s (rk.smooth.mul (sm _ rA)) (rI.smooth.mul (sm _ rB)) φ).trans ((add_le_add P1 P2).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h50 : (1 + E.php s (st_sq Y) φ) ^ 5 ≤ (1 + E.php s (st_sq Y) φ) ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hGR := stH_Gr_mul hE s Y φ
  calc _ = 3 * C₃ * (D * C₂ ^ 16) * (E.L : ℝ)⁻¹ ^ 5 * E.lam s 1 * (1 + E.php s (st_sq Y) φ) ^ 5 * (stH_Gr E s Y φ * E.R s 1 Y φ) := by rw [hZ]; ring
    _ ≤ _ := by gcongr
/-- 8e. -/
theorem st_8e (h1a : Spec1a) (h1g : Spec1g) (h1j : Spec1j) (h1k : Spec1k) (h2a : Spec2a) (h2e : Spec2e) (h3b : Spec3b) (h3c : Spec3c) (h3e : Spec3e) (h4e : Spec4e) : Spec8e := by
  refine st_lvl0_mono (fun C => 3 * C * ((1 + 16 * (17 * C)) ^ 2 * C ^ 16)) (fun C hC => ?_) (fun E hE C hC H hj V hV k hk hkn Y hY s φ => ?_)
    (st_lvl0_and h1j (st_lvl0_and (h4e 8) (st_lvl0_and h3e stH_nv)))
  · have a : 1 ≤ (1 + 16 * (17 * C)) ^ 2 := one_le_pow₀ (by linarith)
    have b : 1 ≤ C ^ 16 := one_le_pow₀ hC
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_mul_of_one_le_of_one_le a b)
  obtain ⟨⟨C₁, c1, c1', F1⟩, _, m0, m1, ⟨C₂, c2, c2', F2⟩, _, n0, n1, ⟨C₃, c3, c3', F3⟩, _, _, _, F4⟩ := H
  have hV' := stH_drop_Gd hE hV
  have k2 : C₂ ≤ C := c2'.trans m1
  have k3 : C₃ ≤ C := c3'.trans (n1.trans m1)
  have hL : 0 ≤ (E.L : ℝ)⁻¹ := by positivity
  refine stH_8e h1a h1g h1k h2a h2e h3b h3c hE hk hkn hY s (by linarith) hC hC (fun b φ => ?_) (fun b φ => ?_) (fun F hF φ => ?_) φ
  · refine (((F1 s).2 _ φ).2.2.1 b).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := F4 _ hV' s
    have h0 : 0 ≤ E.nv s (st_drop V) := norm_nonneg _
    have hp := stH_ph_nn (E := E) s (st_nb 15 b) φ
    have : C₁ * E.nv s (st_drop V) ≤ 17 * C := by nlinarith
    gcongr
  · have hR := stH_R_pos s 1 {b} φ
    refine (mul_le_mul_right le_self_add _).trans ((F2 hj _ hV' b s φ).trans (ENNReal.ofReal_le_ofReal ?_))
    gcongr
  · have hp : 0 ≤ E.php s (st_sq Y) φ := apply_nonneg _ _
    refine (F3 s Y hY F hF φ).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    gcongr
end Rg
