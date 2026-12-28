import FixedCoupling.RgStB4a
/-!
# Package 2, part 4b: the bound of `W` by induction over the scales (Spec2d)
`stB_step`: one step, for any `E`; the induction runs over `stB_at E i`, `i ≤ j`, and the last step uses `E` itself.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

theorem stB_ENN {K : ℝ} (hK : 0 < K) {x y : ℝ≥0∞} (h : ∀ M : ℝ, 0 ≤ M → x ≤ ENNReal.ofReal M → y ≤ ENNReal.ofReal (K * M)) : y ≤ ENNReal.ofReal K * x := by
  by_cases hx : x = ⊤
  · rw [hx, ENNReal.mul_top (by simpa using hK)]; exact le_top
  · have := h x.toReal ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hx])
    rwa [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal hx] at this

section small
variable {E : st_Env}
theorem stB_oml_add (h1e : Spec1e) (hE : E.Ok) (x : E.Site) {F G : E.Fn} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    st_oml x (F + G) = st_oml x F + st_oml x G := by
  have := (h1e E hE x).2.1 1 F G hF.contDiffAt hG.contDiffAt
  rw [one_smul, one_smul] at this
  simp only [st_oml, this]
  have e : st_Vx (fun _ => st_locx x F + st_locx x G) x = st_Vx (fun _ => st_locx x F) x + st_Vx (fun _ => st_locx x G) x :=
    st_Vx_add (fun _ => st_locx x F) (fun _ => st_locx x G) x
  rw [e]; ring
theorem stB_oml_zero (h1e : Spec1e) (hE : E.Ok) (x : E.Site) : st_oml x (0 : E.Fn) = 0 := by
  have := stB_oml_add h1e hE x (F := (0 : E.Fn)) (G := 0) contDiff_const contDiff_const
  rw [add_zero] at this
  simpa using this
theorem stB_oml_sum (h1e : Spec1e) (hE : E.Ok) (x : E.Site) {ι : Type*} (s : Finset ι) {F : ι → E.Fn} (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    st_oml x (∑ i ∈ s, F i) = ∑ i ∈ s, st_oml x (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stB_oml_zero h1e hE x
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, stB_oml_add h1e hE x (hF i) ?_, ih]
    rw [show (∑ m ∈ s, F m) = fun φ => ∑ m ∈ s, F m φ by funext φ; simp]
    exact ContDiff.sum fun m _ => hF m
theorem stB_L2 (hE : E.Ok) : (2:ℝ) ≤ E.L := by exact_mod_cast (by norm_num : 2 ≤ 81).trans hE.sc.hL
theorem stB_Hp_le' (hE : E.Ok) (s : Bool) : (E.Hp s : ℝ) ≤ 2 / E.L * E.H s := by
  obtain ⟨r, r1, r2, e⟩ := stB_Hp hE s
  have := stB_Lpos hE; have := stB_H_pos hE s
  rw [e, div_mul_eq_mul_div]; gcongr
theorem stB_Hp_le (hE : E.Ok) (s : Bool) : E.Hp s ≤ E.H s := by
  have h := stB_Hp_le' hE s
  have h1 := stB_L2 hE; have h2 := stB_H_pos hE s
  have : (2:ℝ) / E.L ≤ 1 := (div_le_one (by linarith)).2 h1
  have : (E.Hp s : ℝ) ≤ E.H s := h.trans (by nlinarith)
  exact_mod_cast this
/-- The norm of scale `j+1` is smaller. -/
theorem stB_Tp_le (hE : E.Ok) (s : Bool) (F : E.Fn) (φ) : E.Tp s F φ ≤ E.T' s F φ := by
  refine norm_T_mono_Phi (by exact_mod_cast (stB_H_pos hE s).ne') (by exact_mod_cast (stB_Hp_pos hE s).ne') (stB_Hp_le hE s) ?_ _ F φ
  exact_mod_cast Nat.pow_le_pow_right (NeZero.pos E.L) (by omega)
/-- One pair, for any covariance of range `r`. -/
theorem stB_FC1_reg (h1a : Spec1a) (h1b : Spec1b) (h1d : Spec1d) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) {r : ℝ} (r0 : 0 ≤ r)
    (hR : st_Range C r) (A A' : E.Pot) (x y) : st_Reg (st_FC C (st_Vx A x) (st_Vx A' y)) (stB_ball (r + 3) x) := by
  by_cases hy : y ∈ stB_ball (r + 2) x
  · refine stB_FC_reg h1b hE hC (h1a E hE A x).1 (h1a E hE A' y).1 (stB_reg_mono (h1a E hE A x).2 (stB_ball_mono (by linarith) x))
      (stB_reg_mono (h1a E hE A' y).2 fun z hz => ?_)
    exact stB_ball_mono (by linarith) x (stB_ball_tri hy hz)
  · rw [stB_FC_zero h1b h1d hE hC (h1a E hE A x).1 (h1a E hE A' y).1 (h1a E hE A x).2.dep (h1a E hE A' y).2.dep (stB_far hR hy)]
    exact stB_reg_zero
theorem stB_FC1_nb (h1a : Spec1a) (h1b : Spec1b) (h1d : Spec1d) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) {i : ℕ} (hi : i ≤ E.N)
    (hR : st_Range C ((E.L : ℝ) ^ i / 2)) (A A' : E.Pot) (x y) :
    st_Reg (st_FC C (st_Vx A x) (st_Vx A' y)) (st_nb 15 (st_bk i x : st_Blk E.L E.N i)) ∧ stB_ball 1 x ⊆ st_nb 15 (st_bk i x : st_Blk E.L E.N i) := by
  have l1 : (1:ℝ) ≤ (E.L : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast NeZero.pos E.L)
  exact ⟨stB_reg_mono (stB_FC1_reg h1a h1b h1d hE hC (by positivity) hR A A' x y) (stB_ball_nb hi 15 (by push_cast; linarith) x),
    stB_ball_nb hi 15 (by push_cast; linarith) x⟩
end small

/-- Term 1: `(1 - Loc_x) E₊θ` contracts by as much as we want per volume factor. -/
theorem stB_term1 (h1b : Spec1b) (h3f : Spec3f) : st_lvl0 fun E C => ∀ (s : Bool) (x : E.Site) (F : E.Fn),
    mom_pol 9 F → st_Reg F (st_nb 15 (st_bk E.j x : E.Bk)) →
    E.Tp s (st_oml x (st_heat (1 / 2) E.Γ F)) 0 ≤ ENNReal.ofReal (1 / (2048 * (E.L : ℝ) ^ 4)) * E.T' s F 0 := by
  refine stB_lvl0_imp ?_ (st_lvl0_L (fun C _ _ _ => ⌈2048 * C ^ 2⌉₊) (st_lvl0_and stB_heat_near h3f))
  rintro E hE C hC ⟨⟨⟨C₁, l1, c1, -, -, h1⟩, C₂, l2, c2, h2⟩, hL⟩ s x F hF rF
  have hL' : 2048 * C ^ 2 ≤ E.L := (Nat.le_ceil _).trans (by exact_mod_cast hL)
  have L0 := stB_Lpos hE
  have hΓ := (st_2a E hE).1
  have g1 := stB_heat_reg h1b hE hΓ (1 / 2) (stA_pol_mono (by norm_num) hF) rF
  have hN : E.j ≤ E.N := by have := stB_hjN hE; omega
  have a := h2 E.j le_rfl x _ g1 (E.H s) (E.Hp s) (by exact_mod_cast stB_H_pos hE s) (by exact_mod_cast stB_Hp_pos hE s) (stB_Hp_le' hE s)
  have b := (h1 s (1 / 2) (by norm_num [abs_of_pos]) (st_bk E.j x) F (stB_dep_mono rF.dep fun y hy => by
    rw [st_mem_nb hN] at hy ⊢
    rw [bnd_mem_box] at hy ⊢
    obtain ⟨z, hz, h⟩ := hy
    exact ⟨z, fun i => (hz i).trans (by push_cast), h⟩) 0).1 hF
  refine a.trans ((mul_le_mul_right b _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc _ ≤ C * (E.L : ℝ)⁻¹ ^ 5 * C := by gcongr
    _ = (2048 * C ^ 2) / (2048 * (E.L : ℝ) ^ 5) := by field_simp
    _ ≤ E.L / (2048 * (E.L : ℝ) ^ 5) := by gcongr
    _ = _ := by field_simp

/-- `1 - Loc_x` at scale `j+1` for the pieces with `Γ₊`. -/
theorem stB_term2 (h1a : Spec1a) (h1b : Spec1b) (h1d : Spec1d) (h2c : Spec2c) (h3j : Spec3j) : st_lvl1 fun E C => ∀ (s : Bool) (A A' : E.Pot) x,
    ∑ y, E.Tp s (st_oml x (st_FC E.Γ (st_Vx A x) (st_Vx A' y))) 0 ≤ ENNReal.ofReal (C * (E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nvp s A * E.nvp s A')) := by
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => 256 * C ^ 2) (fun _ _ _ _ _ _ _ _ C h => by nlinarith) ?_ (st_lvl1_and h2c (st_lvl01 h3j))
  rintro E hE C hC ⟨⟨C₁, l1, c1, h1⟩, C₂, l2, c2, h2⟩ s A A' x
  obtain ⟨hΓ, -, -, -, R, -⟩ := st_2a E hE
  have hN := stB_hjN hE
  have step : ∀ y, E.Tp s (st_oml x (st_FC E.Γ (st_Vx A x) (st_Vx A' y))) 0 ≤ ENNReal.ofReal C₂ * E.T' s (st_FC E.Γ (st_Vx A x) (st_Vx A' y)) 0 := fun y => by
    have r := (stB_FC1_nb h1a h1b h1d hE hΓ hN R A A' x y).1
    refine le_trans (stB_ENN (by linarith) fun M hM hx => ?_) (mul_le_mul_right (stB_Tp_le hE s _ _) _)
    exact (h2 (E.j + 1) le_rfl x _ r (E.Hp s) (by exact_mod_cast stB_Hp_pos hE s) M hM hx).2
  refine (sum_le_sum fun y _ => step y).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_right (h1 s A A' x) _).trans ?_
  have := stB_nV_nonneg E.j (E.H s) A
  have := stB_nV_nonneg E.j (E.H s) A'
  have := stB_nV_nonneg (E.j + 1) (E.Hp s) A
  have := stB_nV_nonneg (E.j + 1) (E.Hp s) A'
  have := stB_Lpos hE
  have := stB_ra_pos hE s
  rw [← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ C * (C * E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * (16 * E.nvp s A) * (16 * E.nvp s A')) := by
        gcongr
        · exact (stB_nvp hE s A).2
        · exact (stB_nvp hE s A').2
    _ = _ := by ring
end Rg
