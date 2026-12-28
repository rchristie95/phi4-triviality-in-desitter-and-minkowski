import FixedCoupling.RgStG2
import FixedCoupling.RgStC4
/-!
# Package 7: the difference `δI(b)` in any norm weaker than that of scale `j` (for 7p and 7d)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

theorem stG_heat_zero {L N : ℕ} [NeZero L] (c : ℝ) (F : st_Fn L N) : st_heat c 0 F = F := by
  have h : ∀ G : st_Fn L N, mom_Dl (0 : st_Cov L N) G = 0 := fun G => by funext φ; simp [mom_Dl]
  funext φ
  unfold st_heat mom_eDl
  rw [sum_eq_single 0]
  · simp
  · intro m _ hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Function.iterate_succ_apply', h]; simp
  · simp
theorem stG_FC_zero {L N : ℕ} [NeZero L] (A A' : st_Fn L N) : st_FC 0 A A' = 0 := by
  unfold st_FC; simp only [stG_heat_zero, sub_self]
theorem stG_WB_zero {L N j : ℕ} [NeZero L] (A : st_Pot L N) (b : st_Blk L N j) : st_WB 0 A b = 0 := by
  have : ∀ x, st_W 0 A x = 0 := fun x => by
    unfold st_W st_Wb
    rw [stG_FC_zero, show st_oml x (0 : st_Fn L N) = 0 from ?_, smul_zero]
    unfold st_oml st_locx
    rw [stC_loc_zero]
    funext φ; simp [st_Vx]
  unfold st_WB; simp [this]
theorem stG_w0 (E : st_Env) (h : E.j = 0) : E.w = 0 := by simp [st_Env.w, st_wj, h]

/-- One factor of `E.Sup` (with `q = 1`, `r = 6`); at `ℓ` without the regulator. -/
noncomputable def stG_Sv (E : st_Env) (s : Bool) (b : E.Bk) (φ ζ : E.Fld) (t : unitInterval) : ℝ :=
  (if s then E.R true 1 {b} (φ + (t : ℝ) • ζ) else 1) * Real.exp (1 * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ (6 : ℝ) * (1 + E.nz (E.j + 1) b ζ) ^ (6 : ℝ)
/-- What depends on `φ` only. -/
noncomputable def stG_U (E : st_Env) (s : Bool) (b : E.Bk) (φ : E.Fld) : ℝ := if s then Real.exp (2 * E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2) else 1

theorem stG_nz0 (E : st_Env) (i : ℕ) (b : E.Bk) (ζ : E.Fld) : 0 ≤ E.nz i b ζ := apply_nonneg _ _
theorem stG_U1 {E : st_Env} (hE : E.Ok) (s : Bool) (b : E.Bk) (φ : E.Fld) : 1 ≤ stG_U E s b φ := by
  have := hE.g0; unfold stG_U; split_ifs
  · exact Real.one_le_exp (by positivity)
  · exact le_rfl

/-- `e^{-V_t(b)}` with a power of the field; the tail of `E.Sup` is kept. -/
theorem stG_Sv_ge {E : st_Env} (_ : E.Ok) {s : Bool} {b : E.Bk} {φ ζ : E.Fld} (t : unitInterval) {R x : ℝ} {k : ℕ} (hk : k ≤ 6)
    (hR : 0 ≤ R) (hR' : R ≤ if s then E.R true 1 {b} (φ + (t : ℝ) • ζ) else 1) (hx : x ≤ 1) :
    R * Real.exp (x * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ k ≤ stG_Sv E s b φ ζ t := by
  have n0 := stG_nz0 E E.j b ζ
  have n1 := stG_nz0 E (E.j + 1) b ζ
  unfold stG_Sv
  have h1 : (1 : ℝ) ≤ (1 + E.nz (E.j + 1) b ζ) ^ (6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h2 : (1 + E.nz E.j b ζ) ^ k ≤ (1 + E.nz E.j b ζ) ^ (6 : ℝ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hk)
  have h3 := hR.trans hR'
  calc _ ≤ (if s then E.R true 1 {b} (φ + (t : ℝ) • ζ) else 1) * Real.exp (1 * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ (6 : ℝ) := by gcongr
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h1

theorem stG_ofReal_iSup_le {I : Type*} {K : ℝ} (hK : 0 ≤ K) {f : I → ℝ≥0∞} {g : I → ℝ} (h : ∀ t, f t ≤ ENNReal.ofReal (K * g t)) :
    ⨆ t, f t ≤ ENNReal.ofReal K * ⨆ t, ENNReal.ofReal (g t) := by
  rw [ENNReal.mul_iSup]
  exact iSup_mono fun t => (h t).trans_eq (ENNReal.ofReal_mul hK)

/-- `ε(h) ≤ 1` for small `g`. -/
theorem stG_ep_small {Φ : st_Env → ℝ → Prop} (h : st_lvl1 Φ) : st_lvl1 fun E C => Φ E C ∧ ∀ s, E.ep s ≤ 2 * E.g ^ (1 / 4 : ℝ) ∧ E.ep s ≤ 1 := by
  refine st_lvl1_imp ?_ (st_lvl1_g (fun _ _ _ _ _ _ _ B => if 0 < B then (4 + 4 * B)⁻¹ ^ 4 else 1) (fun _ _ _ _ _ _ _ B => by split_ifs <;> positivity) h)
  rintro E hE C hC ⟨h1, h2⟩
  have hB := hE.B1; have h0 := hE.g0; have g1 := hE.g1
  rw [ite_eq_left (by linarith)] at h2
  have k : (4 + 4 * E.B) * E.g ^ (1 / 4 : ℝ) ≤ 1 := by
    have : E.g ^ (1 / 4 : ℝ) ≤ (4 + 4 * E.B)⁻¹ := by
      refine (Real.rpow_le_rpow h0.le h2 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc _ ≤ (4 + 4 * E.B) * (4 + 4 * E.B)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have e1 : E.g ^ (1 / 2 : ℝ) ≤ E.g ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 g1 (by norm_num)
  have e2 : E.g ≤ E.g ^ (1 / 4 : ℝ) * E.g ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add h0]
    calc E.g = E.g ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 g1 (by norm_num)
  set x := E.g ^ (1 / 4 : ℝ)
  have x0 : 0 < x := by positivity
  refine ⟨h1, fun s => ?_⟩
  have : E.ep s ≤ 2 * x := by
    unfold ep; split_ifs
    · change x * _ ≤ _
      have k3 : E.B * E.g ^ (1 / 2 : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left e1 (by linarith)).trans (by nlinarith)
      calc x * (1 + E.B * E.g ^ (1 / 2 : ℝ)) ≤ x * (1 + 1) := by gcongr
        _ = 2 * x := by ring
    · have k2 : (1 + E.B) * x ≤ 1 := by nlinarith
      calc (1 + E.B) * E.g ≤ (1 + E.B) * (x * x) := by gcongr
        _ = (1 + E.B) * x * x := by ring
        _ ≤ 1 * x := by gcongr
        _ ≤ 2 * x := by linarith
  exact ⟨this, this.trans (by nlinarith)⟩

set_option maxHeartbeats 1600000 in
/-- **The bound of `δI(b)`** in a norm `p` weaker than that of scale `j`; `w` is a bound of `W₊[U](b)` in this norm. -/
theorem stG_dI (h1j : Spec1j) (h2b : Spec2b) (h2f : Spec2f) (h4c : Spec4c) (h4d : Spec4d) (h4e : Spec4e) (h4g : Spec4g) (h6f : Spec6f) :
    st_lvl1 fun E C => (∀ s, E.ep s ≤ 2 * E.g ^ (1 / 4 : ℝ) ∧ E.ep s ≤ 1) ∧ ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (b : E.Bk) (ζ : E.Fld) (p : Seminorm ℝ E.Fld) (s : Bool),
      (∀ (F : E.Fn) φ, norm_T p F φ ≤ E.T' s F φ) → ∀ (φ : E.Fld) (w : ℝ), 0 ≤ w → (s = false → φ = 0) →
      norm_T p (st_WB (E.w + E.Γ) (E.fU A) b) φ ≤ ENNReal.ofReal w →
      norm_T p (fun ψ => E.dI A b ψ ζ) φ ≤ ENNReal.ofReal (C * (E.ep s + w) * stG_U E s b φ) * ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t) := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl0_and h1j (st_lvl0_and (h4c 4) (st_lvl0_and (h4c 0) (st_lvl0_and h4d (h4e 6)))))) (st_lvl1_and h2b (st_lvl1_and h2f h4g))
  have a1 := stG_ep_small a0
  have pos : ∀ (l₀ : ℝ≥0) (k₀ c : ℝ) (C : ℝ), 1 ≤ C → 1 ≤ C ^ 2 * ((l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1) := fun l₀ k₀ c C h => by
    have h3 : 1 ≤ (l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1 := by linarith [show 0 ≤ (l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 by positivity]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) h3
  refine st_lvl1_mono (fun _ _ k₀ _ _ l₀ _ c C => 3 * (C ^ 2 * ((l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1)))
    (fun _ _ k₀ _ _ l₀ _ c C h => by linarith [pos l₀ k₀ c C h]) ?_ a1
  rintro E hE C hC ⟨⟨⟨D, d, d', ⟨C₁, c1, c1', f1j⟩, D₁, d1, d1', ⟨C₂, c2, c2', f4c4⟩, D₂, d2, d2', ⟨C₃, c3, c3', f4c0⟩, D₃, d3, d3', ⟨C₄, c4, c4', f4d⟩, C₅, c5, c5', f4e⟩,
    D₄, d4, d4', ⟨C₆, c6, c6', f2b⟩, D₅, d5, d5', ⟨C₇, c7, c7', f2f⟩, C₈, c8, c8', f4g⟩, hep⟩
  clear a0 a1
  refine ⟨hep, fun γ A hA b ζ p s hp φ w hw hφ hW => ?_⟩
  have k2 : C₂ ≤ C := c2'.trans (d1'.trans d')
  have k3 : C₃ ≤ C := c3'.trans (d2'.trans (d1'.trans d'))
  have k4 : C₄ ≤ C := c4'.trans (d3'.trans (d2'.trans (d1'.trans d')))
  have k5 : C₅ ≤ C := c5'.trans (d3'.trans (d2'.trans (d1'.trans d')))
  have k6 : C₆ ≤ C := c6'.trans d4'
  have k7 : C₇ ≤ C := c7'.trans (d5'.trans d4')
  have k8 : C₈ ≤ C := c8'.trans (d5'.trans d4')
  have hC0 : 0 < C := by linarith
  have g0 := hE.g0; have g1 := hE.g1; have hc := hE.c1; have hB := hE.B1
  obtain ⟨-, ep1⟩ := hep s
  have ep0 := (stG_ep_pos hE s).le
  have ep2 : E.ep s ^ 2 ≤ E.ep s := pow_le_of_le_one ep0 ep1 (by norm_num)
  set K := (E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + E.c ^ 2 + 1 with hK
  have K1 : 1 ≤ K := by rw [hK]; linarith [show 0 ≤ (E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + E.c ^ 2 by positivity]
  have n0 := stG_nz0 E E.j b ζ
  have pf0 : 0 ≤ E.pf b φ := by unfold pf; linarith [stG_ph0 E true (st_nb 15 b) φ]
  set U := stG_U E s b φ with hU
  have U1 : 1 ≤ U := stG_U1 hE s b φ
  -- smoothness
  have sV := stG_Vb_smooth A b
  have sU := stG_Vb_smooth (E.fU A) b
  have sh : ContDiff ℝ ∞ (fun ψ : E.Fld => ψ + ζ) := contDiff_id.add contDiff_const
  have sV' : ContDiff ℝ ∞ (fun ψ => st_Vb A b (ψ + ζ)) := sV.comp sh
  have sIw : ContDiff ℝ ∞ (st_I E.w A b) := ((h6f E hE 0 A (st_up b)).2.2.2.2.2 b).1.smooth
  have sIt := stG_It_smooth h6f hE A b
  have cE : ∀ V : E.Pot, ContDiff ℝ ∞ (fun ψ => Complex.exp (st_Vb V b ψ)) := fun V => Complex.contDiff_exp.comp (stG_Vb_smooth V b)
  have cEn : ∀ V : E.Pot, ContDiff ℝ ∞ (fun ψ => Complex.exp (-st_Vb V b ψ)) := fun V => Complex.contDiff_exp.comp (stG_Vb_smooth V b).neg
  have sWof : ∀ (w : st_Cov E.L E.N) (V : E.Pot), ContDiff ℝ ∞ (st_I w V b) → ContDiff ℝ ∞ (st_WB w V b) := fun w V h => by
    have e : st_WB w V b = fun ψ => Complex.exp (st_Vb V b ψ) * st_I w V b ψ - 1 := by
      funext ψ; unfold st_I; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; ring
    rw [e]; exact ((cE V).mul h).sub contDiff_const
  have sW := sWof _ _ sIw
  have sWp : ContDiff ℝ ∞ (st_WB (E.w + E.Γ) (E.fU A) b) := sWof _ _ sIt
  -- the decomposition
  have dec : (fun ψ => E.dI A b ψ ζ) = fun ψ => ((Complex.exp (-st_Vb A b (ψ + ζ)) - Complex.exp (-st_Vb (E.fU A) b ψ)) * (1 + st_WB (E.w + E.Γ) (E.fU A) b ψ) -
      Complex.exp (-st_Vb A b (ψ + ζ)) * st_WB (E.w + E.Γ) (E.fU A) b ψ) + Complex.exp (-st_Vb A b (ψ + ζ)) * st_WB E.w A b (ψ + ζ) := by
    funext ψ; simp only [dI, fIt, st_I]; ring
  -- the exponential at `t = 1`
  have one1 : (fun ψ => Complex.exp (-((1 - ((1 : unitInterval) : ℝ) : ℝ) * st_Vb (E.fU A) b ψ + (((1 : unitInterval) : ℝ) : ℂ) * st_Vb A b (ψ + ζ)))) =
      fun ψ => Complex.exp (-st_Vb A b (ψ + ζ)) := by funext ψ; simp
  set S := ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t) with hS
  have Sle : ∀ (t : unitInterval) (M : ℝ), 0 ≤ M → ENNReal.ofReal (M * stG_Sv E s b φ ζ t) ≤ ENNReal.ofReal M * S := fun t M hM => by
    rw [ENNReal.ofReal_mul hM]; exact mul_le_mul_right (le_iSup (fun t => ENNReal.ofReal (stG_Sv E s b φ ζ t)) t) _
  have g14 : E.g ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one g0.le g1 (by norm_num)
  have g12 : E.g ^ (1 / 2 : ℝ) ≤ E.g ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge g0 g1 (by norm_num)
  have T1 : norm_T p (fun ψ => Complex.exp (-st_Vb A b (ψ + ζ))) φ ≤ ENNReal.ofReal (C * U) * S := by
    refine (hp _ _).trans ?_
    rw [← one1]
    refine le_trans ?_ (Sle 1 _ (by positivity))
    cases s
    · rw [hφ rfl]
      refine (f4d _ _ hA.u hA.a b ζ 1).trans (ENNReal.ofReal_le_ofReal ?_)
      have := stG_Sv_ge hE (s := false) (b := b) (φ := φ) (ζ := ζ) 1 (R := 1) (x := E.g ^ (1 / 2 : ℝ)) (k := 0) (by norm_num) zero_le_one (by simp) (g12.trans g14)
      rw [one_mul, pow_zero, mul_one] at this
      rw [hφ rfl] at this
      calc _ ≤ C * stG_Sv E false b 0 ζ 1 := by gcongr
        _ ≤ C * U * _ := by
          have h0 : 0 ≤ stG_Sv E false b 0 ζ 1 := (Real.exp_pos _).le.trans this
          have := le_mul_of_one_le_right hC0.le U1
          gcongr
    · have := f4c0 _ _ hA.u hA.a b φ ζ 1
      rw [pow_zero, ENNReal.ofReal_one, one_mul] at this
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      have R0 := (stG_R_pos E true 1 {b} (φ + ((1 : unitInterval) : ℝ) • ζ)).le
      have := stG_Sv_ge hE (s := true) (b := b) (φ := φ) (ζ := ζ) 1 (R := E.R true 1 {b} (φ + ((1 : unitInterval) : ℝ) • ζ)) (x := E.g ^ (1 / 4 : ℝ)) (k := 0)
        (by norm_num) R0 (by simp) g14
      rw [pow_zero, mul_one] at this
      have hu : Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2) ≤ U := by
        rw [hU]; simp only [stG_U, ite_true]; gcongr
        linarith [show 0 ≤ E.g ^ (1 / 4 : ℝ) by positivity]
      calc _ = C₃ * Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2) * (E.R true 1 {b} (φ + ((1 : unitInterval) : ℝ) • ζ) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2)) := by ring
        _ ≤ C * U * stG_Sv E true b φ ζ 1 := by gcongr
  -- the increment
  have T2 : norm_T p (fun ψ => Complex.exp (-st_Vb A b (ψ + ζ)) - Complex.exp (-st_Vb (E.fU A) b ψ)) φ ≤ ENNReal.ofReal (C ^ 2 * E.ep s * U) * S := by
    have cR : ∀ V : E.Pot, Continuous fun φ => C₁ * E.nv s V * (1 + E.ph s (st_nb 15 b) φ) ^ 4 := fun V => by
      have := stG_ph_cont E s (st_nb 15 b); fun_prop
    have nn : ∀ (V : E.Pot) φ, 0 ≤ C₁ * E.nv s V * (1 + E.ph s (st_nb 15 b) φ) ^ 4 := fun V φ => by
      have := stG_nv0 E s V; have := stG_ph0 E s (st_nb 15 b) φ; positivity
    have bV : ∀ (V : E.Pot) φ, E.T' s (st_Vb V b) φ ≤ ENNReal.ofReal (C₁ * E.nv s V * (1 + E.ph s (st_nb 15 b) φ) ^ 4) := fun V φ => ((f1j s).2 V φ).2.2.1 b
    refine (stG_seg_exp p sU sV' (cR (E.fU A)) ((cR A).comp (continuous_add_const ζ)) (nn _) (fun _ => nn _ _) (fun φ => (hp _ _).trans (bV _ φ))
      (fun φ => (hp _ _).trans (by unfold T'; rw [stG_T_shift]; exact bV A (φ + ζ))) φ).trans ?_
    refine stG_ofReal_iSup_le (by positivity) fun t => (hp _ _).trans ?_
    have sd : ContDiff ℝ ∞ (fun ψ => st_Vb A b (ψ + ζ) - st_Vb (E.fU A) b ψ) := sV'.sub sU
    have se : ContDiff ℝ ∞ (fun ψ => Complex.exp (-((1 - (t : ℝ) : ℝ) * st_Vb (E.fU A) b ψ + ((t : ℝ) : ℂ) * st_Vb A b (ψ + ζ)))) :=
      Complex.contDiff_exp.comp ((contDiff_const.mul sU).add (contDiff_const.mul sV')).neg
    refine (norm_T_mul_le _ sd se φ).trans ?_
    cases s
    · rw [hφ rfl]
      refine (mul_le_mul' (f4g γ A hA b ζ).2 (f4d _ _ hA.u hA.a b ζ t)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := stG_Sv_ge hE (s := false) (b := b) (φ := 0) (ζ := ζ) t (R := 1) (x := E.g ^ (1 / 2 : ℝ)) (k := 4) (by norm_num) zero_le_one (by simp) (g12.trans g14)
      rw [one_mul] at this
      calc _ = C₈ * C₄ * E.ep false * (Real.exp (E.g ^ (1 / 2 : ℝ) * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ 4) := by ring
        _ ≤ C * C * E.ep false * stG_Sv E false b 0 ζ t := by gcongr
        _ = C ^ 2 * E.ep false * 1 * stG_Sv E false b 0 ζ t := by ring
        _ ≤ _ := by
          have h0 : 0 ≤ stG_Sv E false b 0 ζ t := le_trans (by positivity) this
          gcongr
    · have k := f4c4 _ _ hA.u hA.a b φ ζ t
      have pb0 : 0 ≤ E.pb b (φ + (t : ℝ) • ζ) := by
        unfold pb lat_p lat_avg4; positivity
      have e : C₈ * E.ep true * E.pb b (φ + (t : ℝ) • ζ) ^ 4 * (1 + E.nz E.j b ζ) ^ 4 * Real.exp (E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2) =
        (C₈ * E.ep true * (1 + E.nz E.j b ζ) ^ 4 * Real.exp (E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2)) * E.pb b (φ + (t : ℝ) • ζ) ^ 4 := by ring
      have k' := (f4g γ A hA b ζ).1 φ t
      rw [e, ENNReal.ofReal_mul (by positivity)] at k'
      refine (mul_le_mul_left k' _).trans ?_
      rw [mul_assoc]
      refine (mul_le_mul_right k _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have R0 := (stG_R_pos E true 1 {b} (φ + (t : ℝ) • ζ)).le
      have := stG_Sv_ge hE (s := true) (b := b) (φ := φ) (ζ := ζ) t (R := E.R true 1 {b} (φ + (t : ℝ) • ζ)) (x := E.g ^ (1 / 4 : ℝ)) (k := 4)
        (by norm_num) R0 (by simp) g14
      have hu : Real.exp (E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2) ≤ U := by
        rw [hU, ← Real.exp_add]; simp only [stG_U, ite_true]; gcongr
        nlinarith [mul_le_mul_of_nonneg_right g12 (sq_nonneg (E.pf b φ))]
      calc _ = C₈ * C₂ * E.ep true * (Real.exp (E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.pf b φ ^ 2)) *
            (E.R true 1 {b} (φ + (t : ℝ) • ζ) * Real.exp (E.g ^ (1 / 4 : ℝ) * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ 4) := by ring
        _ ≤ C * C * E.ep true * U * stG_Sv E true b φ ζ t := by gcongr
        _ = _ := by ring
  -- the term with `W`
  have T3 : norm_T p (fun ψ => Complex.exp (-st_Vb A b (ψ + ζ)) * st_WB E.w A b (ψ + ζ)) φ ≤ ENNReal.ofReal (C ^ 2 * K * E.ep s * U) * S := by
    by_cases hj : E.j = 0
    · have : (fun ψ => Complex.exp (-st_Vb A b (ψ + ζ)) * st_WB E.w A b (ψ + ζ)) = fun _ => 0 := by
        rw [stG_w0 E hj, stG_WB_zero]; simp
      rw [this, norm_T_const]; simp
    refine (hp _ _).trans ?_
    unfold T'
    rw [stG_T_shift (st_Ph E.q E.N E.j (E.H s)) (fun ψ => Complex.exp (-st_Vb A b ψ) * st_WB E.w A b ψ) ζ φ]
    refine (norm_T_mul_le _ (cEn A) sW _).trans ?_
    have q1 := (f2f s A A (φ + ζ)).1 b
    have q2 := f4e (Nat.one_le_iff_ne_zero.2 hj) A hA.a b s (φ + ζ)
    have ph0 := stG_ph0 E s (st_nb 15 b) (φ + ζ)
    have rn : E.ra s * E.nv s A * E.nv s A ≤ K * E.ep s := by
      refine (stG_ra_nv hE hC0.le (by linarith) hA.a (((f2b true A).2.2.2.1 hA.a).trans (by gcongr)) s).trans ?_
      calc _ ≤ K * E.ep s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ _ := by gcongr
    have ra0 := stG_ra0 E s
    have nv0 := stG_nv0 E s A
    have q1' : E.T' s (st_WB E.w A b) (φ + ζ) ≤ ENNReal.ofReal (C * (K * E.ep s)) * ENNReal.ofReal ((1 + E.ph s (st_nb 15 b) (φ + ζ)) ^ 6) := by
      refine LE.le.trans q1 ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc C₇, mul_assoc C₇]; gcongr
    have q2' := (mul_le_mul_right (le_add_self (a := E.T' s (fun ψ => Complex.exp (-st_Vb A b ψ)) (φ + ζ)) (b := E.T' s (st_I E.w A b) (φ + ζ))) _).trans q2
    calc _ ≤ E.T' s (fun ψ => Complex.exp (-st_Vb A b ψ)) (φ + ζ) * (ENNReal.ofReal (C * (K * E.ep s)) * ENNReal.ofReal ((1 + E.ph s (st_nb 15 b) (φ + ζ)) ^ 6)) := mul_le_mul_right q1' _
      _ = ENNReal.ofReal (C * (K * E.ep s)) * (ENNReal.ofReal ((1 + E.ph s (st_nb 15 b) (φ + ζ)) ^ 6) * E.T' s (fun ψ => Complex.exp (-st_Vb A b ψ)) (φ + ζ)) := by ring
      _ ≤ ENNReal.ofReal (C * (K * E.ep s)) * ENNReal.ofReal (C₅ * E.R s 1 {b} (φ + ζ)) := mul_le_mul_right q2' _
      _ = ENNReal.ofReal (C * (K * E.ep s) * (C₅ * E.R s 1 {b} (φ + ζ))) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (C ^ 2 * K * E.ep s * U * stG_Sv E s b φ ζ 1) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have R0 := (stG_R_pos E s 1 {b} (φ + ζ)).le
        have : E.R s 1 {b} (φ + ζ) ≤ stG_Sv E s b φ ζ 1 := by
          cases s
          · have := stG_Sv_ge hE (s := false) (b := b) (φ := φ) (ζ := ζ) 1 (R := 1) (x := 1) (k := 0) (by norm_num) zero_le_one (by simp) le_rfl
            rw [one_mul, pow_zero, mul_one, one_mul] at this
            refine le_trans (le_of_eq ?_) this
            rw [hφ rfl, zero_add]
            simp only [R, Bool.false_eq_true, ite_false, Real.rpow_one, st_RG, norm_G, sum_singleton]; rfl
          · have := stG_Sv_ge hE (s := true) (b := b) (φ := φ) (ζ := ζ) 1 (R := E.R true 1 {b} (φ + ((1 : unitInterval) : ℝ) • ζ)) (x := 0) (k := 0)
              (by norm_num) (by simpa using R0) (by simp) zero_le_one
            simpa using this
        have S0 := R0.trans this
        calc _ ≤ C * (K * E.ep s) * (C * stG_Sv E s b φ ζ 1) := by gcongr
          _ = C ^ 2 * K * E.ep s * 1 * stG_Sv E s b φ ζ 1 := by ring
          _ ≤ _ := by gcongr
      _ ≤ _ := Sle 1 _ (by positivity)
  rw [dec]
  have s1 : ContDiff ℝ ∞ fun ψ => Complex.exp (-st_Vb A b (ψ + ζ)) := (cEn A).comp sh
  have s2 : ContDiff ℝ ∞ fun ψ => 1 + st_WB (E.w + E.Γ) (E.fU A) b ψ := contDiff_const.add sWp
  have s3 : ContDiff ℝ ∞ fun ψ => Complex.exp (-st_Vb A b (ψ + ζ)) - Complex.exp (-st_Vb (E.fU A) b ψ) := s1.sub (cEn _)
  have w1 : norm_T p (fun ψ => 1 + st_WB (E.w + E.Γ) (E.fU A) b ψ) φ ≤ ENNReal.ofReal (1 + w) := by
    refine (norm_T_add_le p contDiff_const sWp φ).trans ?_
    rw [ENNReal.ofReal_add zero_le_one hw, norm_T_const]
    exact add_le_add (by simp) hW
  have U0 : 0 ≤ U := by linarith
  refine (norm_T_add_le p ((s3.mul s2).sub (s1.mul sWp)) (s1.mul (sW.comp sh)) φ).trans ?_
  refine (add_le_add ((norm_sub_T_le p (s3.mul s2) (s1.mul sWp) φ).trans (add_le_add ((norm_T_mul_le p s3 s2 φ).trans (mul_le_mul' T2 w1))
    ((norm_T_mul_le p s1 sWp φ).trans (mul_le_mul' T1 hW)))) T3).trans ?_
  calc _ = (ENNReal.ofReal (C ^ 2 * E.ep s * U * (1 + w)) + ENNReal.ofReal (C * U * w) + ENNReal.ofReal (C ^ 2 * K * E.ep s * U)) * S := by
        rw [ENNReal.ofReal_mul (p := C ^ 2 * E.ep s * U) (by positivity), ENNReal.ofReal_mul (p := C * U) (by positivity)]; ring
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr
      have h1 : C ≤ C ^ 2 := by nlinarith
      have h2 : C ^ 2 ≤ C ^ 2 * K := le_mul_of_one_le_right (by positivity) K1
      have h3 : E.ep s * w ≤ w := mul_le_of_le_one_left hw ep1
      set D := C ^ 2 * K
      have D0 : 0 ≤ D := by positivity
      calc _ = (C ^ 2 * E.ep s + C ^ 2 * (E.ep s * w) + C * w + D * E.ep s) * U := by ring
        _ ≤ (D * E.ep s + D * w + D * w + D * E.ep s) * U := by gcongr; exact h1.trans h2
        _ ≤ _ := by gcongr; nlinarith [mul_nonneg D0 ep0, mul_nonneg D0 hw]
end Rg
