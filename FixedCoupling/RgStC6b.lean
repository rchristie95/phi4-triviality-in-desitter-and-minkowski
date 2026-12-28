import FixedCoupling.RgStC6
/-!
# Package 3, part 6b: the germ of `K/I_V` for small polymers and its dependence on `V`; Spec 3g
* `stC_I_diff`: `‖I_V(b)‖`, `‖I_V(b) - I_{V'}(b)‖` at `ℓ` and zero field, from 1a, 1g, 1j, 2a, 2e, 2f.
* `stC_KI`: level 1 statement that collects what 3g and 3h need. `st_3g`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
set_option linter.unusedSectionVars false

/-- Bound of `I_V(b)`. -/
noncomputable def stC_A0 (C : ℝ) : ℝ := Real.exp C * (1 + C)
/-- Lipschitz constant of `I_V(b)`. -/
noncomputable def stC_D0 (C : ℝ) : ℝ := Real.exp C * (2 * C * Real.exp (2 * C) * (1 + C)) + Real.exp C * (2 * C)

theorem stC_nV_add {L N j : ℕ} [NeZero L] {h : ℝ} (A B : st_Pot L N) : st_nV j h (A + B) ≤ st_nV j h A + st_nV j h B := by
  unfold st_nV
  have : (fun x S => (st_w L j h S : ℂ) * (A + B) x S) = (fun x S => (st_w L j h S : ℂ) * A x S) + fun x S => (st_w L j h S : ℂ) * B x S := by
    funext x S; simp [mul_add]
  rw [this]; exact norm_add_le _ _
theorem stC_nV_neg {L N j : ℕ} [NeZero L] {h : ℝ} (A : st_Pot L N) : st_nV j h (-A) = st_nV j h A := by
  unfold st_nV
  have : (fun x S => (st_w L j h S : ℂ) * (-A) x S) = -fun x S => (st_w L j h S : ℂ) * A x S := by
    funext x S; simp
  rw [this]; exact norm_neg _

theorem stC_ra {E : st_Env} (hE : E.Ok) : E.ra false = 1 := by
  have := (st_H_pos hE false).1
  have h : (E.H false : ℝ) ≠ 0 := by exact_mod_cast this.ne'
  rw [st_Env.ra, div_self h, one_pow]
theorem stC_ph0 (E : st_Env) (s : Bool) (Y) : E.ph s Y 0 = 0 := map_zero _

theorem stC_T_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E) {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (φ : E) {a : ℝ} (ha : 0 ≤ a)
    (h : norm_T p F φ ≤ ENNReal.ofReal a) : norm_T p (fun y => Complex.exp (F y)) φ ≤ ENNReal.ofReal (Real.exp a) := by
  have ht : norm_T p F φ ≠ ⊤ := (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine (norm_T_exp p hF φ ht).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have h2 : (norm_T p F φ).toReal ≤ a := ENNReal.toReal_le_of_le_ofReal ha h
  have := Complex.re_le_norm (F φ); linarith

theorem stC_I_diff (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) {E : st_Env} (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C)
    (F1 : ∀ (A : E.Pot) (b : E.Bk), E.T' false (st_Vb A b) 0 ≤ ENNReal.ofReal (C * E.nv false A))
    (F2 : ∀ (A A' : E.Pot) (b : E.Bk), E.T' false (∑ x ∈ st_bl b, st_Wb E.w A A' x) 0 ≤ ENNReal.ofReal (C * E.nv false A * E.nv false A'))
    {V V' : E.Pot} (hV : E.nv false V ≤ 1) (hV' : E.nv false V' ≤ 1) (b : E.Bk) :
    E.T' false (st_I E.w V b) 0 ≤ ENNReal.ofReal (stC_A0 C) ∧
    E.T' false (st_I E.w V b - st_I E.w V' b) 0 ≤ ENNReal.ofReal (stC_D0 C * E.nv false (V - V')) := by
  have hj := (stC_ok hE).1
  have hC0 : 0 ≤ C := by linarith
  have n0 : 0 ≤ E.nv false V := stC_nv_nonneg _ _
  have n1 : 0 ≤ E.nv false V' := stC_nv_nonneg _ _
  have n2 : 0 ≤ E.nv false (V - V') := stC_nv_nonneg _ _
  have n3 : E.nv false (V - V') ≤ 2 := by
    have := stC_nV_add (j := E.j) (h := E.H false) V (-V'); rw [stC_nV_neg, ← sub_eq_add_neg] at this; exact this.trans (by linarith)
  have rV : ∀ A : E.Pot, ContDiff ℝ ∞ (st_Vb A b) := fun A => (stF_Vb_reg h1a hE hj A b).smooth
  have rW : ∀ A : E.Pot, ContDiff ℝ ∞ (st_WB E.w A b) := fun A => (stF_WB_reg h2e hE A b).smooth
  have re : ∀ A : E.Pot, ContDiff ℝ ∞ fun φ => Complex.exp (-st_Vb A b φ) := fun A => Complex.contDiff_exp.comp (rV A).neg
  have r1 : ∀ A : E.Pot, ContDiff ℝ ∞ (1 + st_WB E.w A b) := fun A => contDiff_const.add (rW A)
  have be : ∀ A : E.Pot, E.nv false A ≤ 1 → E.T' false (fun φ => Complex.exp (-st_Vb A b φ)) 0 ≤ ENNReal.ofReal (Real.exp C) := fun A hA =>
    stC_T_exp _ (rV A).neg 0 hC0 (by
      rw [norm_T_neg]
      exact (F1 A b).trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
  have bW : ∀ A : E.Pot, E.nv false A ≤ 1 → E.T' false (st_WB E.w A b) 0 ≤ ENNReal.ofReal C := fun A hA =>
    (F2 A A b).trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ E.nv false A := stC_nv_nonneg _ _
      calc C * E.nv false A * E.nv false A ≤ C * 1 * 1 := by gcongr
        _ = C := by ring))
  have b1 : ∀ A : E.Pot, E.nv false A ≤ 1 → E.T' false (1 + st_WB E.w A b) 0 ≤ ENNReal.ofReal (1 + C) := fun A hA =>
    stC_T_add _ contDiff_const (rW A) zero_le_one hC0 ((norm_T_const _ (1 : ℂ) _).trans (by simp)).le (bW A hA)
  have eI : ∀ A : E.Pot, st_I E.w A b = (fun φ => Complex.exp (-st_Vb A b φ)) * (1 + st_WB E.w A b) := fun A => rfl
  refine ⟨by rw [eI]; exact stC_T_mul _ (re V).contDiffAt (r1 V).contDiffAt (Real.exp_pos C).le (be V hV) (b1 V hV), ?_⟩
  set δ := E.nv false (V - V') with hδ
  -- the exponential
  have x1 : E.T' false (fun φ => Complex.exp (-st_Vb (V - V') b φ) - 1) 0 ≤ ENNReal.ofReal (2 * (C * δ) * Real.exp (C * δ)) :=
    stC_T_exp_sub _ (rV (V - V')).neg 0 (by positivity) (by
      rw [norm_T_neg]; exact F1 _ b)
  have rx : ContDiff ℝ ∞ (fun φ => Complex.exp (-st_Vb (V - V') b φ) - 1) := (re (V - V')).sub contDiff_const
  -- the quadratic part
  obtain ⟨p1, p2⟩ : E.w.PosSemidef ∧ E.Γ.PosSemidef := by have := h2a E hE; exact ⟨by tauto, by tauto⟩
  have eW : st_WB E.w V b - st_WB E.w V' b = (∑ x ∈ st_bl b, st_Wb E.w (V - V') V x) + ∑ x ∈ st_bl b, st_Wb E.w V' (V - V') x := by
    simp only [st_WB, st_W]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have a1 := (h1g E hE E.w E.Γ p1 p2 1 (V - V') V' V).1
    have a2 := (h1g E hE E.w E.Γ p1 p2 1 (V - V') V' V').2.1
    rw [one_smul, sub_add_cancel] at a1 a2
    have a1 := congrFun a1 x
    have a2 := congrFun a2 x
    simp only [Pi.add_apply, one_smul] at a1 a2
    rw [a1, a2]; ring
  have rWb : ∀ A A' : E.Pot, ContDiff ℝ ∞ (∑ x ∈ st_bl b, st_Wb E.w A A' x) := fun A A' => by
    have : (∑ x ∈ st_bl b, st_Wb E.w A A' x) = fun φ => ∑ x ∈ st_bl b, st_Wb E.w A A' x φ := by funext φ; simp
    rw [this]; exact ContDiff.sum fun x _ => (h2e E hE A A' x).2.2.1.smooth
  have x2 : E.T' false (st_WB E.w V b - st_WB E.w V' b) 0 ≤ ENNReal.ofReal (2 * C * δ) := by
    rw [eW]
    refine (stC_T_add _ (rWb _ _) (rWb _ _) (a := C * δ) (b := C * δ) (by positivity) (by positivity) ((F2 _ _ b).trans (ENNReal.ofReal_le_ofReal ?_))
      ((F2 _ _ b).trans (ENNReal.ofReal_le_ofReal ?_))).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · calc C * δ * E.nv false V ≤ C * δ * 1 := by gcongr
        _ = _ := mul_one _
    · calc C * E.nv false V' * δ ≤ C * 1 * δ := by gcongr
        _ = _ := by ring
  have eD : st_I E.w V b - st_I E.w V' b = (fun φ => Complex.exp (-st_Vb V' b φ)) * ((fun φ => Complex.exp (-st_Vb (V - V') b φ) - 1) * (1 + st_WB E.w V b)) +
      (fun φ => Complex.exp (-st_Vb V' b φ)) * (st_WB E.w V b - st_WB E.w V' b) := by
    funext φ
    have h1 : st_Vb (V - V') b = st_Vb V b - st_Vb V' b := st_VX_sub _ _ _
    have h2 : Complex.exp (-st_Vb V b φ) = Complex.exp (-st_Vb V' b φ) * Complex.exp (-(st_Vb V b φ - st_Vb V' b φ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [st_I, h1, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, h2]; ring
  rw [eD]
  have rD := (rW V).sub (rW V')
  have xx := stC_T_mul _ rx.contDiffAt (r1 V).contDiffAt (φ := (0 : E.Fld)) (by positivity) x1 (b1 V hV)
  refine (stC_T_add _ ((re V').mul (rx.mul (r1 V))) ((re V').mul rD) (a := Real.exp C * (2 * (C * δ) * Real.exp (C * δ) * (1 + C)))
    (b := Real.exp C * (2 * C * δ)) (by positivity) (by positivity)
    (stC_T_mul _ (re V').contDiffAt (rx.mul (r1 V)).contDiffAt (Real.exp_pos C).le (be V' hV') xx)
    (stC_T_mul _ (re V').contDiffAt rD.contDiffAt (Real.exp_pos C).le (be V' hV') x2)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 : Real.exp (C * δ) ≤ Real.exp (2 * C) := Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ Real.exp C * (2 * (C * δ) * Real.exp (2 * C) * (1 + C)) + Real.exp C * (2 * C * δ) := by gcongr
    _ = _ := by rw [stC_D0]; ring

/-- What 3g and 3h need of `K/I_V`, for `V` in the complex domain. -/
def stC_PP (E : st_Env) (C : ℝ) : Prop := ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → ∀ X : Finset E.Bk, Small E.G X →
    ∀ K : E.Act, st_Adm K → st_Germ (st_KI E.w V K X) (st_sq X) ∧ ∀ M : ℝ, 0 ≤ M → st_nK E.q 1 E.g K ≤ ENNReal.ofReal M →
    E.T' false (st_KI E.w V K X) 0 ≤ ENNReal.ofReal (C * M) ∧
    ∀ V' : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V' →
      E.T' false (st_KI E.w V K X - st_KI E.w V' K X) 0 ≤ ENNReal.ofReal (C * M * E.nv false (V - V'))

theorem stC_A0_one {C : ℝ} (hC : 1 ≤ C) : 1 ≤ stC_A0 C := by
  unfold stC_A0
  have := Real.one_le_exp (by linarith : 0 ≤ C); nlinarith
theorem stC_D0_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ stC_D0 C := by unfold stC_D0; positivity

theorem stC_KI (h1a : Spec1a) (h1g : Spec1g) (h1j : Spec1j) (h2a : Spec2a) (h2e : Spec2e) (h2f : Spec2f) (h4f : Spec4f) (h4m : Spec4m) :
    st_lvl1 stC_PP := by
  have H := st_lvl1_g (fun C _ _ _ _ _ _ B => (max C 1 * (1 + |B|))⁻¹) (fun C _ _ _ _ _ _ B => by positivity)
    (st_lvl1_and (st_lvl1_chain h4m (st_lvl01 h4f)) (st_lvl1_and (st_lvl01 h1j) h2f))
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => C + C * C * (16 * stC_A0 C ^ 16 * stC_D0 C)) (fun _ _ _ _ _ _ _ _ C hC => ?_) ?_ H
  · have h1 := stC_D0_nonneg hC; have h2 := stC_A0_one hC
    have : 0 ≤ C * C * (16 * stC_A0 C ^ 16 * stC_D0 C) := by positivity
    linarith
  rintro E hE C hC ⟨⟨⟨Ca, ca1, ca, C₁, c1, c1', G1, C₂, c2, c2', G2⟩, Cb, cb1, cb, ⟨C₃, c3, c3', G3⟩, C₄, c4, c4', G4⟩, hg⟩ V hV X hX K hK
  have hB := hE.B1
  have hg0 := hE.g0
  have hC0 : 0 ≤ C := by linarith
  have small : ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → E.nv false V ≤ 1 := fun V hV => by
    refine (G1 V hV).nrm.trans ?_
    rw [max_eq_left hC, abs_of_nonneg (by linarith)] at hg
    calc C₁ * ((1 + E.B) * E.g) ≤ C * ((1 + E.B) * (C * (1 + E.B))⁻¹) := by gcongr; linarith
      _ = 1 := by field_simp
  have F1 : ∀ (A : E.Pot) (b : E.Bk), E.T' false (st_Vb A b) 0 ≤ ENNReal.ofReal (C * E.nv false A) := fun A b => by
    have h := ((G3 false).2 A 0).2.2.1 b
    rw [stC_ph0, add_zero, one_pow, mul_one] at h
    have : 0 ≤ E.nv false A := stC_nv_nonneg _ _
    exact h.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
  have F2 : ∀ (A A' : E.Pot) (b : E.Bk), E.T' false (∑ x ∈ st_bl b, st_Wb E.w A A' x) 0 ≤ ENNReal.ofReal (C * E.nv false A * E.nv false A') := fun A A' b => by
    have h := (G4 false A A' 0).1 b
    rw [stC_ph0, add_zero, one_pow, mul_one, stC_ra hE, mul_one] at h
    have : 0 ≤ E.nv false A := stC_nv_nonneg _ _
    have : 0 ≤ E.nv false A' := stC_nv_nonneg _ _
    exact h.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
  have Inv : ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → (∀ b : E.Bk, st_I E.w V b 0 ≠ 0) ∧
      E.T' false (fun φ => (∏ b ∈ X, st_I E.w V b φ)⁻¹) 0 ≤ ENNReal.ofReal C := fun V hV => by
    obtain ⟨a, b⟩ := G2 V (G1 V hV) X false hX
    exact ⟨a, b.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have rI : ∀ (V : E.Pot) (b : E.Bk), st_Reg (st_I E.w V b) (st_nb 15 b) := fun V b => stF_Iw_reg h1a h2e hE V b
  have kr := stF_adm_reg hK hX.1
  obtain ⟨g1, g2⟩ := stC_KI_germ hK hX (rI V) (Inv V hV).1
  have hD := stC_D0_nonneg hC
  have hA := stC_A0_one hC
  have hx : 0 ≤ C * C * (16 * stC_A0 C ^ 16 * stC_D0 C) := by positivity
  refine ⟨g2, fun M hM hKM => ?_⟩
  have kM : E.T' false (K X) 0 ≤ ENNReal.ofReal M := (stC_K_small hX).trans hKM
  refine ⟨?_, fun V' hV' => ?_⟩
  · have e : st_KI E.w V K X = K X * fun φ => (∏ b ∈ X, st_I E.w V b φ)⁻¹ := by funext φ; simp [st_KI, div_eq_mul_inv]
    rw [e]
    refine (stC_T_mul _ kr.smooth.contDiffAt g1.smooth.self_of_nhds hM kM (Inv V hV).2).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  · obtain ⟨g1', -⟩ := stC_KI_germ hK hX (rI V') (Inv V' hV').1
    set δ := E.nv false (V - V') with hδ
    have hδ0 : 0 ≤ δ := stC_nv_nonneg _ _
    have d1 : E.T' false (∏ b ∈ X, st_I E.w V' b - ∏ b ∈ X, st_I E.w V b) 0 ≤ ENNReal.ofReal (16 * stC_A0 C ^ 16 * (stC_D0 C * δ)) := by
      have hs : ∀ b, E.T' false (st_I E.w V' b - st_I E.w V b) 0 ≤ ENNReal.ofReal (stC_D0 C * δ) := fun b => by
        have := (stC_I_diff h1a h1g h2a h2e hE hC F1 F2 (small V' hV') (small V hV) b).2
        rwa [← neg_sub V V', show E.nv false (-(V - V')) = δ from stC_nV_neg _] at this
      refine (stC_T_prod_sub _ X (fun b => (rI V' b).smooth) (fun b => (rI V b).smooth) 0 hA (by positivity)
        (fun b _ => (stC_I_diff h1a h1g h2a h2e hE hC F1 F2 (small V' hV') (small V hV) b).1)
        (fun b _ => (stC_I_diff h1a h1g h2a h2e hE hC F1 F2 (small V hV) (small V' hV') b).1) fun b _ => hs b).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : (X.card : ℝ) ≤ 16 := by exact_mod_cast hX.2
      have h2 : stC_A0 C ^ X.card ≤ stC_A0 C ^ 16 := pow_le_pow_right₀ hA hX.2
      gcongr
    have rP : ∀ V : E.Pot, ContDiff ℝ ∞ (∏ b ∈ X, st_I E.w V b) := fun V => by
      have : (∏ b ∈ X, st_I E.w V b) = fun y => ∏ b ∈ X, st_I E.w V b y := by funext y; simp
      rw [this]; exact contDiff_prod fun b _ => (rI V b).smooth
    have ne : ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → ∀ᶠ φ in 𝓝 (0 : E.Fld), ∏ b ∈ X, st_I E.w V b φ ≠ 0 := fun V hV => by
      have h2 : (∏ b ∈ X, st_I E.w V b) 0 ≠ 0 := by simpa using prod_ne_zero_iff.2 fun b _ => (Inv V hV).1 b
      filter_upwards [(rP V).continuous.continuousAt.eventually_ne h2] with φ h; simpa using h
    have e : (st_KI E.w V K X - st_KI E.w V' K X) =ᶠ[𝓝 0] (K X * fun φ => (∏ b ∈ X, st_I E.w V b φ)⁻¹) *
        ((fun φ => (∏ b ∈ X, st_I E.w V' b φ)⁻¹) * (∏ b ∈ X, st_I E.w V' b - ∏ b ∈ X, st_I E.w V b)) := by
      filter_upwards [ne V hV, ne V' hV'] with φ a b
      simp only [st_KI, Pi.sub_apply, Pi.mul_apply, Finset.prod_apply]
      field_simp
    have s0 := kr.smooth.contDiffAt (x := (0 : E.Fld))
    have s1 := g1.smooth.self_of_nhds
    have s2 := g1'.smooth.self_of_nhds
    have s3 := ((rP V').sub (rP V)).contDiffAt (x := (0 : E.Fld))
    have t1 := stC_T_mul _ s0 s1 hM kM (Inv V hV).2
    have t2 := stC_T_mul _ s2 s3 hC0 (Inv V' hV').2 d1
    have t3 := stC_T_mul _ (s0.mul s1) (s2.mul s3) (by positivity) t1 t2
    rw [st_Env.T', st_T_germ _ e]
    refine t3.trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ = C * C * (16 * stC_A0 C ^ 16 * stC_D0 C) * M * δ := by ring
      _ ≤ _ := by gcongr; linarith

theorem stC_Germ_sub {L N : ℕ} [NeZero L] {F G : st_Fn L N} {Y} (g1 : st_Germ F Y) (g2 : st_Germ G Y) : st_Germ (F - G) Y :=
  ⟨by filter_upwards [g1.smooth, g2.smooth] with φ a b using a.sub b, fun φ => by simp [g1.even φ, g2.even φ], fun φ ψ h => by simp [g1.dep φ ψ h, g2.dep φ ψ h]⟩
theorem stC_LocX_sub {L N j : ℕ} [NeZero L] (X : Finset (st_Blk L N j)) {F G : st_Fn L N} {Y} (g1 : st_Germ F Y) (g2 : st_Germ G Y) :
    st_LocX X (F - G) = st_LocX X F - st_LocX X G := by
  have h := stC_LocX_lin X (-1) g2.smooth.self_of_nhds g1.smooth.self_of_nhds
  rw [show (-1 : ℂ) • G + F = F - G by rw [neg_smul, one_smul]; abel] at h
  rw [h, neg_smul, one_smul]; abel

theorem stC_nv_LocX {L N j : ℕ} [NeZero L] {h D : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D) (F : Finset (st_Blk L N j) → st_Fn L N)
    (hb : ∀ X, Small (st_G L N j) X → st_nV j h (st_LocX X (F X)) ≤ D) (T : Finset (Finset (st_Blk L N j))) (hT : ∀ X ∈ T, Small (st_G L N j) X) :
    st_nV j h (∑ X ∈ T, st_LocX X (F X)) ≤ stC_N0 * D :=
  stC_nv_sum hh hD (fun X => st_LocX X (F X)) (fun X x S h => stC_LocX_supp F X x S h) hb T hT

open Classical in
theorem st_3g (h1a : Spec1a) (h1g : Spec1g) (h1j : Spec1j) (h2a : Spec2a) (h2e : Spec2e) (h2f : Spec2f) (h3d : Spec3d) (h4f : Spec4f) (h4m : Spec4m) :
    Spec3g := by
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => stC_N0 * (C * C)) (fun _ _ _ _ _ _ _ _ C hC => one_le_mul_of_one_le_of_one_le stC_N0_one (one_le_mul_of_one_le_of_one_le hC hC)) ?_
    (st_lvl1_and (st_lvl01 h3d) (stC_KI h1a h1g h1j h2a h2e h2f h4f h4m))
  rintro E hE C hC ⟨⟨C₁, c1, c1', G1⟩, C₂, c2, c2', G2⟩ V hV K hK M hM hKM
  have hN := stC_N0_one
  have hT : ∀ X ∈ univ.filter (fun X : Finset E.Bk => Small E.G X), Small E.G X := fun X hX => (mem_filter.1 hX).2
  have hh : 0 ≤ (E.H false : ℝ) := (E.H false).2
  refine ⟨?_, fun V' hV' => ?_, fun a K' hK' => ?_⟩
  · have := stC_nv_LocX (h := E.H false) (D := C * (C * M)) hh (by positivity) (fun X => st_KI E.w V K X)
      (fun X hX => by
        obtain ⟨g1, g⟩ := G2 V hV X hX K hK
        have g2 := (g M hM hKM).1
        refine (G1 false X hX _ g1 (C₂ * M) (by positivity) g2).1.trans ?_
        gcongr) _ hT
    exact (le_of_eq rfl).trans (this.trans (le_of_eq (by ring)))
  · set δ := E.nv false (V - V') with hδ
    have hδ0 : 0 ≤ δ := stC_nv_nonneg _ _
    have e : st_Q E.w V K - st_Q E.w V' K = ∑ X ∈ univ.filter (fun X : Finset E.Bk => Small E.G X), st_LocX X (st_KI E.w V K X - st_KI E.w V' K X) := by
      rw [st_Q, st_Q, ← sum_sub_distrib]
      refine sum_congr rfl fun X hX => ?_
      obtain ⟨g1, -⟩ := G2 V hV X (hT X hX) K hK
      obtain ⟨g2, -⟩ := G2 V' hV' X (hT X hX) K hK
      exact (stC_LocX_sub X g1 g2).symm
    rw [e]
    have := stC_nv_LocX (h := E.H false) (D := C * (C * M * δ)) hh (by positivity) (fun X => st_KI E.w V K X - st_KI E.w V' K X)
      (fun X hX => by
        obtain ⟨g1, g⟩ := G2 V hV X hX K hK
        have g3 := (g M hM hKM).2
        obtain ⟨g2, -⟩ := G2 V' hV' X hX K hK
        refine (G1 false X hX _ (stC_Germ_sub g1 g2) (C₂ * M * δ) (by positivity) (g3 V' hV')).1.trans ?_
        gcongr) _ hT
    exact this.trans (le_of_eq (by ring))
  · rw [st_Q, st_Q, st_Q, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨g1, -⟩ := G2 V hV X (hT X hX) K hK
    have g2 : st_Germ (st_KI E.w V K' X) (st_sq X) := (G2 V hV X (hT X hX) K' hK').1
    rw [← stC_LocX_lin X a g1.smooth.self_of_nhds g2.smooth.self_of_nhds]
    congr 1
    funext φ; simp only [st_KI, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
end Rg
