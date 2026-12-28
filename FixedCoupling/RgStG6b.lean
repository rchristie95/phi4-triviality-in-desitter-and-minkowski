import FixedCoupling.RgStG6
/-!
# Package 7: 7d. The remainders of (one) and (two), of third order, pointwise in the noise
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

/-- The remainder of (one), after the part of `ϖ` with `Ĩ(b)` is taken away. -/
noncomputable def stG_H1 (E : st_Env) (A : E.Pot) (b : E.Bk) (ζ ψ : E.Fld) : ℂ :=
  stG_R1 E A b ζ ψ + stG_e0 E A b ψ * (1 / 2 * (st_WB (E.w + E.Γ) (E.fU A) b ψ * st_Cv E.Γ (st_Vb A b) (st_VX A (univ \ st_bl b)) ψ) +
    1 / 2 * st_Vb (st_PP E.w E.Γ A) b ψ ^ 2 + stG_DW E A b ψ)
/-- The remainder of (two). -/
noncomputable def stG_H2 (E : st_Env) (A : E.Pot) (b b' : E.Bk) (ζ ψ : E.Fld) : ℂ :=
  (-(stG_e0 E A b ψ * stG_d E A b ζ ψ) * stG_r E A b' ζ ψ - stG_r E A b ζ ψ * (stG_e0 E A b' ψ * stG_d E A b' ζ ψ) + stG_r E A b ζ ψ * stG_r E A b' ζ ψ) +
  stG_e0 E A b ψ * stG_e0 E A b' ψ * (st_Vb (st_PP E.w E.Γ A) b ψ * st_Vb (st_PP E.w E.Γ A) b' ψ -
    (st_WB (E.w + E.Γ) (E.fU A) b ψ + st_WB (E.w + E.Γ) (E.fU A) b' ψ + st_WB (E.w + E.Γ) (E.fU A) b ψ * st_WB (E.w + E.Γ) (E.fU A) b' ψ) * st_Cv E.Γ (st_Vb A b) (st_VX A (st_bl b')) ψ)
/-- What depends on the outer field. -/
noncomputable def stG_Z (E : st_Env) (b : E.Bk) (φ : E.Fld) : ℝ := E.PB (st_up b) φ ^ 18 * Real.exp (4 * E.g ^ (1 / 4 : ℝ) * E.PB (st_up b) φ ^ 2)

section alg
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : Seminorm ℝ F) {f g : F → ℂ} {x y : ℝ} {φ : F}
theorem stG_bm (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (hx : 0 ≤ x) (hf : norm_T p f φ ≤ ENNReal.ofReal x) (hg : norm_T p g φ ≤ ENNReal.ofReal y) :
    norm_T p (fun ψ => f ψ * g ψ) φ ≤ ENNReal.ofReal (x * y) := by
  rw [ENNReal.ofReal_mul hx]; exact (norm_T_mul_le p sf sg φ).trans (mul_le_mul' hf hg)
theorem stG_ba (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : norm_T p f φ ≤ ENNReal.ofReal x) (hg : norm_T p g φ ≤ ENNReal.ofReal y) :
    norm_T p (fun ψ => f ψ + g ψ) φ ≤ ENNReal.ofReal (x + y) := by
  rw [ENNReal.ofReal_add hx hy]; exact (norm_T_add_le p sf sg φ).trans (add_le_add hf hg)
theorem stG_bs (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : norm_T p f φ ≤ ENNReal.ofReal x) (hg : norm_T p g φ ≤ ENNReal.ofReal y) :
    norm_T p (fun ψ => f ψ - g ψ) φ ≤ ENNReal.ofReal (x + y) := by
  rw [ENNReal.ofReal_add hx hy]; exact (norm_sub_T_le p sf sg φ).trans (add_le_add hf hg)
theorem stG_bh (sf : ContDiff ℝ ∞ f) (hf : norm_T p f φ ≤ ENNReal.ofReal x) : norm_T p (fun ψ => 1 / 2 * f ψ) φ ≤ ENNReal.ofReal x := by
  rw [sd_T_csmul p sf]
  refine le_trans ?_ hf
  calc _ ≤ 1 * norm_T p f φ := by gcongr; rw [← ofReal_norm, ENNReal.ofReal_le_one]; norm_num
    _ = _ := one_mul _
end alg

theorem stG_dI_smooth (h6f : Spec6f) {E : st_Env} (hE : E.Ok) (A : E.Pot) (b : E.Bk) (ζ : E.Fld) : ContDiff ℝ ∞ (fun ψ => E.dI A b ψ ζ) :=
  ((stG_I_smooth h6f hE A b).comp (contDiff_id.add contDiff_const)).sub (stG_It_smooth h6f hE A b)
theorem stG_r_smooth (h6f : Spec6f) {E : st_Env} (hE : E.Ok) (A : E.Pot) (b : E.Bk) (ζ : E.Fld) : ContDiff ℝ ∞ (stG_r E A b ζ) :=
  (stG_dI_smooth h6f hE A b ζ).add ((stG_e0_smooth E A b).mul (stG_d_smooth E A b ζ))
theorem stG_R1_smooth (h2e : Spec2e) (h6f : Spec6f) {E : st_Env} (hE : E.Ok) (A : E.Pot) (b : E.Bk) (ζ : E.Fld) : ContDiff ℝ ∞ (stG_R1 E A b ζ) := by
  have sd := stG_d_smooth E A b ζ
  have w : ContDiff ℝ ∞ (st_WB (E.w + E.Γ) (E.fU A) b) := stG_sum_smooth _ fun x _ => (h2e E hE _ _ x).2.2.2.smooth
  exact (stG_dI_smooth h6f hE A b ζ).sub ((stG_e0_smooth E A b).mul (((sd.neg.add (contDiff_const.mul (sd.pow 2))).add
    ((stG_WB_smooth h6f hE A b).comp (contDiff_id.add contDiff_const))).sub w))

set_option maxHeartbeats 1600000 in
theorem stG_H12 (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h1f : Spec1f) (h1g : Spec1g) (h1j : Spec1j) (h2b : Spec2b) (h2c : Spec2c) (h2e : Spec2e)
    (h2f : Spec2f) (h2g : Spec2g) (h2i : Spec2i) (h4c : Spec4c) (h4d : Spec4d) (h4g : Spec4g) (h5h : Spec5h) (h6f : Spec6f) :
    st_lvl1 fun E C => ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (p : Seminorm ℝ E.Fld) (s : Bool) (θ : ℝ), 1 ≤ θ →
      (∀ (F : E.Fn) φ, norm_T p F φ ≤ E.T' s F φ) → (∀ (F : E.Fn) φ, mom_pol 7 F → norm_T p F φ ≤ ENNReal.ofReal θ * E.Tp s F φ) →
      ∀ (b : E.Bk) (ζ φ : E.Fld), (s = false → φ = 0) →
      norm_T p (stG_H1 E A b ζ) φ ≤ ENNReal.ofReal (C * θ ^ 3 * E.ep s ^ 3 * stG_Z E b φ) * ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t) ∧
      ∀ b', norm_T p (stG_H2 E A b b' ζ) φ ≤ ENNReal.ofReal (C * θ ^ 3 * E.ep s ^ 3 * (stG_Z E b φ * stG_Z E b' φ)) *
        ((⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t)) * ⨆ t, ENNReal.ofReal (stG_Sv E s b' φ ζ t)) := by
  have a0 := stG_ep_small (st_lvl1_and (stG_pieces h1a h1b h1c h1d h1f h1g h1j h2b h2c h2e h2f h2g h2i h4c h4d h4g h5h h6f) (stG_det h1a h1b h1c h1d h1f h1g h1j h2b h2c h2e h2f h2g h2i))
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => 7 * C ^ 5) (fun _ _ _ _ _ _ _ _ C h => by linarith [one_le_pow₀ (n := 5) h]) ?_ a0
  rintro E hE C hC ⟨⟨⟨C₁, c1, c1', f1⟩, C₂, c2, c2', f2⟩, hep⟩ γ A hA p s θ hθ hp hpol b ζ φ hφ
  clear a0
  have hC0 : 0 < C := by linarith
  have θ0 : 0 < θ := by linarith
  obtain ⟨-, ep1⟩ := hep s
  have ep0 := (stG_ep_pos hE s).le
  have zz : ∀ b : E.Bk, 1 ≤ E.PB (st_up b) φ ∧ 1 + E.ph s (st_nb 15 b) φ ≤ E.PB (st_up b) φ ∧ 1 + E.php s (st_nb 15 (st_up b)) φ ≤ E.PB (st_up b) φ := fun b => by
    have z1 : 1 ≤ E.PB (st_up b) φ := by
      have : 0 ≤ norm_PhiY (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 15 (st_up b)) φ := apply_nonneg _ _
      unfold PB; linarith
    refine ⟨z1, ?_, ?_⟩
    · cases s
      · rw [hφ rfl] at z1 ⊢; unfold ph; rw [map_zero, add_zero]; exact z1
      · exact ((h5h E hE).2.2.2.2.2 (st_up b) b (by simp [st_pre]) φ).2
    · cases s
      · rw [hφ rfl] at z1 ⊢; rw [stG_php_zero, add_zero]; exact z1
      · exact le_of_eq (stG_PB_eq E _ _).symm
  -- polynomials
  have mono : ∀ {F : E.Fn} {x y : ℝ}, norm_T p F φ ≤ ENNReal.ofReal x → x ≤ y → norm_T p F φ ≤ ENNReal.ofReal y := fun h h' => h.trans (ENNReal.ofReal_le_ofReal h')
  have bW : ∀ b : E.Bk, norm_T p (st_WB (E.w + E.Γ) (E.fU A) b) φ ≤ ENNReal.ofReal (θ * C * E.ep s ^ 2 * E.PB (st_up b) φ ^ 6) := fun b => by
    obtain ⟨w1, -, -, -, w2, -, -⟩ := f2 γ A hA s b φ
    refine (hpol _ φ w2).trans ((mul_le_mul_right w1 _).trans ?_)
    rw [← ENNReal.ofReal_mul θ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (zz b).2.2; have := stG_php0 E s (st_nb 15 (st_up b)) φ
    calc _ ≤ θ * (C * E.ep s ^ 2 * E.PB (st_up b) φ ^ 6) := by gcongr
      _ = _ := by ring
  have bC : ∀ T, norm_T p (st_Cv E.Γ (st_Vb A b) (st_VX A T)) φ ≤ ENNReal.ofReal (θ * C * E.ep s ^ 2 * E.PB (st_up b) φ ^ 6) := fun T => by
    obtain ⟨-, -, -, w1, -, -, w2⟩ := f2 γ A hA s b φ
    refine (hpol _ φ (w2 T)).trans ((mul_le_mul_right (w1 T) _).trans ?_)
    rw [← ENNReal.ofReal_mul θ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (zz b).2.2; have := stG_php0 E s (st_nb 15 (st_up b)) φ
    calc _ ≤ θ * (C * E.ep s ^ 2 * E.PB (st_up b) φ ^ 6) := by gcongr
      _ = _ := by ring
  have bD : norm_T p (stG_DW E A b) φ ≤ ENNReal.ofReal (θ * C * E.ep s ^ 3 * E.PB (st_up b) φ ^ 6) := by
    obtain ⟨-, w1, -, -, -, w2, -⟩ := f2 γ A hA s b φ
    refine (hpol _ φ w2).trans ((mul_le_mul_right w1 _).trans ?_)
    rw [← ENNReal.ofReal_mul θ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (zz b).2.2; have := stG_php0 E s (st_nb 15 (st_up b)) φ
    calc _ ≤ θ * (C * E.ep s ^ 3 * E.PB (st_up b) φ ^ 6) := by gcongr
      _ = _ := by ring
  have bP : ∀ b : E.Bk, norm_T p (st_Vb (st_PP E.w E.Γ A) b) φ ≤ ENNReal.ofReal (C * E.ep s ^ 2 * E.PB (st_up b) φ ^ 6) := fun b => by
    obtain ⟨-, -, w1, -⟩ := f2 γ A hA s b φ
    refine (hp _ _).trans (LE.le.trans w1 (ENNReal.ofReal_le_ofReal ?_))
    have h1 := (zz b).2.1; have h2 := stG_ph0 E s (st_nb 15 b) φ
    have h3 := pow_le_pow_right₀ (zz b).1 (show 4 ≤ 6 by norm_num)
    have h4 := (pow_le_pow_left₀ (by linarith) h1 4).trans h3
    gcongr
  have sW : ∀ b : E.Bk, ContDiff ℝ ∞ (st_WB (E.w + E.Γ) (E.fU A) b) := fun b => (f2 γ A hA s b φ).2.2.2.2.1.1
  have sD := (f2 γ A hA s b φ).2.2.2.2.2.1.1
  have sC : ∀ T, ContDiff ℝ ∞ (st_Cv E.Γ (st_Vb A b) (st_VX A T)) := fun T => ((f2 γ A hA s b φ).2.2.2.2.2.2 T).1
  have sP : ∀ b : E.Bk, ContDiff ℝ ∞ (st_Vb (st_PP E.w E.Γ A) b) := fun b => stG_Vb_smooth _ b
  have se := fun b : E.Bk => stG_e0_smooth E A b
  set z := E.PB (st_up b) φ with hz
  have z1 : 1 ≤ z := (zz b).1
  have zp : ∀ k ≤ 12, z ^ k ≤ z ^ 12 := fun k h => pow_le_pow_right₀ z1 h
  set X := Real.exp (4 * E.g ^ (1 / 4 : ℝ) * z ^ 2) with hX
  have X0 : 0 ≤ X := (Real.exp_pos _).le
  have ep43 : E.ep s ^ 4 ≤ E.ep s ^ 3 := pow_le_pow_of_le_one ep0 ep1 (by norm_num)
  have θ3 : 1 ≤ θ ^ 3 := one_le_pow₀ hθ
  have θ23 : θ ^ 2 ≤ θ ^ 3 := pow_le_pow_right₀ hθ (by norm_num)
  have θ13 : θ ≤ θ ^ 3 := le_self_pow₀ hθ (by norm_num)
  have cp : ∀ k ≤ 5, C ^ k ≤ C ^ 5 := fun k h => pow_le_pow_right₀ hC h
  obtain ⟨e1, e2, e3, e4⟩ := f1 γ A hA p s θ hθ hp hpol b ζ φ hφ
  rw [← hz, ← hX] at e1 e2 e3 e4
  have hZ : stG_Z E b φ = z ^ 12 * (z ^ 6 * X) := by rw [stG_Z, ← hz, ← hX]; ring
  constructor
  · have G1 : norm_T p (fun ψ => 1 / 2 * (st_WB (E.w + E.Γ) (E.fU A) b ψ * st_Cv E.Γ (st_Vb A b) (st_VX A (univ \ st_bl b)) ψ) +
        1 / 2 * st_Vb (st_PP E.w E.Γ A) b ψ ^ 2 + stG_DW E A b ψ) φ ≤ ENNReal.ofReal (3 * C ^ 2 * θ ^ 3 * E.ep s ^ 3 * z ^ 12) := by
      have q1 := stG_bh p ((sW b).mul (sC _)) (stG_bm p (sW b) (sC (univ \ st_bl b)) (by positivity) (bW b) (bC _))
      have q2 : norm_T p (fun ψ => 1 / 2 * st_Vb (st_PP E.w E.Γ A) b ψ ^ 2) φ ≤ ENNReal.ofReal ((C * E.ep s ^ 2 * z ^ 6) ^ 2) := by
        refine stG_bh p ((sP b).pow 2) ((stG_T_pow p (sP b) 2 φ).trans ?_)
        rw [ENNReal.ofReal_pow (by positivity)]
        exact pow_le_pow_left₀ zero_le (bP b) 2
      refine mono (stG_ba p ((contDiff_const.mul ((sW b).mul (sC _))).add (contDiff_const.mul ((sP b).pow 2))) sD (by positivity) (by positivity)
        (stG_ba p (contDiff_const.mul ((sW b).mul (sC _))) (contDiff_const.mul ((sP b).pow 2)) (by positivity) (by positivity) q1 q2) bD) ?_
      rw [← hz]
      calc _ = C ^ 2 * θ ^ 2 * E.ep s ^ 4 * z ^ 12 + C ^ 2 * 1 * E.ep s ^ 4 * z ^ 12 + C * θ * E.ep s ^ 3 * z ^ 6 := by ring
        _ ≤ C ^ 2 * θ ^ 3 * E.ep s ^ 3 * z ^ 12 + C ^ 2 * θ ^ 3 * E.ep s ^ 3 * z ^ 12 + C ^ 2 * θ ^ 3 * E.ep s ^ 3 * z ^ 12 := by
            have := zp 6 (by norm_num); have : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
            gcongr
        _ = _ := by ring
    have sG : ContDiff ℝ ∞ (fun ψ => 1 / 2 * (st_WB (E.w + E.Γ) (E.fU A) b ψ * st_Cv E.Γ (st_Vb A b) (st_VX A (univ \ st_bl b)) ψ) +
        1 / 2 * st_Vb (st_PP E.w E.Γ A) b ψ ^ 2 + stG_DW E A b ψ) := ((contDiff_const.mul ((sW b).mul (sC _))).add (contDiff_const.mul ((sP b).pow 2))).add sD
    refine (norm_T_add_le p (stG_R1_smooth h2e h6f hE A b ζ) ((se b).mul sG) φ).trans ((add_le_add e4 ((norm_T_mul_le p (se b) sG φ).trans (mul_le_mul' e1 G1))).trans ?_)
    rw [mul_right_comm (ENNReal.ofReal _) _ (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [hZ]
    have z12 : 1 ≤ z ^ 12 := one_le_pow₀ z1
    have r1 : C₁ ≤ C ^ 5 := c1'.trans (le_self_pow₀ hC (by norm_num))
    have r2 : C₁ * (3 * C ^ 2) ≤ 3 * C ^ 5 := by
      calc _ ≤ C * (3 * C ^ 2) := by gcongr
        _ = 3 * C ^ 3 := by ring
        _ ≤ _ := by gcongr <;> first | exact hC | norm_num
    calc _ = C₁ * 1 * E.ep s ^ 3 * (1 * (z ^ 6 * X)) + C₁ * (3 * C ^ 2) * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * (z ^ 6 * X)) := by ring
      _ ≤ C ^ 5 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * (z ^ 6 * X)) + 3 * C ^ 5 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * (z ^ 6 * X)) := by gcongr
      _ = 4 * (C ^ 5 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * (z ^ 6 * X))) := by ring
      _ ≤ 7 * (C ^ 5 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * (z ^ 6 * X))) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · intro b'
    obtain ⟨u1, u2, u3, -⟩ := f1 γ A hA p s θ hθ hp hpol b' ζ φ hφ
    set y := E.PB (st_up b') φ with hy
    have y1 : 1 ≤ y := (zz b').1
    set X' := Real.exp (4 * E.g ^ (1 / 4 : ℝ) * y ^ 2) with hX'
    have X0' : 0 ≤ X' := (Real.exp_pos _).le
    have hZ' : stG_Z E b' φ = y ^ 12 * (y ^ 6 * X') := by rw [stG_Z, ← hy, ← hX']; ring
    have G2 : norm_T p (fun ψ => st_Vb (st_PP E.w E.Γ A) b ψ * st_Vb (st_PP E.w E.Γ A) b' ψ -
        (st_WB (E.w + E.Γ) (E.fU A) b ψ + st_WB (E.w + E.Γ) (E.fU A) b' ψ + st_WB (E.w + E.Γ) (E.fU A) b ψ * st_WB (E.w + E.Γ) (E.fU A) b' ψ) * st_Cv E.Γ (st_Vb A b) (st_VX A (st_bl b')) ψ) φ ≤
        ENNReal.ofReal (4 * C ^ 3 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * y ^ 12)) := by
      have q1 := stG_bm p (sP b) (sP b') (by positivity) (bP b) (bP b')
      have q2 := stG_ba p ((sW b).add (sW b')) ((sW b).mul (sW b')) (by positivity) (by positivity) (stG_ba p (sW b) (sW b') (by positivity) (by positivity) (bW b) (bW b')) (stG_bm p (sW b) (sW b') (by positivity) (bW b) (bW b'))
      have q3 := stG_bm p (((sW b).add (sW b')).add ((sW b).mul (sW b'))) (sC (st_bl b')) (by positivity) q2 (bC _)
      refine mono (stG_bs p ((sP b).mul (sP b')) ((((sW b).add (sW b')).add ((sW b).mul (sW b'))).mul (sC _)) (by positivity) (by positivity) q1 q3) ?_
      rw [← hz, ← hy]
      have z6 : 1 ≤ z ^ 6 := one_le_pow₀ z1
      have y6 : 1 ≤ y ^ 6 := one_le_pow₀ y1
      have y12 : 1 ≤ y ^ 12 := one_le_pow₀ y1
      have y612 : y ^ 6 ≤ y ^ 12 := pow_le_pow_right₀ y1 (by norm_num)
      have ep2 : E.ep s ^ 2 ≤ 1 := pow_le_one₀ ep0 ep1
      have t1 : θ * C * E.ep s ^ 2 * z ^ 6 + θ * C * E.ep s ^ 2 * y ^ 6 + θ * C * E.ep s ^ 2 * z ^ 6 * (θ * C * E.ep s ^ 2 * y ^ 6) ≤ 3 * (θ ^ 2 * C ^ 2 * E.ep s ^ 2 * z ^ 6 * y ^ 6) := by
        have v0 : θ ≤ θ ^ 2 := le_self_pow₀ hθ (by norm_num)
        have v1 : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
        have v2 : θ * C * E.ep s ^ 2 * z ^ 6 * 1 ≤ θ ^ 2 * C ^ 2 * E.ep s ^ 2 * z ^ 6 * y ^ 6 := by gcongr
        have v3 : θ * C * E.ep s ^ 2 * 1 * y ^ 6 ≤ θ ^ 2 * C ^ 2 * E.ep s ^ 2 * z ^ 6 * y ^ 6 := by gcongr
        have v4 : θ ^ 2 * C ^ 2 * E.ep s ^ 2 * z ^ 6 * y ^ 6 * E.ep s ^ 2 ≤ θ ^ 2 * C ^ 2 * E.ep s ^ 2 * z ^ 6 * y ^ 6 * 1 := by gcongr
        linarith
      calc _ ≤ C * E.ep s ^ 2 * z ^ 6 * (C * E.ep s ^ 2 * y ^ 6) + 3 * (θ ^ 2 * C ^ 2 * E.ep s ^ 2 * z ^ 6 * y ^ 6) * (θ * C * E.ep s ^ 2 * z ^ 6) := by gcongr
        _ = C ^ 2 * 1 * E.ep s ^ 4 * (z ^ 6 * y ^ 6) + 3 * (C ^ 3 * θ ^ 3 * E.ep s ^ 4 * (z ^ 12 * y ^ 6)) := by ring
        _ ≤ C ^ 3 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * y ^ 12) + 3 * (C ^ 3 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * y ^ 12)) := by
            have := zp 6 (by norm_num); have : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
            gcongr
        _ = _ := by ring
    have sG : ContDiff ℝ ∞ (fun ψ => st_Vb (st_PP E.w E.Γ A) b ψ * st_Vb (st_PP E.w E.Γ A) b' ψ -
        (st_WB (E.w + E.Γ) (E.fU A) b ψ + st_WB (E.w + E.Γ) (E.fU A) b' ψ + st_WB (E.w + E.Γ) (E.fU A) b ψ * st_WB (E.w + E.Γ) (E.fU A) b' ψ) * st_Cv E.Γ (st_Vb A b) (st_VX A (st_bl b')) ψ) :=
      ((sP b).mul (sP b')).sub ((((sW b).add (sW b')).add ((sW b).mul (sW b'))).mul (sC _))
    have r := fun b => stG_r_smooth h6f hE A b ζ
    have ed := fun b => (se b).mul (stG_d_smooth E A b ζ)
    have n2 : norm_T p (fun ψ => -(stG_e0 E A b ψ * stG_d E A b ζ ψ)) φ = _ := norm_T_neg p (fun ψ => stG_e0 E A b ψ * stG_d E A b ζ ψ) φ
    refine (norm_T_add_le p ((((ed b).neg.mul (r b')).sub ((r b).mul (ed b'))).add ((r b).mul (r b'))) (((se b).mul (se b')).mul sG) φ).trans ((add_le_add
      ((norm_T_add_le p (((ed b).neg.mul (r b')).sub ((r b).mul (ed b'))) ((r b).mul (r b')) φ).trans (add_le_add ((norm_sub_T_le p ((ed b).neg.mul (r b')) ((r b).mul (ed b')) φ).trans
        (add_le_add ((norm_T_mul_le p (ed b).neg (r b') φ).trans (mul_le_mul' (n2.trans_le e2) u3)) ((norm_T_mul_le p (r b) (ed b') φ).trans (mul_le_mul' e3 u2))))
        ((norm_T_mul_le p (r b) (r b') φ).trans (mul_le_mul' e3 u3))))
      ((norm_T_mul_le p ((se b).mul (se b')) sG φ).trans (mul_le_mul' ((norm_T_mul_le p (se b) (se b') φ).trans (mul_le_mul' e1 u1)) G2))).trans ?_)
    set S := ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t)
    set S' := ⨆ t, ENNReal.ofReal (stG_Sv E s b' φ ζ t)
    have com : ∀ x y : ℝ, 0 ≤ x → ENNReal.ofReal x * S * (ENNReal.ofReal y * S') = ENNReal.ofReal (x * y) * (S * S') := fun x y hx => by
      rw [ENNReal.ofReal_mul hx]; ring
    rw [com _ _ (by positivity), com _ _ (by positivity), com _ _ (by positivity), com _ _ (by positivity), mul_right_comm (ENNReal.ofReal _) _ (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← add_mul, ← add_mul,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [hZ, hZ']
    have z12 : 1 ≤ z ^ 12 := one_le_pow₀ z1
    have y12 : 1 ≤ y ^ 12 := one_le_pow₀ y1
    set Q := (z ^ 6 * X) * (y ^ 6 * X') with hQ
    have Q0 : 0 ≤ Q := by positivity
    have c5 : C₁ ^ 2 ≤ C ^ 5 := (pow_le_pow_left₀ (by linarith) c1' 2).trans (cp 2 (by norm_num))
    have c25 : C₁ ^ 2 * (4 * C ^ 3) ≤ 4 * C ^ 5 := by
      calc _ ≤ C ^ 2 * (4 * C ^ 3) := by gcongr
        _ = _ := by ring
    calc _ = C₁ ^ 2 * θ * E.ep s ^ 3 * (1 * 1 * Q) + C₁ ^ 2 * θ * E.ep s ^ 3 * (1 * 1 * Q) + C₁ ^ 2 * θ ^ 2 * E.ep s ^ 4 * (1 * 1 * Q) +
          C₁ ^ 2 * (4 * C ^ 3) * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * y ^ 12 * Q) := by rw [hQ]; ring
      _ ≤ C ^ 5 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * y ^ 12 * Q) + C ^ 5 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * y ^ 12 * Q) + C ^ 5 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * y ^ 12 * Q) +
          4 * C ^ 5 * θ ^ 3 * E.ep s ^ 3 * (z ^ 12 * y ^ 12 * Q) := by gcongr
      _ = _ := by rw [hQ]; ring
end Rg
