import FixedCoupling.RgStB5a
import FixedCoupling.RgStSpecT
import FixedCoupling.RgStSpec4
/-!
# Package 2, part 5b: `P` and `E₊θV - V` (Spec2g), clause (iii) of the proposition (SpecT_W)
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

theorem st_2g (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h1e : Spec1e) (h1f : Spec1f) (h1j : Spec1j) (h2c : Spec2c) (h2d : Spec2d) (h2e : Spec2e)
    (h2i : Spec2i) (h3j : Spec3j) : Spec2g := by
  refine st_lvl1_mono (fun _ _ _ _ L _ _ _ C => 5 * (L : ℝ) ^ 4 * C ^ 3 + C) (fun _ _ _ _ L _ _ _ C h => ?_) ?_
    (st_lvl1_and (st_lvl1_and h2c h2d) (st_lvl01 (st_lvl0_and (st_lvl0_and (stB_nvEV h1a h1d h2i) stB_heat_near) (st_lvl0_and (stB_heat_coef h1a h1b h1e h1j h3j) h3j))))
  · have : 0 ≤ C ^ 3 := by positivity
    have : (0:ℝ) ≤ (L:ℝ) ^ 4 := by positivity
    have : 0 ≤ 5 * (L:ℝ) ^ 4 * C ^ 3 := by positivity
    linarith
  rintro E hE C hC ⟨⟨C₀, k0, e0, ⟨C₁, l1, c1, h1⟩, C₂, l2, c2, h2⟩, C₃, l3, c3, ⟨C₄, l4, c4, ⟨C₅, -, -, -, h5⟩, C₆, l6, c6, -, -, h6⟩, C₇, l7, c7, ⟨C₈, l8, c8, h8⟩, C₉, l9, c9, h9⟩
  obtain ⟨hΓ, hw, iΓ, iw, RΓ, Rw, -⟩ := st_2a E hE
  have hN := stB_hjN hE
  have hj : E.j ≤ E.N := by omega
  have L0 := stB_Lpos hE
  have L1 : (1:ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have C0 : 0 ≤ C := by linarith
  have L4 : (0:ℝ) < (E.L : ℝ) ^ (4 * E.j) := by positivity
  refine ⟨fun A A' => ?_, fun s A => ?_⟩
  · have n1 := stB_nV_nonneg E.j (E.H false) A
    have n2 := stB_nV_nonneg E.j (E.H false) A'
    have m1 := stB_nV_nonneg E.j (E.H false) (st_EV E.Γ A)
    have m2 := stB_nV_nonneg E.j (E.H false) (st_EV E.Γ A')
    refine stB_nV_le _ (stB_H_pos hE false) _ (by positivity) fun x S => ?_
    have pW : mom_pol 9 (st_Wb E.w A A' x) := stA_pol_mono (by norm_num) (h2e E hE A A' x).1
    have rW := (h2e E hE A A' x).2.2.1
    have l1 : (1:ℝ) ≤ (E.L : ℝ) ^ E.j := one_le_pow₀ L1
    have l2 : (E.L : ℝ) ^ E.j ≤ (E.L : ℝ) ^ (E.j + 1) := pow_le_pow_right₀ L1 (by omega)
    have bb : stB_ball 1 x ⊆ st_nb 15 (st_bk (E.j + 1) x : E.Bp) := stB_ball_nb hN 15 (by push_cast; linarith) x
    -- regularity at scale `j+1`
    have rW' : st_Reg (st_Wb E.w A A' x) (st_nb 15 (st_bk (E.j + 1) x : E.Bp)) :=
      stB_reg_smul (stB_oml_reg h1a hE (stB_reg_mono (stB_FCsum_reg h1a h1b h1c h1d hE hw (by positivity) Rw A A' x)
        (stB_ball_nb hN 15 (by push_cast; linarith) x)) x bb) _
    have eC : st_Cv E.Γ (st_Vx A x) (st_VX A' univ) = ∑ y, st_FC E.Γ (st_Vx (st_EV E.Γ A) x) (st_Vx (st_EV E.Γ A') y) := by
      have := stB_Cv_sum h1a h1c h1d h1f hE A A' {x} univ
      simpa only [st_VX, sum_singleton] using this
    have pC : mom_pol 7 (st_Cv E.Γ (st_Vx A x) (st_VX A' univ)) := by
      rw [eC]; exact stA_pol_sum _ fun y _ => stB_FC_pol hΓ (h1a E hE _ x).1 (h1a E hE _ y).1
    have rC : st_Reg (st_Cv E.Γ (st_Vx A x) (st_VX A' univ)) (st_nb 15 (st_bk (E.j + 1) x : E.Bp)) := by
      rw [eC]; exact stB_reg_sum _ fun y _ => (stB_FC1_nb h1a h1b h1d hE hΓ hN RΓ _ _ x y).1
    have eE : st_E E.Γ (st_Wb E.w A A' x) = st_heat (1 / 2) E.Γ (st_Wb E.w A A' x) := (h1d E hE E.Γ hΓ).1 _ (stA_pol_mono (by norm_num) pW)
    let X : ℝ := ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv false A * E.nv false A'
    have X0 : 0 ≤ X := by positivity
    have ra1 : E.ra false = 1 := stB_ra_false hE
    have tW : E.T' false (st_heat (1 / 2) E.Γ (st_Wb E.w A A' x)) 0 ≤ ENNReal.ofReal (C ^ 2 * X) := by
      have hd : norm_Dep (st_Wb E.w A A' x) (st_nb 16 (st_bk E.j x : E.Bk)) := stB_dep_mono rW.dep fun y hy => by
        rw [st_mem_nb hj] at hy ⊢
        rw [bnd_mem_box] at hy ⊢
        obtain ⟨z, hz, h⟩ := hy
        exact ⟨z, fun i => (hz i).trans (by push_cast), h⟩
      refine ((h6 false (1 / 2) (by norm_num [abs_of_pos]) (st_bk E.j x) _ hd 0).1 pW).trans ?_
      have : E.T' false (st_Wb E.w A A' x) 0 ≤ ENNReal.ofReal (C * X) := by
        refine (stB_Wb_T h1a h1c h1e hE _ hw A A' x 0).trans ((h2 false A A' x).1.trans (ENNReal.ofReal_le_ofReal ?_))
        rw [ra1]
        calc _ = C₂ * X := by simp only [X]; ring
          _ ≤ _ := by gcongr; linarith
      refine (mul_le_mul_right this _).trans ?_
      rw [← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ C * (C * X) := by gcongr; linarith
        _ = _ := by ring
    have tC : E.T' false ((1 / 2 : ℂ) • st_Cv E.Γ (st_Vx A x) (st_VX A' univ)) 0 ≤ ENNReal.ofReal (4 * C * X) := by
      refine (stB_half pC.1 0).trans ?_
      rw [eC]
      refine (stB_T_sum _ 0 univ fun y _ => (stB_FC_pol hΓ (h1a E hE _ x).1 (h1a E hE _ y).1).1).trans ((h1 false _ _ x).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [ra1]
      calc _ ≤ C * 1 * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * (2 * E.nv false A) * (2 * E.nv false A') := by
            gcongr
            · linarith
            · exact h5 false A
            · exact h5 false A'
        _ = _ := by simp only [X]; ring
    have sE := stB_heat_reg h1b hE hΓ (1 / 2) (stA_pol_mono (by norm_num) pW) rW'
    have sC := stB_reg_smul rC (1 / 2 : ℂ)
    have tot : E.T' false (st_E E.Γ (st_Wb E.w A A' x) + (1 / 2 : ℂ) • st_Cv E.Γ (st_Vx A x) (st_VX A' univ)) 0 ≤ ENNReal.ofReal (5 * C ^ 2 * X) := by
      rw [eE]
      refine (norm_T_add_le _ sE.smooth sC.smooth 0).trans ((add_le_add tW tC).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : C * X ≤ C ^ 2 * X := mul_le_mul_of_nonneg_right (by nlinarith) X0
      linarith
    have reg := stB_reg_add sE sC
    rw [← eE] at reg
    have fin := (h9 (E.j + 1) le_rfl x _ reg (E.H false) (by exact_mod_cast stB_H_pos hE false) (5 * C ^ 2 * X) (by positivity)
      ((norm_T_mono_Phi (by exact_mod_cast (stB_H_pos hE false).ne') (by exact_mod_cast (stB_H_pos hE false).ne') le_rfl
        (by exact_mod_cast Nat.pow_le_pow_right (NeZero.pos E.L) (by omega)) _ _ _).trans tot)).1 S
    have hd : (E.L : ℝ) ^ sY_dif S ≤ (E.L : ℝ) ^ 4 := pow_le_pow_right₀ L1 (by cases S <;> simp [sY_dif])
    have hf : 0 ≤ st_fac S := by cases S <;> simp [st_fac]
    have hH := stB_H_pos hE false
    show st_w E.L E.j (E.H false) S * ‖st_locx x _ S‖ ≤ _
    set Z := ‖st_locx x (st_E E.Γ (st_Wb E.w A A' x) + (1 / 2 : ℂ) • st_Cv E.Γ (st_Vx A x) (st_VX A' univ)) S‖
    calc _ = (E.L : ℝ) ^ (4 * E.j) * (E.L : ℝ) ^ sY_dif S * (st_fac S * (E.H false : ℝ) ^ sY_deg S / ((E.L : ℝ) ^ (E.j + 1)) ^ sY_dif S * Z) := by
          unfold st_w; rw [pow_succ, mul_pow]; field_simp
      _ ≤ (E.L : ℝ) ^ (4 * E.j) * (E.L : ℝ) ^ 4 * (C₉ * (5 * C ^ 2 * X)) := by
          gcongr
      _ = 5 * (E.L : ℝ) ^ 4 * C₉ * C ^ 2 * E.nv false A * E.nv false A' := by simp only [X]; field_simp
      _ ≤ (5 * (E.L : ℝ) ^ 4 * C * C ^ 2 + C) * E.nv false A * E.nv false A' := by
          have : 5 * (E.L : ℝ) ^ 4 * C₉ * C ^ 2 ≤ 5 * (E.L : ℝ) ^ 4 * C * C ^ 2 + C := by
            have : 5 * (E.L : ℝ) ^ 4 * C₉ * C ^ 2 ≤ 5 * (E.L : ℝ) ^ 4 * C * C ^ 2 := by gcongr; linarith
            linarith
          gcongr
      _ = _ := by ring
  · have n1 := stB_nV_nonneg E.j (E.H s) A
    have r0 := stB_ra_pos hE s
    have e : st_EV E.Γ A - A = fun x => st_locx x (st_heat (1 / 2) E.Γ (st_Vx A x) - st_Vx A x) := by
      funext x
      have hF := (h1a E hE A x).1
      have hs := stB_heat_pol hE hΓ (1 / 2) hF
      have t := (h1e E hE x).2.1 (-1) (st_Vx A x) (st_heat (1 / 2) E.Γ (st_Vx A x)) hF.1.contDiffAt hs.1.contDiffAt
      rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub, (h1e E hE x).1 A] at t
      rw [t, Pi.sub_apply, st_EV, (h1d E hE E.Γ hΓ).1 _ (stA_pol_mono (by norm_num) hF)]
    rw [e]
    refine (h8 s (1 / 2) (by norm_num [abs_of_pos]) A).1.trans ?_
    have : C₈ ≤ 5 * (E.L : ℝ) ^ 4 * C ^ 3 + C := by
      have : 0 ≤ 5 * (E.L:ℝ) ^ 4 * C ^ 3 := by positivity
      linarith
    gcongr

theorem st_T_W (h2b : Spec2b) (h2f : Spec2f) (h4m : Spec4m) : SpecT_W := by
  refine st_lvl12 (st_lvl1_mono (fun _ _ k₀ _ _ l₀ _ _ C => (4 + 2 * ((l₀ : ℝ) / k₀) ^ 2) * C ^ 3) (fun _ _ k₀ _ _ l₀ _ _ C h => ?_) ?_ (st_lvl1_and h2f (st_lvl1_chain h4m h2b)))
  · have : 1 ≤ C ^ 3 := one_le_pow₀ h
    have : 0 ≤ ((l₀ : ℝ) / k₀) ^ 2 := by positivity
    nlinarith
  rintro E hE C hC ⟨⟨C₁, l1, c1, h1⟩, C₂, l2, c2, C₃, l3, c3, h3, C₄, l4, c4, h4⟩ γ Vb Kb V K hD
  have g0 := hE.g0
  have B1 := hE.B1
  have k0 := hE.k0
  have G : E.Gd C₃ V := h3 V ⟨V, hD.V, by
    rw [sub_self]
    exact (stB_nV_le E.j (stB_H_pos hE false) (0 : E.Pot) le_rfl fun x S => by simp).trans (mul_pos hE.e0 g0).le⟩
  have n1 := stB_nV_nonneg E.j (E.H false) V
  have n2 := stB_nV_nonneg E.j (E.H true) V
  have a1 : E.nv false V ≤ C * ((1 + E.B) * E.g) := G.nrm.trans (by gcongr; linarith)
  have q0 : 0 < E.g ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos g0 _
  have q2 : (E.g ^ (1 / 2 : ℝ)) ^ 2 = E.g := by rw [← Real.rpow_natCast, ← Real.rpow_mul g0.le]; norm_num
  have a2 : E.nv true V ≤ C * (1 + E.B * E.g ^ (1 / 2 : ℝ)) := ((h4 true V).2.2.2.1 G).trans (by gcongr; linarith)
  have r1 := stB_ra_false hE
  have r2 := stB_ra_true hE
  have C0 : 0 ≤ C := by linarith
  have w0 : 0 ≤ ((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 := by positivity
  refine ⟨fun b => ?_, fun b => ?_⟩
  · refine ((h1 false V V 0).1 b).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [stB_ph0, r1]
    calc _ ≤ C * 1 * (C * ((1 + E.B) * E.g)) * (C * ((1 + E.B) * E.g)) * (1 + 0) ^ 6 := by gcongr
      _ = 1 * C ^ 3 * (1 + E.B) ^ 2 * E.g ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · refine ((h1 true V V 0).1 b).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [stB_ph0, r2]
    calc _ ≤ C * (((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ)) * (C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) * (C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) * (1 + 0) ^ 6 := by
          gcongr
      _ = ((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 * C ^ 3 * (1 + E.B * E.g ^ (1 / 2 : ℝ)) ^ 2 * E.g ^ (1 / 2 : ℝ) := by ring
      _ ≤ ((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 * C ^ 3 * (2 * (1 + E.B ^ 2 * E.g)) * E.g ^ (1 / 2 : ℝ) := by
          gcongr
          have : (E.B * E.g ^ (1 / 2 : ℝ)) ^ 2 = E.B ^ 2 * E.g := by rw [mul_pow, q2]
          nlinarith [sq_nonneg (1 - E.B * E.g ^ (1 / 2 : ℝ))]
      _ = 2 * ((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 * C ^ 3 * (1 + E.B ^ 2 * E.g) * E.g ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := by gcongr; linarith
end Rg
