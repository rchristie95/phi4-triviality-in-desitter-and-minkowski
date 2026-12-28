import FixedCoupling.RgStH4b
/-!
# Package 8, file 5: 8f and 8l
-/
open Finset
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
theorem stH_ra {E : st_Env} (hE : E.Ok) : E.ra false = 1 ∧ E.ra true = E.q.l₀ ^ 2 / E.q.k₀ ^ 2 * E.g ^ (1 / 2 : ℝ) := by
  have h1 := stE_l0 hE
  have hk := hE.k0
  have hg := hE.g0
  have hL : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  constructor
  · rw [st_Env.ra, div_self (stE_H_pos hE false).ne', one_pow]
  · rw [st_Env.ra, stE_H_true hE, stE_H_false, mul_div_mul_right _ _ (by positivity), div_pow, mul_pow, ← Real.rpow_natCast (E.g ^ (-1 / 4 : ℝ)), ← Real.rpow_mul hg.le,
      show (-1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hg.le]
    field_simp
/-- A bound for the numbers in 8f. -/
noncomputable def stH_f0 (C : ℝ) (q : st_Prm) (c B : ℝ) : ℝ := 2 * |C| ^ 4 * (|c| * (1 + |B|) + 17 * |C| * (q.l₀ ^ 2 / q.k₀ ^ 2)) + 1
theorem stH_8f_num {E : st_Env} (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (hg : E.g ≤ stH_f0 C E.q E.c E.B ^ (-(2 : ℝ))) (s : Bool) {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ if s then C * E.g⁻¹ * C else C) (hy : y ≤ if s then 17 else E.c * ((1 + E.B) * E.g)) :
    C * (2 * (C * E.ra s * x * y)) ≤ E.lam s 1 * E.g ^ (1 / 2 : ℝ) := by
  obtain ⟨r0, r1⟩ := stH_ra hE
  have hg0 := hE.g0
  have hc := hE.c1
  have hB := hE.B1
  have hk := hE.k0
  have hl := stE_l0 hE
  set K := stH_f0 C E.q E.c E.B with hK
  have K1 : 1 ≤ K := by rw [hK, stH_f0]; have : 0 ≤ 2 * |C| ^ 4 * (|E.c| * (1 + |E.B|) + 17 * |C| * (E.q.l₀ ^ 2 / E.q.k₀ ^ 2)) := by positivity
                        linarith
  have h1 : E.g ^ (1 / 2 : ℝ) * K ≤ 1 := by
    have := Real.rpow_le_rpow hg0.le hg (show (0:ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_mul (by linarith), show -(2:ℝ) * (1 / 2) = -1 by norm_num, Real.rpow_neg_one] at this
    calc _ ≤ K⁻¹ * K := by gcongr
      _ = 1 := inv_mul_cancel₀ (by linarith)
  have p0 : 0 < E.g ^ (1 / 2 : ℝ) := by positivity
  have e : E.g ^ (1 / 2 : ℝ) * E.g ^ (1 / 2 : ℝ) = E.g := by rw [← Real.rpow_add hg0]; norm_num
  have Ke : K = 2 * C ^ 4 * (E.c * (1 + E.B) + 17 * C * (E.q.l₀ ^ 2 / E.q.k₀ ^ 2)) + 1 := by
    rw [hK, stH_f0, abs_of_nonneg (by linarith : 0 ≤ C), abs_of_nonneg (by linarith : 0 ≤ E.c), abs_of_nonneg (by linarith : 0 ≤ E.B)]
  have q0 : 0 ≤ (E.q.l₀ : ℝ) ^ 2 / E.q.k₀ ^ 2 := by positivity
  have c34 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  cases s
  · simp only [Bool.false_eq_true, ite_false, st_Env.lam] at hx hy ⊢
    rw [r0, one_mul]
    have h3 : 2 * C ^ 4 * (E.c * (1 + E.B)) ≤ K := by
      rw [Ke]; have : 0 ≤ 2 * C ^ 4 * (17 * C * (E.q.l₀ ^ 2 / E.q.k₀ ^ 2)) := by positivity
      linarith
    calc C * (2 * (C * 1 * x * y)) ≤ C * (2 * (C * 1 * C * (E.c * ((1 + E.B) * E.g)))) := by gcongr
      _ = 2 * C ^ 3 * (E.c * (1 + E.B)) * E.g := by ring
      _ ≤ 2 * C ^ 4 * (E.c * (1 + E.B)) * E.g := by gcongr
      _ ≤ K * E.g := by gcongr
      _ = E.g ^ (1 / 2 : ℝ) * (E.g ^ (1 / 2 : ℝ) * K) := by nth_rewrite 1 [← e]; ring
      _ ≤ E.g ^ (1 / 2 : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  · simp only [ite_true, st_Env.lam] at hx hy ⊢
    rw [r1]
    have h3 : 2 * C ^ 4 * (17 * C * (E.q.l₀ ^ 2 / E.q.k₀ ^ 2)) ≤ K := by
      rw [Ke]; have : 0 ≤ 2 * C ^ 4 * (E.c * (1 + E.B)) := by positivity
      linarith
    have e2 : E.g ^ (-(9 / 4) : ℝ) * E.g ^ (1 / 2 : ℝ) = E.g⁻¹ * E.g ^ (-(3 / 4) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hg0, ← Real.rpow_add hg0]; norm_num
    have h4 : 1 ≤ E.g ^ (-(3 / 4) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hE.g1 (by norm_num)
    have c45 : C ^ 4 ≤ C ^ 5 := pow_le_pow_right₀ hC (by norm_num)
    calc C * (2 * (C * (E.q.l₀ ^ 2 / E.q.k₀ ^ 2 * E.g ^ (1 / 2 : ℝ)) * x * y)) ≤ C * (2 * (C * (E.q.l₀ ^ 2 / E.q.k₀ ^ 2 * E.g ^ (1 / 2 : ℝ)) * (C * E.g⁻¹ * C) * 17)) := by gcongr
      _ = 2 * 17 * C ^ 4 * (E.q.l₀ ^ 2 / E.q.k₀ ^ 2) * E.g ^ (1 / 2 : ℝ) * E.g⁻¹ := by ring
      _ ≤ 2 * 17 * C ^ 5 * (E.q.l₀ ^ 2 / E.q.k₀ ^ 2) * E.g ^ (1 / 2 : ℝ) * E.g⁻¹ := by gcongr
      _ = E.g ^ (1 / 2 : ℝ) * (2 * C ^ 4 * (17 * C * (E.q.l₀ ^ 2 / E.q.k₀ ^ 2))) * E.g⁻¹ := by ring
      _ ≤ E.g ^ (1 / 2 : ℝ) * K * E.g⁻¹ := by gcongr
      _ ≤ 1 * E.g⁻¹ := by gcongr
      _ ≤ E.g ^ (-(3 / 4) : ℝ) * E.g⁻¹ := by gcongr
      _ = _ := by rw [mul_one, e2, mul_comm]

/-- `Lin2` at a block. -/
theorem stH_Lin2_b {E : st_Env} (V : E.Pot) (k : E.Act) (b : E.Bk) : E.Lin2 V k {b} = fun φ => Complex.exp (-st_Vb V b φ) *
    ((∑ x ∈ st_bl b, st_Wb E.w (st_Q E.w V k) V x) φ + (∑ x ∈ st_bl b, st_Wb E.w V (st_Q E.w V k) x) φ) := by
  funext φ; simp only [st_Env.Lin2, card_singleton, ite_true, sum_singleton, Finset.sum_apply, sum_add_distrib]
theorem stH_Wsum_reg (h2e : Spec2e) {E : st_Env} (hE : E.Ok) (A A' : E.Pot) (b : E.Bk) : st_Reg (∑ x ∈ st_bl b, st_Wb E.w A A' x) (st_nb 15 b) :=
  stF_Reg_sum _ _ fun x hx => (st_mem_bl (stC_ok hE).1).1 hx ▸ (h2e E hE A A' x).2.2.1
theorem stH_exp_reg (h1a : Spec1a) {E : st_Env} (hE : E.Ok) (A : E.Pot) (b : E.Bk) : st_Reg (fun φ => Complex.exp (-st_Vb A b φ)) (st_nb 15 b) :=
  stF_Reg_exp (stF_Reg_neg (stF_Reg_mono (stF_Vb_reg h1a hE (stC_ok hE).1 A b) (stF_nb_mono (by norm_num) b)))
theorem stH_Tj_mul {E : st_Env} (s : Bool) {F G : E.Fn} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (φ : E.Fld) : E.T' s (F * G) φ ≤ E.T' s F φ * E.T' s G φ := by
  unfold st_Env.T'; exact norm_T_mul_le _ hF hG φ
theorem stH_Tj_add {E : st_Env} (s : Bool) {F G : E.Fn} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {φ : E.Fld} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : E.T' s F φ ≤ ENNReal.ofReal a) (h2 : E.T' s G φ ≤ ENNReal.ofReal b) : E.T' s (F + G) φ ≤ ENNReal.ofReal (a + b) := by
  unfold st_Env.T' at *; exact stH_T_add hF hG ha hb h1 h2
/-- 8f. -/
theorem st_8f (h1a : Spec1a) (h2b : Spec2b) (h2e : Spec2e) (h2f : Spec2f) (h3g : Spec3g) (h4e : Spec4e) : Spec8f := by
  refine st_lvl3_free (st_lvl23 (st_lvl12 (st_lvl1_imp ?_ (st_lvl1_g (fun C q _ _ c _ _ B => stH_f0 C q c B ^ (-(2 : ℝ))) (fun C q _ _ c _ _ B => by unfold stH_f0; positivity)
    (st_lvl1_and h2b (st_lvl1_and h2f (st_lvl1_and h3g (st_lvl01 (st_lvl0_and (h4e 6) stH_nv)))))))))
  rintro E hE C hC ⟨⟨⟨C₁, c1, c1', F1⟩, _, m0, m1, ⟨C₂, c2, c2', F2⟩, _, n0, n1, ⟨C₃, c3, c3', F3⟩, _, o0, o1, ⟨C₄, c4, c4', F4⟩, _, _, _, F5⟩, hg⟩ hj V hV hVg k hk hkn b s φ
  have k2 : C₂ ≤ C := c2'.trans m1
  have k3 : C₃ ≤ C := c3'.trans (n1.trans m1)
  have k4 : C₄ ≤ C := c4'.trans (o1.trans (n1.trans m1))
  have hg0 := hE.g0
  have hQ : E.nv false (st_Q E.w V k) ≤ C₃ := by
    have := (F3 V hV k hk 1 zero_le_one (by rwa [ENNReal.ofReal_one])).1; rwa [mul_one] at this
  set Q := st_Q E.w V k with hQd
  set z := 1 + E.ph s (st_nb 15 b) φ with hz
  have z0 : 1 ≤ z := by have := stH_ph_nn (E := E) s (st_nb 15 b) φ; linarith
  have x0 : 0 ≤ E.nv s Q := norm_nonneg _
  have y0 : 0 ≤ E.nv s V := norm_nonneg _
  have r0 : 0 ≤ E.ra s := sq_nonneg _
  have num := stH_8f_num hE hC hg s x0 y0 (by
      cases s
      · simp only [Bool.false_eq_true, ite_false]; exact hQ.trans k3
      · simp only [ite_true]
        refine ((F1 true Q).2.2.1).trans ?_
        have : 0 ≤ E.nv false Q := norm_nonneg _
        gcongr; exact hQ.trans k3) (by
      cases s
      · simp only [Bool.false_eq_true, ite_false]; exact hVg.nrm
      · simp only [ite_true]; exact F5 V hVg true)
  have b1 : ∀ A A' : E.Pot, E.nv s A * E.nv s A' = E.nv s Q * E.nv s V → E.T' s (∑ x ∈ st_bl b, st_Wb E.w A A' x) φ ≤ ENNReal.ofReal (C * E.ra s * E.nv s Q * E.nv s V * z ^ 6) := fun A A' h => by
    refine ((F2 s A A' φ).1 b).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc (C₂ * E.ra s), h, ← mul_assoc]; gcongr
  have w1 := (stH_Wsum_reg h2e hE Q V b).smooth
  have w2 := (stH_Wsum_reg h2e hE V Q b).smooth
  have we := (stH_exp_reg h1a hE V b).smooth
  have t0 : 0 ≤ C * E.ra s * E.nv s Q * E.nv s V * z ^ 6 := by positivity
  have b2 := stH_Tj_add s w1 w2 t0 t0 (b1 Q V rfl) (b1 V Q (mul_comm _ _))
  have b3 : ENNReal.ofReal (z ^ 6) * E.T' s (fun ψ => Complex.exp (-st_Vb V b ψ)) φ ≤ ENNReal.ofReal (C * E.R s 1 {b} φ) := by
    have hR := stH_R_pos s 1 {b} φ
    refine (mul_le_mul_right le_add_self _).trans ((F4 hj V hVg b s φ).trans (ENNReal.ofReal_le_ofReal ?_)); gcongr
  rw [stH_Lin2_b]
  refine (stH_Tj_mul s we (w1.add w2) φ).trans ?_
  refine (stH_ofR_mul (x := z ^ 6) (c := 2 * (C * E.ra s * E.nv s Q * E.nv s V)) (by positivity) b3 (b2.trans (ENNReal.ofReal_le_ofReal (by linarith)))).trans (ENNReal.ofReal_le_ofReal ?_)
  have hR := stH_R_pos s 1 {b} φ
  calc _ = C * (2 * (C * E.ra s * E.nv s Q * E.nv s V)) * E.R s 1 {b} φ := by ring
    _ ≤ _ := by gcongr

/-- The linearisation is an activity. -/
theorem stH_Lin_adm (h1a : Spec1a) (h2e : Spec2e) {E : st_Env} (hE : E.Ok) (V : E.Pot) {k : E.Act} (hk : st_Adm k) : st_Adm (E.Lin V k) := by
  refine stF_reg_adm fun X hX => stF_Reg_add ?_ ?_
  · have rV : ∀ A : E.Pot, st_Reg (st_VX A (st_sites X)) (st_sq X) := fun A => by
      rw [st_VX_sites (stC_ok hE).1]
      exact stF_Reg_sum _ _ fun b hb => stF_Reg_mono (stF_Reg_mono (stF_Vb_reg h1a hE (stC_ok hE).1 _ b) (stF_nb_mono (by norm_num) b)) (stH_nb_sq hb)
    have rI : st_Reg (∏ b ∈ X, st_I E.w V b) (st_sq X) := stF_Reg_prod _ _ fun b hb => stF_Reg_mono (stF_Iw_reg h1a h2e hE _ b) (stH_nb_sq hb)
    by_cases hs : Small E.G X
    · have e : E.Lin1 V k X = k X - (∏ b ∈ X, st_I E.w V b) * st_VX (st_LocX X (st_KI E.w V k X)) (st_sites X) := by
        funext φ; simp only [st_Env.Lin1, Pi.sub_apply, Pi.mul_apply, Finset.prod_apply, hs, ite_true]
      rw [e]; exact stF_Reg_sub (stF_adm_reg hk hX) (stF_Reg_mul rI (rV _))
    · have e : E.Lin1 V k X = k X := by funext φ; simp only [st_Env.Lin1, hs, ite_false, sub_zero]
      rw [e]; exact stF_adm_reg hk hX
  · by_cases hc : X.card = 1
    · obtain ⟨b, rfl⟩ := card_eq_one.1 hc
      rw [stH_Lin2_b]
      exact stF_Reg_mono (stF_Reg_mul (stH_exp_reg h1a hE V b) (stF_Reg_add (stH_Wsum_reg h2e hE _ _ b) (stH_Wsum_reg h2e hE _ _ b))) (stH_nb_sq (mem_singleton_self b))
    · have : E.Lin2 V k X = 0 := by funext φ; simp [st_Env.Lin2, hc]
      rw [this]; exact stF_Reg_zero
/-- 8l. -/
theorem st_8l (h1a : Spec1a) (h1g : Spec1g) (h1k : Spec1k) (h2a : Spec2a) (h2e : Spec2e) (h3d : Spec3d) (h4e : Spec4e) (h4f : Spec4f) (h8f : Spec8f) : Spec8l := by
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => 1 + 16 * C * C * C ^ 16 + 1) (fun _ _ _ _ _ _ _ _ C hC => ?_) (fun E hE C hC H hj V hV hVg k hk hkn => ?_)
    (st_lvl01 (st_lvl0_and h3d (st_lvl0_and (h4e 8) (st_lvl0_and h4f h8f))))
  · have : 0 ≤ 16 * C * C * C ^ 16 := by positivity
    linarith
  obtain ⟨⟨C₁, c1, c1', F1⟩, _, m0, m1, ⟨C₂, c2, c2', F2⟩, _, n0, n1, ⟨C₃, c3, c3', F3⟩, _, _, _, F4⟩ := H
  have k2 : C₂ ≤ C := c2'.trans m1
  have k3 : C₃ ≤ C := c3'.trans (n1.trans m1)
  have hg0 := hE.g0
  have hadm := stH_Lin_adm h1a h2e hE V hk
  refine ⟨hadm, fun X hX s φ => ?_⟩
  have hR := stH_R_pos s 1 X φ
  have hlam := stH_lam_nn hE s zero_le_one
  have hkT := stH_k_T hE zero_le_one (by rwa [ENNReal.ofReal_one]) hX s
  have hn : E.Lin V k X = fun φ => E.Lin1 V k X φ + E.Lin2 V k X φ := rfl
  set a := E.lam s 1 * E.R s 1 X φ with ha
  have a0 : 0 ≤ a := by positivity
  by_cases hs : Small E.G X
  swap
  · have hc : X.card ≠ 1 := fun h => hs ⟨hX, by omega⟩
    have e : E.Lin V k X = k X := by funext φ; simp [st_Env.Lin, st_Env.Lin1, st_Env.Lin2, hs, hc]
    rw [e]
    refine (hkT φ).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := stH_A_anti hE (show (1 - 1 / 2500 : ℝ) ≤ 1 by norm_num) X
    have h2 := stH_A_pos hE.ρ0 (1 - 1 / 2500) X
    have : 0 ≤ (16 * C * C * C ^ 16 + 1) * E.lam s 1 * st_A E.q (1 - 1 / 2500) X := by positivity
    have h3 : E.lam s 1 * st_A E.q 1 X ≤ E.lam s 1 * st_A E.q (1 - 1 / 2500) X := by gcongr
    refine mul_le_mul_of_nonneg_right ?_ hR.le
    linarith
  rw [stH_A_small _ hs, mul_one]
  have hkT' : ∀ φ, E.T' s (k X) φ ≤ ENNReal.ofReal (E.lam s 1 * E.R s 1 X φ) := fun φ => by have := hkT φ; rwa [stH_A_small 1 hs, mul_one] at this
  have hV' := stH_drop_Gd hE hVg
  obtain ⟨i0, i1⟩ := F3 _ hV' X s hs
  -- the localised part
  obtain ⟨gI, gK⟩ := stC_KI_germ (w := E.w) (V := st_drop V) hk hs (stF_Iw_reg h1a h2e hE _) fun b => stH_I_ne _ _ _
  have bF : E.T' s (st_KI E.w (st_drop V) k X) 0 ≤ ENNReal.ofReal (E.lam s 1 * C) := by
    have e : st_KI E.w (st_drop V) k X = fun ψ => k X ψ * (∏ b ∈ X, st_I E.w (st_drop V) b ψ)⁻¹ := by funext ψ; exact div_eq_mul_inv _ _
    rw [e]
    refine stH_T_mul (hk.smooth X hX).contDiffAt gI.smooth.self_of_nhds hlam ?_ (i1.trans (ENNReal.ofReal_le_ofReal k3))
    have := hkT' 0; rwa [stH_R_zero, mul_one] at this
  have bL := (F1 s X hs _ gK _ (by positivity) bF).2
  have rI := stH_IY_reg h1a h2e hE V X
  have rk := hk.smooth X hX
  have rV : ∀ b : E.Bk, ContDiff ℝ ∞ (st_Vb (st_LocX X (st_KI E.w (st_drop V) k X)) b) := fun b => (stF_Vb_reg h1a hE (stC_ok hE).1 _ b).smooth
  have bS : E.T' s (fun ψ => ∑ b ∈ X, st_Vb (st_LocX X (st_KI E.w (st_drop V) k X)) b ψ) φ ≤ ENNReal.ofReal (16 * (C * (E.lam s 1 * C)) * stH_Pi s X φ ^ 8) := by
    refine (stH_T_sumb hs.2 (fun b _ => rV b) (D := C * (E.lam s 1 * C)) (by positivity) fun b hb => (bL b hb φ).trans (ENNReal.ofReal_le_ofReal ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
    · have := stH_ph_nn (E := E) s (st_nb 15 b) φ
      gcongr
    · have := stH_Pi_one s X φ
      gcongr <;> norm_num
  have bI := stH_IY_T h1a h2e hE hC (s := s) (V := V) (fun b φ => (mul_le_mul_right le_self_add _).trans ((F2 hj _ hV' b s φ).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right k2 (stH_R_pos s 1 {b} φ).le)))) hs.2 φ
  have e1 : E.Lin1 V k X = fun ψ => k X ψ - stH_IY V X ψ * ∑ b ∈ X, st_Vb (st_LocX X (st_KI E.w (st_drop V) k X)) b ψ := by
    rw [← stH_Lin1_drop h1g h1k h2a h2e hE V hk hs]
    funext ψ
    simp only [st_Env.Lin1, hs, ite_true, stH_IY, Finset.prod_apply, st_VX_sites (stC_ok hE).1, Finset.sum_apply]
  have sS : ContDiff ℝ ∞ (fun ψ => ∑ b ∈ X, st_Vb (st_LocX X (st_KI E.w (st_drop V) k X)) b ψ) := ContDiff.sum fun b _ => rV b
  have b1 : E.T' s (E.Lin1 V k X) φ ≤ ENNReal.ofReal (a + 16 * (C * (E.lam s 1 * C)) * (C ^ 16 * E.R s 1 X φ)) := by
    rw [e1]
    refine stH_T_sub rk (rI.smooth.mul sS) a0 (by positivity) (hkT' φ) ?_
    exact (norm_T_mul_le _ rI.smooth sS φ).trans (stH_ofR_mul (by positivity) bI bS)
  by_cases hc : X.card = 1
  · obtain ⟨b, rfl⟩ := card_eq_one.1 hc
    have b2 := F4 hj V hV hVg k hk hkn b s φ
    have s2 : ContDiff ℝ ∞ (E.Lin2 V k {b}) := by
      rw [stH_Lin2_b]; exact (stH_exp_reg h1a hE V b).smooth.mul ((stH_Wsum_reg h2e hE _ _ b).smooth.add (stH_Wsum_reg h2e hE _ _ b).smooth)
    rw [hn]
    refine (stH_T_add (by rw [e1]; exact rk.sub (rI.smooth.mul sS)) s2 (by positivity) (by positivity) b1 b2).trans (ENNReal.ofReal_le_ofReal ?_)
    have : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hg0.le hE.g1 (by norm_num)
    have h3 : E.lam s 1 * E.g ^ (1 / 2 : ℝ) * E.R s 1 {b} φ ≤ E.lam s 1 * 1 * E.R s 1 {b} φ := by gcongr
    rw [ha] at *
    linarith
  · have e : E.Lin V k X = E.Lin1 V k X := by funext φ; simp [st_Env.Lin, st_Env.Lin2, hc]
    rw [e]
    refine b1.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ E.lam s 1 * E.R s 1 X φ := by positivity
    rw [ha]; linarith
end Rg
