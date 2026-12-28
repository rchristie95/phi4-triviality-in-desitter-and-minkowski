import FixedCoupling.RgStG1
/-!
# Package 7: 7a, Map 2 and conclusion
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

theorem stG_Vb_lin {L N j : ℕ} [NeZero L] (a a' : ℂ) (A A' : st_Pot L N) (b : st_Blk L N j) (ψ : st_Fld L N) :
    st_Vb (a • A + a' • A') b ψ = a * st_Vb A b ψ + a' * st_Vb A' b ψ := by
  simp only [st_Vb, st_VX, st_Vx, Finset.sum_apply, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun S _ => by ring

theorem stG_ra_nv1 {E : st_Env} (hE : E.Ok) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) {A : E.Pot} (hA : E.Gd c A)
    (h : E.nv true A ≤ C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) (s : Bool) (h1 : E.ep s ≤ 1) : E.ra s * E.nv s A ≤ (E.q.l₀ / E.q.k₀) ^ 2 * C + c := by
  have h0 := hE.g0; have g1 := hE.g1; have hB := hE.B1
  have n0 := stG_nv0 E s A
  cases s
  · rw [stG_ra_false hE, one_mul]
    refine LE.le.trans hA.nrm ?_
    simp only [ep, Bool.false_eq_true, ite_false] at h1
    calc _ ≤ c * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact le_add_of_nonneg_left (by positivity)
  · rw [stG_ra_true hE]
    simp only [ep, ite_true] at h1
    have e : E.g ^ (1 / 2 : ℝ) = E.g ^ (1 / 4 : ℝ) * E.g ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add h0]; norm_num
    have g4 : E.g ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one h0.le g1 (by norm_num)
    calc _ ≤ (E.q.l₀ / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ) * (C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) := by gcongr
      _ = (E.q.l₀ / E.q.k₀) ^ 2 * C * (E.g ^ (1 / 4 : ℝ) * (E.g ^ (1 / 4 : ℝ) * (1 + E.B * E.g ^ (1 / 2 : ℝ)))) := by
          nth_rewrite 1 [e]; ring
      _ ≤ (E.q.l₀ / E.q.k₀) ^ 2 * C * (1 * 1) := by gcongr
      _ ≤ _ := by rw [mul_one, mul_one]; exact le_add_of_nonneg_right hc

theorem stG_WB_smooth (h6f : Spec6f) {E : st_Env} (hE : E.Ok) (V : E.Pot) (b : E.Bk) : ContDiff ℝ ∞ (st_WB E.w V b) := by
  have e : st_WB E.w V b = fun ψ => Complex.exp (st_Vb V b ψ) * st_I E.w V b ψ - 1 := by
    funext ψ; unfold st_I; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; ring
  rw [e]; exact ((Complex.contDiff_exp.comp (stG_Vb_smooth V b)).mul (stG_I_smooth h6f hE V b)).sub contDiff_const

set_option maxHeartbeats 1000000 in
/-- `I(V) - I(V̂)` is of order `λ_h`. -/
theorem stG_dIQ (h1g : Spec1g) (h1j : Spec1j) (h2a : Spec2a) (h2b : Spec2b) (h2e : Spec2e) (h2f : Spec2f) (h3g : Spec3g) (h4e : Spec4e) (h6f : Spec6f) : st_lvl1 fun E C =>
    1 ≤ E.j → ∀ (l : ℝ) (V : E.Pot) (K : E.Act), E.In l V K → E.Gd E.c V → E.Gd E.c (st_Vh E.w V K) → ∀ b s,
      E.Ba s (C * E.lam s l) 1 {b} (st_I E.w V b - st_I E.w (st_Vh E.w V K) b) := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl0_and h1j (st_lvl0_and (h4e 6) (h4e 10)))) (st_lvl1_and h2b (st_lvl1_and h2f h3g))
  have a1 := stG_ep_small a0
  have posK : ∀ (l₀ : ℝ≥0) (k₀ c : ℝ) (C : ℝ), 1 ≤ C → 1 ≤ C ^ 4 * (1 + C * ((l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1)) + 2 * C ^ 4 * ((l₀ / k₀) ^ 2 * C + |c|) := fun l₀ k₀ c C h => by
    have h1 : 1 ≤ C ^ 4 := one_le_pow₀ h
    have h2 : 1 ≤ 1 + C * ((l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1) := le_add_of_nonneg_right (by positivity)
    have h3 : 0 ≤ 2 * C ^ 4 * ((l₀ / k₀) ^ 2 * C + |c|) := by positivity
    nlinarith [one_le_mul_of_one_le_of_one_le h1 h2]
  refine st_lvl1_mono (fun _ _ k₀ _ _ l₀ _ c C => C ^ 4 * (1 + C * ((l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1)) + 2 * C ^ 4 * ((l₀ / k₀) ^ 2 * C + |c|))
    (fun _ _ k₀ _ _ l₀ _ c C h => posK l₀ k₀ c C h) ?_ a1
  rintro E hE C hC ⟨⟨⟨D₁, d1, d1', ⟨C₁, c1, c1', f1j⟩, D₂, d2, d2', ⟨C₂, c2, c2', f4e6⟩, C₃, c3, c3', f4e10⟩, D₃, d3, d3', ⟨C₄, c4, c4', f2b⟩, D₄, d4, d4', ⟨C₅, c5, c5', f2f⟩, C₆, c6, c6', f3g⟩, hep⟩
  clear a0 a1
  intro hj l V K hIn hV hV' b s
  have hC0 : 0 < C := by linarith
  have k1 : C₁ ≤ C := c1'.trans d1'
  have k2 : C₂ ≤ C := c2'.trans (d2'.trans d1')
  have k3 : C₃ ≤ C := c3'.trans (d2'.trans d1')
  have k4 : C₄ ≤ C := c4'.trans d3'
  have k5 : C₅ ≤ C := c5'.trans (d4'.trans d3')
  have k6 : C₆ ≤ C := c6'.trans (d4'.trans d3')
  have hc : 0 ≤ E.c := by linarith [hE.c1]
  have hB := hE.B1; have g0 := hE.g0
  rw [abs_of_nonneg hc]
  set KK := (E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + E.c ^ 2 + 1 with hKK
  set κ := (E.q.l₀ / E.q.k₀) ^ 2 * C + E.c with hκ
  have KK0 : 0 ≤ KK := by positivity
  have κ0 : 0 ≤ κ := by positivity
  have l0 := hIn.l0
  have lm0 := stG_lam_nonneg hE s l0
  obtain ⟨-, ep1⟩ := hep s
  have ep0 := (stG_ep_pos hE s).le
  set Q := st_Q E.w V K with hQ
  set V' := st_Vh E.w V K with hV'd
  have eV : V = V' + Q := by rw [hV'd, st_Vh]; abel
  have ra0 := stG_ra0 E s
  have nQ0 := stG_nv0 E s Q
  have nQ : E.nv s Q ≤ C ^ 2 * E.lam s l := by
    have h1 := (f3g V hIn.V K hIn.adm l l0 hIn.bd).1
    have h2 : E.nv false Q ≤ C * l := h1.trans (by gcongr)
    have n0 := stG_nv0 E false Q
    have h3 := stG_ginv hE s l0
    cases s
    · refine h2.trans ?_
      simp only [Bool.false_eq_true, ite_false, one_mul] at h3
      calc C * l ≤ C ^ 2 * l := by gcongr; exact le_self_pow₀ hC (by norm_num)
        _ ≤ _ := by gcongr
    · simp only [ite_true] at h3
      calc E.nv true Q ≤ C₄ * E.g⁻¹ * E.nv false Q := (f2b true Q).2.2.1
        _ ≤ C * E.g⁻¹ * (C * l) := by gcongr
        _ = C ^ 2 * (E.g⁻¹ * l) := by ring
        _ ≤ _ := by gcongr
  have bg : ∀ A : E.Pot, E.Gd E.c A → E.nv true A ≤ C * (1 + E.B * E.g ^ (1 / 2 : ℝ)) := fun A hA =>
    ((f2b true A).2.2.2.1 hA).trans (mul_le_mul_of_nonneg_right k4 (by positivity))
  have r1 : ∀ A : E.Pot, E.Gd E.c A → E.ra s * E.nv s A ≤ κ := fun A hA => stG_ra_nv1 hE hC0.le hc hA (bg A hA) s ep1
  have r2 : E.ra s * E.nv s V * E.nv s V ≤ KK := by
    refine (stG_ra_nv hE hC0.le hc hV (bg V hV) s).trans ?_
    calc _ ≤ ((E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + E.c ^ 2) * 1 := by gcongr; exact pow_le_one₀ ep0 ep1
      _ ≤ _ := by rw [mul_one, hKK]; linarith
  rw [stG_Ba]
  intro φ
  rw [prod_singleton]
  set R := E.R s 1 {b} φ with hR
  have R0 : 0 ≤ R := (stG_R_pos E s 1 {b} φ).le
  set z := 1 + E.ph s (st_nb 15 b) φ with hz
  have z1 : 1 ≤ z := le_add_of_nonneg_right (stG_ph0 E s _ φ)
  have z0 : 0 ≤ z := by linarith
  have sV := stG_Vb_smooth V b
  have sV' := stG_Vb_smooth V' b
  have cE : ∀ A : E.Pot, ContDiff ℝ ∞ (fun ψ => Complex.exp (-st_Vb A b ψ)) := fun A => Complex.contDiff_exp.comp (stG_Vb_smooth A b).neg
  have sW := stG_WB_smooth h6f hE V b
  have sW' := stG_WB_smooth h6f hE V' b
  have dec : st_I E.w V b - st_I E.w V' b = fun ψ => (Complex.exp (-st_Vb V b ψ) - Complex.exp (-st_Vb V' b ψ)) * (1 + st_WB E.w V b ψ) +
      Complex.exp (-st_Vb V' b ψ) * (st_WB E.w V b - st_WB E.w V' b) ψ := by
    funext ψ; simp only [st_I, Pi.sub_apply]; ring
  -- second term
  have hw : E.w.PosSemidef := (h2a E hE).2.1
  have hΓ : E.Γ.PosSemidef := (h2a E hE).1
  have eW : st_WB E.w V b - st_WB E.w V' b = ∑ x ∈ st_bl b, st_Wb E.w Q V x + ∑ x ∈ st_bl b, st_Wb E.w V' Q x := by
    rw [← sum_add_distrib]
    change ∑ x ∈ st_bl b, st_Wb E.w V V x - ∑ x ∈ st_bl b, st_Wb E.w V' V' x = _
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have u1 := congrFun (h1g E hE E.w E.Γ hw hΓ 1 Q V' V).1 x
    have u2 := congrFun (h1g E hE E.w E.Γ hw hΓ 1 Q V' V').2.1 x
    rw [one_smul, one_smul, add_comm Q, ← eV] at u1 u2
    rw [Pi.add_apply] at u1 u2
    rw [u1, u2]; abel
  have sWb : ∀ A A' : E.Pot, ContDiff ℝ ∞ (∑ x ∈ st_bl b, st_Wb E.w A A' x) := fun A A' => stG_sum_smooth _ fun x _ => (h2e E hE A A' x).2.2.1.smooth
  have bW : E.T' s (st_WB E.w V b - st_WB E.w V' b) φ ≤ ENNReal.ofReal (2 * C ^ 3 * κ * E.lam s l * z ^ 6) := by
    rw [eW]
    refine (norm_T_add_le _ (sWb _ _) (sWb _ _) φ).trans ?_
    have e1 : C₅ * E.ra s * E.nv s Q * E.nv s V ≤ C ^ 3 * κ * E.lam s l := by
      calc _ = C₅ * E.nv s Q * (E.ra s * E.nv s V) := by ring
        _ ≤ C * (C ^ 2 * E.lam s l) * κ := by have := r1 V hV; have := stG_nv0 E s V; gcongr
        _ = _ := by ring
    have e2 : C₅ * E.ra s * E.nv s V' * E.nv s Q ≤ C ^ 3 * κ * E.lam s l := by
      calc _ = C₅ * E.nv s Q * (E.ra s * E.nv s V') := by ring
        _ ≤ C * (C ^ 2 * E.lam s l) * κ := by have := r1 V' hV'; have := stG_nv0 E s V'; gcongr
        _ = _ := by ring
    refine (add_le_add ((f2f s Q V φ).1 b) ((f2f s V' Q φ).1 b)).trans ?_
    have := stG_nv0 E s V; have := stG_nv0 E s V'
    change ENNReal.ofReal (_ * z ^ 6) + ENNReal.ofReal (_ * z ^ 6) ≤ _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ C ^ 3 * κ * E.lam s l * z ^ 6 + C ^ 3 * κ * E.lam s l * z ^ 6 := by gcongr
      _ = _ := by ring
  have T2 : E.T' s (fun ψ => Complex.exp (-st_Vb V' b ψ) * (st_WB E.w V b - st_WB E.w V' b) ψ) φ ≤ ENNReal.ofReal (2 * C ^ 3 * κ * E.lam s l * (C * R)) := by
    refine stG_absorb (cE V') (sW.sub sW') (by positivity) bW ?_
    exact ((mul_le_mul_right le_add_self _).trans (f4e6 hj V' hV' b s φ)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right k2 R0))
  -- first term
  have bV : ∀ (A : E.Pot) φ, E.T' s (st_Vb A b) φ ≤ ENNReal.ofReal (C * E.nv s A * (1 + E.ph s (st_nb 15 b) φ) ^ 4) := fun A φ => by
    refine (((f1j s).2 A φ).2.2.1 b).trans (ENNReal.ofReal_le_ofReal ?_)
    have := stG_nv0 E s A; have := stG_ph0 E s (st_nb 15 b) φ
    gcongr
  have bW1 : E.T' s (fun ψ => 1 + st_WB E.w V b ψ) φ ≤ ENNReal.ofReal ((1 + C * KK) * z ^ 6) := by
    refine (norm_T_add_le _ contDiff_const sW φ).trans ?_
    have z6 : 1 ≤ z ^ 6 := one_le_pow₀ z1
    have e : (1 + C * KK) * z ^ 6 = z ^ 6 + C * KK * z ^ 6 := by ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity), norm_T_const]
    refine add_le_add ?_ (LE.le.trans ((f2f s V V φ).1 b) (ENNReal.ofReal_le_ofReal ?_))
    · rw [eNorm_one, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal z6
    · have := stG_nv0 E s V
      calc _ = C₅ * (E.ra s * E.nv s V * E.nv s V) * z ^ 6 := by ring
        _ ≤ _ := by gcongr
  have T1 : E.T' s (fun ψ => (Complex.exp (-st_Vb V b ψ) - Complex.exp (-st_Vb V' b ψ)) * (1 + st_WB E.w V b ψ)) φ ≤
      ENNReal.ofReal (C ^ 3 * E.lam s l * (1 + C * KK) * (C * R)) := by
    refine (norm_T_mul_le _ ((cE V).sub (cE V')) (contDiff_const.add sW) φ).trans ?_
    have cR : ∀ A : E.Pot, Continuous fun φ => C * E.nv s A * (1 + E.ph s (st_nb 15 b) φ) ^ 4 := fun A => by
      have := stG_ph_cont E s (st_nb 15 b); fun_prop
    have nn : ∀ (A : E.Pot) φ, 0 ≤ C * E.nv s A * (1 + E.ph s (st_nb 15 b) φ) ^ 4 := fun A φ => by
      have := stG_nv0 E s A; have := stG_ph0 E s (st_nb 15 b) φ; positivity
    refine (mul_le_mul' (stG_seg_exp _ sV' sV (cR V') (cR V) (nn _) (nn _) (bV V') (bV V) φ) bW1).trans ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun t => ?_
    set A := ((1 - (t : ℝ) : ℝ) : ℂ) • V' + ((t : ℝ) : ℂ) • V with hA
    have gA : E.Gd E.c A := stG_Gd_convex hV' hV t.2.1 t.2.2
    have eA : (fun ψ => (st_Vb V b ψ - st_Vb V' b ψ) * Complex.exp (-((1 - (t : ℝ) : ℝ) * st_Vb V' b ψ + ((t : ℝ) : ℂ) * st_Vb V b ψ))) =
        fun ψ => Complex.exp (-st_Vb A b ψ) * st_Vb Q b ψ := by
      funext ψ
      rw [hA, stG_Vb_lin]
      have : st_Vb V b ψ = st_Vb V' b ψ + st_Vb Q b ψ := by
        have := stG_Vb_lin 1 1 V' Q b ψ
        rwa [one_smul, one_smul, ← eV, one_mul, one_mul] at this
      rw [mul_comm]; congr 1; rw [this]; ring
    rw [eA]
    have q1 : E.T' s (st_Vb Q b) φ ≤ ENNReal.ofReal (C ^ 3 * E.lam s l * z ^ 4) := (bV Q φ).trans (ENNReal.ofReal_le_ofReal (by
      calc _ ≤ C * (C ^ 2 * E.lam s l) * z ^ 4 := by gcongr
        _ = _ := by ring))
    refine (mul_le_mul_left (norm_T_mul_le _ (cE A) (stG_Vb_smooth Q b) φ) _).trans ?_
    have q3 := (mul_le_mul_right (le_add_self (a := E.T' s (fun ψ => Complex.exp (-st_Vb A b ψ)) φ) (b := E.T' s (st_I E.w A b) φ)) _).trans (f4e10 hj A gA b s φ)
    calc _ ≤ E.T' s (fun ψ => Complex.exp (-st_Vb A b ψ)) φ * ENNReal.ofReal (C ^ 3 * E.lam s l * z ^ 4) * ENNReal.ofReal ((1 + C * KK) * z ^ 6) :=
          mul_le_mul_left (mul_le_mul_right q1 _) _
      _ = ENNReal.ofReal (C ^ 3 * E.lam s l * (1 + C * KK)) * (ENNReal.ofReal (z ^ 10) * E.T' s (fun ψ => Complex.exp (-st_Vb A b ψ)) φ) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), mul_comm]
          congr 2; ring
      _ ≤ ENNReal.ofReal (C ^ 3 * E.lam s l * (1 + C * KK)) * ENNReal.ofReal (C₃ * R) := mul_le_mul_right q3 _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
  rw [dec]
  refine (norm_T_add_le _ (((cE V).sub (cE V')).mul (contDiff_const.add sW)) ((cE V').mul (sW.sub sW')) φ).trans ((add_le_add T1 T2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- `K⁽²⁾` for good `V`, `V̂`, `j ≥ 1`. -/
theorem stG_K2 (h1a : Spec1a) (h1g : Spec1g) (h1j : Spec1j) (h2a : Spec2a) (h2b : Spec2b) (h2e : Spec2e) (h2f : Spec2f) (h3g : Spec3g) (h3h : Spec3h) (h4e : Spec4e)
    (h6f : Spec6f) : st_lvl1 fun E C =>
    1 ≤ E.j → ∀ (l : ℝ) (V : E.Pot) (K : E.Act), E.In l V K → E.Gd E.c V → E.Gd E.c (st_Vh E.w V K) → ∀ X, Conn E.G X → ∀ s,
      E.Ba s (C * E.lam s l * st_A E.q (1 - 1 / 2500) X) 1 X (st_K2 E.w V K X) := by
  have a0 := st_lvl1_and (stG_K1 h3h h4e h6f) (stG_dIQ h1g h1j h2a h2b h2e h2f h3g h4e h6f)
  have a1 := stG_rho (fun _ _ => 2) (c := 1 / 5000) (by norm_num) a0
  have a2 := stG_lvl1_e (fun C ρ _ => if 0 < C ∧ 0 < ρ then ρ ^ (16 : ℝ) / C else 1) (fun C ρ _ => by
    by_cases h : 0 < C ∧ 0 < ρ
    · rw [ite_eq_left h]; obtain ⟨h1, h2⟩ := h; positivity
    · rw [ite_eq_right h]; exact one_pos) a1
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => 2 ^ 16 * C) (fun _ _ _ _ _ _ _ _ C h => by linarith) ?_ a2
  rintro E hE C hC ⟨⟨⟨⟨C₁, c1, c1', f1⟩, C₂, c2, c2', f2⟩, hρ⟩, he⟩ hj l V K hIn hV hV' X hX s
  clear a0 a1 a2
  have hC0 : 0 < C := by linarith
  have ρ0 := hE.ρ0
  rw [ite_eq_left ⟨hC0, ρ0⟩] at he
  have lm0 := stG_lam_nonneg hE s hIn.l0
  have lme : E.lam s l ≤ E.e := stG_lam_le hE s hIn.l0 hIn.l1
  have R0 : ∀ b φ, 0 ≤ E.R s 1 {b} φ := fun b φ => (stG_R_pos E s 1 {b} φ).le
  have f1' := f1 hj l V K hIn hV
  have f2' := f2 hj l V K hIn hV hV'
  rw [stG_Ba]
  intro φ
  have key := (st_T_circ (p := st_Ph E.q E.N E.j (E.H s)) (φ := φ) (dI := fun b => st_I E.w V b - st_I E.w (st_Vh E.w V K) b) (K := st_K1 E.w V K)
    (g := fun b => E.R s 1 {b} φ) (fun b => R0 b φ) (ρ := E.q.ρ) (a := 1 - 1 / 5000) (δ := 1 / 4999) (A := C * E.lam s l) ρ0 hE.ρ1 (by norm_num)
    (by rw [show (1 - 1 / 5000 : ℝ) * (1 / 4999) = 1 / 5000 by norm_num]; exact hρ) (by positivity) ?_
    (fun b => (stG_I_smooth h6f hE V b).sub (stG_I_smooth h6f hE _ b)) (fun b => ?_) (stF_K1_adm h1a h2e hE V hIn.adm).smooth (fun W hW => ?_) hX).1
  · refine LE.le.trans key (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [show (1 - 1 / 5000 : ℝ) * (1 - 1 / 4999) = 1 - 1 / 2500 by norm_num, ← mul_assoc (2 ^ 16 : ℝ)]; rfl
  · calc C * E.lam s l ≤ C * (E.q.ρ ^ (16 : ℝ) / C) := by gcongr; exact lme.trans he
      _ = E.q.ρ ^ (16 : ℝ) := by field_simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ρ0 hE.ρ1.le (by norm_num)
  · have := stG_Ba.1 (f2' b s) φ
    rw [prod_singleton] at this
    refine LE.le.trans this (ENNReal.ofReal_le_ofReal ?_)
    have := R0 b φ; gcongr
  · refine LE.le.trans (stG_Ba.1 (f1' W hW s) φ) (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun b _ => R0 b φ)
    exact mul_le_mul_of_nonneg_right (by gcongr) (stG_A_pos ρ0 _ W).le

/-- **7a.** -/
theorem st_7a (h1a : Spec1a) (h1g : Spec1g) (h1j : Spec1j) (h2a : Spec2a) (h2b : Spec2b) (h2e : Spec2e) (h2f : Spec2f) (h3g : Spec3g) (h3h : Spec3h) (h4b : Spec4b)
    (h4e : Spec4e) (h6e : Spec6e) (h6f : Spec6f) : Spec7a := by
  refine st_lvl1_mono (fun _ _ _ _ _ _ _ _ C => C) (fun _ _ _ _ _ _ _ _ C h => h) ?_ (st_lvl1_chain h4b (stG_K2 h1a h1g h1j h2a h2b h2e h2f h3g h3h h4e h6f))
  rintro E hE C hC ⟨C₁, c1, c1', f4b, C₂, c2, c2', f⟩ l V K hIn
  obtain ⟨g1, g2⟩ := f4b l V K hIn 0 (by rw [norm_zero]; have := hE.c1; have := hE.g0; positivity)
  obtain ⟨u, v⟩ := h6e E hE V K hIn.adm
  have z : E.j = 0 → ∀ X, Conn E.G X → st_K2 E.w V K X = 0 := fun h X hX => by rw [hIn.z h]; exact v X hX
  refine ⟨u, hIn.l0, hIn.l1, fun X hX s => ?_, z⟩
  have lm0 := stG_lam_nonneg hE s hIn.l0
  have A0 := stG_A_pos (q := E.q) hE.ρ0 (1 - 1 / 2500) X
  by_cases hj : E.j = 0
  · intro φ
    change E.T' s (st_K2 E.w V K X) φ ≤ _
    rw [z hj X hX]
    exact ((norm_T_const _ (0 : ℂ) φ).trans (by simp)).trans_le (zero_le (a := ENNReal.ofReal _))
  · intro φ
    refine (f (Nat.one_le_iff_ne_zero.2 hj) l V K ⟨hIn.V, hIn.adm, hIn.l0, hIn.l1, hIn.bd, hIn.z⟩ g2.a g1.a X hX s φ).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ A0.le) (stG_R_pos E s 1 X φ).le
    exact mul_le_mul_of_nonneg_right c2' lm0
end Rg
