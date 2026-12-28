import FixedCoupling.RgStG3
/-!
# Package 7: 7p, conclusion
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

theorem stG_sum_up {E : st_Env} (hE : E.Ok) (Y : Finset E.Bk) {f : E.Bp → ℝ} (hf : ∀ B, 0 ≤ f B) : ∑ b ∈ Y, f (st_up b) ≤ (E.L : ℝ) ^ 4 * ∑ B ∈ Y.image st_up, f B := by
  rw [Finset.sum_comp f st_up, mul_sum]
  refine sum_le_sum fun B _ => ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf B)
  have h1 : (Y.filter fun b => st_up b = B).card ≤ (st_pre {B} : Finset E.Bk).card := card_le_card fun b hb => by
    rw [stG_mem_pre]; simpa using (mem_filter.1 hb).2
  have h2 := h1.trans (stG_card_pre hE {B})
  rw [card_singleton, mul_one] at h2
  exact_mod_cast h2

theorem stG_php_zero (E : st_Env) (s : Bool) (Y : Set E.Site) : E.php s Y 0 = 0 := by unfold php; exact map_zero _

/-- The two scales as seminorms. -/
theorem stG_scale_back {E : st_Env} (hE : E.Ok) : ∃ θ : ℝ≥0, 1 ≤ θ ∧ st_Ph E.q E.N (E.j + 1) (E.Hp true) ≤ θ • st_Ph (L := E.L) E.q E.N E.j (E.H true) := by
  obtain ⟨h1, h2⟩ := st_H_pos hE true
  have hL : (1 : ℝ≥0) ≤ E.L := by have := hE.sc.hL; exact_mod_cast (by omega : 1 ≤ E.L)
  refine ⟨max 1 ((E.L : ℝ≥0) ^ E.q.P * (E.H true / E.Hp true)), le_max_left _ _, ?_⟩
  have := stG_Phi_back (M := E.L ^ E.N) h1.ne' h2.ne' ((E.L ^ E.j : ℕ) : ℝ≥0) hL E.q.P
  have e : (E.L : ℝ≥0) * ((E.L ^ E.j : ℕ) : ℝ≥0) = ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) := by push_cast; ring
  rw [e] at this
  intro f
  refine (this f).trans ?_
  rw [smul_apply, smul_apply, NNReal.smul_def, NNReal.smul_def]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) (apply_nonneg _ _)

set_option maxHeartbeats 800000 in
/-- **7p.** -/
theorem st_7p (h1j : Spec1j) (h2b : Spec2b) (h2e : Spec2e) (h2f : Spec2f) (h4c : Spec4c) (h4d : Spec4d) (h4e : Spec4e) (h4g : Spec4g) (h5h : Spec5h) (h6f : Spec6f) :
    Spec7p := by
  refine ⟨1, 6, le_rfl, by norm_num, ?_⟩
  have a0 := st_lvl1_and (stG_dI h1j h2b h2f h4c h4d h4e h4g h6f) (st_lvl1_and h2b h2f)
  have a1 := stG_gpow' (fun C q L c => 768 * (C ^ 3 * ((q.l₀ / q.k₀) ^ 2 * C ^ 2 + c ^ 2 + 1)) * (L : ℝ) ^ 12) (x := 1 / 100) (by norm_num) a0
  have Q1 : ∀ (l₀ : ℝ≥0) (k₀ c : ℝ) (C : ℝ), 1 ≤ C → 1 ≤ C ^ 3 * ((l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1) := fun l₀ k₀ c C h =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) (by linarith [show 0 ≤ (l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 by positivity])
  refine st_lvl1_mono (fun _ _ k₀ _ _ l₀ _ c C => 2 * C * (C ^ 3 * ((l₀ / k₀) ^ 2 * C ^ 2 + c ^ 2 + 1)) + |c|)
    (fun _ _ k₀ _ _ l₀ _ c C h => by nlinarith [Q1 l₀ k₀ c C h, abs_nonneg c]) ?_ a1
  rintro E hE C hC ⟨⟨⟨D₁, d1, d1', hep, fdI⟩, D₂, d2, d2', ⟨C₆, c6, c6', f2b⟩, C₇, c7, c7', f2f⟩, hx⟩ l Y W hW
  clear a0 a1
  have hC0 : 0 < C := by linarith
  have hc := hE.c1
  have g0 := hE.g0; have g1 := hE.g1
  have hL1 : (1 : ℝ) ≤ E.L := by have := hE.sc.hL; exact_mod_cast (by omega : 1 ≤ E.L)
  rw [abs_of_nonneg (by linarith : 0 ≤ E.c)]
  set Q := C ^ 3 * ((E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + E.c ^ 2 + 1) with hQ
  have hQ1 : 1 ≤ Q := Q1 _ _ _ _ hC
  have fW : ∀ (γ : ℂ) (A : E.Pot), E.Vok E.c γ A → ∀ (s : Bool) (φ : E.Fld) (b : E.Bk), E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ ≤
      ENNReal.ofReal (Q * E.ep s ^ 2 * (1 + E.php s (st_nb 15 (st_up b)) φ) ^ 6) := fun γ A hA s φ b =>
    stG_Wp hE hC (c6'.trans d2') (c7'.trans d2') hA f2b (fun s A A' φ b => (f2f s A A' φ).2.1 b) s φ b
  have A0 : ∀ S : Finset E.Bk, 0 < st_A E.q (1 - 1 / 2500) S := fun S => stG_A_pos hE.ρ0 _ S
  have kbd : ∀ k : E.Act, E.K2ok l k → ∀ s, ∀ S ∈ comps E.G W, ∀ φ, E.T' s (k S) φ ≤ ENNReal.ofReal (|E.c * E.lam s l * st_A E.q (1 - 1 / 2500) S| * E.R s 1 S φ) :=
    fun k hk s S hS φ => (hk.bd S (alg_mem_comps.1 hS).2.1 s φ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (stG_R_pos E s 1 S φ).le))
  have sup : ∀ φ ζ, (⨆ t : E.Bk → unitInterval, ENNReal.ofReal (∏ b ∈ Y, stG_Sv E true b φ ζ (t b))) = E.Sup 1 6 Y φ ζ := fun φ ζ => by
    simp only [Sup, stG_Sv, ite_true]
  refine ⟨?_, fun γ A k hA hk => ?_⟩
  · -- the rough majorant at scale `j`
    obtain ⟨θ, h1, hθ⟩ := stG_scale_back hE
    set w : E.Bk → E.Fld → ℝ := fun b φ => (θ : ℝ) ^ 6 * (Q * E.ep true ^ 2 * (1 + E.php true (st_nb 15 (st_up b)) φ) ^ 6) with hw
    have w0 : ∀ b φ, 0 ≤ w b φ := fun b φ => by have := stG_php0 E true (st_nb 15 (st_up b)) φ; positivity
    have ep0 := (stG_ep_pos hE true).le
    set DD : E.Bk → E.Fld → ℝ := fun b φ => D₁ * (E.ep true + w b φ) * stG_U E true b φ with hDD
    have DD0 : ∀ b φ, 0 ≤ DD b φ := fun b φ => by
      have := w0 b φ; have := (zero_le_one.trans (stG_U1 hE true b φ)); positivity
    refine ⟨fun φ => (∏ b ∈ Y \ W, DD b φ) * ∏ S ∈ comps E.G W, |E.c * E.lam true l * st_A E.q (1 - 1 / 2500) S|, ?_, fun φ =>
      mul_nonneg (prod_nonneg fun b _ => DD0 b φ) (prod_nonneg fun _ _ => abs_nonneg _), fun γ A k hA hk => ⟨?_, fun φ ζ => ?_⟩⟩
    · refine (continuous_finsetProd _ fun b _ => ?_).mul continuous_const
      have := stG_php_cont E true (st_nb 15 (st_up b))
      have := stG_ph_cont E true (st_nb 15 b)
      simp only [hDD, hw, stG_U, ite_true, pf]
      fun_prop
    · refine ContDiff.mul (contDiff_prod fun b _ => ((h6f E hE γ A (st_up b)).2.2.2.2.2 b).2) ?_
      have e : (fun p : E.Fld × E.Fld => ext E.G k W (p.1 + p.2)) = fun p => ∏ S ∈ comps E.G W, k S (p.1 + p.2) := by funext p; simp only [ext, Finset.prod_apply]
      rw [e]
      exact contDiff_prod fun S hS => (hk.adm.smooth S (alg_mem_comps.1 hS).2.1).comp (contDiff_fst.add contDiff_snd)
    · rw [← sup φ ζ]
      refine stG_H hE h6f _ true (fun _ _ => le_rfl) hk.adm hW φ ζ (by simp) (fun b => DD0 b φ) (fun _ _ => abs_nonneg _) (fun b => ?_)
        fun S hS => kbd k hk true S hS _
      refine fdI γ A hA b ζ _ true (fun _ _ => le_rfl) φ (w b φ) (w0 b φ) (by simp) ?_
      have pol : mom_pol 7 (st_WB (E.w + E.Γ) (E.fU A) b) := stA_pol_sum _ fun x _ => (h2e E hE (E.fU A) (E.fU A) x).2.1
      refine (stG_T_pol h1 hθ (k := 6) pol φ).trans ?_
      rw [hw, ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (le_of_eq ?_) (fW γ A hA true φ b)
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
  have lam0 : ∀ s, 0 ≤ E.lam s l := fun s => stG_lam_nonneg hE s hk.l0
  have mS : ∀ s S, |E.c * E.lam s l * st_A E.q (1 - 1 / 2500) S| = E.c * E.lam s l * st_A E.q (1 - 1 / 2500) S := fun s S => by
    have := lam0 s; have := A0 S; exact abs_of_nonneg (by positivity)
  have mP : ∀ s, ∏ S ∈ comps E.G W, |E.c * E.lam s l * st_A E.q (1 - 1 / 2500) S| ≤ ∏ S ∈ comps E.G W, ((2 * C * Q + E.c) * E.lam s l * st_A E.q (1 - 1 / 2500) S) := fun s =>
    prod_le_prod₀ (fun _ _ => abs_nonneg _) fun S _ => by
      rw [mS]; have := lam0 s; have := A0 S
      have : E.c ≤ 2 * C * Q + E.c := by nlinarith
      gcongr
  have CQ : 0 ≤ 2 * C * Q + E.c := by nlinarith
  constructor
  · -- the sharp bound at `𝔥₊`
    intro φ ζ
    have ep0 := stG_ep_pos hE true
    set x := E.g ^ (1 / 100 : ℝ) with hx'
    have x0 : 0 < x := by positivity
    have x1 : x ≤ 1 := Real.rpow_le_one g0.le g1 (by norm_num)
    have e25 : E.g ^ (1 / 4 : ℝ) = x ^ 25 := by rw [hx', ← Real.rpow_natCast, ← Real.rpow_mul g0.le]; norm_num
    have L12 : (1 : ℝ) ≤ (E.L : ℝ) ^ 12 := one_le_pow₀ hL1
    have hZ : 768 * Q * (E.L : ℝ) ^ 12 * x ≤ 1 := by
      have := hx (by positivity)
      rwa [← one_div, le_div_iff₀ (by positivity), mul_comm] at this
    set η := x / (4 * (E.L : ℝ) ^ 4) with hη
    have L4 : (1 : ℝ) ≤ (E.L : ℝ) ^ 4 := one_le_pow₀ hL1
    have L412 : (E.L : ℝ) ^ 4 ≤ (E.L : ℝ) ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    have η0 : 0 < η := by positivity
    have i1 : 2 * E.g ^ (1 / 4 : ℝ) ≤ η := by
      rw [e25, hη, le_div_iff₀ (by positivity)]
      have h1 : 8 * (E.L : ℝ) ^ 4 * x ≤ 1 := by
        refine le_trans ?_ hZ
        have : 8 * (E.L : ℝ) ^ 4 ≤ 768 * Q * (E.L : ℝ) ^ 12 := by nlinarith [mul_le_mul hQ1 L412 (by positivity) (by linarith)]
        gcongr
      calc 2 * x ^ 25 * (4 * (E.L : ℝ) ^ 4) = (8 * (E.L : ℝ) ^ 4 * x) * x ^ 23 * x := by ring
        _ ≤ 1 * 1 * x := by gcongr; exact pow_le_one₀ x0.le x1
        _ = x := by ring
    have i2 : Q * E.ep true * (6 * η⁻¹ ^ 3) ≤ 1 := by
      have e : η⁻¹ ^ 3 = 64 * (E.L : ℝ) ^ 12 / x ^ 3 := by rw [hη]; field_simp; norm_num
      rw [e, ← mul_div_assoc, ← mul_div_assoc, div_le_one (by positivity)]
      calc Q * E.ep true * (6 * (64 * (E.L : ℝ) ^ 12)) ≤ Q * (2 * x ^ 25) * (6 * (64 * (E.L : ℝ) ^ 12)) := by gcongr; rw [← e25]; exact (hep true).1
        _ = (768 * Q * (E.L : ℝ) ^ 12 * x) * x ^ 21 * x ^ 3 := by ring
        _ ≤ 1 * 1 * x ^ 3 := by gcongr; exact pow_le_one₀ x0.le x1
        _ = _ := by ring
    set DD : E.Bk → ℝ := fun b => 2 * C * E.ep true * Real.exp (2 * η * E.PB (st_up b) φ ^ 2) with hDD
    rw [← sup φ ζ]
    refine (stG_H hE h6f _ true (stG_Tp_le hE h5h true) hk.adm hW φ ζ (D := DD) (by simp) (fun b => by positivity) (fun _ _ => abs_nonneg _) (fun b => ?_)
      fun S hS => kbd k hk true S hS _).trans ?_
    · set z := E.PB (st_up b) φ with hz
      have z1 : 1 ≤ z := by rw [hz, stG_PB_eq]; linarith [stG_php0 E true (st_nb 15 (st_up b)) φ]
      have pz := stG_pow_exp η0 3 z
      have hz6 : Q * E.ep true ^ 2 * z ^ 6 ≤ E.ep true * Real.exp (η * z ^ 2) := by
        calc Q * E.ep true ^ 2 * z ^ 6 ≤ Q * E.ep true ^ 2 * (((3 : ℕ).factorial : ℝ) * η⁻¹ ^ 3 * Real.exp (η * z ^ 2)) := by gcongr
          _ = (Q * E.ep true * (6 * η⁻¹ ^ 3)) * (E.ep true * Real.exp (η * z ^ 2)) := by
              have : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
              rw [this]; ring
          _ ≤ 1 * (E.ep true * Real.exp (η * z ^ 2)) := by gcongr
          _ = _ := one_mul _
      refine (fdI γ A hA b ζ _ true (stG_Tp_le hE h5h true) φ (E.ep true * Real.exp (η * z ^ 2)) (by positivity) (by simp)
        ((fW γ A hA true φ b).trans (ENNReal.ofReal_le_ofReal hz6))).trans ?_
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hu : stG_U E true b φ ≤ Real.exp (η * z ^ 2) := by
        simp only [stG_U, ite_true]
        have h := ((h5h E hE).2.2.2.2.2 (st_up b) b (by simp [st_pre]) φ).2
        have h0 : 0 ≤ E.pf b φ := by unfold pf; linarith [stG_ph0 E true (st_nb 15 b) φ]
        change E.pf b φ ≤ z at h
        gcongr
      have e1 : 1 ≤ Real.exp (η * z ^ 2) := Real.one_le_exp (by positivity)
      have e2 : Real.exp (2 * η * z ^ 2) = Real.exp (η * z ^ 2) * Real.exp (η * z ^ 2) := by rw [← Real.exp_add]; ring_nf
      calc D₁ * (E.ep true + E.ep true * Real.exp (η * z ^ 2)) * stG_U E true b φ ≤ C * (E.ep true * Real.exp (η * z ^ 2) + E.ep true * Real.exp (η * z ^ 2)) * Real.exp (η * z ^ 2) := by
            have := zero_le_one.trans (stG_U1 hE true b φ)
            gcongr
            exact le_mul_of_one_le_right ep0.le e1
        _ = _ := by simp only [hDD]; rw [← hz, e2]; ring
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have e : ∏ b ∈ Y \ W, DD b = (2 * C * E.ep true) ^ (Y \ W).card * Real.exp (2 * η * ∑ b ∈ Y \ W, E.PB (st_up b) φ ^ 2) := by
        rw [prod_mul_distrib, prod_const, ← Real.exp_sum, mul_sum]
      have s1 : 2 * η * ∑ b ∈ Y \ W, E.PB (st_up b) φ ^ 2 ≤ x * ∑ B ∈ Y.image st_up, E.PB B φ ^ 2 := by
        have h1 : ∑ b ∈ Y \ W, E.PB (st_up b) φ ^ 2 ≤ ∑ b ∈ Y, E.PB (st_up b) φ ^ 2 := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
        have h2 := stG_sum_up hE Y (f := fun B => E.PB B φ ^ 2) fun B => sq_nonneg _
        have h3 : 0 ≤ ∑ B ∈ Y.image st_up, E.PB B φ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        calc _ ≤ 2 * η * ((E.L : ℝ) ^ 4 * ∑ B ∈ Y.image st_up, E.PB B φ ^ 2) := by gcongr; exact h1.trans h2
          _ = x / 2 * ∑ B ∈ Y.image st_up, E.PB B φ ^ 2 := by rw [hη]; field_simp; ring
          _ ≤ _ := by gcongr; linarith
      rw [e]
      have c1 : 2 * C * E.ep true ≤ (2 * C * Q + E.c) * E.ep true := by gcongr; nlinarith
      calc _ ≤ ((2 * C * Q + E.c) * E.ep true) ^ (Y \ W).card * Real.exp (x * ∑ B ∈ Y.image st_up, E.PB B φ ^ 2) *
            ∏ S ∈ comps E.G W, ((2 * C * Q + E.c) * E.lam true l * st_A E.q (1 - 1 / 2500) S) := by
            refine mul_le_mul (by gcongr) (mP true) (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = _ := by ring
  · -- `ℓ₊`, zero field
    intro ζ
    have ep0 := (stG_ep_pos hE false).le
    have ep2 : E.ep false ^ 2 ≤ E.ep false := pow_le_of_le_one ep0 (hep false).2 (by norm_num)
    refine (stG_H hE h6f _ false (stG_Tp_le hE h5h false) hk.adm hW 0 ζ (D := fun _ => (2 * C * Q + E.c) * E.ep false) (fun _ => rfl) (fun b => by positivity)
      (fun _ _ => abs_nonneg _) (fun b => ?_) fun S hS => kbd k hk false S hS _).trans ?_
    · refine (fdI γ A hA b ζ _ false (stG_Tp_le hE h5h false) 0 (Q * E.ep false) (by positivity) (fun _ => rfl) ((fW γ A hA false 0 b).trans (ENNReal.ofReal_le_ofReal ?_))).trans ?_
      · rw [stG_php_zero, add_zero, one_pow, mul_one]; gcongr
      · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        simp only [stG_U, Bool.false_eq_true, ite_false, mul_one]
        calc D₁ * (E.ep false + Q * E.ep false) ≤ C * (Q * E.ep false + Q * E.ep false) := by gcongr; nlinarith
          _ = 2 * C * Q * E.ep false := by ring
          _ ≤ _ := by gcongr; linarith
    · have e : ∀ t : E.Bk → unitInterval, ∏ b ∈ Y, stG_Sv E false b 0 ζ (t b) =
          ∏ b ∈ Y, (Real.exp (1 * E.nz E.j b ζ ^ 2) * (1 + E.nz E.j b ζ) ^ (6 : ℝ) * (1 + E.nz (E.j + 1) b ζ) ^ (6 : ℝ)) := fun t => by
        simp only [stG_Sv, Bool.false_eq_true, ite_false, one_mul]
      simp only [e, ciSup_const]
      rw [prod_const, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (prod_nonneg fun _ _ => abs_nonneg _))]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mP false) (by positivity)) (prod_nonneg fun b _ => ?_))
      have := stG_nz0 E E.j b ζ; have := stG_nz0 E (E.j + 1) b ζ; positivity
end Rg
