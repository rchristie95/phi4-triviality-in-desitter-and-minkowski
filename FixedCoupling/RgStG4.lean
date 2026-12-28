import FixedCoupling.RgStG9
/-!
# Package 7: 7c (general bound of a term of Map 3), from 4i, 5a, 5b, 5c, 5f, 6f, 7p; 7e
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

theorem stG_u2_sum {E : st_Env} (hE : E.Ok) (X : Finset E.Bp) (Y : Finset E.Bk) (φ : E.Fld) :
    ∑ B ∈ X, E.u2 (st_pre {B} \ Y) φ = E.u2 (st_pre X \ Y) φ := by
  unfold u2
  have hj : E.j ≤ E.N := by have := stG_hj hE; omega
  rw [← mul_sum]
  congr 1
  have : (st_pre X \ Y : Finset E.Bk) = X.biUnion fun B => st_pre {B} \ Y := by
    ext b; simp [st_pre]
  simp only [st_sum_sites hj, this]
  rw [sum_biUnion (stG_pre_disj X _ fun B => sdiff_subset)]

theorem stG_ofReal_prod_le {ι : Type*} (T : Finset ι) {f : ι → ℝ≥0∞} {m : ι → ℝ} (hm : ∀ i ∈ T, 0 ≤ m i) (h : ∀ i ∈ T, f i ≤ ENNReal.ofReal (m i)) :
    ∏ i ∈ T, f i ≤ ENNReal.ofReal (∏ i ∈ T, m i) := by
  rw [ENNReal.ofReal_prod_of_nonneg hm]; exact Finset.prod_le_prod h

/-- The product of `Ĩ` over `X \ Y`, from the bounds of 4i in each block. -/
theorem stG_It_pre (h6f : Spec6f) {E : st_Env} (hE : E.Ok) (A : E.Pot) (X : Finset E.Bp) (Y : Finset E.Bk) (s : Bool) (φ : E.Fld) {m : E.Bp → ℝ}
    (hm : ∀ B, 0 ≤ m B) (h : ∀ B, E.Tp s (∏ b ∈ st_pre {B} \ Y, E.fIt A b) φ ≤ ENNReal.ofReal (m B)) :
    E.Tp s (∏ b ∈ st_pre X \ Y, E.fIt A b) φ ≤ ENNReal.ofReal (∏ B ∈ X, m B) := by
  have : (st_pre X \ Y : Finset E.Bk) = X.biUnion fun B => st_pre {B} \ Y := by ext b; simp [st_pre]
  rw [this, prod_biUnion (stG_pre_disj X _ fun B => sdiff_subset)]
  exact (stG_Tp_prod E s X (fun B _ => stG_prod_smooth _ fun b hb => ((h6f E hE 0 A B).1 b (mem_sdiff.1 hb).1).smooth) φ).trans
    (stG_ofReal_prod_le X (fun B _ => hm B) fun B _ => h B)

theorem stG_It_smooth (h6f : Spec6f) {E : st_Env} (hE : E.Ok) (A : E.Pot) (b : E.Bk) : ContDiff ℝ ∞ (E.fIt A b) :=
  ((h6f E hE 0 A (st_up b)).1 b (by simp [st_pre])).smooth

/-- `g^x ≤ 1/K(C, L)` for a fixed `x > 0`. -/
theorem stG_gpow {Φ : st_Env → ℝ → Prop} (K : ℝ → ℕ → ℝ) (hK : ∀ C L, 1 ≤ C → 0 < K C L) {x : ℝ} (hx : 0 < x) (h : st_lvl1 Φ) :
    st_lvl1 fun E C => Φ E C ∧ E.g ^ x ≤ (K C E.L)⁻¹ := by
  refine st_lvl1_imp ?_ (st_lvl1_g (fun C _ L _ _ _ _ _ => if 0 < K C L then (K C L)⁻¹ ^ (1 / x) else 1)
    (fun C _ L _ _ _ _ _ => by split_ifs <;> positivity) h)
  rintro E hE C hC ⟨h1, h2⟩
  have k := hK C E.L hC
  rw [ite_eq_left k] at h2
  refine ⟨h1, (Real.rpow_le_rpow hE.g0.le h2 hx.le).trans_eq ?_⟩
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hx.ne', Real.rpow_one]

/-- **7c.** -/
theorem st_7c (h4i : Spec4i) (h5a : Spec5a) (h5b : Spec5b) (h5c : Spec5c) (h5f : Spec5f) (h6f : Spec6f) (h7p : Spec7p) : Spec7c := by
  obtain ⟨q, r, hq, hr, h7p⟩ := h7p
  have a0 := st_lvl1_and (st_lvl01 (st_lvl0_and h4i (st_lvl0_and (h5a q r hq hr) (st_lvl0_and (h5b q r (by linarith) hr) (st_lvl0_and (h5c q r hq hr) (h5f (8 * q) (by linarith))))))) h7p
  have a1 := stG_gpow (fun C _ => 2 * C) (fun C _ h => by positivity) (x := 1 / 100) (by norm_num) a0
  have ge : ∀ (L : ℕ) (C : ℝ), 1 ≤ C → C ≤ C * C ^ L ^ 4 * C := fun L C h => by
    have := one_le_pow₀ (n := L ^ 4) h
    calc C = C * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  refine st_lvl1_mono (fun _ _ _ _ L _ _ _ C => C * C ^ (L ^ 4) * C) (fun _ _ _ _ L _ _ _ C h => h.trans (ge L C h)) ?_ a1
  rintro E hE C hC ⟨⟨⟨D, d, d', ⟨C₁, c1, c1', f4i⟩, C₂, c2, c2', ⟨C₃, c3, c3', f5a⟩, C₄, c4, c4', ⟨C₅, c5, c5', f5b⟩, C₆, c6, c6', ⟨_, _, _, f5c⟩, C₇, c7, c7', f5f⟩,
    C₈, c8, c8', f7p⟩, hg⟩ l γ A k hA hk X Y W hY hW s
  clear a0 a1
  have hC0 : 0 < C := by linarith
  have k1 : C₁ ≤ C := c1'.trans d'
  have k3 : C₃ ≤ C := c3'.trans (c2'.trans d')
  have k5 : C₅ ≤ C := c5'.trans (c4'.trans (c2'.trans d'))
  have k7 : C₇ ≤ C := c7'.trans (c6'.trans (c4'.trans (c2'.trans d')))
  obtain ⟨⟨M, m1, m2, m3⟩, f7⟩ := f7p l Y W hW
  obtain ⟨u, v⟩ := m3 γ A k hA hk
  obtain ⟨w1, w2⟩ := f7 γ A k hA hk
  obtain ⟨-, sI, bI⟩ := f5c Y M _ m1 m2 u v
  have sP : ContDiff ℝ ∞ (∏ b ∈ st_pre X \ Y, E.fIt A b) := stG_prod_smooth _ fun b _ => stG_It_smooth h6f hE A b
  have hcY : Y.card ≤ E.L ^ 4 * X.card := (card_le_card fun b hb => stG_mem_pre.2 (hY ▸ mem_image_of_mem _ hb)).trans (stG_card_pre hE X)
  have em : E.m3 A k X Y W = fun φ => (∏ b ∈ st_pre X \ Y, E.fIt A b) φ *
      ∫ ζ, (∏ b ∈ Y \ W, E.dI A b φ (WithLp.ofLp ζ)) * ext E.G k W (φ + WithLp.ofLp ζ) ∂(st_P E.Γ) := by
    funext φ; rw [Finset.prod_apply]; rfl
  have hmul : ∀ φ, E.Tp s (E.m3 A k X Y W) φ ≤ E.Tp s (∏ b ∈ st_pre X \ Y, E.fIt A b) φ *
      ∫⁻ ζ, E.Tp s (fun ψ => (∏ b ∈ Y \ W, E.dI A b ψ (WithLp.ofLp ζ)) * ext E.G k W (ψ + WithLp.ofLp ζ)) φ ∂(st_P E.Γ) := fun φ => by
    rw [em]
    exact (norm_T_mul_le _ sP sI φ).trans (mul_le_mul_right (bI s φ).2 _)
  have ep0 := (stG_ep_pos hE s).le
  have lm0 := stG_lam_nonneg hE s hk.l0
  have A0 : ∀ S : Finset E.Bk, 0 < st_A E.q (1 - 1 / 2500) S := fun S => stG_A_pos hE.ρ0 _ S
  set C' := C * C ^ (E.L ^ 4) * C with hC'
  have C0' : 0 ≤ C' := by positivity
  have hCC : C₈ ≤ C' := c8'.trans (ge _ _ hC)
  set F := (C₈ * E.ep s) ^ (Y \ W).card * ∏ S ∈ comps E.G W, (C₈ * E.lam s l * st_A E.q (1 - 1 / 2500) S) with hF
  have F0 : 0 ≤ F := mul_nonneg (by positivity) (prod_nonneg fun S _ => by have := A0 S; positivity)
  have F1 : F ≤ (C' * E.ep s) ^ (Y \ W).card * ∏ S ∈ comps E.G W, (C' * E.lam s l * st_A E.q (1 - 1 / 2500) S) := by
    refine mul_le_mul (by gcongr) (prod_le_prod₀ (fun S _ => by have := A0 S; positivity) fun S _ => by have := A0 S; gcongr)
      (prod_nonneg fun S _ => by have := A0 S; positivity) (by positivity)
  have hcn : ∀ c : ℝ, 1 ≤ c → c ≤ C → c ^ Y.card ≤ (C ^ E.L ^ 4) ^ X.card := fun c h h' => by
    rw [← pow_mul]; exact (pow_le_pow_right₀ h hcY).trans (pow_le_pow_left₀ (by linarith) h' _)
  cases s
  · -- `ℓ₊`, zero field
    simp only [Bdp, Bool.false_eq_true, ite_false]
    refine (hmul 0).trans ?_
    have p1 := stG_It_pre h6f hE A X Y false 0 (m := fun _ => C₁) (fun _ => by linarith) fun B => (f4i γ A hA B _ sdiff_subset).2.1
    rw [prod_const] at p1
    have p2 : ∫⁻ ζ, E.Tp false (fun ψ => (∏ b ∈ Y \ W, E.dI A b ψ (WithLp.ofLp ζ)) * ext E.G k W (ψ + WithLp.ofLp ζ)) 0 ∂(st_P E.Γ) ≤
        ENNReal.ofReal F * ENNReal.ofReal (C₅ ^ Y.card) := by
      refine (lintegral_mono fun ζ => (w2 (WithLp.ofLp ζ)).trans_eq (ENNReal.ofReal_mul F0)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (f5b Y) _
    refine (mul_le_mul' p1 p2).trans ?_
    rw [← ENNReal.ofReal_mul F0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C₁ ^ X.card * (F * C₅ ^ Y.card) = C₁ ^ X.card * C₅ ^ Y.card * F := by ring
      _ ≤ C ^ X.card * (C ^ E.L ^ 4) ^ X.card * F := by gcongr; exact hcn _ c5 k5
      _ ≤ C ^ X.card * (C ^ E.L ^ 4) ^ X.card * C ^ X.card * F := by
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hC)) F0
      _ = C' ^ X.card * F := by rw [hC', mul_pow, mul_pow]
      _ ≤ _ := by rw [mul_assoc]; gcongr
  · simp only [Bdp, ite_true]
    intro φ
    refine (hmul φ).trans ?_
    set P := ∑ B ∈ X, E.PB B φ ^ 2 with hP
    have P0 : 0 ≤ P := sum_nonneg fun _ _ => sq_nonneg _
    have p1 := stG_It_pre h6f hE A X Y true φ (m := fun B => C₁ * Real.exp (-3 * E.q.κ * E.u2 (st_pre {B} \ Y) φ) * Real.exp (E.g ^ (1 / 50 : ℝ) * E.PB B φ ^ 2))
      (fun _ => by positivity) fun B => (f4i γ A hA B _ sdiff_subset).1 φ
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, ← Real.exp_sum, ← Real.exp_sum, ← mul_sum, ← mul_sum, stG_u2_sum hE] at p1
    have w1' := w1 φ
    rw [hY] at w1'
    have p2 : ∫⁻ ζ, E.Tp true (fun ψ => (∏ b ∈ Y \ W, E.dI A b ψ (WithLp.ofLp ζ)) * ext E.G k W (ψ + WithLp.ofLp ζ)) φ ∂(st_P E.Γ) ≤
        ENNReal.ofReal (F * Real.exp (E.g ^ (1 / 100 : ℝ) * P)) * ENNReal.ofReal (C₃ ^ Y.card * E.R true (8 * q) Y φ) := by
      refine (lintegral_mono fun ζ => w1' (WithLp.ofLp ζ)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (f5a Y φ) _
    have R0 := (stG_R_pos E true (8 * q) Y φ).le
    have Rp0 := (stG_Rp_pos E true (1 / 2) X φ).le
    refine (mul_le_mul' p1 p2).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have key := f5f X Y (fun b hb => stG_mem_pre.2 (hY ▸ mem_image_of_mem _ hb)) φ
    have g1 : E.g ^ (1 / 50 : ℝ) + E.g ^ (1 / 100 : ℝ) ≤ C₇⁻¹ := by
      have a : E.g ^ (1 / 50 : ℝ) ≤ E.g ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hE.g0 hE.g1 (by norm_num)
      calc _ ≤ (2 * C)⁻¹ + (2 * C)⁻¹ := by linarith
        _ = C⁻¹ := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have e2 : Real.exp (E.g ^ (1 / 50 : ℝ) * P) * Real.exp (E.g ^ (1 / 100 : ℝ) * P) ≤ Real.exp (C₇⁻¹ * P) := by
      rw [← Real.exp_add, ← add_mul]; gcongr
    set D₁ := Real.exp (-3 * E.q.κ * E.u2 (st_pre X \ Y) φ)
    calc _ = C₁ ^ X.card * C₃ ^ Y.card * F * ((Real.exp (E.g ^ (1 / 50 : ℝ) * P) * Real.exp (E.g ^ (1 / 100 : ℝ) * P)) * D₁ * E.R true (8 * q) Y φ) := by ring
      _ ≤ C ^ X.card * (C ^ E.L ^ 4) ^ X.card * F * (Real.exp (C₇⁻¹ * P) * D₁ * E.R true (8 * q) Y φ) := by
          gcongr; exact hcn _ c3 k3
      _ ≤ C ^ X.card * (C ^ E.L ^ 4) ^ X.card * F * (C₇ ^ X.card * E.Rp true (1 / 2) X φ) := by gcongr
      _ ≤ C ^ X.card * (C ^ E.L ^ 4) ^ X.card * F * (C ^ X.card * E.Rp true (1 / 2) X φ) := by gcongr
      _ = C' ^ X.card * F * E.Rp true (1 / 2) X φ := by rw [hC', mul_pow, mul_pow]; ring
      _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left F1 (by positivity)).trans_eq (by ring)) Rp0
end Rg
