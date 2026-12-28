import FixedCoupling.RgStG4a
/-!
# Package 7: 7f (Map 3 without its second-order part), from 7b, 7c, 7d
Tools: `stG_rho`, `stG_small` (smallness of `ϱ`, `e`, `g`), `stG_f3_eq` (Map 3 as a sum over pairs).
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

/-- `ϱ` so small that `K(C, L) ≤ ϱ^{-c}`. -/
theorem stG_rho {Φ : st_Env → ℝ → Prop} (K : ℝ → ℕ → ℝ) {c : ℝ} (hc : 0 < c) (h : st_lvl1 Φ) :
    st_lvl1 fun E C => Φ E C ∧ K C E.L ≤ E.q.ρ ^ (-c) := by
  refine st_lvl1_imp ?_ (st_lvl1_rho (fun C _ _ _ L _ _ _ => if 0 < K C L then K C L ^ (-1 / c) else 1)
    (fun C _ _ _ L _ _ _ => by split_ifs <;> positivity) h)
  rintro E hE C - ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have hρ := hE.ρ0
  by_cases hK : 0 < K C E.L
  · rw [ite_eq_left hK] at h2
    calc K C E.L = (K C E.L ^ (-1 / c)) ^ (-c) := by
          rw [← Real.rpow_mul hK.le, show -1 / c * -c = 1 by field_simp, Real.rpow_one]
      _ ≤ E.q.ρ ^ (-c) := Real.rpow_le_rpow_of_nonpos hρ h2 (by linarith)
  · exact (not_lt.1 hK).trans (Real.rpow_nonneg hρ.le _)

theorem stG_ep_le {E : st_Env} (hE : E.Ok) (s : Bool) : E.ep s ≤ (1 + E.B) * E.g ^ (1 / 4 : ℝ) := by
  have h0 := hE.g0; have h1 := hE.g1; have hB := hE.B1
  unfold ep; split_ifs
  · have : E.g ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h0.le h1 (by norm_num)
    have : 1 + E.B * E.g ^ (1 / 2 : ℝ) ≤ 1 + E.B := by nlinarith
    rw [mul_comm]; gcongr
  · have : E.g ≤ E.g ^ (1 / 4 : ℝ) := by
      calc E.g = E.g ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
    gcongr
theorem stG_lam_le {E : st_Env} (hE : E.Ok) (s : Bool) {l : ℝ} (_ : 0 ≤ l) (l1 : l ≤ E.e * E.g ^ (9 / 4 : ℝ)) : E.lam s l ≤ E.e := by
  have h0 := hE.g0; have g1 := hE.g1; have e0 := hE.e0
  unfold lam; split_ifs
  · calc E.g ^ (-(9 / 4) : ℝ) * l ≤ E.g ^ (-(9 / 4) : ℝ) * (E.e * E.g ^ (9 / 4 : ℝ)) := by gcongr
      _ = E.e * (E.g ^ (-(9 / 4) : ℝ) * E.g ^ (9 / 4 : ℝ)) := by ring
      _ = E.e := by rw [← Real.rpow_add h0]; norm_num
  · exact l1.trans (mul_le_of_le_one_right e0.le (Real.rpow_le_one h0.le g1 (by norm_num)))

/-- `ε(h)` and `λ_h` below any positive function of `C, ϱ, L`. -/
theorem stG_small {Φ : st_Env → ℝ → Prop} (θ : ℝ → ℝ → ℕ → ℝ) (hθ : ∀ C ρ L, 1 ≤ C → 0 < ρ → 0 < θ C ρ L) (h : st_lvlR Φ) :
    st_lvlR fun E C => Φ E C ∧ ∀ s : Bool, E.ep s ≤ θ C E.q.ρ E.L ∧
      ∀ l : ℝ, 0 ≤ l → l ≤ E.e * E.g ^ (9 / 4 : ℝ) → E.lam s l ≤ θ C E.q.ρ E.L := by
  have a := st_lvlR_e (fun C ρ L => if 0 < θ C ρ L then θ C ρ L else 1) (fun C ρ L => by split_ifs <;> positivity) h
  have b := st_lvlR_g (fun C q L _ _ _ _ B => if 0 < θ C q.ρ L ∧ 0 < 1 + B then (θ C q.ρ L / (1 + B)) ^ 4 else 1)
    (fun C q L _ _ _ _ B => by
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h; positivity
      · exact one_pos) a
  refine st_lvlR_mono (fun _ _ _ _ C => C) (fun _ _ _ _ _ h => h) ?_ b
  rintro E hE C hC ⟨⟨h1, h2⟩, h3⟩
  have t0 := hθ C E.q.ρ E.L hC hE.ρ0
  have hB : 0 < 1 + E.B := by linarith [hE.B1]
  rw [ite_eq_left t0] at h2
  rw [ite_eq_left ⟨t0, hB⟩] at h3
  refine ⟨h1, fun s => ⟨(stG_ep_le hE s).trans ?_, fun l l0 l1 => (stG_lam_le hE s l0 l1).trans h2⟩⟩
  have : E.g ^ (1 / 4 : ℝ) ≤ θ C E.q.ρ E.L / (1 + E.B) := by
    refine (Real.rpow_le_rpow hE.g0.le h3 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc _ ≤ (1 + E.B) * (θ C E.q.ρ E.L / (1 + E.B)) := by gcongr
    _ = _ := by field_simp

/-- The pairs of Map 3: `p.1 = Y`, `p.2 = Y \ W` carries `δI`. -/
noncomputable def stG_pr (E : st_Env) (X : Finset E.Bp) : Finset (Finset E.Bk × Finset E.Bk) :=
  open Classical in univ.filter fun p => p.2 ⊆ p.1 ∧ p.1.image st_up = X

theorem stG_f3_eq {E : st_Env} (A : E.Pot) (k : E.Act) (X : Finset E.Bp)
    (h : ∀ (Y W : Finset E.Bk), Y.image st_up = X → W ⊆ Y → ∀ φ : E.Fld,
      Integrable (fun ζ => (∏ b ∈ Y \ W, E.dI A b φ (WithLp.ofLp ζ)) * ext E.G k W (φ + WithLp.ofLp ζ)) (st_P E.Γ)) :
    E.f3 A k X = ∑ p ∈ stG_pr E X, E.m3 A k X p.1 (p.1 \ p.2) := by
  classical
  funext φ
  rw [Finset.sum_apply]
  have e1 : ∀ Y ∈ univ.filter (fun Y : Finset E.Bk => Y.image st_up = X), (∏ b ∈ st_pre X \ Y, E.fIt A b φ) *
      ∫ ζ, circ E.G (fun b => st_I E.w A b (φ + WithLp.ofLp ζ) - E.fIt A b φ) (fun Z => k Z (φ + WithLp.ofLp ζ)) Y ∂(st_P E.Γ) =
      ∑ Z ∈ Y.powerset, E.m3 A k X Y (Y \ Z) φ := by
    intro Y hY
    have hY := (mem_filter.1 hY).2
    have e2 : ∑ Z ∈ Y.powerset, E.m3 A k X Y (Y \ Z) φ = ∑ W ∈ Y.powerset, E.m3 A k X Y W φ :=
      sum_nbij' (fun Z => Y \ Z) (fun W => Y \ W) (by simp) (by simp)
        (fun Z hZ => by simpa using mem_powerset.1 hZ) (fun Z hZ => by simpa using mem_powerset.1 hZ) (fun _ _ => rfl)
    rw [e2]
    unfold circ
    rw [integral_finsetSum _ fun W hW => by simp only [st_ext_eval]; exact h Y W hY (mem_powerset.1 hW) φ, mul_sum]
    refine sum_congr rfl fun W _ => ?_
    simp only [st_ext_eval]; rfl
  have e0 : E.f3 A k X φ = ∑ Y ∈ univ.filter (fun Y : Finset E.Bk => Y.image st_up = X), (∏ b ∈ st_pre X \ Y, E.fIt A b φ) *
      ∫ ζ, circ E.G (fun b => st_I E.w A b (φ + WithLp.ofLp ζ) - E.fIt A b φ) (fun Z => k Z (φ + WithLp.ofLp ζ)) Y ∂(st_P E.Γ) := by
    unfold f3 st_M3; exact sum_congr (by congr) fun _ _ => rfl
  rw [e0, sum_congr rfl e1, sum_sigma']
  refine sum_nbij' (fun q => (q.1, q.2)) (fun p => ⟨p.1, p.2⟩) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨Y, Z⟩ h; simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_powerset, stG_pr] at h ⊢; exact ⟨h.2, h.1⟩
  · rintro ⟨Y, Z⟩ h; simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_powerset, stG_pr] at h ⊢; exact ⟨h.2, h.1⟩

theorem stG_comps_ne {α : Type*} [DecidableEq α] (G : SimpleGraph α) {W : Finset α} (h : W.Nonempty) : 1 ≤ (comps G W).card := by
  obtain ⟨x, hx⟩ := h
  rw [← alg_sup_comps (G := G) W] at hx
  obtain ⟨S, hS, -⟩ := mem_sup.1 hx
  exact card_pos.2 ⟨S, hS⟩

open Classical in
/-- **7f.** -/
theorem st_7f (h6f : Spec6f) (h7b : Spec7b) (h7c : Spec7c) (h7d : Spec7d) : Spec7f := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl3_free h7b)) (st_lvl1_and h7c h7d)
  have a1 := stG_rho (fun C L => 3 ^ (L ^ 4) * C) (c := 624 / 1562500) (by norm_num) a0
  have a2 := stG_small (fun C ρ _ => ρ ^ (33 : ℝ) / C) (fun C ρ _ h h' => by positivity) (st_lvl1R a1)
  refine st_lvlR_mono (fun _ L _ _ C => (3 ^ (L ^ 4) * C) ^ 16 * C ^ 3 + C) (fun _ L _ _ C h => by
    have : 1 ≤ 3 ^ (L ^ 4) * C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h
    have : (0:ℝ) ≤ (3 ^ (L ^ 4) * C) ^ 16 * C ^ 3 := by positivity
    linarith) ?_ a2
  rintro E hE C hC ⟨⟨⟨⟨_, _, _, f7b⟩, C₀, c0, c0', ⟨C₁, c1, c1', f7c⟩, C₂, c2, c2', f7d⟩, hρ⟩, hs⟩ l γ A k hA hk X hX s
  clear a0 a1 a2
  have ρ0 := hE.ρ0
  have ρ1 := hE.ρ1
  have hC0 : 0 < C := by linarith
  have hC1 : C₁ ≤ C := c1'.trans c0'
  have hC2 : C₂ ≤ C := c2'.trans c0'
  have ep0 := (stG_ep_pos hE s).le
  have lm0 := stG_lam_nonneg hE s hk.l0
  have wA := (stG_A_pos (q := E.q) ρ0 (1 + 1 / 1250) X).le
  have hT := fun (Y W : Finset E.Bk) hY hW => f7b l γ A k hA hk X Y W hY hW
  have sm3 : ∀ p ∈ stG_pr E X, ContDiff ℝ ∞ (E.m3 A k X p.1 (p.1 \ p.2)) := fun p hp =>
    (hT _ _ (mem_filter.1 hp).2.2 sdiff_subset).1
  set T1 := (stG_pr E X).filter fun p => p.1 = p.2 ∧ p.1.card ≤ 2 with hT1
  set T2 := (stG_pr E X).filter fun p => ¬ (p.1 = p.2 ∧ p.1.card ≤ 2) with hT2
  have split : E.f3 A k X = ∑ p ∈ T1, E.m3 A k X p.1 (p.1 \ p.2) + ∑ p ∈ T2, E.m3 A k X p.1 (p.1 \ p.2) := by
    rw [stG_f3_eq A k X fun Y W hY hW => (hT Y W hY hW).2]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have e1 : ∑ p ∈ T1, E.m3 A k X p.1 (p.1 \ p.2) =
      ∑ Y ∈ univ.filter (fun Y : Finset E.Bk => Y.image st_up = X ∧ Y.card ≤ 2), E.m3 A (0 : E.Act) X Y ∅ := by
    refine sum_nbij' (fun p => p.1) (fun Y => (Y, Y)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨Y, Z⟩ h; simp only [T1, stG_pr, mem_filter, mem_univ, true_and] at h ⊢; exact ⟨h.1.2, h.2.2⟩
    · intro Y h; simp only [T1, stG_pr, mem_filter, mem_univ, true_and] at h ⊢; exact ⟨⟨Subset.rfl, h.1⟩, h.2⟩
    · rintro ⟨Y, Z⟩ h; simp only [T1, mem_filter] at h; rw [← h.2.1]
    · intro Y h; rfl
    · rintro ⟨Y, Z⟩ h; simp only [T1, mem_filter] at h
      rw [← h.2.1]; simp only [sdiff_self]
      funext φ; simp only [m3, ext, alg_comps_empty, prod_empty, bot_eq_empty]
  -- the part of second order
  have sJ : ContDiff ℝ ∞ (E.fJ A X) := by
    unfold fJ alg_J; split_ifs
    · refine stG_sum_smooth _ fun B _ => ContDiff.mul (stG_prod_smooth _ fun B' _ => (h6f E hE 0 A B').2.1.smooth) ((h6f E hE 0 A B).2.2.2.2.1 X).smooth
    · exact contDiff_const
  have b1 : E.Bdp s (C * (E.ep s ^ 3 + E.lam s l) * st_A E.q (1 + 1 / 1250) X) (1 / 2) X (∑ p ∈ T1, E.m3 A k X p.1 (p.1 \ p.2) - E.fJ A X) := by
    rw [e1]
    by_cases hc : X.card ≤ 2
    · refine stG_Bdp_mono ?_ (f7d γ A hA X hX s)
      rw [stG_A_small _ hX (by omega), mul_one]
      have : E.ep s ^ 3 ≤ E.ep s ^ 3 + E.lam s l := by linarith
      gcongr
    · rw [filter_false_of_mem, sum_empty, zero_sub]
      · have : E.fJ A X = 0 := by
          unfold fJ alg_J; split_ifs
          · refine sum_eq_zero fun B _ => ?_
            have : st_vpi E.Γ A B X = 0 := by
              unfold st_vpi
              rw [ite_eq_right (by rintro rfl; simp at hc), ite_eq_right (by rintro ⟨-, h, -⟩; omega)]
            rw [this, mul_zero]
          · rfl
        rw [this]
        exact stG_Bdp_neg (stG_Bdp_zero (by positivity))
      · rintro Y - ⟨h1, h2⟩; exact hc (h1 ▸ card_image_le.trans h2)
  -- the rest
  set ε := C * E.ep s with hε
  set lm := C * E.lam s l with hlm
  have hβ : (1 - 1 / 2500 : ℝ) * (1 + 1 / 625) ≤ 33 / 32 := by norm_num
  have hερ : ε ≤ E.q.ρ ^ ((1 - 1 / 2500 : ℝ) * (1 + 1 / 625)) := by
    calc C * E.ep s ≤ C * (E.q.ρ ^ (33 : ℝ) / C) := by gcongr; exact (hs s).1
      _ = E.q.ρ ^ (33 : ℝ) := by field_simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ρ0 ρ1.le (by norm_num)
  have hlρ : lm ≤ E.q.ρ ^ (32 * ((1 - 1 / 2500 : ℝ) * (1 + 1 / 625))) := by
    calc C * E.lam s l ≤ C * (E.q.ρ ^ (33 : ℝ) / C) := by gcongr; exact (hs s).2 l hk.l0 hk.l1
      _ = E.q.ρ ^ (33 : ℝ) := by field_simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ρ0 ρ1.le (by norm_num)
  have b2 : E.Bdp s ((3 ^ (E.L ^ 4) * C) ^ 16 * C ^ 3 * (E.ep s ^ 3 + E.lam s l) * st_A E.q (1 + 1 / 1250) X) (1 / 2) X
      (∑ p ∈ T2, E.m3 A k X p.1 (p.1 \ p.2)) := by
    have F0 : ∀ p : Finset E.Bk × Finset E.Bk, 0 ≤ bnd_F E.G E.q.ρ (1 - 1 / 2500) ε lm p.1 p.2 := fun p => by
      unfold bnd_F
      exact mul_nonneg (by positivity) (prod_nonneg fun S _ => mul_nonneg (by positivity) (Real.rpow_nonneg (stG_wt_pos ρ0 S).le _))
    refine stG_Bdp_mono ?_ (stG_Bdp_sum (m := fun p => C ^ X.card * bnd_F E.G E.q.ρ (1 - 1 / 2500) ε lm p.1 p.2) T2
      (fun p hp => sm3 p (mem_filter.1 hp).1) (fun p _ => mul_nonneg (by positivity) (F0 p)) ?_)
    · have key := bnd_lemma6_sum (H := E.Gp) (G := E.G) (ρ := E.q.ρ) (a := 1 - 1 / 2500) (b := (1 - 1 / 2500 : ℝ) * (1 + 1 / 625)) (c := 624 / 1562500)
        (ε := ε) (l := lm) (C := C) (E := 3 ^ (E.L ^ 4) * C) (M := ε ^ 3 + lm) (st_up : E.Bk → E.Bp) (X := X) (P := st_pre X) (n := E.L ^ 4)
        (fun x h => stG_mem_pre.2 h) (stG_card_pre hE X) ρ0 hC0.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC) le_rfl hρ (by positivity)
        hX T2 (fun p hp => ⟨(mem_filter.1 (mem_filter.1 hp).1).2.1, (mem_filter.1 (mem_filter.1 hp).1).2.2⟩) ?_
      · refine key.trans ?_
        rw [show (1 - 1 / 2500 : ℝ) * (1 + 1 / 625) - 624 / 1562500 = 1 + 1 / 1250 by norm_num]
        change _ * st_A E.q (1 + 1 / 1250) X ≤ _
        refine mul_le_mul_of_nonneg_right ?_ wA
        rw [mul_assoc ((3 ^ (E.L ^ 4) * C) ^ 16)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
        rw [hε, hlm, mul_pow, mul_add]
        gcongr
      · intro p hp
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
        have hX' : Conn E.Gp (p.1.image st_up) := by rw [h4]; exact hX
        have w0 : 0 ≤ wt E.Gp E.q.ρ (p.1.image st_up) ^ ((1 - 1 / 2500 : ℝ) * (1 + 1 / 625)) := Real.rpow_nonneg (stG_wt_pos ρ0 _).le _
        rw [← h4]
        rcases (p.1 \ p.2).eq_empty_or_nonempty with h5 | h5
        · have h6 : p.1 = p.2 := (sdiff_eq_empty_iff_subset.1 h5).antisymm h3
          have h7 : 3 ≤ p.2.card := by
            by_contra h; exact h2 ⟨h6, by rw [h6]; omega⟩
          refine (bnd_lemma6_none (stG_clos hE) ρ0 ρ1 (by norm_num) (by positivity) (by positivity) (by norm_num) hερ h3 hX'
            (by rw [h5, alg_comps_empty, card_empty]) h7 (by norm_num)).trans ?_
          gcongr; linarith [show 0 ≤ lm by positivity]
        · refine (bnd_lemma6_one (stG_clos hE) ρ0 ρ1 (by norm_num) (by positivity) (by positivity) (by norm_num) hερ hlρ h3 hX'
            (stG_comps_ne _ h5)).trans ?_
          gcongr; linarith [show 0 ≤ ε ^ 3 by positivity]
    · intro p hp
      obtain ⟨-, h3, h4⟩ := mem_filter.1 (mem_filter.1 hp).1
      refine stG_Bdp_mono ?_ (f7c l γ A k hA hk X p.1 (p.1 \ p.2) h4 sdiff_subset s)
      rw [sdiff_sdiff_right_self, inter_eq_right.2 h3, bnd_F, mul_assoc, hε]
      have : ∀ S : Finset E.Bk, 0 < st_A E.q (1 - 1 / 2500) S := fun S => stG_A_pos ρ0 _ S
      have p1 : ∏ S ∈ comps E.G (p.1 \ p.2), (C₁ * E.lam s l * st_A E.q (1 - 1 / 2500) S) ≤
          ∏ S ∈ comps E.G (p.1 \ p.2), lm * wt E.G E.q.ρ S ^ (1 - 1 / 2500 : ℝ) :=
        prod_le_prod₀ (fun S _ => by have := this S; positivity) fun S _ => by
          change _ ≤ C * E.lam s l * st_A E.q (1 - 1 / 2500) S
          have := this S; gcongr
      have p0 : 0 ≤ ∏ S ∈ comps E.G (p.1 \ p.2), (C₁ * E.lam s l * st_A E.q (1 - 1 / 2500) S) :=
        prod_nonneg fun S _ => by have := this S; positivity
      gcongr
  rw [split, add_sub_right_comm]
  refine stG_Bdp_mono ?_ (stG_Bdp_add ((stG_sum_smooth _ fun p hp => sm3 p (mem_filter.1 hp).1).sub sJ)
    (stG_sum_smooth _ fun p hp => sm3 p (mem_filter.1 hp).1) (by positivity) (by positivity) b1 b2)
  exact le_of_eq (by ring)
end Rg
