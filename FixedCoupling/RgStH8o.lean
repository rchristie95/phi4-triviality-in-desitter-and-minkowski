import FixedCoupling.RgStH8m
import FixedCoupling.RgStH8n
/-!
# Package 8, file 8o: 8g (the linear part of Map 3)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {E : st_Env}
theorem stH_lvl0_g {Φ : st_Env → ℝ → Prop} (δ : ℝ → ℕ → ℝ) (hδ : ∀ C L, 0 < δ C L) (h : st_lvl0 Φ) : st_lvl0 fun E C => Φ E C ∧ E.g ≤ δ C E.L := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨C, hC, Ls, h⟩ := h κ hκ
  refine ⟨C, hC, Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  refine ⟨min gs (δ C L), lt_min h4 (hδ _ _), fun E hE => ⟨h E (st_Is_g (min_le_left _ _) hE), ?_⟩⟩
  obtain ⟨-, a2, -, a4, a5, a6, a7, a8, a9, a10⟩ := hE
  rw [a4]; exact a10.trans (min_le_right _ _)
theorem stH_hs_lvl : st_lvl0 fun E _ => E.q.κ * ((E.H false : ℝ) / E.H true) ^ 2 ≤ 1 := by
  refine stE_mk fun P Nc k₀ κ _ _ _ _ hκ => ?_
  obtain ⟨gs, h1, h2⟩ := stE_small k₀ κ hκ.le
  exact ⟨1, le_rfl, 0, fun _ l => gs l, fun _ l => h1 l, fun E hE _ _ h3 h4 _ hg => by rw [h4]; exact (h2 E hE h3 hg).1⟩
/-- The derivative of Map 3 as a sum, and its part `stH_S2`. -/
def stH_Big (E : st_Env) (V : E.Pot) (F : E.Act) (X : Finset E.Bp) : Prop :=
  (fun φ => deriv (fun t : ℂ => E.f3 V (t • F) X φ) 0) = ∑ p ∈ stH_S E X, E.m3 V F X p.1 (p.1 \ p.2) ∧
  (∀ p ∈ stH_S E X, ContDiff ℝ ∞ (E.m3 V F X p.1 (p.1 \ p.2))) ∧
  ∀ s, E.Bdp s ((E.L : ℝ)⁻¹ * E.lam s 1 * st_A E.q (1 + 1 / 1250) X) (1 / 2) X (∑ p ∈ stH_S2 E X, E.m3 V F X p.1 (p.1 \ p.2))
theorem stH_big_core (h7b : Spec7b) (h7c : Spec7c) : st_lvl3 fun E _ => 1 ≤ E.j → ∀ (γ : ℂ) (V : E.Pot) (F : E.Act), E.Vok E.c γ V → st_Adm F →
    (∀ X, Conn E.G X → ∀ s, E.Ba s (E.c * E.lam s 1 * st_A E.q (1 - 1 / 2500) X) 1 X (F X)) → ∀ X, Conn E.Gp X → stH_Big E V F X := by
  have a0 := st_lvl1_and (st_lvl01 (st_lvl3_free h7b)) h7c
  have a1 := stG_rho (fun C L => 3 ^ (L ^ 4) * C) (c := 2992 / 10000000) (by norm_num) a0
  have a2 := stG_rho stH_KL (c := 1 / 10000) (by norm_num) a1
  have a3 := stG_small (fun C ρ L => ρ ^ (33 : ℝ) / (C * stH_KL C L)) (fun C ρ L h h' => by
    have := stH_KL_one h L; have := Real.rpow_pos_of_pos h' 33; have : 0 < stH_KL C L := by linarith
    have : 0 < C := by linarith
    positivity) (st_lvl1R a2)
  refine st_lvl3_imp ?_ (st_lvl23 (st_lvlR2 a3))
  rintro E hE C hC ⟨⟨⟨⟨⟨_, _, _, F1⟩, C₁, c1, c1', F2⟩, r1⟩, r2⟩, sm⟩ hj γ V F hV hF hb X hX
  have g0 := hE.g0
  have e0 := hE.e0
  have ρ0 := hE.ρ0
  set t₀ : ℝ := E.e * E.g ^ (9 / 4 : ℝ) with ht
  have t0 : 0 < t₀ := by positivity
  have hk : ∀ z : ℂ, ‖z‖ ≤ t₀ → E.K2ok ‖z‖ (z • F) := fun z hz => stH_Lin_ok hE hj hF hb hz
  have nt : ‖(t₀ : ℂ)‖ = t₀ := by rw [Complex.norm_real, Real.norm_of_nonneg t0.le]
  have hk0 := hk (t₀ : ℂ) nt.le
  rw [nt] at hk0
  have tc : (t₀ : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have e1 : ∀ p ∈ stH_S E X, E.m3 V F X p.1 (p.1 \ p.2) = fun φ => (t₀ : ℂ)⁻¹ * E.m3 V ((t₀ : ℂ) • F) X p.1 (p.1 \ p.2) φ := fun p hp => by
    funext φ
    rw [stH_m3_smul, (stH_S_mem.1 hp).2, pow_one, ← mul_assoc, inv_mul_cancel₀ tc, one_mul]
  have s0 : ∀ p ∈ stH_S E X, ContDiff ℝ ∞ (E.m3 V ((t₀ : ℂ) • F) X p.1 (p.1 \ p.2)) := fun p hp =>
    (F1 t₀ γ V _ hV hk0 X _ _ (stH_S_mem.1 hp).1.2 sdiff_subset).1
  refine ⟨stH_f3_der V F X t0 fun t h Y W hY hW => (F1 _ γ V _ hV (hk t h) X Y W hY hW).2, fun p hp => ?_, fun s => ?_⟩
  · rw [e1 p hp]; exact contDiff_const.mul (s0 p hp)
  have hS : ∀ p ∈ stH_S2 E X, p ∈ stH_S E X := fun p hp => (mem_filter.1 hp).1
  have ep0 := (stG_ep_pos hE s).le
  have lm0 := stG_lam_nonneg hE s t0.le
  have B := stH_big_sum hE hC r1 r2 (s := s) (sm s).1 t0.le ((sm s).2 t₀ t0.le le_rfl) hX (f := fun p => E.m3 V ((t₀ : ℂ) • F) X p.1 (p.1 \ p.2)) (fun p hp => s0 p (hS p hp)) fun p hp => by
    obtain ⟨⟨h3, h4⟩, -⟩ := stH_S_mem.1 (hS p hp)
    refine stG_Bdp_mono ?_ (F2 t₀ γ V _ hV hk0 X p.1 (p.1 \ p.2) h4 sdiff_subset s)
    rw [sdiff_sdiff_right_self, inter_eq_right.2 h3, bnd_F, mul_assoc]
    have : ∀ S : Finset E.Bk, 0 < st_A E.q (1 - 1 / 2500) S := fun S => stG_A_pos ρ0 _ S
    have p1 : ∏ S ∈ comps E.G (p.1 \ p.2), (C₁ * E.lam s t₀ * st_A E.q (1 - 1 / 2500) S) ≤
        ∏ S ∈ comps E.G (p.1 \ p.2), C * E.lam s t₀ * wt E.G E.q.ρ S ^ (1 - 1 / 2500 : ℝ) :=
      prod_le_prod₀ (fun S _ => by have := this S; positivity) fun S _ => by
        change _ ≤ C * E.lam s t₀ * st_A E.q (1 - 1 / 2500) S
        have := this S; gcongr
    have p0 : 0 ≤ ∏ S ∈ comps E.G (p.1 \ p.2), (C₁ * E.lam s t₀ * st_A E.q (1 - 1 / 2500) S) :=
      prod_nonneg fun S _ => by have := this S; positivity
    gcongr
  have e2 : ∑ p ∈ stH_S2 E X, E.m3 V F X p.1 (p.1 \ p.2) = fun φ => (t₀ : ℂ)⁻¹ * (∑ p ∈ stH_S2 E X, E.m3 V ((t₀ : ℂ) • F) X p.1 (p.1 \ p.2)) φ := by
    rw [sum_congr rfl fun p hp => e1 p (hS p hp)]
    funext φ; simp only [Finset.sum_apply, mul_sum]
  rw [e2]
  refine stG_Bdp.2 fun φ h0 => (stH_T_cmul (stG_sum_smooth _ fun p hp => s0 p (hS p hp)) _ (stG_Bdp.1 B φ h0)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [norm_inv, nt, stH_lam_mul s t₀]; field_simp
theorem stH_big (h7b : Spec7b) (h7c : Spec7c) (h8l : Spec8l) : st_lvl3 fun E _ => 1 ≤ E.j → ∀ (γ : ℂ) (V : E.Pot), E.Vok E.c γ V → st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V →
    ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 → (st_Adm (E.Lin V k) ∧ ∀ Y, Small E.G Y → ∃ c, 0 ≤ c ∧ ∀ φ, E.T' true (E.Lin V k Y) φ ≤ ENNReal.ofReal (c * E.R true 1 Y φ)) ∧
      ∀ X, Conn E.Gp X → stH_Big E V (E.Lin V k) X := by
  refine st_lvl3_imp ?_ (st_lvl13_chain (stH_PL_lvl h8l) (stH_big_core h7b h7c))
  rintro E hE C hC ⟨C₁, c1, ⟨F0, F1⟩, F2⟩ hj γ V hV hD k hk hn
  obtain ⟨a, b⟩ := F1 hj V hD hV.a k hk hn
  refine ⟨⟨a, fun Y hY => ⟨C₁ * E.lam true 1 * st_A E.q (1 - 1 / 2500) Y, ?_, fun φ => b Y hY.1 true φ⟩⟩, fun X hX => ?_⟩
  · have := stG_lam_nonneg hE true zero_le_one; have := (stG_A_pos hE.ρ0 (1 - 1 / 2500) Y).le; positivity
  · exact F2 hj γ V (E.Lin V k) ((st_Vok_c (E := E) C₁).2 (st_Vok_mono hE F0 hV)) a b X hX
end Rg
