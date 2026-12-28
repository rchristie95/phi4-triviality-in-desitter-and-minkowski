import FixedCoupling.RgSmcC36
/-!
# Prop. A, part C37: assembly. `Rg.smc_P7 : sm_P7`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ}

/-- `c` is an admissible number: it comes from the coefficients of the last step and a local propagator. It does not depend on the order `m` of the moment. -/
def smc_Good (F : sm_Fam) (K0 M Cj CΘ Cs cψ C₀ : ℝ) (k Pl c' : ℕ) (a t c : ℝ) : Prop :=
  ∃ (QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ) (ωQ : F.Site a → ℝ) (Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ) (ϖ : F.Site a → ℝ) (zb : ℝ) (Θ : F.Fld a → ℝ)
    (J u : F.Site a → F.Site a → ℝ), smc_Cx F K0 M Cj CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ ∧ smb_St F a t k (c' + 9) Cs M (sm_Rb a / a) J u Θ (fun x χ => fderiv ℝ (smb_lZ F a t QW Q3 EY) χ (u x)) zb ∧
      sm_LP F a (sm_Rb a) C₀ J u ∧ (∀ x z, J x z ≠ 0 → F.dst a x z ≤ 1) ∧ smc_Ψ F a t cψ J ∧ c = 2 * (1 - F.tau a t) + smc_cϖ F a (smc_cc F Cj) ϖ (smc_gA a √(bx_LL a)) J

lemma smc_dirY {K0 Cd : ℝ} {k Pl : ℕ} (Y : smc_Yy F K0 k Pl a t) (hd : ∀ a ρ : ℝ, sma_Ok F a → smb_Kn F a k → 0 < a → a ≤ 1 / 4 → 1 ≤ ρ → 32 * ρ ≤ F.side a → a * smb_s F a ≤ 1 → 4 * (a * (k * smb_s F a)) ≤ 1 → (∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y) →
    (∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K0 * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0) → smc_Dir F a ρ Cd (smc_gA a ρ)) :
    smc_Dir F a √(bx_LL a) Cd (smc_gA a √(bx_LL a)) ∧ ∀ y : F.Site a, (smc_gA a √(bx_LL a) y : ℝ) ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a) := by
  have a0 := Y.a0
  have l1 := Y.Z.l1
  have q1 : 1 ≤ √(bx_LL a) := Real.one_le_sqrt.2 (by linarith)
  refine ⟨hd a _ Y.ok Y.A.K a0 Y.a4 q1 (by linarith [Y.sd8 (R := 4 * √(bx_LL a)) le_rfl]) Y.ls' ?_ Y.tr Y.W, fun y h => ?_⟩
  · refine le_trans ?_ Y.hr
    have : (0 : ℝ) ≤ F.q.P + 6 := by positivity
    gcongr; linarith
  · by_contra c
    push Not at c
    exact h (by unfold smc_gA; rw [smc_cut_0 (by linarith) c.le, zero_mul])

set_option maxHeartbeats 1000000 in
/-- **Prop. A.** -/
theorem smc_Av (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) {K : ℝ} (HD : sm_D F K) (HT : sm_Ty F K) (h52 : sm_52 F K) (Hd : sm_dec F K) (HLx : sm_Lx F K) (HS : sm_Sψ F K) : sm_Av F K := by
  classical
  obtain ⟨C₀, C₀0, hLP⟩ := HLP
  obtain ⟨K0, M, Cj, CΘ, Cs, k, c', K01, Cj0, hcx⟩ := smc_cx_ev B D HD HT Hd C₀0
  obtain ⟨cψ, P1, cψ1, hΨ⟩ := smc_Ψ_ev B D h52 HS C₀0 K0
  obtain ⟨Cd, hd⟩ := smc_dir B (by linarith : 0 ≤ K0) k
  set Pl := c' + 20 + P1 with hPl
  have cc0 : 0 ≤ smc_cc F Cj := by unfold smc_cc; have := B.Ct; positivity
  obtain ⟨C1, C10, hc⟩ := smc_cϖ_b F K0 (smc_cc F Cj) Cd cψ
  -- the admissible numbers exist
  have good : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∃ c, smc_Good F K0 M Cj CΘ Cs cψ C₀ k Pl c' a t c := by
    filter_upwards [hcx Pl (by omega), hΨ Pl (by omega), hLP, smc_len_ev B C₀, smc_len_ev B 1] with a hcx hΨ hLP l1 l2 t ht
    obtain ⟨J, u, H⟩ := hLP (sm_Rb a) le_rfl (by linarith [l2.2.2.1])
    obtain ⟨QW, Q3, EY, ωQ, Ker, ϖ, zb, Θ, X, W⟩ := hcx t ht
    exact ⟨_, QW, Q3, EY, ωQ, Ker, ϖ, zb, Θ, J, u, X, W J u H, H, fun x z h => (H.Js x z h).trans l1.2.2.1, hΨ t ht k X.Y J u H, rfl⟩
  set c : ℝ → ℝ → ℝ := fun a t => if h : ∃ c, smc_Good F K0 M Cj CΘ Cs cψ C₀ k Pl c' a t c then h.choose else 0 with hcdef
  have hgood : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → smc_Good F K0 M Cj CΘ Cs cψ C₀ k Pl c' a t (c a t) := by
    filter_upwards [good] with a h t ht
    have e := h t ht
    rw [hcdef]; dsimp only; rw [dif_pos e]; exact e.choose_spec
  have cb : ∀ {a t : ℝ}, smc_Good F K0 M Cj CΘ Cs cψ C₀ k Pl c' a t (c a t) → |c a t - 2 * (1 - F.tau a t)| ≤ C1 / smb_y a ^ 100 := fun {a t} h => by
    obtain ⟨QW, Q3, EY, ωQ, Ker, ϖ, zb, Θ, J, u, X, W, H, hJ, P, e⟩ := h
    rw [e, add_sub_cancel_left]
    exact hc X.Y cc0 (smc_dirY X.Y hd).1 P ϖ
  refine ⟨c, ⟨C1, ?_⟩, fun m => ?_⟩
  · filter_upwards [hgood] with a h t ht
    have h1 := h t ht
    refine (cb h1).trans ?_
    obtain ⟨QW, Q3, EY, ωQ, Ker, ϖ, zb, Θ, J, u, X, -⟩ := h1
    have l1 := X.Y.Z.l1
    have y1 := X.Y.y1
    have y0 : 0 < smb_y a := by linarith
    have e : bx_LL a ^ (-(1 / 4) : ℝ) = (smb_y a ^ 50)⁻¹ := by rw [smb_y_pow l1, Real.rpow_neg (by linarith)]; norm_num
    rw [e, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ y1 (by norm_num))) C10
  · obtain ⟨CL, hL⟩ := HLx C₀ m C₀0
    obtain ⟨C2, C20, h2⟩ := smc_coarse F K0 M Cj CΘ Cs Cd cψ CL k c' m
    obtain ⟨C3, C30, h3⟩ := smc_spins F K0 C2 (5 + C1) k m C20
    refine ⟨C3, ?_⟩
    filter_upwards [hgood, hL, D.law] with a h hL hlaw t ht
    have h1 := h t ht
    have cb1 := cb h1
    obtain ⟨QW, Q3, EY, ωQ, Ker, ϖ, zb, Θ, J, u, X, W, H, hJ, P, e⟩ := h1
    have Y := X.Y
    have l1 := Y.Z.l1
    have a0 := Y.a0
    have y1 := Y.y1
    have y0 : 0 < smb_y a := by linarith
    obtain ⟨R, g3⟩ := smc_dirY Y hd
    have Cd0 : 0 < Cd := by linarith [R.C1]
    have hq := hL t ht J u H (fun x => smc_U F a (smc_gA a √(bx_LL a)) x / (a * Cd)) fun x => by
      constructor
      · rw [abs_div, abs_of_pos (by positivity : 0 < a * Cd), div_le_iff₀ (by positivity)]
        exact (R.Ub x).trans (le_of_eq (by ring))
      · intro h; exact R.Us x fun h0 => h (by rw [h0, zero_div])
    have h4 := h2 X cc0 R g3 W hJ P hq
    rw [← e] at h4
    have ctop : |c a t| ≤ 5 + C1 := by
      have h5 := cb1.trans (div_le_self C10 (one_le_pow₀ y1))
      have := Y.tau
      rw [abs_le] at h5 ⊢; constructor <;> linarith [h5.1, h5.2, this.1, this.2]
    have h6 := h3 Y (hlaw t ht.1).2 W.G0.le (c a t) ctop h4
    have e7 : bx_LL a ^ (-(1 / 200) : ℝ) = (smb_y a)⁻¹ := by unfold smb_y; rw [Real.rpow_neg (by linarith)]
    rw [e7]; exact h6

theorem smc_P7 : sm_P7 := fun Nc L q Cp CR Cg Ct => ⟨1, one_pos, fun F _ _ _ _ _ _ _ _ B D HLP K K0 HD HT _ h52 _ hdec _ HLx HS => smc_Av B D HLP HD HT h52 hdec HLx HS⟩
end Rg
