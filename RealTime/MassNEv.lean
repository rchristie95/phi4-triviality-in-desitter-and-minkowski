import RealTime.MassNE
import RealTime.MassNLaw
import FixedCoupling.RgSmcC20
/-!
# Negative `t`: all sizes hold for small `a`

`smc_Yy_ev`, `smc_cx_ev`: the hypotheses of the moment equation for `-3/2 ≤ τ ≤ 0`, from those at `t = 0`.
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace RealTime.Mass.N
open Rg
variable {F : sm_Fam}

theorem smb_at_ev (B : sm_Base F) (D : sm_Dict F) (BN : sm_BaseN F) {k : ℕ} (hA : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → Rg.smb_At F a t k) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.RngN a t → smb_At F a t k := by
  filter_upwards [hA, sm_ev B, sm_lawN B BN, sm_momN B BN, sm_newk B D BN] with a hA e hl hm hn t ht
  have A := hA 0 ⟨le_rfl, by rw [mul_zero]; have := e.2.2.2.2.1; positivity⟩
  refine ⟨⟨A.O, ht.1⟩, A.K, A.a1, A.sd, (hl t ht).1, hm t ht, fun h p => ?_⟩
  have := hn t ht (2 * p) fun _ => h
  have e : (sm_W fun _ _ : Fin (2 * p) => F.GGk a t h h) = ((2 * p - 1)‼ : ℝ) * F.GGk a t h h ^ p := by
    unfold sm_W
    have : (Sym2.lift ⟨fun i j : Fin (2 * p) => max (F.GGk a t h h) (F.GGk a t h h), fun i j => max_comm _ _⟩) = fun _ => F.GGk a t h h := by
      funext s; induction s using Sym2.ind with | _ i j => simp
    rw [this, nw_W_const, card_univ, Fintype.card_fin, ite_eq_left (even_two_mul p), Nat.mul_div_cancel_left p two_pos]
  rw [e] at this
  simp only [prod_const, card_univ, Fintype.card_fin] at this
  exact (le_abs_self _).trans this

/-- The lump near the origin does not depend on `t` after the subtraction of `-2τΩ²`. -/
lemma tl_zero (B : sm_Base F) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, ∀ y : F.Site a, F.p a * F.tl a t y + a ^ 2 * (2 * F.tau a t * F.Om a y ^ 2) = F.p a * F.tl a 0 y + a ^ 2 * (2 * F.tau a 0 * F.Om a y ^ 2) := by
  filter_upwards [sm_ev B] with a e t y
  have a0 := e.1; have z0 := e.2.2.2.2.1
  have pz : F.p a = (F.zs a)⁻¹ := (inv_inv _).symm
  have k : ∀ s, F.p a * F.tl a s y = a ^ 2 * (F.tl a s y / (a ^ 2 * F.zs a)) := fun s => by rw [pz]; field_simp
  rw [k, k, sm_lump_form a0.ne' z0.ne', sm_lump_form a0.ne' z0.ne']; ring

lemma T_le (B : sm_Base F) {a t : ℝ} (a0 : 0 < a) (r0 : 0 ≤ F.ra a) (t0 : t ≤ 0) (R : ℝ) : smb_T F a t R ≤ smb_T F a 0 R := by
  unfold smb_T smb_κ
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (GGk_le B r0 t0 _ _) ?_) (by positivity)
  split_ifs; exacts [(smb_Om_pos z).le, le_rfl]

lemma T_nn (B : sm_Base F) {a t : ℝ} (a0 : 0 < a) (r0 : 0 ≤ F.ra a) (R : ℝ) : 0 ≤ smb_T F a t R := by
  unfold smb_T smb_κ
  refine mul_nonneg (by positivity) (sum_nonneg fun z _ => mul_nonneg ?_ (smb_GGk_nn B r0 _ _))
  split_ifs; exacts [(smb_Om_pos z).le, le_rfl]

/-- **All sizes, `t ≤ 0`.** -/
theorem smc_Yy_ev (B : sm_Base F) (D : sm_Dict F) (BN : sm_BaseN F) {K : ℝ} (HD : Rg.sm_D F K) (Hd : Rg.sm_dec F K) : ∃ (K0 : ℝ) (k : ℕ), 1 ≤ K0 ∧ ∀ Pl : ℕ, 1 ≤ Pl → ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.PathN K a t →
    smc_Yy F K0 k Pl a t ∧ Rg.smc_Yy F K0 k Pl a 0 := by
  obtain ⟨K0, k, K1, hY⟩ := Rg.smc_Yy_ev B D HD Hd
  refine ⟨K0, k, K1, fun Pl hPl => ?_⟩
  have hY := hY Pl hPl
  filter_upwards [hY, sm_ev B, tl_zero B, sm_lawN B BN, sm_momN B BN, sm_newk B D BN] with a hY e htl hl hm hn t ht
  have r0 : 0 ≤ F.ra a := by linarith [e.2.2.1]
  have z0 := e.2.2.2.2.1
  have Y := hY 0 (path0 z0.le ht)
  have t0 := ht.1.1
  have A : smb_At F a t k := by
    have A := Y.A
    refine ⟨⟨A.O, t0⟩, A.K, A.a1, A.sd, (hl t ht.1).1, hm t ht.1, fun h p => ?_⟩
    have := hn t ht.1 (2 * p) fun _ => h
    have e : (sm_W fun _ _ : Fin (2 * p) => F.GGk a t h h) = ((2 * p - 1)‼ : ℝ) * F.GGk a t h h ^ p := by
      unfold sm_W
      have : (Sym2.lift ⟨fun i j : Fin (2 * p) => max (F.GGk a t h h) (F.GGk a t h h), fun i j => max_comm _ _⟩) = fun _ => F.GGk a t h h := by
        funext s; induction s using Sym2.ind with | _ i j => simp
      rw [this, nw_W_const, card_univ, Fintype.card_fin, ite_eq_left (even_two_mul p), Nat.mul_div_cancel_left p two_pos]
    rw [e] at this
    simp only [prod_const, card_univ, Fintype.card_fin] at this
    exact (le_abs_self _).trans this
  refine ⟨{ B := Y.B, A := A, Z := Y.Z, ok := Y.ok, hD := Y.hD, N := hn t ht.1, tr := Y.tr, sC := Y.sC, K1 := Y.K1, kd := Y.kd, qs := Y.qs
            al := fun x => (GGk_le B r0 t0 _ _).trans (Y.al x), hX := (GGk_le B r0 t0 _ _).trans Y.hX
            S0 := Y.S0, S1 := Y.S1, c1 := Y.c1, W := Y.W, li := Y.li, ls := Y.ls, hr := Y.hr, hr' := Y.hr', a4 := Y.a4, LS := Y.LS, gS := Y.gS
            T0 := T_nn B e.1 r0 _, T := (T_le B e.1 r0 t0 _).trans Y.T, sd := Y.sd, pom := Y.pom
            tau := ?_, tl := fun y hy => by rw [htl t y]; exact Y.tl y hy
            z1 := Y.z1, z2 := Y.z2, pl := Y.pl, yb := Y.yb, P1 := Y.P1, O2 := Y.O2, O1 := Y.O1, Gl := (GG_le B r0 t0 _ _).trans Y.Gl }, Y⟩
  have h2 : 2 * F.tau a t = F.ra a * t / F.zs a := by unfold sm_Fam.tau; field_simp
  rw [h2, le_div_iff₀ z0, div_le_iff₀ z0]
  exact ⟨by linarith [ht.1.2], by rw [zero_mul]; exact mul_nonpos_of_nonneg_of_nonpos r0 t0⟩

/-- **Atypical fields are rare**, `t ≤ 0`. -/
theorem sm_TyN (B : sm_Base F) (D : sm_Dict F) (BN : sm_BaseN F) {K : ℝ} (HD : Rg.sm_D F K) (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ a in 𝓝[>] 0, ∀ t, F.PathN K a t → (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ (bx_LL a ^ n)⁻¹ := by
  obtain ⟨k, hA⟩ := Rg.smb_at_ev B D
  obtain ⟨C, C0, hQ⟩ := Rg.smb_Qs B D HD
  obtain ⟨M, M1, h⟩ := smb_typ B D (smb_at_ev B D BN hA) C0.le n
  refine ⟨M, M1, ?_⟩
  filter_upwards [hQ, h, sm_ev B] with a hQ h e t ht
  exact h t ht.1 (hQ 0 (path0 e.2.2.2.2.1.le ht))

theorem smc_cx_ev (B : sm_Base F) (D : sm_Dict F) (BN : sm_BaseN F) {K : ℝ} (HD : Rg.sm_D F K) (Hd : Rg.sm_dec F K) : ∃ (K0 M Cj CΘ : ℝ) (k c' : ℕ), 1 ≤ K0 ∧ 0 ≤ Cj ∧ ∀ Pl : ℕ, c' + 20 ≤ Pl →
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.PathN K a t → ∃ (QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ) (ωQ : F.Site a → ℝ)
    (Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ) (ϖ : F.Site a → ℝ) (zb : ℝ) (Θ : F.Fld a → ℝ), smc_Cx F K0 M Cj CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ ∧ Rg.smc_Yy F K0 k Pl a 0 := by
  obtain ⟨K0, k, K1, hY⟩ := smc_Yy_ev B D BN HD Hd
  obtain ⟨M, M1, hTy⟩ := sm_TyN B D BN HD 20
  obtain ⟨CΘ, CΘ0, hΘ⟩ := sh1_Typ_cut
  obtain ⟨Cj, c', Cj0, hlast⟩ := BN.last sh_k (4 * M) smb_k.1 smb_k.2 (by linarith)
  refine ⟨K0, M, Cj, CΘ, k, c', K1, Cj0.le, fun Pl hPl => ?_⟩
  filter_upwards [hY Pl (by omega), hTy, hlast, D.c1.choose_spec, smb_y_top.eventually_ge_atTop (10 ^ 4)]
    with a hY hTy last c1 y4 t ht
  obtain ⟨Y, Y0⟩ := hY t ht
  have g0 := Y.Z.g0
  have g1 : F.g a < 1 := by linarith [Y.Z.g3]
  obtain ⟨⟨QW, Q3, EY, L, ωQ, Ker, T⟩, ϖ, zb, Co⟩ := last t ht.1
  obtain ⟨Θ, cΘ, oΘ, sΘ⟩ := hΘ (F.par a) (F.m a) M (F.g a) (by linarith) g0 g1
  have sC := c1.2.1
  have hK : (F.C1 a)⁻¹.IsSymm := by unfold Matrix.IsSymm; rw [Matrix.transpose_nonsing_inv, sC]
  refine ⟨QW, Q3, EY, ωQ, Ker, ϖ, zb, Θ, ⟨Y, M1, Cj0.le, CΘ0.le, hPl, y4, hK, L, T, Co, cΘ, oΘ, sΘ, ?_⟩, Y0⟩
  have l0 : 0 < bx_LL a := by linarith [Y.Z.l1]
  refine Real.sqrt_le_iff.2 ⟨by positivity, (hTy t ht).trans (le_of_eq ?_)⟩
  rw [← inv_pow, ← inv_pow, ← pow_mul]
end RealTime.Mass.N
