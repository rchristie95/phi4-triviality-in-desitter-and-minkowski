import RealTime.AdsMVh
/-!
# A cube of the lattice against the torus, with a potential: both sides

`box_near`: for bounded weights of any sign the sums of the two-point functions of the cube `zb N` and of the torus agree up to `o(1)`.
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.AdsM.V
open Rg RealTime.Mass DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

open Classical in
/-- The couplings with the potential. -/
noncomputable def kV (Pv : Prof) (a t : ℝ) (x y : Z4) : ℝ := fl 1 x y + if x = y then -γV Pv a t x else 0

lemma kV_below (Pv : Prof) {a t : ℝ} (t0 : t ≤ 0) : Dom.Below 1 (kV Pv a t) fun _ => True := by
  refine ⟨fun x y _ _ h => ?_, fun x y _ _ => ?_, fun x y _ _ => ?_⟩
  · unfold kV; rw [ite_eq_right h, add_zero]; exact fl_nonneg _ _
  · unfold kV; split_ifs with h
    · linarith [γV_nn Pv t0 (a := a) x]
    · rw [add_zero]
  · unfold kV; rw [fl_symm x y]
    by_cases h : x = y
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma gV_box {l b : ℝ} (hl : 0 < l) (Pv : Prof) (a t : ℝ) {N : ℕ} {x y : Z4} (hx : x ∈ zb N) (hy : y ∈ zb N) :
    Spin.gV (GS.nphi (l / 4) (2 * b)) (kV Pv a t) (zb N) x y = boxS l b Pv a t N x y := by
  have hl4 : 0 < l / 4 := by positivity
  unfold Spin.gV boxS
  rw [dite_eq_left ⟨hx, hy⟩, dite_eq_left ⟨hx, hy⟩]
  have q := GS.ev_avg (mu := 2 * b) hl4 (Matrix.of fun x y : zb N => kV Pv a t x y) fun φ => φ ⟨x, hx⟩ * φ ⟨y, hy⟩
  rw [show 4 * (l / 4) = l by ring] at q
  refine q.trans ?_
  have e : (Matrix.of fun x y : zb N => kV Pv a t x y) = bxS_nK (zb N) + Matrix.diagonal fun x : zb N => -γV Pv a t x := by
    ext x y
    rw [Matrix.add_apply, Matrix.diagonal_apply]
    unfold kV bxS_nK
    simp only [Matrix.of_apply, Subtype.ext_iff]
  have k := bxS_S2_diag (fun _ : zb N => l) (fun _ => 2 * b) (fun x : zb N => -γV Pv a t x) (bxS_nK (zb N)) ⟨x, hx⟩ ⟨y, hy⟩
  rw [e]
  refine k.trans ?_
  simp only [sub_neg_eq_add]

/-- The sum over the torus is the two-point function of the torus. -/
lemma tor_sum {F : sm_Fam} (B : sm_Base F) (Pv : Prof) (a t : ℝ) (A A' : R5 → ℝ) :
    ∑ z : F.Site a, ∑ z' : F.Site a, A (stereo (bx_torY a z)) * A' (stereo (bx_torY a z')) * (bxS_w a (bxS_c z) * bxS_w a (bxS_c z') * sma_cg F Pv a t z z')
      = ∫ ω, F.lin a (smc_w3 F A a) ω * F.lin a (smc_w3 F A' a) ω ∂muV F Pv a t := by
  have i2 : ∀ z z' : F.Site a, Integrable (fun ω : F.Fld a => ω z * ω z') (muV F Pv a t) := fun z z' =>
    Rg.sh1_tame_int B.l0 _ ((Tame.coord z).mul (.coord z'))
  have e : ∀ ω : F.Fld a, F.lin a (smc_w3 F A a) ω * F.lin a (smc_w3 F A' a) ω
      = ∑ z, ∑ z', (A (stereo (bx_torY a z)) * A' (stereo (bx_torY a z')) * (bxS_w a (bxS_c z) * bxS_w a (bxS_c z'))) * (ω z * ω z') := fun ω => by
    rw [smc_linE, smc_linE, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    have h : ∀ z : F.Site a, a ^ 3 * smc_w3 F A a z = bxS_w a (bxS_c z) * A (stereo (bx_torY a z)) := fun z => by
      unfold smc_w3 bxS_w sm_Fam.O3; show a ^ 3 * (F.Om a z ^ 3 * _) = a ^ 3 * F.Om a z ^ 3 * _; ring
    have h' : a ^ 3 * smc_w3 F A' a z' = bxS_w a (bxS_c z') * A' (stereo (bx_torY a z')) := by
      unfold smc_w3 bxS_w sm_Fam.O3; show a ^ 3 * (F.Om a z' ^ 3 * _) = a ^ 3 * F.Om a z' ^ 3 * _; ring
    rw [h, h']; ring
  simp only [e]
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun z' _ => (i2 z z').const_mul _]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun z' _ => (i2 z z').const_mul _]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [integral_const_mul]
  have : sma_cg F Pv a t z z' = ∫ ω, ω z * ω z' ∂muV F Pv a t := rfl
  rw [this]; ring

set_option maxHeartbeats 2000000 in
/-- **The cube and the torus.** -/
theorem box_near {F : sm_Fam} (B : sm_Base F) (Pv : Prof) {b : ℝ} (hb : Critical (phiSpin (F.l / 4) b) 1) (eν : F.νc = 2 * b - 8) (hq : 12 ≤ F.pw) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ a in 𝓝[>] 0, ∀ t ≤ 0, ∀ N, F.L ^ F.N a ≤ N → ∀ (u u' : Z4 → ℝ) (H : ℝ), (∀ x, |u x| ≤ H) → (∀ x, |u' x| ≤ H) →
      |∑ x ∈ zb N, ∑ y ∈ zb N, u x * u' y * (bxS_w a x * bxS_w a y * boxS F.l b Pv a t N x y)
        - ∑ z : F.Site a, ∑ z' : F.Site a, u (bxS_c z) * u' (bxS_c z') * (bxS_w a (bxS_c z) * bxS_w a (bxS_c z') * sma_cg F Pv a t z z')| ≤ ε * H ^ 2 := by
  classical
  have hl := B.l0
  have hl4 : F.l ≤ 4 := by linarith [B.l1]
  have z : ∀ᶠ a in 𝓝[>] 0, 0 < 2 * F.zs a / F.ra a := by
    filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
    have : 0 < F.ra a := by linarith
    positivity
  have G := (sm_geo B z (tendsto_const_nhds.congr' (by
    filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
    have : 0 < F.ra a := by linarith
    unfold sm_Fam.tau; field_simp))).tobx_Geo
  set T := F.T fun a => 2 * F.zs a / F.ra a with hT
  have hu : ∀ a z, T.u a z = 1 := fun _ _ => rfl
  obtain ⟨K', hS⟩ := smb_S0 B
  set Λ := max K' 1 with hΛ'
  have Λ1 : 1 ≤ Λ := le_max_right _ _
  have small : Tendsto (fun a => 200000 * Λ ^ 4 * (bx_LL a)⁻¹) (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp bxS_LL).const_mul (200000 * Λ ^ 4)
  filter_upwards [box_err0 hl hl4 hb G 1 hq, bxS_LL.eventually_ge_atTop (256 * Λ), hS, small.eventually (ge_mem_nhds (show 0 < ε / 4 by positivity))] with a ⟨H, E⟩ big hS hε t t0 N hN u u' M up1 up2
  rw [pow_one] at E
  have a0 := H.a0
  have x0 : 0 < bx_LL a := by linarith [H.x1]
  have η0 : 0 < (bx_LL a)⁻¹ := by positivity
  have η1 : 256 * Λ * (bx_LL a)⁻¹ ^ 2 ≤ 1 := by
    have h1 : 256 * Λ * (bx_LL a)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one x0]; exact big
    have h2 : (bx_LL a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc _ = 256 * Λ * (bx_LL a)⁻¹ * (bx_LL a)⁻¹ := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 η0.le zero_le_one
      _ = 1 := one_mul 1
  have hΛ : (T.sys F.l (2 * b - 8) a 0).S ≤ Λ := by
    have : (T.sys F.l (2 * b - 8) a 0).S = F.S a 0 := by rw [← eν]; rfl
    rw [this]; exact hS.trans (le_max_left _ _)
  rw [tor_S] at hΛ
  have hl' : ∀ _ : Tor (T.n a), 0 < F.l := fun _ => hl
  have hn := (bxS_sq_mono (lam := fun _ : Tor (T.n a) => F.l) (b := fun z => T.mass (2 * b - 8) a 0 z + 8) hl' bx_tK_nn (h := fun x => bxS_wn a (T.n a / 8) (bxS_c x)) (fun x => bxS_wn_nn a0 _ _) fun x => bxS_wn_le a0 _ _).trans hΛ
  have γ0 : ∀ y, 0 ≤ γV Pv a t y := γV_nn Pv t0
  set n := T.n a with hnn
  have hN' : n ≤ N := hN
  set bT : Tor n → ℝ := fun z => massV F Pv a t z + 8 with hbT
  have eT : ∀ z, bT z = (T.mass (2 * b - 8) a 0 z + 8) + γV Pv a t (bxS_c z) := fun z => by
    have e2 : T.mass (2 * b - 8) a 0 z = F.νc - 0 * a ^ 2 * F.Om a z ^ 2 * 1 + a ^ 2 * F.w a z := by rw [← eν]; rfl
    have e3 : γV Pv a t (bxS_c z) = -(t * a ^ 2 * Pv.q (bx_torY a z 3)) := rfl
    have e4 : bT z = F.νc - t * a ^ 2 * Pv.q (bx_torY a z 3) + a ^ 2 * F.w a z + 8 := rfl
    rw [e2, e3, e4]; ring
  have E0 := E N hN
  have S0 := bxS_set H hl hb hN
  have key := box_upD S0 E0 γ0 eT η0 Λ1 η1 hn
  set β := bxS_β T F.pw a 0 with hβ
  have S : bxS_Set F.l b a 0 n (zb N) bT (fun x => γV Pv a t x + β x) :=
    ⟨hl, hb, a0, H.a1, le_rfl, S0.emb, fun y => add_nonneg (γ0 y) (S0.β0 y), fun z => by rw [eT, S0.eq]; ring⟩
  set R := n / 8 with hR
  have Rn : 2 * R < n := E0.Rn
  have nC := S2_nonneg (b := bT) hl' (bxS_tC_nn (n := n))
  have w0 : ∀ x, 0 ≤ bxS_wn a R x := bxS_wn_nn a0 R
  have wl : ∀ x, bxS_wn a R x ≤ bxS_w a x := bxS_wn_le a0 R
  have wz : ∀ x, R < nrm x → bxS_wn a R x = 0 := fun x hx => by unfold bxS_wn; exact ite_eq_left hx
  have cp : ∀ x, ¬ R < nrm x → bxS_c (pr n x) = x := fun x hx => bxS_c_pr (by omega)
  have hlV : ∀ _ : zb N, 0 < F.l := fun _ => hl
  have bn : ∀ x y, 0 ≤ boxS F.l b Pv a t N x y := fun x y => by unfold boxS; split_ifs; exacts [S2_nonneg hlV bxS_nK_nn _ _, le_rfl]
  -- the cut torus is below the cube
  have cut : ∀ z z' : Tor n, S2 (fun _ => F.l) bT (bxS_tC n) z z' ≤ boxS F.l b Pv a t N (bxS_c z) (bxS_c z') := fun z z' => by
    have e2 : S2 (fun _ => F.l) bT (bxS_tC n) z z' = S2 (fun _ => F.l) (fun x : zb N => bxS_bM b a 0 (fun x => γV Pv a t x + β x) x) (bxS_KD n (zb N)) (bxS_e S.emb z) (bxS_e S.emb z') :=
      (bxS_avD S fun ψ => ψ z * ψ z').symm
    unfold boxS
    rw [dite_eq_left ⟨S.emb z, S.emb z'⟩, e2]
    refine (S2_mono hlV bxS_KD_nn bxS_KD_le _ _).trans (bxS_S2_anti hlV bxS_nK_nn (fun x => ?_) _ _)
    unfold bxS_bM; linarith [S0.β0 x]
  have d := dom2 (zb N) (A := fun x y => bxS_wn a R x * bxS_wn a R y * S2 (fun _ => F.l) bT (bxS_tC n) (pr n x) (pr n y)) (B := fun x y => bxS_w a x * bxS_w a y * boxS F.l b Pv a t N x y) (u := u) (u' := u') (H := M)
    (fun x y => mul_nonneg (mul_nonneg (w0 x) (w0 y)) (nC _ _)) (fun x y => by
      by_cases hx : R < nrm x
      · rw [wz x hx, zero_mul, zero_mul]; exact mul_nonneg (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y)) (bn x y)
      by_cases hy : R < nrm y
      · rw [wz y hy, mul_zero, zero_mul]; exact mul_nonneg (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y)) (bn x y)
      have c := cut (pr n x) (pr n y)
      rw [cp x hx, cp y hy] at c
      exact mul_le_mul (mul_le_mul (wl x) (wl y) (w0 y) (bxS_w_nn a0 x)) c (nC _ _) (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y))) up1 up2
  have s0 : ∀ f f' : Z4 → ℝ, ∑ x ∈ zb N, ∑ y ∈ zb N, f x * f' y * (bxS_wn a R x * bxS_wn a R y * S2 (fun _ => F.l) bT (bxS_tC n) (pr n x) (pr n y))
      = ∑ z : Tor n, ∑ z' : Tor n, f (bxS_c z) * f' (bxS_c z') * (bxS_wn a R (bxS_c z) * bxS_wn a R (bxS_c z') * S2 (fun _ => F.l) bT (bxS_tC n) z z') := fun f f' => by
    rw [near_sum hN' Rn _ fun x hx => Finset.sum_eq_zero fun y _ => by rw [wz x hx]; ring]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [near_sum hN' Rn _ fun y hy => by rw [wz y hy]; ring]
    exact Finset.sum_congr rfl fun z' _ => by rw [bxS_pr_c, bxS_pr_c]
  have s1 : ∑ x ∈ zb N, ∑ y ∈ zb N, bxS_wn a R x * bxS_wn a R y * S2 (fun _ => F.l) bT (bxS_tC n) (pr n x) (pr n y) = avg (fun _ => F.l) bT (bxS_tC n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) := by
    rw [sq_S2 hl']
    simpa only [one_mul] using s0 (fun _ => 1) fun _ => 1
  have s2 : ∑ x ∈ zb N, ∑ y ∈ zb N, bxS_w a x * bxS_w a y * boxS F.l b Pv a t N x y = avg (fun _ => F.l) (fun x : zb N => 2 * b + γV Pv a t x) (bxS_nK (zb N)) (fun φ => lin (fun x : zb N => bxS_w a x) φ ^ 2) := by
    rw [sq_S2 hlV, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold boxS; rw [dite_eq_left ⟨x.2, y.2⟩]
  rw [s0, s1, s2] at d
  have M2 := sq_nonneg M
  -- the torus and the cut torus
  have bb : ∀ z, T.mass (2 * b - 8) a 0 z + 8 ≤ bT z := fun z => by rw [eT]; linarith [γ0 (bxS_c z)]
  have low := torN_low S bb Rn E0.T (bV := fun x : zb N => 2 * b + γV Pv a t x) fun x => by linarith [S0.β0 x]
  set η := (bx_LL a)⁻¹ with hη
  set X := avg (fun _ => F.l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) with hX
  set Y := avg (fun _ => F.l) (fun x : zb N => 2 * b + γV Pv a t x) (bxS_nK (zb N)) (fun φ => lin (fun x : zb N => bxS_wn a R x) φ ^ 2) with hY
  set C := avg (fun _ => F.l) (fun x : zb N => 2 * b + γV Pv a t x) (bxS_nK (zb N)) (fun φ => lin (fun x : zb N => bxS_w a x) φ ^ 2) with hC
  set W := avg (fun _ => F.l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_w a (bxS_c x)) φ ^ 2) with hW
  have X0 : 0 ≤ X := avg_nonneg' hl' _ fun _ => sq_nonneg _
  have Y0 : 0 ≤ Y := avg_nonneg' hlV _ fun _ => sq_nonneg _
  have YC : Y ≤ C := bxS_sq_mono hlV bxS_nK_nn (fun x => w0 _) fun x => wl _
  have XΛ : X ≤ Λ := (sq_anti hl' bx_tK_nn bb fun x => w0 _).trans hn
  have XY : X ≤ Y + η ^ 2 * (1 + X) ^ 2 := by
    rcases le_total X Y with k | k
    · have : 0 ≤ η ^ 2 * (1 + X) ^ 2 := by positivity
      linarith
    · have k1 : 1 + X ≤ (1 + Y) * (1 + η ^ 2 * (1 + X)) := by
        have := mul_le_mul_of_nonneg_left low (show 0 ≤ (1 + Y) * (1 + X) by positivity)
        have a1 : (1 + Y) * (1 + X) * (1 / (1 + Y) - η ^ 2) = (1 + X) - (1 + Y) * (1 + X) * η ^ 2 := by field_simp
        have a2 : (1 + Y) * (1 + X) * (1 / (1 + X)) = 1 + Y := by field_simp
        rw [a1, a2] at this
        linarith
      have k2 : (1 + Y) * (η ^ 2 * (1 + X)) ≤ (1 + X) * (η ^ 2 * (1 + X)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
  have far : avg (fun _ => F.l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wf a R (bxS_c x)) φ ^ 2) ≤ η ^ 2 := (sq_anti hl' bx_tK_nn bb fun x => bxS_wf_nn a0 R _).trans E0.F
  have sp := sq_split (b := bT) hl' (bx_tK n) (fun x : Tor n => bxS_wn a R (bxS_c x)) (fun x : Tor n => bxS_wf a R (bxS_c x)) η
  simp only [bxS_wnf] at sp
  rw [← hX, ← hW] at sp
  have WX : W ≤ (1 + η) * X + (1 + η) * η := by
    have : η * W ≤ η * ((1 + η) * X + (1 + η) * η) := by nlinarith [mul_le_mul_of_nonneg_left far (show 0 ≤ 1 + η by linarith)]
    exact le_of_mul_le_mul_left this η0
  have WC : W ≤ C + ε / 2 := by
    have Λ4 : Λ ≤ Λ ^ 4 := le_self_pow₀ Λ1 (by norm_num)
    have Λ2 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ Λ1 (by norm_num)
    have h1 : η ≤ 1 := by
      have : 256 * Λ * η ^ 2 ≤ 1 := η1
      nlinarith
    have q1 : (1 + X) ^ 2 ≤ 4 * Λ ^ 4 := by
      calc (1 + X) ^ 2 ≤ (2 * Λ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = 4 * Λ ^ 2 := by ring
        _ ≤ _ := by linarith
    have q2 : η ^ 2 * (1 + X) ^ 2 ≤ η * (4 * Λ ^ 4) := mul_le_mul (by nlinarith) q1 (by positivity) η0.le
    have q3 : η * X ≤ η * Λ ^ 4 := mul_le_mul_of_nonneg_left (by linarith) η0.le
    have q4 : (1 + η) * η ≤ 2 * (η * Λ ^ 4) := by nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ Λ ^ 4 by linarith) η0.le]
    have q5 : 200000 * Λ ^ 4 * η ≤ ε / 4 := hε
    have q6 : 0 ≤ η * Λ ^ 4 := by positivity
    nlinarith
  have tor := dom2 (Finset.univ : Finset (Tor n)) (A := fun x y => bxS_wn a R (bxS_c x) * bxS_wn a R (bxS_c y) * S2 (fun _ => F.l) bT (bxS_tC n) x y) (B := fun x y => bxS_w a (bxS_c x) * bxS_w a (bxS_c y) * S2 (fun _ => F.l) bT (bx_tK n) x y)
    (u := fun z => u (bxS_c z)) (u' := fun z => u' (bxS_c z)) (H := M) (fun x y => mul_nonneg (mul_nonneg (w0 _) (w0 _)) (nC _ _))
    (fun x y => mul_le_mul (mul_le_mul (wl _) (wl _) (w0 _) (bxS_w_nn a0 _)) (S2_mono hl' bxS_tC_nn bxS_tC_le _ _) (nC _ _) (mul_nonneg (bxS_w_nn a0 _) (bxS_w_nn a0 _))) (fun z => up1 _) fun z => up2 _
  have es : ∀ z z' : F.Site a, sma_cg F Pv a t z z' = S2 (fun _ => F.l) bT (bx_tK n) z z' := fun z z' => by
    have := sma_cg_S2 F Pv a t (fun _ => 0) z z'
    rw [this, show (Matrix.diagonal fun _ : F.Site a => (0 : ℝ)) = 0 from Matrix.diagonal_zero, add_zero]
    simp only [hbT, add_zero]; rfl
  have t1 : ∑ z : Tor n, ∑ z' : Tor n, bxS_w a (bxS_c z) * bxS_w a (bxS_c z') * S2 (fun _ => F.l) bT (bx_tK n) z z' = W := by rw [hW, sq_S2 hl']
  have t2 : ∑ z : Tor n, ∑ z' : Tor n, bxS_wn a R (bxS_c z) * bxS_wn a R (bxS_c z') * S2 (fun _ => F.l) bT (bxS_tC n) z z' = avg (fun _ => F.l) bT (bxS_tC n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) := by rw [sq_S2 hl']
  rw [t1, t2] at tor
  simp only [es]
  have f1 := abs_le.1 d
  have f2 := abs_le.1 tor
  have key' : C - avg (fun _ => F.l) bT (bxS_tC n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) ≤ ε / 4 := by linarith
  have g1 := mul_le_mul_of_nonneg_left key' M2
  have g2 := mul_le_mul_of_nonneg_left (show W - avg (fun _ => F.l) bT (bxS_tC n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) ≤ 3 * ε / 4 by linarith) M2
  refine abs_le.2 ⟨?_, ?_⟩
  · refine le_trans ?_ (sub_le_sub f1.1 f2.2 |>.trans (le_of_eq (sub_sub_sub_cancel_right _ _ _)))
    linarith
  · refine (le_of_eq (sub_sub_sub_cancel_right _ _ _).symm).trans ((sub_le_sub f1.2 f2.1).trans ?_)
    linarith
end RealTime.AdsM.V
