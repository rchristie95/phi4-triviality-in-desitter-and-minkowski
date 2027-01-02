import RealTime.SoftVg
import RealTime.MassQF
/-!
# A cube of the lattice against the torus, with a potential

The two-point function of every cube `zb N` of `ℤ⁴` (free boundary) with the potential `-t a² Ω² v ≥ 0` is at most the one of the torus, up to `o(1)`, when smeared with bounded nonnegative functions.
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Soft.V
open Rg RealTime.Mass DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

/-- The potential on `ℤ⁴`. -/
noncomputable def γV (Pv : Prof) (a t : ℝ) (y : Z4) : ℝ := -(t * a ^ 2 * (cf a y ^ 2 * Pv.f (stereo fun i => a * y i)))

lemma γV_nn (Pv : Prof) {a t : ℝ} (t0 : t ≤ 0) (y : Z4) : 0 ≤ γV Pv a t y := by
  have h : 0 ≤ cf a y ^ 2 * Pv.f (stereo fun i => a * y i) := mul_nonneg (sq_nonneg _) (Pv.nn _)
  have : 0 ≤ -t := by linarith
  have : 0 ≤ -t * a ^ 2 * (cf a y ^ 2 * Pv.f (stereo fun i => a * y i)) := by positivity
  unfold γV; linarith

/-- Termwise domination, two functions. -/
lemma dom2 {ι : Type} (s : Finset ι) {A B : ι → ι → ℝ} {u u' : ι → ℝ} {H : ℝ} (h0 : ∀ x y, 0 ≤ A x y) (h : ∀ x y, A x y ≤ B x y) (hu : ∀ x, |u x| ≤ H) (hu' : ∀ x, |u' x| ≤ H) :
    |∑ x ∈ s, ∑ y ∈ s, u x * u' y * B x y - ∑ x ∈ s, ∑ y ∈ s, u x * u' y * A x y| ≤ H ^ 2 * (∑ x ∈ s, ∑ y ∈ s, B x y - ∑ x ∈ s, ∑ y ∈ s, A x y) := by
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hu x)
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (h x y))]
  have := mul_le_mul (hu x) (hu' y) (abs_nonneg _) H0
  exact mul_le_mul_of_nonneg_right (this.trans (le_of_eq (by ring))) (sub_nonneg.2 (h x y))

/-- The two-point function of the cube `zb N` with the potential, as a function on `ℤ⁴`. -/
noncomputable def boxS (l b : ℝ) (Pv : Prof) (a t : ℝ) (N : ℕ) (x y : Z4) : ℝ := by
  classical
  exact if h : x ∈ zb N ∧ y ∈ zb N then S2 (ι := zb N) (fun _ => l) (fun x : zb N => 2 * b + γV Pv a t x) (bxS_nK (zb N)) ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

set_option maxHeartbeats 1000000 in
/-- **The cube from above by the torus.** -/
theorem box_torus {F : sm_Fam} (B : sm_Base F) (Pv : Prof) {b : ℝ} (hb : Critical (phiSpin (F.l / 4) b) 1) (eν : F.νc = 2 * b - 8) (hq : 12 ≤ F.pw) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ a in 𝓝[>] 0, ∀ t ≤ 0, ∀ N, F.L ^ F.N a ≤ N → ∀ (u u' : Z4 → ℝ) (H : ℝ), (∀ x, 0 ≤ u x ∧ u x ≤ H) → (∀ x, 0 ≤ u' x ∧ u' x ≤ H) →
      ∑ x ∈ zb N, ∑ y ∈ zb N, u x * u' y * (bxS_w a x * bxS_w a y * boxS F.l b Pv a t N x y)
        ≤ ∑ z : F.Site a, ∑ z' : F.Site a, u (bxS_c z) * u' (bxS_c z') * (bxS_w a (bxS_c z) * bxS_w a (bxS_c z') * sma_cg F Pv a t z z') + ε * H ^ 2 := by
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
  filter_upwards [box_err0 hl hl4 hb G 1 hq, bxS_LL.eventually_ge_atTop (256 * Λ), hS, small.eventually (ge_mem_nhds e0)] with a ⟨H, E⟩ big hS hε t t0 N hN u u' M hu1 hu2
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
    have e3 : γV Pv a t (bxS_c z) = -(t * a ^ 2 * (F.Om a z ^ 2 * Pv.f (stereo (bx_torY a z)))) := rfl
    have e4 : bT z = F.νc - t * a ^ 2 * (F.Om a z ^ 2 * Pv.f (stereo (bx_torY a z))) + a ^ 2 * F.w a z + 8 := rfl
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
  have up1 : ∀ x, |u x| ≤ M := fun x => by rw [abs_of_nonneg (hu1 x).1]; exact (hu1 x).2
  have up2 : ∀ x, |u' x| ≤ M := fun x => by rw [abs_of_nonneg (hu2 x).1]; exact (hu2 x).2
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
  have d2 := (abs_le.1 d).2
  have d3 : M ^ 2 * (avg (fun _ => F.l) (fun x : zb N => 2 * b + γV Pv a t x) (bxS_nK (zb N)) (fun φ => lin (fun x : zb N => bxS_w a x) φ ^ 2) - avg (fun _ => F.l) bT (bxS_tC n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2)) ≤ M ^ 2 * ε :=
    mul_le_mul_of_nonneg_left (by linarith) M2
  have d4 : ∑ z : Tor n, ∑ z' : Tor n, u (bxS_c z) * u' (bxS_c z') * (bxS_wn a R (bxS_c z) * bxS_wn a R (bxS_c z') * S2 (fun _ => F.l) bT (bxS_tC n) z z')
      ≤ ∑ z : F.Site a, ∑ z' : F.Site a, u (bxS_c z) * u' (bxS_c z') * (bxS_w a (bxS_c z) * bxS_w a (bxS_c z') * sma_cg F Pv a t z z') := by
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hu1 _).1 (hu2 _).1)
    refine mul_le_mul (mul_le_mul (wl _) (wl _) (w0 _) (bxS_w_nn a0 _)) ?_ (nC _ _) (mul_nonneg (bxS_w_nn a0 _) (bxS_w_nn a0 _))
    refine (S2_mono hl' bxS_tC_nn bxS_tC_le _ _).trans (le_of_eq ?_)
    have := sma_cg_S2 F Pv a t (fun _ => 0) z z'
    rw [this, show (Matrix.diagonal fun _ : F.Site a => (0 : ℝ)) = 0 from Matrix.diagonal_zero, add_zero]
    simp only [hbT, add_zero]; rfl
  linarith
end RealTime.Soft.V
