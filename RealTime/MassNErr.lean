import RealTime.MassNTor
/-!
# Masses above the conformal one, part T2: the errors of the torus at `t = 0`, and the lower bound for the lattice

`box_err0`: the errors of `RgBxS` at `t = 0`.  `lat_low`: for `t ≤ 0` the second moment on `ℤ⁴` is at least the one on the torus, up to small errors.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Mass
open Rg DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

/-- `⟨(h + h', φ)²⟩ ≤ (1 + η)⟨(h, φ)²⟩ + (1 + 1/η)⟨(h', φ)²⟩`, multiplied by `η`. -/
lemma sq_split {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (K : Matrix ι ι ℝ) (h h' : ι → ℝ) (η : ℝ) :
    η * avg lam b K (fun φ => lin (fun x => h x + h' x) φ ^ 2) ≤ η * (1 + η) * avg lam b K (fun φ => lin h φ ^ 2) + (1 + η) * avg lam b K fun φ => lin h' φ ^ 2 := by
  have t : ∀ h : ι → ℝ, Tame fun φ : ι → ℝ => lin h φ ^ 2 := fun h => tame_npow hl (tame_ln h) 2
  have q : 0 ≤ avg lam b K fun φ => lin (fun x => η * h x - h' x) φ ^ 2 := avg_nonneg' hl _ fun _ => sq_nonneg _
  have e : (fun φ : ι → ℝ => η * lin (fun x => h x + h' x) φ ^ 2 + lin (fun x => η * h x - h' x) φ ^ 2) = fun φ => (η * (1 + η)) * lin h φ ^ 2 + (1 + η) * lin h' φ ^ 2 := by
    ext φ
    have a1 : lin (fun x => h x + h' x) φ = lin h φ + lin h' φ := by unfold lin; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have a2 : lin (fun x => η * h x - h' x) φ = η * lin h φ - lin h' φ := by unfold lin; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [a1, a2]; ring
  have k := avg_add' (b := b) hl K ((Tame.const η).mul (t fun x => h x + h' x)) (t fun x => η * h x - h' x)
  rw [e, avg_add' hl K ((Tame.const _).mul (t h)) ((Tame.const _).mul (t h')), avg_smul', avg_smul', avg_smul'] at k
  linarith

/-- **The errors at `t = 0`** (as in `bxS_box`). -/
theorem box_err0 {l b : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) {T : bx_Fam} {q : ℕ} (G : bx_Geo T q) (K : ℕ) (hq : K + 11 ≤ q) :
    ∀ᶠ a in 𝓝[>] 0, bxS_At T q a 0 (bx_LL a) ∧ ∀ N, T.n a ≤ N →
      bxS_Err l b a 0 (T.n a) (zb N) (fun z => T.mass (2 * b - 8) a 0 z + 8) (bxS_β T q a 0) (T.n a / 8) (bx_LL a ^ K)⁻¹ := by
  obtain ⟨C₁, a₁, C10, a10, dec⟩ := bxS_dec
  obtain ⟨C₂, C20, hX⟩ := crX_Xi
  obtain ⟨C₃, C30, hS⟩ := crX_set
  obtain ⟨Cs, hs⟩ := G.side
  have hl4' : 0 < l / 4 := by positivity
  have J1 : Jc (GS.nphi (l / 4) (2 * b)) = 1 := by have h := (crit_phi_eq hl4' b 1).1 hb; exact_mod_cast h.symm
  have B0 : 0 ≤ bxS_B l b * 40000 := mul_nonneg (bxS_B_nn hl) (by norm_num)
  have small : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ a₁ := by
    filter_upwards [Ioc_mem_nhdsGT a10] with a h using h.2
  filter_upwards [bxS_at G 0, hs, small, bxS_LL.eventually (bxS_num q K hq (Cs := max Cs 0) (le_max_right _ _) C10 C20.le B0), bxS_LL.eventually (bxS_steps q C30.le)]
    with a at' hs ha1 num steps
  have H := at' 0 le_rfl (by rw [zero_mul])
  refine ⟨H, ?_⟩
  set x := bx_LL a with hx
  have a0 := H.a0; have a1 := H.a1
  have x1' := H.x1
  have x0 : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have ex : a = Real.exp (-x) := bxS_LLe a0
  have xq : 1 ≤ x ^ (2 * q) := one_le_pow₀ x1
  set s := a ^ 2 / x ^ (2 * q) with hs'
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 := by
    rw [hs', div_le_one (by positivity)]
    exact (pow_le_one₀ a0.le a1).trans xq
  have ls : 1 + |Real.log s| ≤ (2 * q + 3) * x := by
    have e : Real.log s = -(2 * x + 2 * q * Real.log x) := by
      rw [hs', Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, ex, Real.log_exp]; push_cast; ring
    have l0 := Real.log_nonneg x1
    have l1 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos x0).trans (by linarith)
    have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left l1 q0]
  obtain ⟨su, Xb⟩ := hX hl4' (by linarith) (2 * b) J1 s ⟨s0, s1⟩
  obtain ⟨r, _, hr, S, W, S0, Sr, SW, fx⟩ := hS hl4' (by linarith) (2 * b) J1 s ⟨s0, s1⟩
  have mr := steps a (T.n a) r ex H.side (hr.trans (by gcongr))
  have D := bxS_dat H S0 Sr SW su fx.le mr
  have n0 : (0 : ℝ) < T.n a := by exact_mod_cast Nat.pos_of_ne_zero (T.n0 a).out
  have tw := bxS_two x0.le (Nat.le_ceil (8 * x))
  have ε0 : 0 ≤ bxS_ε l b a ⌈8 * x⌉₊ := by unfold bxS_ε; have := bxS_B_nn (b := b) hl; positivity
  have ε1 : bxS_ε l b a ⌈8 * x⌉₊ ≤ bxS_B l b * 40000 * a ^ 4 := by
    unfold bxS_ε
    rw [← ex] at tw
    calc _ = bxS_B l b * 40000 / a * (1 / 2 ^ ⌈8 * x⌉₊) := by ring
      _ ≤ bxS_B l b * 40000 / a * a ^ 5 := mul_le_mul_of_nonneg_left tw (by positivity)
      _ = _ := by field_simp
  obtain ⟨n1, n2, n3, n4⟩ := num a (a * T.n a) (max 1 0) (bxS_ε l b a ⌈8 * x⌉₊) (Xi (GS.nphi (l / 4) (2 * b + s)) 1) ex H.side
    (hs.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (le_max_left _ _) (max_le x1 H.tx) (Xb.trans (mul_le_mul_of_nonneg_left ls (by positivity))) ε0 ε1
  rw [mul_div_cancel_left₀ _ a0.ne'] at n3
  exact fun N hN => bxS_err C10 (bxS_set H hl hb hN) D (fun γ γ0 y => dec l b a 0 (zb N) γ hl hb a0 ha1 le_rfl γ0 y) (by positivity) n1 n2 n3 n4

/-- **The lattice from below**: for `t ≤ 0` the second moment of the field near the origin in every state on `ℤ⁴` is at least the one on the torus, up to small errors. -/
theorem lat_low {l b : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) {T : bx_Fam} {q : ℕ} (G : bx_Geo T q) (hu : ∀ a z, T.u a z = 1) (K : ℕ) (hq : K + 11 ≤ q) :
    ∀ᶠ a in 𝓝[>] 0, 0 < bx_LL a ∧ ∀ t σ, t ≤ 0 → bx_IsSt l b a t σ → let η := (bx_LL a ^ K)⁻¹; let S := (T.sys l (2 * b - 8) a t).S
      S ≤ (1 + η) * (c2s a σ (T.n a / 8) + η ^ 2 * (1 + S) ^ 2) + (1 + η) * η := by
  classical
  filter_upwards [box_err0 hl hl4 hb G K hq] with a ⟨H, E⟩
  have a0 := H.a0
  have x0 : 0 < bx_LL a := by linarith [H.x1]
  refine ⟨x0, fun t σ t0 hσ => ?_⟩
  dsimp only
  set η := (bx_LL a ^ K)⁻¹ with hη
  have η0 : 0 < η := by positivity
  set n := T.n a with hn
  set R := n / 8 with hR
  set bT0 : Tor n → ℝ := fun z => T.mass (2 * b - 8) a 0 z + 8 with hbT0
  set bT : Tor n → ℝ := fun z => T.mass (2 * b - 8) a t z + 8 with hbT
  have hl' : ∀ _ : Tor n, 0 < l := fun _ => hl
  have E0 := E n le_rfl
  have nn : ∀ y, 0 ≤ -(t * a ^ 2 * cf a y ^ 2) := fun y => by
    have : 0 ≤ (-t) * a ^ 2 * cf a y ^ 2 := by have : 0 ≤ -t := by linarith
                                               positivity
    linarith
  set β' : Z4 → ℝ := fun y => (if ∃ z : Tor n, bxS_c z = y then a ^ 2 * T.w a (pr n y) else 0) - t * a ^ 2 * cf a y ^ 2 with hβ
  have wn : ∀ y, 0 ≤ if ∃ z : Tor n, bxS_c z = y then a ^ 2 * T.w a (pr n y) else 0 := fun y => by
    split_ifs
    · exact mul_nonneg (sq_nonneg a) (H.w0 _)
    · exact le_rfl
  have bb : ∀ z, bT0 z ≤ bT z := fun z => by
    have := nn (bxS_c z)
    simp only [hbT0, hbT, bx_Fam.mass, hu, bxS_conf]
    linarith
  have HS : ∀ N, n ≤ N → bxS_Set l b a 0 n (zb N) bT β' := fun N hN =>
    ⟨hl, hb, a0, H.a1, le_rfl, fun z => mem_zb.2 (by have := bxS_c_le z; omega), fun y => by have := nn y; have := wn y; simp only [hβ]; linarith, fun z => by
      have e : (if ∃ z' : Tor n, bxS_c z' = bxS_c z then a ^ 2 * T.w a (pr n (bxS_c z)) else 0) = a ^ 2 * T.w a z := by rw [ite_eq_left ⟨z, rfl⟩, bxS_pr_c]
      simp only [hβ, hbT, bx_Fam.mass, hu, bxS_conf, e]; ring⟩
  have key := torN_state hl t0 hσ HS bb E0.Rn E0.T fun y => by have := wn y; simp only [hβ]; linarith
  set X := avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) with hX
  have X0 : 0 ≤ X := avg_nonneg' hl' _ fun _ => sq_nonneg _
  have far : avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wf a R (bxS_c x)) φ ^ 2) ≤ η ^ 2 :=
    (sq_anti hl' bx_tK_nn bb fun x => bxS_wf_nn a0 R _).trans E0.F
  have ST : (T.sys l (2 * b - 8) a t).S = avg (fun _ => l) bT (bx_tK n) fun φ => lin (fun y => bxS_w a (bxS_c y)) φ ^ 2 := by
    change ∫ φ, bx_tfld a 1 φ ^ 2 ∂bx_torP l (T.mass (2 * b - 8) a t) = _
    rw [bxS_tor]
    have e : ∀ φ : Tor n → ℝ, bx_tfld a 1 φ = lin (fun y => bxS_w a (bxS_c y)) φ := fun φ => by
      rw [sh1_lin]
      have : (fun y : Tor n => bxS_w a (bxS_c y)) = fun y : Tor n => bxS_w a (bxS_c y) * (1 : C(S4, ℝ)) (stereo fun i => a * bxS_c y i) := by ext y; simp
      rw [this]; rfl
    exact congrArg (avg (fun _ => l) bT (bx_tK n)) (funext fun φ => by rw [e])
  rw [ST]
  set S := avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun y : Tor n => bxS_w a (bxS_c y)) φ ^ 2) with hS
  have XS : X ≤ S := bxS_sq_mono hl' bx_tK_nn (fun x => bxS_wn_nn a0 R _) fun x => bxS_wn_le a0 R _
  have sp := sq_split (b := bT) hl' (bx_tK n) (fun x : Tor n => bxS_wn a R (bxS_c x)) (fun x : Tor n => bxS_wf a R (bxS_c x)) η
  simp only [bxS_wnf] at sp
  rw [← hS, ← hX] at sp
  have sp2 : S ≤ (1 + η) * X + (1 + η) * η := by
    have : η * S ≤ η * ((1 + η) * X + (1 + η) * η) := by nlinarith [mul_le_mul_of_nonneg_left far (show 0 ≤ 1 + η by linarith)]
    exact le_of_mul_le_mul_left this η0
  have : η ^ 2 * (1 + X) ^ 2 ≤ η ^ 2 * (1 + S) ^ 2 := by gcongr
  have : X ≤ c2s a σ R + η ^ 2 * (1 + S) ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + η by linarith)
  linarith
end RealTime.Mass
