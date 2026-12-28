import FixedCoupling.RgBxS7
import FixedCoupling.RgBxS10
import FixedCoupling.RgShDef
import FixedCoupling.RgCrX4
import FixedCoupling.RgSh14
/-!
# Package B-b, part 11: the comparison of a state with the torus, `bxS_box`, and `sh_BoxProp` for `λ₀ ≤ 4`
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

/-- For small `a` the family has all properties `bxS_At`. -/
theorem bxS_at {T : bx_Fam} {q : ℕ} (G : bx_Geo T q) (Cz : ℝ) : ∀ᶠ a in 𝓝[>] 0, ∀ t, 0 ≤ t → t ≤ Cz * T.zs a → bxS_At T q a t (bx_LL a) := by
  obtain ⟨Cs, hs⟩ := G.side
  obtain ⟨c, C, c0, hz⟩ := G.zs
  obtain ⟨c', C', c0', hw⟩ := G.w
  have small : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a h using h.2
  have thr : ∀ᶠ x : ℝ in atTop, 2 / (c' * c) ≤ x ^ (1 / 3 : ℝ) := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop _
  filter_upwards [hs, hz, G.u, hw, small, self_mem_nhdsWithin, bxS_LL.eventually (bxS_third (|Cz| * |C|)), bxS_LL.eventually (bxS_third (|C'| * |C|)), bxS_LL.eventually thr,
    bxS_LL.eventually (eventually_ge_atTop (2048 ^ 2)), bxS_LL.eventually (bxS_exp 2)] with a h1 h2 h3 h4 a1 a0 k1 k2 k3 k4 k5 t t0 ht
  have a0 : 0 < a := a0
  have x0 : 0 < bx_LL a := by linarith
  have r0 : 0 ≤ bx_LL a ^ (1 / 3 : ℝ) := by positivity
  have z0 : 0 ≤ T.zs a := le_trans (by positivity) h2.1
  have zC : T.zs a ≤ |C| * bx_LL a ^ (1 / 3 : ℝ) := h2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) r0)
  have zz : ∀ D : ℝ, D * T.zs a ≤ |D| * |C| * bx_LL a ^ (1 / 3 : ℝ) := fun D => by
    calc D * T.zs a ≤ |D| * T.zs a := mul_le_mul_of_nonneg_right (le_abs_self D) z0
      _ ≤ |D| * (|C| * bx_LL a ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left zC (abs_nonneg _)
      _ = _ := by ring
  refine ⟨a0, a1, t0, ht.trans ((zz Cz).trans k1), rfl, k4, ?_, h1.1, h3, fun z => (h4 z).1, fun z => ?_, fun z => (h4 z).2.2.1, fun z hz => ?_⟩
  · rw [← bxS_LLe a0] at k5; exact k5
  · refine (h4 z).2.1.trans ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((zz C').trans k2) (by positivity)
  · refine le_trans ?_ ((h4 z).2.2.2 hz)
    rw [← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)] at k3
    calc (2 : ℝ) ≤ c' * (c * bx_LL a ^ (1 / 3 : ℝ)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2.1 c0'.le

section
variable {n : ℕ} [NeZero n]
/-- Averages on the torus, in the notation of `PhiFour.lean`. -/
lemma bxS_tor (g : ℝ) (ν : Tor n → ℝ) (f : (Tor n → ℝ) → ℝ) : ∫ φ, f φ ∂bx_torP g ν = avg (fun _ => g) (fun x => ν x + 8) (bx_tK n) f := by
  have h := bx_tor_avg g ν 0 f
  rw [show Matrix.diagonal (0 : Tor n → ℝ) = 0 from Matrix.diagonal_zero, add_zero] at h
  simpa using h
end

/-- **The comparison** with explicit dependence on the bound `Λ` of the second moment. -/
theorem bxS_box {l b : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) {T : bx_Fam} {q : ℕ} (G : bx_Geo T q) (K : ℕ) (hq : K + 11 ≤ q) (Cz : ℝ) :
    ∀ᶠ a in 𝓝[>] 0, ∀ t σ, 0 ≤ t → t ≤ Cz * T.zs a → bx_IsSt l b a t σ → ∀ Λ, 1 ≤ Λ → 512 * Λ * ((bx_LL a ^ K)⁻¹) ^ 2 ≤ 1 →
      ((bx_latSys a σ).S ≤ Λ ∨ (T.sys l (2 * b - 8) a t).S ≤ Λ) → ∀ (m : ℕ) (h : Fin m → C(S4, ℝ)), (∀ i x, |h i x| ≤ 1) →
      |∫ φ, (∏ i, (bx_latSys a σ).fld (h i) φ) ∂(bx_latSys a σ).P - ∫ φ, (∏ i, (T.sys l (2 * b - 8) a t).fld (h i) φ) ∂(T.sys l (2 * b - 8) a t).P|
        ≤ 20 * ((2 * m).factorial * 8 ^ m) * √(138 * Λ) ^ m * (√(138 * Λ) * (bx_LL a ^ K)⁻¹) := by
  obtain ⟨C₁, a₁, C10, a10, dec⟩ := bxS_dec
  obtain ⟨C₂, C20, hX⟩ := crX_Xi
  obtain ⟨C₃, C30, hS⟩ := crX_set
  obtain ⟨Cs, hs⟩ := G.side
  have hl4' : 0 < l / 4 := by positivity
  have J1 : Jc (GS.nphi (l / 4) (2 * b)) = 1 := by have h := (crit_phi_eq hl4' b 1).1 hb; exact_mod_cast h.symm
  have B0 : 0 ≤ bxS_B l b * 40000 := mul_nonneg (bxS_B_nn hl) (by norm_num)
  have small : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ a₁ := by
    filter_upwards [Ioc_mem_nhdsGT a10] with a h using h.2
  filter_upwards [bxS_at G Cz, hs, small, bxS_LL.eventually (bxS_num q K hq (Cs := max Cs 0) (le_max_right _ _) C10 C20.le B0), bxS_LL.eventually (bxS_steps q C30.le)]
    with a at' hs ha1 num steps t σ t0 ht hσ Λ Λ1 hΛ hSS m h hh
  have H := at' t t0 ht
  set x := bx_LL a with hx
  have a0 := H.a0; have a1 := H.a1
  have x1' := H.x1
  have x0 : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have ex : a = Real.exp (-x) := bxS_LLe a0
  have xq : 1 ≤ x ^ (2 * q) := one_le_pow₀ x1
  -- the mass `s`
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
  -- the numbers
  have n0 : (0 : ℝ) < T.n a := by exact_mod_cast Nat.pos_of_ne_zero (T.n0 a).out
  have tw := bxS_two x0.le (Nat.le_ceil (8 * x))
  have ε0 : 0 ≤ bxS_ε l b a ⌈8 * x⌉₊ := by unfold bxS_ε; have := bxS_B_nn (b := b) hl; positivity
  have ε1 : bxS_ε l b a ⌈8 * x⌉₊ ≤ bxS_B l b * 40000 * a ^ 4 := by
    unfold bxS_ε
    rw [← ex] at tw
    calc _ = bxS_B l b * 40000 / a * (1 / 2 ^ ⌈8 * x⌉₊) := by ring
      _ ≤ bxS_B l b * 40000 / a * a ^ 5 := mul_le_mul_of_nonneg_left tw (by positivity)
      _ = _ := by field_simp
  obtain ⟨n1, n2, n3, n4⟩ := num a (a * T.n a) (max 1 t) (bxS_ε l b a ⌈8 * x⌉₊) (Xi (GS.nphi (l / 4) (2 * b + s)) 1) ex H.side
    (hs.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (le_max_left _ _) (max_le x1 H.tx) (Xb.trans (mul_le_mul_of_nonneg_left ls (by positivity))) ε0 ε1
  rw [mul_div_cancel_left₀ _ a0.ne'] at n3
  have all : ∀ N, T.n a ≤ N → bxS_Set l b a t (T.n a) (zb N) (fun z => T.mass (2 * b - 8) a t z + 8) (bxS_β T q a t) ∧
      bxS_Err l b a t (T.n a) (zb N) (fun z => T.mass (2 * b - 8) a t z + 8) (bxS_β T q a t) (T.n a / 8) (x ^ K)⁻¹ := fun N hN =>
    ⟨bxS_set H hl hb hN, bxS_err C10 (bxS_set H hl hb hN) D (fun γ γ0 y => dec l b a t (zb N) γ hl hb a0 ha1 t0 γ0 y) (by positivity) n1 n2 n3 n4⟩
  -- the sums
  set g : C(S4, ℝ) → Z4 → ℝ := fun h y => bxS_w a y * h (stereo fun i => a * y i) with hg
  have lin' : ∀ (h : C(S4, ℝ)) (φ : Tor (T.n a) → ℝ), bx_tfld a h φ = lin (fun y => g h (bxS_c y)) φ := fun h φ => by rw [sh1_lin]; rfl
  have eT : ∀ {k : ℕ} (h : Fin k → C(S4, ℝ)), ∫ φ, (∏ i, (T.sys l (2 * b - 8) a t).fld (h i) φ) ∂(T.sys l (2 * b - 8) a t).P
      = avg (fun _ => l) (fun z => T.mass (2 * b - 8) a t z + 8) (bx_tK (T.n a)) fun φ => ∏ i, lin (fun y => g (h i) (bxS_c y)) φ := fun h => by
    change ∫ φ, ∏ i, bx_tfld a (h i) φ ∂bx_torP l (T.mass (2 * b - 8) a t) = _
    simp only [lin']
    exact bxS_tor _ _ _
  have ST : (T.sys l (2 * b - 8) a t).S = avg (fun _ => l) (fun z => T.mass (2 * b - 8) a t z + 8) (bx_tK (T.n a)) fun φ => lin (fun y => bxS_w a (bxS_c y)) φ ^ 2 := by
    change ∫ φ, bx_tfld a 1 φ ^ 2 ∂bx_torP l (T.mass (2 * b - 8) a t) = _
    simp only [lin']
    rw [bxS_tor]
    have : (fun y : Tor (T.n a) => g 1 (bxS_c y)) = fun y => bxS_w a (bxS_c y) := by ext y; simp [hg]
    rw [this]
  rw [ST] at hSS
  have key := bxS_inf hl a0 a1 t0 hσ all Λ1 hΛ hSS (g := fun i => g (h i)) fun i y => by
    rw [hg]
    dsimp only
    rw [abs_mul, abs_of_nonneg (bxS_w_nn a0 y)]
    exact mul_le_of_le_one_right (bxS_w_nn a0 y) (hh i _)
  rw [eT]
  have eL : ∫ φ, (∏ i, (bx_latSys a σ).fld (h i) φ) ∂(bx_latSys a σ).P = ∫ φ : Site → ℝ, ∏ i, ∑' y, g (h i) y * φ y ∂(σ : Measure (Site → ℝ)) := by
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    exact Finset.prod_congr rfl fun i _ => bxS_fld a σ (h i) φ
  rw [eL]
  exact key

/-- **`sh_BoxProp`** for `0 < λ₀ ≤ 4` and the critical `b`. -/
theorem bxS_boxProp {l b : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) : sh_BoxProp l b := by
  intro p k m Cz
  set K := p * (m + 1) + k + 1 with hK
  refine ⟨K + 11, fun q hq T G => ?_⟩
  have big : ∀ᶠ x : ℝ in atTop, 20 * ((2 * m).factorial * 8 ^ m) * √138 ^ (m + 1) * 1 ≤ x := eventually_ge_atTop _
  filter_upwards [bxS_box hl hl4 hb G.tobx_Geo K hq Cz, bxS_LL.eventually big, bxS_LL.eventually (eventually_ge_atTop 512)] with a h1 h2 h3 t σ t0 ht hσ hS m' hm h hh
  set x := bx_LL a with hx
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  have L1 : 1 ≤ x ^ p := one_le_pow₀ x1
  have hΛ : 512 * x ^ p * ((x ^ K)⁻¹) ^ 2 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    calc 512 * x ^ p ≤ x ^ (K * 2) := bxS_pw x1 h3 (by rw [hK]; nlinarith)
      _ = _ := by ring
  refine (h1 t σ t0 ht hσ (x ^ p) L1 hΛ hS m' h hh).trans ?_
  have F1 : ((2 * m').factorial : ℝ) ≤ (2 * m).factorial := by exact_mod_cast Nat.factorial_le (by omega)
  have F2 : (8 : ℝ) ^ m' ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have q1 : 1 ≤ √(138 * x ^ p) := Real.one_le_sqrt.2 (by linarith)
  have q2 : √(138 * x ^ p) ≤ √138 * x ^ p := by
    rw [Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc _ = 20 * ((2 * m').factorial * 8 ^ m') * √(138 * x ^ p) ^ (m' + 1) * (x ^ K)⁻¹ := by ring
    _ ≤ 20 * ((2 * m).factorial * 8 ^ m) * (√138 * x ^ p) ^ (m + 1) * (x ^ K)⁻¹ := by
        have : √(138 * x ^ p) ^ (m' + 1) ≤ (√138 * x ^ p) ^ (m + 1) := (pow_le_pow_right₀ q1 (by omega)).trans (pow_le_pow_left₀ (by positivity) q2 _)
        gcongr
    _ = (20 * ((2 * m).factorial * 8 ^ m) * √138 ^ (m + 1) * 1) * x ^ (p * (m + 1)) * (x ^ K)⁻¹ := by ring
    _ ≤ x ^ (p * (m + 1) + 1) * (x ^ K)⁻¹ := mul_le_mul_of_nonneg_right (bxS_pw x1 h2 le_rfl) (by positivity)
    _ = (x ^ k)⁻¹ := by rw [hK]; field_simp; ring
end Rg
