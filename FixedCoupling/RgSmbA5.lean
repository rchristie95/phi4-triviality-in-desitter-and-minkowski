import FixedCoupling.RgSmbA4
/-!
# P4, part 5: the infrared bound for the family, coverings by cubes

`smb_Q F a t r = ∑_{u,v ∈ cube(0,r)} G(u,v)`. `smb_ir0`: at `t = 0` it is `≤ C r⁶/a²`. `smb_cov`: `∬ |f|G|f| ≤ 256 a⁸ (∑p)² Q(r)` if `|f| ≤ ∑_x p_x 1_{cube(x,r)}`, `p ≥ 0`.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

/-- The sum of `G` over the cube of radius `r` at the origin. -/
noncomputable def smb_Q (F : sm_Fam) (a t : ℝ) (r : ℕ) : ℝ := ∑ u ∈ smb_cu (0 : F.Site a) r, ∑ v ∈ smb_cu (0 : F.Site a) r, F.G2 a t u v

/-- The site mass in the form of `phiSpin`. -/
lemma smb_crit (B : sm_Base F) : Critical (phiSpin (F.l / 4) ((8 + F.νc) / 2)) 1 := by
  refine (crit_phi_eq (by have := B.l0; positivity) _ _).2 ?_
  have := (crit_nphi (show 0 < F.l / 4 by have := B.l0; positivity) ((8 + F.νc) / 2) 1).1 B.crit
  exact this

theorem smb_ir0 (B : sm_Base F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ r : ℕ, 1 ≤ r → a * r ≤ 8 → smb_Q F a 0 r ≤ C * r ^ 6 / a ^ 2 := by
  set b := (8 + F.νc) / 2 with hb
  have hν : 2 * b - 8 = F.νc := by rw [hb]; ring
  have hl := B.l0
  have hl4 : 0 < F.l / 4 := by positivity
  have hc := smb_crit B
  rw [← hb] at hc
  obtain ⟨C₂, C20, hX⟩ := crX_Xi
  obtain ⟨C₃, C30, hS⟩ := crX_set
  obtain ⟨C, C0, hC⟩ := bx_G_ir
  have J1 : Jc (GS.nphi (F.l / 4) (2 * b)) = 1 := by have h := (crit_phi_eq hl4 b 1).1 hc; exact_mod_cast h.symm
  have geo := sm_geo B (t1 := fun a => 2 * F.zs a / F.ra a) (by
      filter_upwards [sm_ev B] with a h
      have := h.2.2.1; have := h.2.2.2.2.1
      have : 0 < F.ra a := by linarith
      positivity) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [sm_ev B] with a h
      have := h.2.2.1; have h2 := h.2.2.2.2.1
      have : 0 < F.ra a := by linarith
      unfold sm_Fam.tau; field_simp)
  set T := F.T (fun a => 2 * F.zs a / F.ra a) with hT
  have B0 : 0 ≤ bxS_B F.l b * 40000 := mul_nonneg (bxS_B_nn hl) (by norm_num)
  set q := F.pw
  set D₀ := (257 / 2 : ℝ) ^ 3 * (bxS_B F.l b * 40000) with hD
  have D00 : 0 ≤ D₀ := mul_nonneg (by norm_num) B0
  have ex1 : ∀ᶠ x : ℝ in atTop, D₀ * F.L ^ 4 * x ^ (4 * (q + 3)) * Real.exp (-x) ≤ 1 := by
    filter_upwards [bxS_exp (4 * (q + 3) + 1), eventually_ge_atTop (D₀ * F.L ^ 4), eventually_gt_atTop 0] with x h1 h2 x0
    refine le_trans ?_ h1
    rw [show x ^ (4 * (q + 3) + 1) = x * x ^ (4 * (q + 3)) from pow_succ' _ _]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (Real.exp_pos _).le
  have est : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (a' : ℝ) (n r : ℕ), a' = Real.exp (-bx_LL a) → bx_LL a ^ (q + 3) ≤ a' * n → (r : ℝ) ^ 2 ≤ C₃ / (a' ^ 2 / bx_LL a ^ (2 * q)) * ((2 * q + 3) * bx_LL a) ^ 2 →
      ⌈16 * bx_LL a⌉₊ * (r + 1) ≤ n / 32 := bxS_LL.eventually (smb_steps q C30.le)
  refine ⟨81 * C * 2508 * 4, by positivity, ?_⟩
  refine ((((((smb_at geo.tobx_Geo 1).and B.side).and (sm_ev B)).and (bxS_LL.eventually ex1)).and est).mono ?_)
  rintro a ⟨⟨⟨⟨at', hs⟩, ev⟩, hx1⟩, steps⟩ r r1 har
  have H := at' 0 le_rfl (by have := ev.2.2.2.2.1; show 0 ≤ 1 * F.zs a; linarith)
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
  have l41 : F.l / 4 ≤ 1 := by have := B.l1; linarith
  obtain ⟨su, Xb⟩ := hX hl4 l41 (2 * b) J1 s ⟨s0, s1⟩
  obtain ⟨r', _, hr, S, W, S0, Sr, SW, fx⟩ := hS hl4 l41 (2 * b) J1 s ⟨s0, s1⟩
  have mr := steps a (T.n a) r' ex H.side (hr.trans (by gcongr))
  have D := bxS_dat H S0 Sr SW su fx.le mr
  have St := bxS_set H hl hc (N := T.n a) le_rfl
  have n0 : (0 : ℝ) < T.n a := by exact_mod_cast Nat.pos_of_ne_zero (T.n0 a).out
  have tw := smb_two x0.le (Nat.le_ceil (16 * x))
  have hrn : 32 * r ≤ T.n a := by
    have h1 : (32 : ℝ) * 8 ≤ a * T.n a := by
      have : x ≤ x ^ (q + 3) := le_self_pow₀ x1 (by omega)
      have := H.side; linarith
    have : (32 : ℝ) * r ≤ T.n a := by nlinarith
    exact_mod_cast this
  set ε : ℝ := (257 / 2) ^ 3 / a ^ 3 * bxS_ε F.l b a ⌈16 * x⌉₊ with hε
  have ε0 : 0 ≤ ε := by rw [hε]; unfold bxS_ε; have := bxS_B_nn (b := b) hl; positivity
  have key := smb_ir_one St C0 ε0 (fun x y => hC (a := a) _ hl hc x y) r1 (fun z hz => smb_ε St D har hrn z hz)
  have hP : a * T.n a ≤ F.L * x ^ (q + 3) := by
    have e : a * (T.n a : ℝ) = F.side a := by show a * ((F.L ^ F.N a : ℕ) : ℝ) = _; push_cast; rfl
    rw [e]; exact hs.2
  have small : (T.n a : ℝ) ^ 4 * ε ≤ 1 := by
    rw [← ex] at tw hx1
    have e1 : ε ≤ D₀ * a ^ 7 := by
      rw [hε, hD]; unfold bxS_ε
      calc _ = (257 / 2) ^ 3 * (bxS_B F.l b * 40000) / a ^ 4 * (1 / 2 ^ ⌈16 * x⌉₊) := by field_simp
        _ ≤ (257 / 2) ^ 3 * (bxS_B F.l b * 40000) / a ^ 4 * a ^ 11 := mul_le_mul_of_nonneg_left tw (by positivity)
        _ = _ := by field_simp
    have h4 := pow_le_pow_left₀ (by positivity) hP 4
    calc _ ≤ (T.n a : ℝ) ^ 4 * (D₀ * a ^ 7) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = (a * T.n a) ^ 4 * (D₀ * a ^ 3) := by ring
      _ ≤ (F.L * x ^ (q + 3)) ^ 4 * (D₀ * a) := by
          refine mul_le_mul h4 (mul_le_mul_of_nonneg_left ?_ D00) (by positivity) (by positivity)
          calc a ^ 3 = a ^ 2 * a := by ring
            _ ≤ 1 * a := mul_le_mul_of_nonneg_right (pow_le_one₀ a0.le a1) a0.le
            _ = a := one_mul a
      _ = D₀ * F.L ^ 4 * x ^ (4 * (q + 3)) * a := by ring
      _ ≤ 1 := hx1
  have r0 : (1 : ℝ) ≤ r := by exact_mod_cast r1
  have key2 : ∑ u ∈ smb_cu (0 : Tor (T.n a)) r, ∑ v ∈ smb_cu (0 : Tor (T.n a)) r, S2 (fun _ => F.l) (fun z => T.mass (2 * b - 8) a 0 z + 8) (bx_tK (T.n a)) u v ≤ 81 * C * 2508 * r ^ 6 := by
    refine key.trans ?_
    have : 8 * (T.n a : ℝ) ^ 4 * ε * r ^ 4 ≤ 8 * r ^ 6 := by
      have : (r : ℝ) ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ r0 (by norm_num)
      calc _ = 8 * ((T.n a : ℝ) ^ 4 * ε) * r ^ 4 := by ring
        _ ≤ 8 * 1 * r ^ 6 := by gcongr
        _ = _ := by ring
    calc _ ≤ 81 * C * (2500 * r ^ 6 + 8 * r ^ 6) := by gcongr
      _ = _ := by ring
  have ra1 := ev.2.2.1
  have ra0 : 0 < F.ra a := by linarith
  have e : ∀ u v : F.Site a, F.G2 a 0 u v = (F.ra a * a ^ 2)⁻¹ * S2 (ι := Tor (T.n a)) (fun _ => F.l) (fun z => T.mass (2 * b - 8) a 0 z + 8) (bx_tK (T.n a)) u v := fun u v => by
    unfold sm_Fam.G2 S2
    rw [div_eq_inv_mul, hν]
    congr 1
    have := bx_tor_avg F.l ((F.T 0).mass F.νc a 0) 0 fun φ => φ u * φ v
    rw [show Matrix.diagonal (0 : Tor ((F.T 0).n a) → ℝ) = 0 from Matrix.diagonal_zero, add_zero] at this
    simp only [Pi.zero_apply, add_zero] at this
    exact this
  have e2 : smb_Q F a 0 r = (F.ra a * a ^ 2)⁻¹ * ∑ u ∈ smb_cu (0 : Tor (T.n a)) r, ∑ v ∈ smb_cu (0 : Tor (T.n a)) r, S2 (fun _ => F.l) (fun z => T.mass (2 * b - 8) a 0 z + 8) (bx_tK (T.n a)) u v := by
    unfold smb_Q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => e u v
  rw [e2]
  calc _ ≤ (F.ra a * a ^ 2)⁻¹ * (81 * C * 2508 * r ^ 6) := mul_le_mul_of_nonneg_left key2 (by positivity)
    _ ≤ (1 / 4 * a ^ 2)⁻¹ * (81 * C * 2508 * r ^ 6) := by gcongr
    _ = _ := by field_simp
end Rg
