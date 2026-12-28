import FixedCoupling.RgSmaC1
/-!
# P3, part 2: `sma_cir` : `⟨φ_x φ_z⟩ ≤ C / |x-z|²` for the family at `t = 0`, `|x| ≤ n/3`, all `z`; `|x-z|` is the distance of the representatives.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

/-- The numbers. -/
lemma sma_cnum {a n B Ω P : ℝ} {m : ℕ} (a0 : 0 < a) (n0 : 0 < n) (hP : P = a * n) (P1 : 1 ≤ P) (B0 : 0 ≤ B) (hΩ : 2 / (1 + 4 * P ^ 2) ≤ Ω)
    (tw : 1 / (2 : ℝ) ^ m ≤ a ^ 11) (h : 5000000 * B ^ 2 * P ^ 12 * a ≤ 1) :
    8 * n ^ 4 * (B * (40000 / a) / 2 ^ m / (a ^ 3 * Ω ^ 3)) * B ≤ 1 / n ^ 2 := by
  have P0 : 0 < P := by linarith
  have h5 : 2 / (5 * P ^ 2) ≤ Ω := by
    refine le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) hΩ
    nlinarith
  have hh : (2 / (5 * P ^ 2)) ^ 3 ≤ Ω ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
  have Ω0 : 0 < Ω := lt_of_lt_of_le (by positivity) h5
  rw [le_div_iff₀ (by positivity)]
  calc _ = 8 * n ^ 6 * (B ^ 2 * (40000 / a)) * (1 / 2 ^ m) * (1 / (a ^ 3 * Ω ^ 3)) := by field_simp
    _ ≤ 8 * n ^ 6 * (B ^ 2 * (40000 / a)) * a ^ 11 * (1 / (a ^ 3 * (2 / (5 * P ^ 2)) ^ 3)) := by gcongr
    _ = 5000000 * B ^ 2 * P ^ 12 * a := by rw [hP]; field_simp; ring
    _ ≤ 1 := h

theorem sma_cir (B : sm_Base F) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ x z : F.Site a, 3 * nrm (bxS_c x) ≤ F.L ^ F.N a →
    smb_G (n := F.L ^ F.N a) F.l ((F.T 0).mass F.νc a 0) x z ≤ C / (mx (bxS_c x - bxS_c z) : ℝ) ^ 2 := by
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
  have B0 : 0 ≤ bxS_B F.l b := bxS_B_nn hl
  set q := F.pw
  set D₀ := 5000000 * bxS_B F.l b ^ 2 with hD
  have D00 : 0 ≤ D₀ := by positivity
  have ex1 : ∀ᶠ x : ℝ in atTop, D₀ * F.L ^ 12 * x ^ (12 * (q + 3)) * Real.exp (-x) ≤ 1 := by
    filter_upwards [bxS_exp (12 * (q + 3) + 1), eventually_ge_atTop (D₀ * F.L ^ 12), eventually_gt_atTop 0] with x h1 h2 x0
    refine le_trans ?_ h1
    rw [show x ^ (12 * (q + 3) + 1) = x * x ^ (12 * (q + 3)) from pow_succ' _ _]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (Real.exp_pos _).le
  have est : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (a' : ℝ) (n r : ℕ), a' = Real.exp (-bx_LL a) → bx_LL a ^ (q + 3) ≤ a' * n → (r : ℝ) ^ 2 ≤ C₃ / (a' ^ 2 / bx_LL a ^ (2 * q)) * ((2 * q + 3) * bx_LL a) ^ 2 →
      ⌈16 * bx_LL a⌉₊ * (r + 1) ≤ n / 32 := bxS_LL.eventually (smb_steps q C30.le)
  refine ⟨C + 1, by positivity, ?_⟩
  refine ((((((smb_at geo.tobx_Geo 1).and B.side).and (sm_ev B)).and (bxS_LL.eventually ex1)).and est).mono ?_)
  rintro a ⟨⟨⟨⟨at', hs⟩, ev⟩, hx1⟩, steps⟩ y z hy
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
  rw [← ex] at tw hx1
  have w0 : 0 < bxS_w a (bxS_c (n := T.n a) y) := by have := bx_cf_pos a (bxS_c (n := T.n a) y); unfold bxS_w; positivity
  have key := sma_cpt St D (fun x y => hC (a := a) _ hl hc x y) (x := y) hy w0 le_rfl z
  have hP : a * T.n a ≤ F.L * x ^ (q + 3) := by
    have e : a * (T.n a : ℝ) = F.side a := by show a * ((F.L ^ F.N a : ℕ) : ℝ) = _; push_cast; rfl
    rw [e]; exact hs.2
  have P1 : 1 ≤ a * T.n a := (one_le_pow₀ x1).trans H.side
  have cl : ∀ v : Tor (T.n a), nrm (bxS_c v) ≤ T.n a / 2 := fun v => bxS_c_le v
  have low : 2 / (1 + 4 * (a * T.n a) ^ 2) ≤ cf a (bxS_c (n := T.n a) y) := by
    have e : cf a (bxS_c (n := T.n a) y) = 2 / (1 + ∑ i, (a * ((bxS_c (n := T.n a) y i : ℤ) : ℝ)) ^ 2) := rfl
    rw [e]
    have : ∑ i, (a * ((bxS_c (n := T.n a) y i : ℤ) : ℝ)) ^ 2 ≤ ∑ i : Fin 4, (a * T.n a) ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs (a * _)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_mul, abs_of_pos a0]
      refine mul_le_mul_of_nonneg_left ?_ a0.le
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast (le_nrm _ i).trans ((cl y).trans (Nat.div_le_self _ _))
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith
  have small : 5000000 * bxS_B F.l b ^ 2 * (a * T.n a) ^ 12 * a ≤ 1 := by
    have h4 := pow_le_pow_left₀ (by positivity) hP 12
    calc _ ≤ 5000000 * bxS_B F.l b ^ 2 * (F.L * x ^ (q + 3)) ^ 12 * a := by gcongr
      _ = D₀ * F.L ^ 12 * x ^ (12 * (q + 3)) * a := by rw [hD]; ring
      _ ≤ 1 := hx1
  have nu := sma_cnum a0 n0 rfl P1 B0 low tw small
  have m0 : (1 : ℝ) ≤ mx (bxS_c (n := T.n a) y - bxS_c z) := mx1 _
  have mn : (mx (bxS_c (n := T.n a) y - bxS_c z) : ℝ) ≤ T.n a := by
    have h1 := Current.nrm_sub_le (bxS_c (n := T.n a) y) (bxS_c z)
    have h2 := cl y; have h3 := cl z
    have h4 : 1 ≤ T.n a := Nat.pos_of_ne_zero (T.n0 a).out
    have : mx (bxS_c (n := T.n a) y - bxS_c z) ≤ T.n a := max_le h4 (h1.trans ((Nat.add_le_add h2 h3).trans (by omega)))
    exact_mod_cast this
  have eG : smb_G (n := T.n a) F.l (T.mass F.νc a 0) y z = S2 (ι := Tor (T.n a)) (fun _ => F.l) (fun z => T.mass (2 * b - 8) a 0 z + 8) (bx_tK (T.n a)) y z := by
    unfold smb_G S2
    rw [hν]
    have := bx_tor_avg F.l (T.mass F.νc a 0) 0 fun φ => φ y * φ z
    rw [show Matrix.diagonal (0 : Tor (T.n a) → ℝ) = 0 from Matrix.diagonal_zero, add_zero] at this
    simp only [Pi.zero_apply, add_zero] at this
    exact this
  show smb_G (n := T.n a) F.l (T.mass F.νc a 0) y z ≤ _
  rw [eG]
  refine key.trans ?_
  have g1 := mul_le_mul_of_nonneg_left (smb_gr_mx (bxS_c (n := T.n a) y) (bxS_c z)) C0
  have g2 : 1 / (T.n a : ℝ) ^ 2 ≤ 1 / (mx (bxS_c (n := T.n a) y - bxS_c z) : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) mn 2)
  have fin : ∀ M : ℝ, C * (1 / M) + 1 / M = (C + 1) / M := fun M => by ring
  have nu' : 8 * (T.n a : ℝ) ^ 4 * (bxS_ε F.l b a ⌈16 * x⌉₊ / bxS_w a (bxS_c (n := T.n a) y)) * bxS_B F.l b ≤ 1 / (T.n a : ℝ) ^ 2 := nu
  calc _ ≤ C * (1 / (mx (bxS_c (n := T.n a) y - bxS_c z) : ℝ) ^ 2) + 1 / (mx (bxS_c (n := T.n a) y - bxS_c z) : ℝ) ^ 2 := add_le_add g1 (nu'.trans g2)
    _ = _ := fin _
end Rg
