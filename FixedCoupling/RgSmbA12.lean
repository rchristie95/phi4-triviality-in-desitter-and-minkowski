import FixedCoupling.RgSmbA11
/-!
# P4, part 12: the size of `g`, `Λ`; atypical fields have probability `𝖫^{-n}` if `a²Q(s) ≤ C s⁶` (`smb_typ`)
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal Nat
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}

/-- The sizes at one spacing. -/
structure smb_Sz (F : sm_Fam) (a : ℝ) : Prop where
  a0 : 0 < a
  a1 : a ≤ 1
  l1 : 100 ≤ bx_LL a
  g1 : 8 ≤ F.g a * bx_LL a
  g2 : F.g a * bx_LL a ≤ 9
  G1 : 8 ≤ F.G a * bx_LL a
  G2 : F.G a * bx_LL a ≤ 9
  J1 : a ^ 2 * (F.L : ℝ) ^ (2 * F.J a) ≤ F.g a
  J2 : F.g a ≤ 2 * F.L ^ 2 * (a ^ 2 * (F.L : ℝ) ^ (2 * F.J a))
  s1 : (a * smb_s F a) ^ 2 ≤ F.L ^ 2 * F.g a ^ (1 - sh_k)
  s2 : F.g a ^ (1 - sh_k) ≤ 2 * F.L ^ 2 * (a * smb_s F a) ^ 2
  sd : F.side a ≤ F.L * bx_LL a ^ (F.pw + 3)
  hs : a * smb_s F a ≤ 1

lemma smb_k : 0 < sh_k ∧ sh_k < 1 / 2 := by unfold sh_k sh_e; norm_num

lemma smb_sz (B : sm_Base F) : ∀ᶠ a : ℝ in 𝓝[>] 0, smb_Sz F a := by
  have p1 : 8 < 8 * Real.pi ^ 2 / 9 := by have := Real.pi_gt_three; nlinarith
  have p2 : 8 * Real.pi ^ 2 / 9 < 9 := by have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
  filter_upwards [smb_side B 8, sm_ev B, sm_LL.eventually_ge_atTop 100, B.g.eventually (lt_mem_nhds p1), B.g.eventually (gt_mem_nhds p2), B.G.eventually (lt_mem_nhds p1), B.G.eventually (gt_mem_nhds p2), B.J, B.mm sh_k smb_k.1 smb_k.2, B.side]
    with a ⟨a1, _⟩ ev l g1 g2 G1 G2 J m sd
  have L0 : (0 : ℝ) < F.L := by have := B.L1; exact_mod_cast (by omega : 0 < F.L)
  have l0 : 0 < bx_LL a := by linarith
  have g0 : 0 < F.g a := by by_contra h; nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) l0.le]
  have es : (a * smb_s F a) ^ 2 = a ^ 2 * (F.L : ℝ) ^ (2 * F.J a) * (F.L : ℝ) ^ (2 * F.mm sh_k a) := by
    unfold smb_s sm_Fam.m; push_cast; rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
  have eg : F.g a ^ (1 - sh_k) = F.g a * F.g a ^ (-sh_k) := by rw [show 1 - sh_k = 1 + -sh_k by ring, Real.rpow_add g0, Real.rpow_one]
  have gk : 0 < F.g a ^ (-sh_k) := Real.rpow_pos_of_pos g0 _
  refine ⟨ev.1, a1, l, g1.le, g2.le, G1.le, G2.le, J.2.2.1, J.2.2.2, ?_, ?_, sd.2, ?_⟩
  · rw [es, eg]
    calc _ ≤ F.g a * ((F.L : ℝ) ^ 2 * F.g a ^ (-sh_k)) := mul_le_mul J.2.2.1 m.2.2.2 (by positivity) g0.le
      _ = _ := by ring
  · rw [es, eg]
    calc _ ≤ 2 * F.L ^ 2 * (a ^ 2 * (F.L : ℝ) ^ (2 * F.J a)) * (F.L : ℝ) ^ (2 * F.mm sh_k a) := mul_le_mul J.2.2.2 m.2.2.1 gk.le (by positivity)
      _ = _ := by ring
  · have := m.2.1; unfold smb_s sm_Fam.m; push_cast; exact this

lemma smb_Sz.g0 (Z : smb_Sz F a) : 0 < F.g a := by
  have := Z.g1; have := Z.l1
  by_contra h; nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by linarith : 0 ≤ bx_LL a)]
lemma smb_Sz.g3 (Z : smb_Sz F a) : F.g a ≤ 9 / 100 := by nlinarith [Z.g0, Z.g2, Z.l1]

lemma smb_Sz.logg (Z : smb_Sz F a) : Real.log (bx_LL a) / 2 ≤ Real.log (F.g a)⁻¹ := by
  have l := Z.l1; have g0 := Z.g0; have g2 := Z.g2
  have l0 : 0 < bx_LL a := by linarith
  rw [div_le_iff₀ two_pos, mul_comm, ← Real.log_rpow (by positivity), Real.rpow_two]
  refine Real.log_le_log l0 ?_
  rw [inv_pow, le_inv_comm₀ l0 (by positivity)]
  rw [← one_div, le_div_iff₀ l0]
  nlinarith

/-- `Λ² ≤ 2L²𝖫`. -/
lemma smb_Sz.lam (Z : smb_Sz F a) (B : sm_Base F) : 1 ≤ 2 * F.L ^ 2 * (a * smb_s F a) ^ 2 * bx_LL a := by
  have g0 := Z.g0
  have h : F.g a ≤ F.g a ^ (1 - sh_k) := by
    conv_lhs => rw [← Real.rpow_one (F.g a)]
    exact Real.rpow_le_rpow_of_exponent_ge g0 (by linarith [Z.g3]) (by linarith [smb_k.1])
  have := h.trans Z.s2
  nlinarith [Z.g1, Z.l1, mul_le_mul_of_nonneg_right this (by linarith [Z.l1] : 0 ≤ bx_LL a)]

lemma smb_kd_ev (D : sm_Dict F) : ∃ k' : ℕ, ∀ᶠ a : ℝ in 𝓝[>] 0, smb_Kd F a k' := by
  obtain ⟨C, hC⟩ := D.kd
  refine ⟨⌈|C|⌉₊, ?_⟩
  have Ck : C ≤ ⌈|C|⌉₊ := (le_abs_self C).trans (Nat.le_ceil |C|)
  filter_upwards [hC] with a hC n hn w x
  have es : (F.L : ℝ) ^ (F.J a + F.m a) = smb_s F a := by unfold smb_s; push_cast; rfl
  simp only [es] at hC
  exact ⟨fun u => (hC n (by omega) n (by omega) w w x u).1.trans (by gcongr), (hC n (by omega) n (by omega) w w x x).2.trans (by gcongr)⟩

lemma smb_df (p : ℕ) : ((2 * p - 1)‼ : ℝ) ≤ (2 * p) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e : 2 * (p + 1) - 1 = (2 * p - 1) + 2 ∨ p = 0 := by omega
    rcases e with e | rfl
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · norm_num
      rw [e, Nat.doubleFactorial_add_two, show 2 * p - 1 + 2 = 2 * p + 1 by omega]
      push_cast
      calc _ ≤ (2 * (p + 1) : ℝ) * (2 * p) ^ p := mul_le_mul (by linarith) ih (by positivity) (by positivity)
        _ ≤ (2 * (p + 1) : ℝ) * (2 * (p + 1)) ^ p := by gcongr; linarith
        _ = _ := by ring
    · norm_num

/-- **Atypical fields are rare.** -/
theorem smb_typ (B : sm_Base F) (D : sm_Dict F) {k : ℕ} (hA : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → smb_At F a t k) {C : ℝ} (C0 : 0 ≤ C) (n : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t →
    a ^ 2 * smb_Q F a t (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6 → (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ (bx_LL a ^ n)⁻¹ := by
  obtain ⟨k', hk'⟩ := smb_kd_ev D
  set c := smb_c2 F.q.P k k' C with hc
  have c0 : 0 ≤ c := by rw [hc]; unfold smb_c2; positivity
  set q : ℕ := 4 * F.pw + 14 + n + 1 with hq
  refine ⟨max 1 (8192 * c * Real.exp q), le_max_left _ _, ?_⟩
  set M := max 1 (8192 * c * Real.exp q) with hM
  have M1 : 1 ≤ M := le_max_left _ _
  filter_upwards [hk', hA, smb_sz B, sm_LL.eventually_ge_atTop (64 * smb_nd F.q.P * (F.L : ℝ) ^ 8)] with a Kd A Z big t ht hQ
  have A := A t ht
  have l := Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have a0 := Z.a0
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  set x := Real.log (bx_LL a) with hx
  have x1 : 1 ≤ x := by rw [hx, Real.le_log_iff_exp_le l0]; linarith [Real.exp_one_lt_d9]
  have u2 : M * (x / 2) ≤ sh_u M (F.g a) ^ 2 := by
    unfold sh_u; rw [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith [Z.logg]))]; exact mul_le_mul_of_nonneg_left Z.logg (by linarith)
  have u0 : 0 < sh_u M (F.g a) := Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith [Z.logg]))
  have p1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have px : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have p2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith [(Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le]
  refine (smb_typ1 B A Kd Z.hs hQ u0 p1).trans ?_
  set p := ⌈x⌉₊ with hp
  have h1 : ((2 * p - 1)‼ : ℝ) * (1024 * c / sh_u M (F.g a) ^ 2) ^ p ≤ (bx_LL a ^ q)⁻¹ := by
    calc _ ≤ (2 * p : ℝ) ^ p * (1024 * c / sh_u M (F.g a) ^ 2) ^ p := mul_le_mul_of_nonneg_right (smb_df p) (by positivity)
      _ = (2 * p * (1024 * c / sh_u M (F.g a) ^ 2)) ^ p := (mul_pow _ _ _).symm
      _ ≤ (Real.exp (-q)) ^ p := by
          refine pow_le_pow_left₀ (by positivity) ?_ p
          calc _ ≤ 2 * (2 * x) * (1024 * c / (M * (x / 2))) := by gcongr
            _ = 8192 * c / M := by field_simp; ring
            _ ≤ _ := by
                rw [div_le_iff₀ (by linarith), Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
                exact le_max_right _ _
      _ = Real.exp (-(q * p)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (-(q * x)) := Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
      _ = _ := by rw [Real.exp_neg, Real.exp_natCast_mul, hx, Real.exp_log l0]
  have h2 : ((F.L ^ F.N a : ℕ) : ℝ) ^ 4 / (smb_s F a : ℝ) ^ 4 ≤ 4 * (F.L : ℝ) ^ 8 * bx_LL a ^ (4 * F.pw + 14) := by
    rw [div_le_iff₀ (by positivity)]
    have e : a * ((F.L ^ F.N a : ℕ) : ℝ) ≤ F.L * bx_LL a ^ (F.pw + 3) := by have := Z.sd; unfold sm_Fam.side at this; push_cast; exact this
    have e2 := pow_le_pow_left₀ (by positivity) e 4
    have e3 := pow_le_pow_left₀ zero_le_one (Z.lam B) 2
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < a ^ 4)
    calc _ = (a * ((F.L ^ F.N a : ℕ) : ℝ)) ^ 4 * 1 := by ring
      _ ≤ (F.L * bx_LL a ^ (F.pw + 3)) ^ 4 * (2 * F.L ^ 2 * (a * smb_s F a) ^ 2 * bx_LL a) ^ 2 := mul_le_mul e2 (by linarith) zero_le_one (by positivity)
      _ = _ := by ring
  calc _ = smb_nd F.q.P * (((F.L ^ F.N a : ℕ) : ℝ) ^ 4 / (smb_s F a : ℝ) ^ 4) * 16 * (((2 * p - 1)‼ : ℝ) * (1024 * c / sh_u M (F.g a) ^ 2) ^ p) := by ring
    _ ≤ smb_nd F.q.P * (4 * (F.L : ℝ) ^ 8 * bx_LL a ^ (4 * F.pw + 14)) * 16 * (bx_LL a ^ q)⁻¹ := by gcongr
    _ = (64 * smb_nd F.q.P * (F.L : ℝ) ^ 8) * (bx_LL a ^ (4 * F.pw + 14) * (bx_LL a ^ q)⁻¹) := by ring
    _ ≤ bx_LL a * (bx_LL a ^ (4 * F.pw + 14) * (bx_LL a ^ q)⁻¹) := mul_le_mul_of_nonneg_right big (by positivity)
    _ = _ := by rw [hq]; generalize 4 * F.pw + 14 = A; rw [pow_succ, pow_add]; field_simp
end Rg
