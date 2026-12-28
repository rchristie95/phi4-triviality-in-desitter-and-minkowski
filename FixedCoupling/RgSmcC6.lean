import FixedCoupling.RgSmcC5
import FixedCoupling.RgSmbB22
/-!
# Prop. A, part C6: all sizes at one `(a, t)`, in powers of `y = 𝖫^{1/200}`: the structure `smc_Y`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The sizes; `Pl` is the power of the logarithm that is absorbed in one factor `y`. -/
structure smc_Y (F : sm_Fam) (K0 : ℝ) (k Pl : ℕ) (a t : ℝ) : Prop where
  B : sm_Base F
  A : smb_At F a t k
  Z : smb_Sz F a
  ok : sma_Ok F a
  hD : (F.DD a).PosSemidef
  N : smb_New F a t
  tr : ∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y
  sC : (F.C1 a).IsSymm
  K1 : 1 ≤ K0
  kd : ∀ n ≤ F.q.P + 6, ∀ n' ≤ F.q.P + 6, ∀ (w : Fin n → Fin 4 × Bool) (w' : Fin n' → Fin 4 × Bool) (x y : F.Site a),
      |norm_diffs w (fun z => F.kk a z y) x| ≤ K0 / (smb_s F a : ℝ) ^ (4 + n) ∧ |norm_diffs w (fun z => norm_diffs w' (F.DD a z) y) x| ≤ K0 / (smb_s F a : ℝ) ^ (2 + n + n')
  qs : a ^ 2 * smb_Q F a t (smb_s F a) ≤ K0 * (smb_s F a : ℝ) ^ 6
  al : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ K0 / (smb_s F a : ℝ) ^ 2
  hX : F.GGk a t (smb_hX F a) (smb_hX F a) ≤ K0 * (1 + F.S a t)
  S0 : 0 ≤ F.S a t
  S1 : 1 + F.S a t ≤ K0 * smb_y a ^ 100
  c1 : |F.C1 a 0 0| ≤ K0 / (smb_s F a : ℝ) ^ 2
  W : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K0 * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0
  li : (a * smb_s F a : ℝ)⁻¹ ≤ K0 * smb_y a ^ 51
  ls : a * smb_s F a ≤ K0 / smb_y a ^ 51
  hr : 4 * (a * ((k + F.q.P + 6) * smb_s F a)) ≤ 1
  hr' : 200 * (a * smb_s F a) ≤ 1
  a4 : a ≤ 1 / 4
  LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a
  gS : F.g a * smb_s F a ≤ (F.L : ℝ) ^ F.J a
  T0 : 0 ≤ smb_T F a t (4 * √(bx_LL a))
  T : smb_T F a t (4 * √(bx_LL a)) ≤ K0 * smb_y a ^ 168
  sd : bx_LL a ^ (F.pw + 3) ≤ F.side a
  pom : ∀ x, F.p a * F.om a x = F.Ct * a ^ 2 * F.th a x
  tau : 0 ≤ 2 * F.tau a t ∧ 2 * F.tau a t ≤ 3
  tl : ∀ y : F.Site a, F.nr a y ≤ bx_LL a → |F.p a * F.tl a t y + a ^ 2 * (2 * F.tau a t * F.Om a y ^ 2)| ≤ a ^ 2 * (K0 * (bx_LL a ^ 3 / F.side a ^ 2))
  z1 : 1 ≤ F.zs a
  z2 : F.zs a ≤ K0 * smb_y a ^ 67
  pl : ∀ n ≤ Pl, sm_pl a n ≤ smb_y a
  yb : K0 ≤ smb_y a

theorem smc_Y_ev (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (Hd : sm_dec F K) : ∃ (K0 : ℝ) (k : ℕ), 1 ≤ K0 ∧ ∀ Pl : ℕ, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → smc_Y F K0 k Pl a t := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨C1, h1⟩ := D.kd
  obtain ⟨C2, C20, h2⟩ := smb_Qs B D HD
  obtain ⟨c, c1, hal⟩ := smb_al B D HD
  obtain ⟨C3, h3⟩ := D.c1
  obtain ⟨C4, C40, h4⟩ := smc_Wk B D
  obtain ⟨Cd, n, hd⟩ := Hd
  obtain ⟨cz, Cz, cz0, hz⟩ := B.zs
  obtain ⟨C5, C50, h5⟩ := smc_tl2 B
  set Cβ : ℝ := 4 * smb_c10 k ^ 2 + 8 * (40000 * (81 * k ^ 5)) with hCβ
  have Cβ0 : 0 ≤ Cβ := by positivity
  set CT : ℝ := 2049 * smb_c10 k ^ 2 * (2 ^ 31 * |Cd| * 3) + 2 * (40000 * (81 * k ^ 5)) with hCT
  have CT0 : 0 ≤ CT := by positivity
  set K0 : ℝ := 1 + |C1| + C2 + c + |C3| + C4 + C5 + Cβ + (1 + |K|) + 2 * F.L ^ 2 + 9 * F.L + CT * (1 + |Cz| * |K|) + |Cz| with hK0
  have q2 : (0 : ℝ) ≤ 2 * F.L ^ 2 := by positivity
  have q3 : (0 : ℝ) ≤ 9 * F.L := by positivity
  have q4 : 0 ≤ CT * (1 + |Cz| * |K|) := by positivity
  have := abs_nonneg C1; have := abs_nonneg C3; have := abs_nonneg K; have := abs_nonneg Cz
  have kk : 1 ≤ K0 ∧ |C1| ≤ K0 ∧ C2 ≤ K0 ∧ c ≤ K0 ∧ |C3| ≤ K0 ∧ C4 ≤ K0 ∧ C5 ≤ K0 ∧ Cβ ≤ K0 ∧ 1 + |K| ≤ K0 ∧ 2 * (F.L : ℝ) ^ 2 ≤ K0 ∧ 9 * (F.L : ℝ) ≤ K0 ∧ CT * (1 + |Cz| * |K|) ≤ K0 ∧ |Cz| ≤ K0 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  clear_value K0
  obtain ⟨k01, k02, k03, k04, k05, k06, k07, k08, k09, k10, k11, k12, k13⟩ := kk
  refine ⟨K0, k, k01, fun Pl => ?_⟩
  have pls : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ n ≤ Pl, sm_pl a n ≤ smb_y a := by
    have := (eventually_all_finset (l := 𝓝[>] (0 : ℝ)) (p := fun n a => sm_pl a n ≤ smb_y a) (range (Pl + 1))).2 fun n _ => smb_pl_ev n
    filter_upwards [this] with a h n hn using h n (mem_range.2 (by omega))
  filter_upwards [hA, h1, h2, hal, h3, h4, hd, hz, h5, D.pd, sm_newk B D, smb_sz B, B.side, sma_ok B, smb_gS B, smb_pom B, pls, smb_pl_ev (n + 1), smb_y_top.eventually_ge_atTop (K0 * (4 * (k + F.q.P + 6) + 200) + 4), smb_Rb_ev one_pos, B.J, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num), sm_LL.eventually_ge_atTop (cz⁻¹ ^ 3)]
    with a hA h1 h2 hal h3 h4 hd hz h5 hD New Z sd ok gS pom pls pn yb R1 hJ ha hcz t ht
  have A := hA t ht.1
  have kn : (0 : ℝ) ≤ k + F.q.P + 6 := by positivity
  have K00 : 0 ≤ K0 := by linarith
  have yb1 : K0 * 200 ≤ smb_y a := by linarith [mul_nonneg K00 kn]
  have yb2 : K0 * (4 * (k + F.q.P + 6)) ≤ smb_y a := by linarith
  have yb3 : K0 ≤ smb_y a := by linarith
  have a0 := Z.a0; have l1 := Z.l1; have g0 := Z.g0
  have l0 : 0 < bx_LL a := by linarith
  have y1 := smb_y1 l1
  have y0 : 0 < smb_y a := by linarith
  have S0 := smb_S_nn B A
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have es : (F.L : ℝ) ^ (F.J a + F.m a) = smb_s F a := by unfold smb_s; push_cast; rfl
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  simp only [es] at h1 h3
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs B Z
  have ls : a * smb_s F a ≤ K0 / smb_y a ^ 51 := by
    have e1 : F.g a ^ (1 - sh_k) ≤ (3 / smb_y a ^ 51) ^ 2 := by
      calc _ ≤ (9 / smb_y a ^ 200) ^ (1 - sh_k) := Real.rpow_le_rpow g0.le i4 (by linarith [smb_k.2])
        _ = 9 ^ (1 - sh_k) * (1 / smb_y a ^ 200) ^ (1 - sh_k) := by rw [← Real.mul_rpow (by norm_num) (by positivity), mul_one_div]
        _ ≤ 9 ^ (1 : ℝ) * (1 / smb_y a ^ 102) := by
            refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [smb_k.1])) ?_ (Real.rpow_nonneg (by positivity) _) (by positivity)
            · rw [smb_y200 l1, smb_y_pow l1, one_div, one_div, Real.inv_rpow l0.le]
              refine le_of_eq ?_; congr 2; unfold sh_k sh_e; norm_num
        _ = _ := by rw [Real.rpow_one]; ring
    have e2 : (a * smb_s F a) ^ 2 ≤ (F.L * (3 / smb_y a ^ 51)) ^ 2 := by
      rw [mul_pow (F.L : ℝ)]; exact Z.s1.trans (mul_le_mul_of_nonneg_left e1 (by positivity))
    have e3 := (abs_le_of_sq_le_sq' e2 (by positivity)).2
    calc _ ≤ F.L * (3 / smb_y a ^ 51) := e3
      _ = 3 * F.L / smb_y a ^ 51 := by ring
      _ ≤ _ := by gcongr; linarith
  have ls1 : a * smb_s F a * smb_y a ≤ K0 := by
    calc _ ≤ K0 / smb_y a ^ 51 * smb_y a := by gcongr
      _ = K0 / smb_y a ^ 50 := by field_simp
      _ ≤ K0 := div_le_self (by linarith) (one_le_pow₀ y1)
  have small : ∀ q : ℝ, 0 ≤ q → K0 * q ≤ smb_y a → q * (a * smb_s F a) ≤ 1 := fun q q0 h => by
    have := mul_le_mul_of_nonneg_left ls1 q0
    have h3 : q * (a * smb_s F a) * smb_y a ≤ 1 * smb_y a := by linarith
    exact le_of_mul_le_mul_right h3 y0
  have hr : 4 * (a * ((k + F.q.P + 6) * smb_s F a)) ≤ 1 := by
    refine le_trans (le_of_eq (by ring)) (small (4 * (k + F.q.P + 6)) (by positivity) yb2)
  have kr : 4 * (a * (k * smb_s F a)) ≤ 1 := by
    refine le_trans ?_ hr
    have : 0 ≤ (F.q.P : ℝ) := Nat.cast_nonneg _
    gcongr; linarith
  have z0 : 0 ≤ F.zs a := le_trans (by positivity) hz.1
  have Sy : F.S a t ≤ |K| * smb_y a ^ 100 := by rw [smb_y100 l1]; exact ht.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  have y100 : 1 ≤ smb_y a ^ 100 := one_le_pow₀ y1
  obtain ⟨Tt0, Tt1⟩ := smb_TT B A Z kr sd.1 (abs_nonneg Cd) z0 fun x f h h' => (hd t ht x f h h').trans (by
    have : 0 ≤ sm_pl a n := pow_nonneg (Real.log_nonneg (by linarith)) _
    have h2 : 0 ≤ min (1 + F.S a t) ((1 + F.zs a * F.S a t) / (1 + F.nr a x ^ 2)) := le_min (by linarith) (by positivity)
    gcongr; exact le_abs_self Cd)
  have z1 : F.zs a ≤ |Cz| * smb_y a ^ 67 := by
    refine hz.2.trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
    rw [smb_y_pow l1]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  obtain ⟨τ1, τ2⟩ := h5 t ht.1
  exact {
    B := B, A := A, Z := Z, ok := ok, hD := hD.2, N := New t ht.1, tr := h3.1, sC := h3.2.1, K1 := k01
    kd := fun n hn n' hn' w w' x y => by
      have h := h1 n (by omega) n' (by omega) w w' x y
      exact ⟨h.1.trans (by gcongr; exact (le_abs_self _).trans k02), h.2.trans (by gcongr; exact (le_abs_self _).trans k02)⟩
    qs := (h2 t ht).trans (by gcongr)
    al := fun x => (hal t ht x).trans (by gcongr)
    hX := (smb_hX_GG B A (by linarith) Z.hs).trans (mul_le_mul_of_nonneg_right k08 (by linarith))
    S0 := S0
    S1 := by
      calc _ ≤ 1 * smb_y a ^ 100 + |K| * smb_y a ^ 100 := by linarith
        _ = (1 + |K|) * smb_y a ^ 100 := by ring
        _ ≤ _ := by gcongr
    c1 := by
      have h := h3.2.2 0 (Nat.zero_le _) Fin.elim0 0
      have e0 : norm_diffs (Fin.elim0 : Fin 0 → Fin 4 × Bool) (F.C1 a 0) 0 = F.C1 a 0 0 := by simp [norm_diffs]
      have e1 : max (smb_s F a : ℝ) (cov_len (0 : F.Site a) : ℝ) = smb_s F a := by
        have : cov_len (0 : F.Site a) = 0 := by unfold cov_len; simp
        rw [this]; simp
      rw [e0, e1, add_zero] at h
      exact h.trans (by gcongr; exact (le_abs_self _).trans k05)
    W := fun x y => (h4 x y).trans (by split_ifs <;> gcongr)
    li := i1.trans (by gcongr)
    ls := ls
    hr := hr
    hr' := small 200 (by norm_num) yb1
    a4 := ha.2
    LS := by rw [← es]; exact pow_le_pow_right₀ L1 (Nat.le_add_right _ _)
    gS := gS, T0 := Tt0
    T := by
      have y167 : 1 ≤ smb_y a ^ 167 := one_le_pow₀ y1
      have h1 : 1 + F.zs a * F.S a t ≤ (1 + |Cz| * |K|) * smb_y a ^ 167 := by
        calc _ ≤ 1 + (|Cz| * smb_y a ^ 67) * (|K| * smb_y a ^ 100) := by gcongr
          _ = 1 + |Cz| * |K| * smb_y a ^ 167 := by ring
          _ ≤ _ := by linarith
      calc _ ≤ CT * (sm_pl a (n + 1) * (1 + F.zs a * F.S a t)) := Tt1
        _ ≤ CT * (smb_y a * ((1 + |Cz| * |K|) * smb_y a ^ 167)) := by gcongr
        _ = CT * (1 + |Cz| * |K|) * smb_y a ^ 168 := by ring
        _ ≤ _ := by gcongr
    sd := sd.1, pom := pom, tau := τ1
    tl := fun y hy => (τ2 y hy).trans (by gcongr)
    z1 := by
      refine le_trans ?_ hz.1
      have h := Real.rpow_le_rpow (by positivity) hcz (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      norm_num at h
      calc (1 : ℝ) = cz * cz⁻¹ := (mul_inv_cancel₀ cz0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using h) cz0.le
    z2 := z1.trans (by gcongr)
    pl := pls
    yb := yb3 }
end Rg
