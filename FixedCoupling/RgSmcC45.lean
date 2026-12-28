import FixedCoupling.RgSmcC44
import FixedCoupling.RgSmcB19
import FixedCoupling.RgSmbA19
/-!
# The other modes, part C45: `smc_71` : `⟨M(y)²⟩ ≤ C (R_b⁻² + (1+S) Ω(y)²)` for `|y| ≤ 16A`
From Prop. S for the bump `ψ ≥ |𝔨|J_y`.
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The spins against the coarse field, for a nonnegative weight. -/
lemma smc_GG_noise (B : sm_Base F) (A : smb_At F a t k) (Lw : smb_Law F a t) {ψ : F.Site a → ℝ} (p0 : ∀ z, 0 ≤ ψ z) :
    F.GG a t ψ ψ ≤ 2 * ∫ χ, F.lin a ψ χ ^ 2 ∂F.law a t + 2 * F.GG a t (fun u => F.kf a ψ u - ψ u) (fun u => F.kf a ψ u - ψ u) := by
  have a0 := A.O.a0
  have r0 : 0 < F.ra a := by linarith [A.O.r1]
  set q : (F.Site a → ℝ) → ℝ := fun h => ∑ x, ∑ y, h x * F.G2 a t x y * h y with hq
  have psd : ∀ h, 0 ≤ q h := smb_psd B r0.le
  have qa : ∀ h, q h ≤ ∑ x, ∑ y, |h x| * F.G2 a t x y * |h y| := fun h => sum_le_sum fun x _ => sum_le_sum fun y _ => by
    have g := sm_G2_nn (t := t) B r0.le x y
    calc _ ≤ |h x * F.G2 a t x y * h y| := le_abs_self _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg g]
  have par : ∀ x y : F.Site a → ℝ, q (fun u => x u - y u) + q (fun u => x u + y u) = 2 * q x + 2 * q y := fun x y => by
    simp only [hq, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have e1 : F.GG a t ψ ψ = a ^ 8 * q ψ := by
    unfold sm_Fam.GG; simp only [hq, abs_of_nonneg (p0 _)]
  have e2 : q ψ ≤ 2 * q (F.kf a ψ) + 2 * q (fun u => F.kf a ψ u - ψ u) := by
    have h := par (F.kf a ψ) (fun u => F.kf a ψ u - ψ u)
    simp only [sub_sub_cancel] at h
    have := psd fun u => F.kf a ψ u + (F.kf a ψ u - ψ u)
    linarith
  have e3 : a ^ 8 * q (F.kf a ψ) ≤ ∫ χ, F.lin a ψ χ ^ 2 ∂F.law a t := by
    have h := smb_noise B A Lw fun x => a ^ 3 * ψ x
    have k1 : ∀ u, F.kf a (fun x => a ^ 3 * ψ x) u = a ^ 3 * F.kf a ψ u := fun u => by
      unfold sm_Fam.kf; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [smb_quad B] at h
    have k2 : ∀ χ : F.Fld a, F.lin a ψ χ = ∑ x, a ^ 3 * ψ x * χ x := fun χ => by unfold sm_Fam.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    simp only [k2]
    refine le_trans (le_of_eq ?_) h
    rw [hq]; dsimp only
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
    rw [k1, k1]; unfold sm_Fam.G2
    have : (√(F.ra a))⁻¹ * (√(F.ra a))⁻¹ = (F.ra a)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt r0.le]
    calc _ = (F.ra a)⁻¹ * (a ^ 3 * F.kf a ψ x * (∫ φ, φ x * φ y ∂F.mu a t) * (a ^ 3 * F.kf a ψ y)) := by field_simp
      _ = _ := by rw [← this]; ring
  have e4 := qa fun u => F.kf a ψ u - ψ u
  have a8 : 0 < a ^ 8 := by positivity
  rw [e1]
  unfold sm_Fam.GG
  calc _ ≤ a ^ 8 * (2 * q (F.kf a ψ) + 2 * q (fun u => F.kf a ψ u - ψ u)) := mul_le_mul_of_nonneg_left e2 a8.le
    _ = 2 * (a ^ 8 * q (F.kf a ψ)) + 2 * (a ^ 8 * q (fun u => F.kf a ψ u - ψ u)) := by ring
    _ ≤ _ := by gcongr

lemma smc_as4 {K c y S : ℝ} (c0 : 0 ≤ c) (K0 : 0 ≤ K) (L1 : 1 ≤ bx_LL a) (y0 : 0 ≤ y) (R0 : 0 < sm_Rb a) (h : y ≤ c * bx_LL a ^ (-(51 / 200) : ℝ)) (S0 : 0 ≤ S) (hS : S ≤ K * √(bx_LL a)) : (y / sm_Rb a) ^ 4 * (1 + S) ≤ c ^ 4 * (1 + K) := by
  have L0 : 0 < bx_LL a := by linarith
  have r : y / sm_Rb a ≤ c * bx_LL a ^ (-(47 / 200) : ℝ) := by
    rw [div_le_iff₀ R0, smc_Rb_eq L1, mul_assoc, ← Real.rpow_add L0]; exact h.trans (le_of_eq (by norm_num))
  have sL : 1 + S ≤ (1 + K) * bx_LL a ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow] at hS
    have := Real.one_le_rpow L1 (show (0 : ℝ) ≤ 1 / 2 by norm_num); nlinarith
  calc _ ≤ (c * bx_LL a ^ (-(47 / 200) : ℝ)) ^ 4 * ((1 + K) * bx_LL a ^ (1 / 2 : ℝ)) := mul_le_mul (pow_le_pow_left₀ (by positivity) r 4) sL (by linarith) (by positivity)
    _ = c ^ 4 * (1 + K) * (bx_LL a ^ (-(47 / 50) : ℝ) * bx_LL a ^ (1 / 2 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num; ring
    _ ≤ c ^ 4 * (1 + K) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_add L0]; exact Real.rpow_le_one_of_one_le_of_nonpos L1 (by norm_num)
    _ = _ := mul_one _
lemma smc_ar1v {e r C c3 p V Ri s X : ℝ} (C0 : 0 ≤ C) (c30 : 0 ≤ c3) (p0 : 0 ≤ p) (r0 : 0 ≤ r) (s0 : 0 ≤ s) (X0 : 0 ≤ X) (R1 : 1 ≤ Ri) (hV : V ≤ Ri + s) (r1 : r ≤ 1) (h : r * s ≤ X) :
    e ^ 2 * r * (C * p * (c3 * V)) ≤ e ^ 2 * (C * c3 * (1 + X)) * (p * Ri) := by
  have h1 : r * V ≤ (1 + X) * Ri := by
    calc _ ≤ r * (Ri + s) := mul_le_mul_of_nonneg_left hV r0
      _ = r * Ri + r * s := by ring
      _ ≤ 1 * Ri + X * Ri := add_le_add (mul_le_mul_of_nonneg_right r1 (by linarith)) (h.trans (le_mul_of_one_le_right X0 R1))
      _ = _ := by ring
  calc _ = e ^ 2 * (C * c3) * p * (r * V) := by ring
    _ ≤ e ^ 2 * (C * c3) * p * ((1 + X) * Ri) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring
lemma smc_ar2 {Cs D2 Q m P R o pS pn W : ℝ} (Cs0 : 0 ≤ Cs) (D0 : 0 ≤ D2) (Q0 : 0 ≤ Q) (m0 : 0 ≤ m) (P1 : 1 ≤ P) (h1 : pS ≤ P) (h2 : pn ≤ P) (R0 : 0 ≤ R) (o0 : 0 ≤ o)
    (h : W ≤ 2 * (2 * (Cs * pS * R) + 2 * (D2 * o)) + 2 * (Q / 2 * (pn * R)) + 2 * m * R) : W ≤ (4 * Cs + 4 * D2 + Q + 2 * m) * P * (R + o) := by
  have a1 : Cs * pS * R ≤ Cs * P * R := by gcongr
  have a2 : D2 * o ≤ D2 * (P * o) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left o0 P1) D0
  have a3 : Q / 2 * (pn * R) ≤ Q / 2 * (P * R) := by gcongr
  have a4 : 2 * m * R ≤ 2 * m * (P * R) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left R0 P1) (by positivity)
  have b1 : 0 ≤ 4 * D2 * (P * R) := by positivity
  have b2 : 0 ≤ (4 * Cs + Q + 2 * m) * (P * o) := by positivity
  linarith
set_option profiler true in
set_option profiler.threshold 4000 in
set_option maxHeartbeats 4000000 in
theorem smc_71 (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (K0 : 0 < K) (h52 : sm_52 F K) (HS : sm_Sψ F K) {CL : ℝ} (CL0 : 0 < CL) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ J u, sm_LP F a (sm_Rb a) CL J u → ∀ y : F.Site a, F.nr a y ≤ 16 * sm_A a →
      F.GGk a t (fun z => J y z / a) (fun z => J y z / a) ≤ C * sm_pl a n * ((sm_Rb a)⁻¹ ^ 2 + (1 + F.S a t) * F.Om a y ^ 2) := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨Kw, Kw0, hW⟩ := smc_Wk B D
  obtain ⟨C5, n, h5⟩ := h52
  obtain ⟨cQ, cQ1, hQ⟩ := smc_Q_ev B
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨m0, hm0⟩ : ∃ z : ℝ, z = 81 * (k : ℝ) ^ 5 * CL := ⟨_, rfl⟩
  have m00 : 0 ≤ m0 := by rw [hm0]; positivity
  obtain ⟨c, hc⟩ : ∃ z : ℝ, z = 2 * m0 * CL * (81 * (2 * CL + 1) ^ 4) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨C₀, hC₀⟩ : ∃ z : ℝ, z = c + (3 * CL + 2) := ⟨_, rfl⟩
  have C1 : 1 ≤ C₀ := by rw [hC₀]; linarith
  have C00 : 0 < C₀ := by linarith
  obtain ⟨CS, nS, hS⟩ := HS C₀ C00
  obtain ⟨X1, hX1⟩ : ∃ z : ℝ, z = 4 * (81 * (k : ℝ) ^ 5 * 2049 ^ 3) ^ 2 + 81 * k ^ 5 * 8 * 40000 := ⟨_, rfl⟩
  have X10 : 0 ≤ X1 := by rw [hX1]; positivity
  obtain ⟨d, hd⟩ : ∃ z : ℝ, z = 162 * C₀ ^ 5 * (1 + C₀) ^ 2 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  obtain ⟨e5, he5⟩ : ∃ z : ℝ, z = 20736 * (C₀ + 1) ^ 4 * (5000 * Kw * c) := ⟨_, rfl⟩
  have e50 : 0 ≤ e5 := by rw [he5]; positivity
  obtain ⟨Q1, hQ1⟩ : ∃ z : ℝ, z = 2 * (e5 ^ 2 * (|C5| * (C₀ + 3) ^ 4 * (1 + cQ ^ 4 * (1 + K)))) := ⟨_, rfl⟩
  have Q10 : 0 ≤ Q1 := by rw [hQ1]; positivity
  refine ⟨4 * |CS| + 4 * d ^ 2 * X1 + Q1 + 2 * m0, nS + n, by positivity, ?_⟩
  filter_upwards [hA, hW, h5, hQ, hS, sma_ok B, smc_len_ev B (4 * k + 128 + C₀), smc_len_ev B (8 * (C₀ + 3)), smc_len_ev B (2 * CL + 1), smc_pl1, D.law, D.c1.choose_spec]
    with a hA hW h5 Q hS ok l1 l2 l3 pl Lw hc1 t ht J u HJ y hy
  have A := hA t ht.1
  have a0 := A.O.a0
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast Q.s1
  obtain ⟨R0, l2', l3', l4, A1, _⟩ := l1
  have aS : 0 ≤ a * smb_s F a := by positivity
  have asR : a * smb_s F a ≤ sm_Rb a := by nlinarith [mul_nonneg k0 aS]
  have aR : a ≤ sm_Rb a := (le_mul_of_one_le_right a0.le s1).trans asR
  have R1 : sm_Rb a ≤ 1 := by nlinarith [mul_nonneg k0 R0.le]
  have h8 : 4 * k * (a * smb_s F a) ≤ 1 := by nlinarith
  have ksR : 4 * k * (a * smb_s F a) ≤ sm_Rb a := by nlinarith
  have side8 : 16 * sm_A a ≤ F.side a / 8 := by nlinarith
  have sd1 : 1 ≤ F.side a := by nlinarith [mul_nonneg k0 (by linarith : 0 ≤ sm_A a)]
  have sd2 : 2 * CL ≤ F.side a ^ 2 := by have := l3.2.2.2.2.2; nlinarith
  have C3R : (C₀ + 3) * sm_Rb a ≤ 1 := by have := l2.2.2.1; nlinarith
  have P3 : 8 * (C₀ + 3) ≤ F.side a := l2.2.2.2.2.2
  set R := sm_Rb a with hRd
  have Ri4 : 0 < R⁻¹ ^ 4 := by positivity
  -- the bump
  obtain ⟨b1, b2, b3⟩ := smc_ψ_ok (κ := 2 * m0) CL0 (by positivity) le_rfl m00 a0 R0 R1 aR sd1 sd2 HJ y
  set ψ := smc_ψ F a (2 * m0) ((2 * CL + 1) * R) J y with hψ
  have b2' : ∀ n, n + 2 ≤ F.q.P → ∀ (w : Fin n → Fin 4 × Bool) z, |norm_diffs w ψ z| ≤ c * R⁻¹ ^ 4 * (a / R) ^ n := fun n hn w z => by rw [hc]; exact b2 n hn w z
  have s3 : ∀ z, ψ z ≠ 0 → F.dst a y z ≤ (3 * CL + 1) * R := fun z => (b1 z).2
  have p0 : ∀ z, 0 ≤ ψ z := fun z => (b1 z).1
  have pb : ∀ z, ψ z ≤ c * R⁻¹ ^ 4 := fun z => by
    have := b2' 0 (by have := B.P8; omega) Fin.elim0 z
    simp only [norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, pow_zero, mul_one] at this
    exact (le_abs_self _).trans this
  have Hb : smc_Bump C₀ R a y ψ := fun z => ⟨p0 z, (pb z).trans (by rw [inv_pow]; gcongr; rw [hC₀]; linarith), fun h => (s3 z h).trans (by gcongr; rw [hC₀]; linarith)⟩
  -- Prop. S
  have S1 := hS t ht y ψ hy (fun z => ⟨p0 z, (Hb z).2.2⟩) fun n hn w z => (b2' n hn w z).trans (by gcongr; rw [hC₀]; linarith)
  have pn : 1 ≤ sm_pl a n := smc_pl_one pl n
  have pS : 1 ≤ sm_pl a nS := smc_pl_one pl nS
  set s := 1 + F.S a t with hs
  have S0 : 0 ≤ F.S a t := sm_S_nn (F := F) a t
  have s0 : 0 < s := by linarith
  have Ri2 : 1 ≤ R⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ R0).2 R1)
  have O0 : 0 < F.Om a y := smc_O_pos (a := a) y
  have lO : ∫ χ, F.lin a (F.O3 a) χ ^ 2 ∂F.law a t ≤ X1 * s := by
    have h := smc_N_GGk A (fun x => a ^ 3 * F.O3 a x)
    rw [smb_N_sq] at h
    have e : ∀ χ : F.Fld a, F.lin a (F.O3 a) χ = ∑ x, a ^ 3 * F.O3 a x * χ x := fun χ => by unfold sm_Fam.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    simp only [e]; rw [hX1]; exact h.trans (smc_X1 B A h8)
  have IO : 0 ≤ F.I a (fun z => ψ z * F.Om a z) ∧ F.I a (fun z => ψ z * F.Om a z) ≤ d * F.Om a y := by
    constructor
    · exact mul_nonneg (by positivity) (sum_nonneg fun z _ => mul_nonneg (p0 z) (smc_O_pos z).le)
    · rw [hd]; exact smc_bO Hb a0 C1 R0 aR R1
  have pr := A.pr
  have il : ∀ f : F.Site a → ℝ, Integrable (fun χ => F.lin a f χ ^ 2) (F.law a t) := fun f => by
    have e : ∀ χ : F.Fld a, F.lin a f χ = ∑ x, a ^ 3 * f x * χ x := fun χ => by unfold sm_Fam.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    simp only [e]; exact A.lint _ 2
  have vv := smc_vv24
  have N1 : ∫ χ, F.lin a ψ χ ^ 2 ∂F.law a t ≤ 2 * (|CS| * sm_pl a nS * R⁻¹ ^ 2) + 2 * (d ^ 2 * X1 * (s * F.Om a y ^ 2)) := by
    set κ := F.I a (fun z => ψ z * F.Om a z) / bx_vv with hκ
    have κ1 : κ ^ 2 ≤ (d * F.Om a y) ^ 2 := by
      have : 0 < (bx_vv : ℝ) := by linarith
      refine pow_le_pow_left₀ (div_nonneg IO.1 this.le) ((div_le_self IO.1 (by linarith)).trans IO.2) 2
    have i1 : Integrable (fun χ => (F.lin a ψ χ - F.lin a (F.O3 a) χ / bx_vv * F.I a fun z => ψ z * F.Om a z) ^ 2) (F.law a t) := by
      have e : ∀ χ : F.Fld a, F.lin a ψ χ - F.lin a (F.O3 a) χ / bx_vv * F.I a (fun z => ψ z * F.Om a z) = F.lin a (fun z => ψ z - κ * F.O3 a z) χ := fun χ => by
        unfold sm_Fam.lin; simp only [sub_mul, sum_sub_distrib, mul_sub, mul_assoc κ, ← mul_sum]; rw [hκ]; ring
      simp only [e]; exact il _
    calc _ ≤ ∫ χ, (2 * (F.lin a ψ χ - F.lin a (F.O3 a) χ / bx_vv * F.I a fun z => ψ z * F.Om a z) ^ 2 + 2 * κ ^ 2 * F.lin a (F.O3 a) χ ^ 2) ∂F.law a t := by
          refine integral_mono (il ψ) ((i1.const_mul 2).add ((il (F.O3 a)).const_mul (2 * κ ^ 2))) fun χ => ?_
          have e : F.lin a (F.O3 a) χ / bx_vv * (F.I a fun z => ψ z * F.Om a z) = κ * F.lin a (F.O3 a) χ := by rw [hκ]; ring
          dsimp only; rw [e]
          nlinarith [sq_nonneg (F.lin a ψ χ - 2 * (κ * F.lin a (F.O3 a) χ))]
      _ = 2 * ∫ χ, (F.lin a ψ χ - F.lin a (F.O3 a) χ / bx_vv * F.I a fun z => ψ z * F.Om a z) ^ 2 ∂F.law a t + 2 * κ ^ 2 * ∫ χ, F.lin a (F.O3 a) χ ^ 2 ∂F.law a t := by
          rw [integral_add (i1.const_mul 2) ((il (F.O3 a)).const_mul (2 * κ ^ 2)), integral_const_mul, integral_const_mul]
      _ ≤ 2 * (CS * sm_pl a nS * R⁻¹ ^ 2) + 2 * (d * F.Om a y) ^ 2 * (X1 * s) := by
          have := integral_nonneg (μ := F.law a t) fun χ => sq_nonneg (F.lin a (F.O3 a) χ)
          gcongr
      _ ≤ 2 * (|CS| * sm_pl a nS * R⁻¹ ^ 2) + 2 * (d * F.Om a y) ^ 2 * (X1 * s) := by gcongr; exact le_abs_self _
      _ = _ := by ring
  -- the difference
  set δ : F.Site a → ℝ := fun v => F.kf a ψ v - ψ v with hδ
  set ε := 5000 * Kw * c * (a * smb_s F a / R) ^ 2 with hε
  have ε0 : 0 ≤ ε := by positivity
  have δ1 : ∀ v, |δ v| ≤ ε * R⁻¹ ^ 4 := smc_ψ_kf B ok a0 A.K.s1 hc1.1 Kw0 hW R0 (R1.trans sd1) asR c0 s3 b2'
  have δ2 : ∀ v, δ v ≠ 0 → F.dst a y v ≤ C₀ * R := fun v hv => by
    have c2 : (3 * CL + 2) * R ≤ C₀ * R := by gcongr; rw [hC₀]; linarith
    refine le_trans ?_ c2
    by_cases h0 : ψ v = 0
    · have h1 : smc_sm F a ψ v ≠ 0 := fun h => hv (by
        have h2 : |F.kf a ψ v| ≤ smc_sm F a ψ v := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_mul _ _).le)
        rw [h, abs_nonpos_iff] at h2
        rw [hδ]; dsimp only; rw [h2, h0, sub_zero])
      have := smc_sm_supp A.K a0 s3 v h1
      linarith
    · have := s3 v h0; linarith
  have key0 := fun z => smc_Vz (F := F) (x := y) (z := z) (C5 := C5) B A.O C00 pn R0
  set β := |C5| * sm_pl a n * ((C₀ + 3) ^ 4 * smc_Vx F a t y) with hβ
  have Vn := smc_Vx_nn (t := t) y
  have β0 : 0 ≤ β := by positivity
  have eP : F.side a = a * (F.L ^ F.N a : ℕ) := by unfold sm_Fam.side; push_cast; rfl
  have G1 := smc_cover (F := F) (a := a) (t := t) B A.O (R := R) (c₁ := C₀) (b := R ^ 4 * √β) aR (by rw [← eP]; linarith) C1 (by positivity) y (f := δ) (m := ε * R⁻¹ ^ 4) (by positivity)
    (fun v => ⟨δ1 v, δ2 v⟩) (fun z hz => by
      have r1 := smc_r_tri a0 y z
      change F.nr a z ≤ F.nr a y + F.dst a y z at r1
      have zz : (C₀ + 1) * R ≤ C₀ + 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt β0]
      exact key0 z (hz.trans zz) (by nlinarith) (h5 t ht))
  have G2 : F.GG a t δ δ ≤ Q1 / 2 * (sm_pl a n * R⁻¹ ^ 2) := by
    have e1 : (20736 * (C₀ + 1) ^ 4 * (ε * R⁻¹ ^ 4) * (R ^ 4 * √β)) ^ 2 = e5 ^ 2 * (a * smb_s F a / R) ^ 4 * β := by
      have : 20736 * (C₀ + 1) ^ 4 * (ε * R⁻¹ ^ 4) * (R ^ 4 * √β) = e5 * (a * smb_s F a / R) ^ 2 * √β := by rw [he5, hε]; field_simp
      rw [this, mul_pow, Real.sq_sqrt β0]; ring
    rw [e1] at G1
    refine G1.trans ?_
    have V1 : smc_Vx F a t y ≤ R⁻¹ ^ 2 + s := by
      unfold smc_Vx; rw [← hs]; exact add_le_add le_rfl (mul_le_of_le_one_right s0.le (min_le_left _ _))
    have as4 : (a * smb_s F a / R) ^ 4 * s ≤ cQ ^ 4 * (1 + K) := smc_as4 (by linarith) K0.le L1 aS R0 Q.as1 S0 ht.2
    have asR1 : (a * smb_s F a / R) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one R0).2 asR)
    have q0 : 0 ≤ (a * smb_s F a / R) ^ 4 := by positivity
    refine (smc_ar1v (abs_nonneg C5) (by positivity : 0 ≤ (C₀ + 3) ^ 4) (by linarith : 0 ≤ sm_pl a n) q0 s0.le (by positivity) Ri2 V1 asR1 as4).trans (le_of_eq ?_)
    rw [hQ1]; ring
  have G3 := smc_GG_noise B A (Lw t ht.1).2 p0
  -- the kernel
  set f : F.Site a → ℝ := fun z => J y z / a ^ 4 with hf
  have fJ := sm_J_bump a0 R0 HJ y
  have f1 : ∀ z, |f z| ≤ CL * R⁻¹ ^ 4 := fun z => by
    have := (fJ.2 0 (by have := B.P8; omega) Fin.elim0 z)
    simpa [norm_diffs] using this
  have f0 : ∀ z, 0 ≤ f z := fun z => (fJ.1 z).1
  have sm : ∀ v, smc_sm F a f v ≤ ψ v := fun v => by
    by_cases h0 : smc_sm F a f v = 0
    · rw [h0]; exact p0 v
    have h1 := smc_sm_supp A.K a0 (fun z => (fJ.1 z).2) v h0
    refine le_trans ?_ (b3 v (h1.trans (by linarith)))
    refine (smc_near A.K v f fun x _ => f1 x).trans (le_of_eq (by rw [hm0]; ring))
  have G4 := smc_GGk A.K B A.O (t := t) sm f1
  have ef : (fun z => J y z / a) = fun x => a ^ 3 * f x := by funext z; rw [hf]; field_simp
  rw [ef]
  have m2 : a ^ 4 * ∑ x, |f x| ≤ 2 := by
    have : a ^ 4 * ∑ x, |f x| = ∑ x, J y x := by
      rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
      rw [abs_of_nonneg (f0 x), hf]; field_simp
    rw [this]
    have m := (abs_le.1 (HJ.Jm y)).2
    have q : CL * R ^ 2 / F.side a ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : R ^ 2 ≤ 1 := pow_le_one₀ R0.le R1
      nlinarith
    linarith
  have t2 : 81 * (k : ℝ) ^ 5 * (a * smb_s F a) ^ 2 * (CL * R⁻¹ ^ 4) * (a ^ 4 * ∑ x, |f x|) ≤ 2 * m0 * R⁻¹ ^ 2 := by
    calc _ ≤ 81 * (k : ℝ) ^ 5 * R ^ 2 * (CL * R⁻¹ ^ 4) * 2 := by gcongr
      _ = _ := by rw [hm0]; field_simp
  have pnS : sm_pl a nS ≤ sm_pl a (nS + n) := smc_pl_mono pl (by omega)
  have pnn : sm_pl a n ≤ sm_pl a (nS + n) := smc_pl_mono pl (by omega)
  have p1 : 1 ≤ sm_pl a (nS + n) := smc_pl_one pl _
  have O2 : 0 ≤ s * F.Om a y ^ 2 := by positivity
  have R2 : 0 ≤ R⁻¹ ^ 2 := by positivity
  refine (smc_ar2 (abs_nonneg CS) (by positivity : 0 ≤ d ^ 2 * X1) Q10 m00 p1 pnS pnn R2 O2 (by linarith)).trans (le_of_eq (by ring))
end Rg
