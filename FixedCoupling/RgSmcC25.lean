import FixedCoupling.RgSmcC24
import FixedCoupling.RgSmcB18
/-!
# Prop. A, part C25: `ψ_x = M_x - α Ω_J(x)`: variance (Prop. S) and kernel bounds
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- `Ω_J`. -/
noncomputable def smc_ΩJ (F : sm_Fam) (a : ℝ) (J : F.Site a → F.Site a → ℝ) (x : F.Site a) : ℝ := ∑ y, J x y * F.Om a y
/-- The coefficients of `ψ_x`. -/
noncomputable def smc_eψ (F : sm_Fam) (a : ℝ) (J : F.Site a → F.Site a → ℝ) (x z : F.Site a) : ℝ := J x z / a - smc_ΩJ F a J x / bx_vv * smb_hX F a z
lemma smc_eψ_ap (J : F.Site a → F.Site a → ℝ) (x : F.Site a) (χ : F.Fld a) : ∑ z, smc_eψ F a J x z * χ z = (∑ z, J x z * χ z) / a - smc_ΩJ F a J x / bx_vv * smc_X F a χ := by
  unfold smc_eψ smc_X; simp only [sub_mul, sum_sub_distrib, mul_sum, sum_div]
  congr 1
  · exact sum_congr rfl fun z _ => by ring
  · exact sum_congr rfl fun z _ => by ring
/-- The crude size of `ψ_x`. -/
noncomputable def smc_vx (F : sm_Fam) (a : ℝ) (x : F.Site a) : ℝ := smb_y a ^ 5 + smb_y a ^ 51 * min 1 (F.zs a / (1 + F.nr a x) ^ 2)

structure smc_Ψ (F : sm_Fam) (a t cψ : ℝ) (J : F.Site a → F.Site a → ℝ) : Prop where
  c1 : 1 ≤ cψ
  v2 : ∀ x, F.nr a x ≤ sm_A a → ∫ χ, (∑ z, smc_eψ F a J x z * χ z) ^ 2 ∂F.law a t ≤ cψ ^ 2 * smb_y a ^ 9
  kb : ∀ x, F.nr a x ≤ sm_A a → F.GGk a t (smc_eψ F a J x) (smc_eψ F a J x) ≤ (cψ * smc_vx F a x) ^ 2
  far : ∀ x, F.nr a x ≤ 4 * √(bx_LL a) → sm_A a < F.nr a x → F.GGk a t (fun z => J x z / a) (fun z => J x z / a) ≤ cψ * smb_y a ^ 9
  ΩJ : ∀ x, F.nr a x ≤ bx_LL a → |smc_ΩJ F a J x - F.Om a x| ≤ cψ / smb_y a ^ 8 * F.Om a x

lemma smc_GGk_tri (B : sm_Base F) (r0 : 0 ≤ F.ra a) (hD : (F.DD a).PosSemidef) (h h' : F.Site a → ℝ) : F.GGk a t (fun z => h z - h' z) (fun z => h z - h' z) ≤ 2 * F.GGk a t h h + 2 * F.GGk a t h' h' := by
  set e : F.Site a → ℝ := fun z => h z - h' z with he
  have h1 : ∀ w, F.GGk a t e w ≤ F.GGk a t h w + F.GGk a t h' w := fun w => by
    have := smb_GGk_sup (t := t) B r0 ![(1 : ℝ), -1] ![h, h'] w
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, abs_neg, one_mul, neg_mul, ← sub_eq_add_neg] at this
    exact this
  have p0 := smb_GGk_nn (t := t) B r0 e e
  have p1 := smb_GGk_nn (t := t) B r0 h h
  have p2 := smb_GGk_nn (t := t) B r0 h' h'
  have c1 := smb_GGk_cs (t := t) B r0 hD h e
  have c2 := smb_GGk_cs (t := t) B r0 hD h' e
  have h2 := h1 e
  set E := √(F.GGk a t e e)
  have E2 : E ^ 2 = F.GGk a t e e := Real.sq_sqrt p0
  have A2 := Real.sq_sqrt p1
  have B2 := Real.sq_sqrt p2
  set x := √(F.GGk a t h h)
  set y := √(F.GGk a t h' h')
  have E0 : 0 ≤ E := Real.sqrt_nonneg _
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have h3 : E ^ 2 ≤ (x + y) * E := by rw [E2]; linarith
  have h4 : E ≤ x + y := by
    rcases eq_or_lt_of_le E0 with h | h
    · rw [← h]; positivity
    · rw [sq] at h3; exact le_of_mul_le_mul_right h3 h
  rw [← E2, ← A2, ← B2]
  nlinarith [sq_nonneg (x - y), pow_le_pow_left₀ E0 h4 2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_Ψ_ev (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (h52 : sm_52 F K) (HS : sm_Sψ F K) {C₀ : ℝ} (C₀0 : 0 < C₀) (K0 : ℝ) : ∃ (cψ : ℝ) (P1 : ℕ), 1 ≤ cψ ∧ ∀ Pl : ℕ, P1 ≤ Pl → ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ k, smc_Yy F K0 k Pl a t → ∀ J u, sm_LP F a (sm_Rb a) C₀ J u → smc_Ψ F a t cψ J := by
  obtain ⟨k', hA⟩ := smb_at_ev B D
  set C1 := max C₀ 1 with hC1
  have C11 : 1 ≤ C1 := le_max_right _ _
  obtain ⟨CV, n, CV0, hV⟩ := smc_V B h52 hA C1 C11
  obtain ⟨CS, n', hS⟩ := HS C₀ C₀0
  set c := 1 + |CS| + 2 * CV * (1 + |K0|) + 32 * (1 + 4 * C₀) ^ 2 * |K0| ^ 2 + 4 * C₀ + CV * (1 + |K0| ^ 3) with hc
  have w1 : 0 ≤ 2 * CV * (1 + |K0|) := by positivity
  have w2 : 0 ≤ 32 * (1 + 4 * C₀) ^ 2 * |K0| ^ 2 := by positivity
  have w3 : 0 ≤ CV * (1 + |K0| ^ 3) := by positivity
  have w4 := abs_nonneg CS
  have c1 : 1 ≤ c := by linarith
  have cc : c ≤ c ^ 2 := by nlinarith
  refine ⟨c, n + n', c1, fun Pl hPl => ?_⟩
  filter_upwards [hV, hS, smc_len_ev B 1] with a hV hS l1' t ht k Y J u HL
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have S0 := Y.S0
  have y0 : 0 < smb_y a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  rw [abs_of_nonneg K00] at hc
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  have R0 : 0 < sm_Rb a := l1'.1
  have Ri : (sm_Rb a)⁻¹ ^ 2 = smb_y a ^ 8 := by rw [inv_pow, i2, one_div, inv_inv]
  obtain ⟨eA, A0, A1⟩ := smc_A2 (a := a) l1
  have q1 := Y.w1
  have q0 := Real.sqrt_nonneg (bx_LL a)
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have q10 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have Ale : sm_A a ≤ bx_LL a := by nlinarith
  have pn : sm_pl a n ≤ smb_y a := Y.pl n (by omega)
  have pn' : sm_pl a n' ≤ smb_y a := Y.pl n' (by omega)
  have vv1 : 1 ≤ bx_vv := by linarith [smc_vv24]
  have r0 := Y.mm.r0
  have hJ := sm_J_bump a0 R0 HL
  have Hb := fun x => smc_J_Bump B a0 R0 HL (le_max_left C₀ 1 : C₀ ≤ C1) x
  have hΩ : ∀ x, F.nr a x ≤ bx_LL a → |smc_ΩJ F a J x - F.Om a x| ≤ 4 * C₀ / smb_y a ^ 8 * F.Om a x := fun x hx => by
    have o := smb_Om_pos x; have o2 := smb_Om2 x
    refine (HL.JO x hx).trans ?_
    rw [i2]
    have : F.Om a x ^ 3 ≤ 4 * F.Om a x := by nlinarith [mul_nonneg o.le (sub_nonneg.2 o2), mul_pos o o]
    calc _ ≤ C₀ * (1 / smb_y a ^ 8) * (4 * F.Om a x) := by gcongr
      _ = _ := by ring
  have G1 : ∀ x, F.nr a x ≤ 4 * √(bx_LL a) → F.GGk a t (fun z => J x z / a) (fun z => J x z / a) ≤ CV * smb_y a * smc_Vx F a t x := fun x hx => by
    have h := hV t ht x (fun z => J x z / a ^ 4) (by have := Y.sd8 hx; linarith) fun z => ⟨by rw [abs_of_nonneg (Hb x z).1]; exact (Hb x z).2.1, (Hb x z).2.2⟩
    have e : (fun z => a ^ 3 * (J x z / a ^ 4)) = fun z => J x z / a := by funext z; field_simp
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pn CV0) (smc_Vx_nn x))
  refine ⟨c1, fun x hx => ?_, fun x hx => ?_, fun x hx hA => ?_, fun x hx => (hΩ x hx).trans ?_⟩
  · have h := hS t ht x (fun z => J x z / a ^ 4) (by linarith) (hJ x).1 fun m hm w z => by
      have e : (fun z => J x z / a ^ 4) = (a ^ 4)⁻¹ • J x := by funext z; simp [div_eq_inv_mul]
      rw [e, map_smul, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
      exact (hJ x).2 m hm w z
    have e : ∀ χ : F.Fld a, F.lin a (fun z => J x z / a ^ 4) χ - F.lin a (F.O3 a) χ / bx_vv * F.I a (fun y => J x y / a ^ 4 * F.Om a y) = ∑ z, smc_eψ F a J x z * χ z := fun χ => by
      have e1 : F.I a (fun y => J x y / a ^ 4 * F.Om a y) = smc_ΩJ F a J x := by unfold sm_Fam.I smc_ΩJ; rw [mul_sum]; exact sum_congr rfl fun y _ => by field_simp
      have e2 : F.lin a (fun z => J x z / a ^ 4) χ = (∑ z, J x z * χ z) / a := by unfold sm_Fam.lin; rw [mul_sum, sum_div]; exact sum_congr rfl fun y _ => by field_simp
      have e3 : F.lin a (F.O3 a) χ = smc_X F a χ := smb_hX_lin χ
      rw [smc_eψ_ap, e1, e2, e3]; ring
    simp only [e] at h
    refine h.trans ?_
    rw [Ri]
    calc _ ≤ |CS| * smb_y a * smb_y a ^ 8 := by
          have : 0 ≤ sm_pl a n' := pow_nonneg (Real.log_nonneg (by linarith)) _
          gcongr; exact le_abs_self _
      _ = |CS| * smb_y a ^ 9 := by ring
      _ ≤ _ := by gcongr; linarith
  · have h1 := smc_GGk_tri (t := t) B r0 Y.hD (fun z => J x z / a) fun z => smc_ΩJ F a J x / bx_vv * smb_hX F a z
    refine h1.trans ?_
    rw [smc_GGk_sq B r0 Y.hD]
    have h2 := G1 x (by linarith)
    have o := smb_Om_pos x
    have hw : |smc_ΩJ F a J x| ≤ (1 + 4 * C₀) * F.Om a x := by
      have h3 := (hΩ x (hx.trans Ale)).trans (mul_le_mul_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ y1)) o.le)
      rw [abs_le] at h3 ⊢; constructor <;> nlinarith [h3.1, h3.2, mul_pos C₀0 o]
    have hw2 : (smc_ΩJ F a J x / bx_vv) ^ 2 ≤ (1 + 4 * C₀) ^ 2 * F.Om a x ^ 2 := by
      rw [← sq_abs, abs_div, abs_of_pos (by linarith : 0 < bx_vv), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) ((div_le_self (abs_nonneg _) vv1).trans hw) 2
    obtain ⟨m1, -⟩ := smc_O_min Y.z1 x
    set r := F.nr a x with hr
    have rn : 0 ≤ r := smb_nr0 x
    set mn := min 1 (F.zs a / (1 + r) ^ 2) with hmn
    have z1 := Y.z1
    have mn0 : 0 ≤ mn := le_min zero_le_one (by positivity)
    have em : min 1 (F.zs a ^ 2 / (1 + r) ^ 4) ≤ mn ^ 2 := by
      have e : F.zs a ^ 2 / (1 + r) ^ 4 = (F.zs a / (1 + r) ^ 2) ^ 2 := by rw [div_pow, ← pow_mul]
      rw [e, hmn]
      rcases le_total 1 (F.zs a / (1 + r) ^ 2) with h | h
      · rw [min_eq_left h, one_pow]; exact min_le_left _ _
      · rw [min_eq_right h]; exact min_le_right _ _
    have Vx : smc_Vx F a t x ≤ smb_y a ^ 8 + K0 * smb_y a ^ 100 * mn ^ 2 := by
      unfold smc_Vx; rw [Ri]; gcongr
      exact Y.S1
    have hh := Y.hX
    have gn := smb_GGk_nn (t := t) B r0 (smb_hX F a) (smb_hX F a)
    calc _ ≤ 2 * (CV * smb_y a * (smb_y a ^ 8 + K0 * smb_y a ^ 100 * mn ^ 2)) + 2 * ((1 + 4 * C₀) ^ 2 * (16 * mn ^ 2) * (K0 * (K0 * smb_y a ^ 100))) := by
          have h5 := h2.trans (mul_le_mul_of_nonneg_left Vx (by positivity))
          have h6 : (smc_ΩJ F a J x / bx_vv) ^ 2 * F.GGk a t (smb_hX F a) (smb_hX F a) ≤ (1 + 4 * C₀) ^ 2 * (16 * mn ^ 2) * (K0 * (K0 * smb_y a ^ 100)) :=
            mul_le_mul (hw2.trans (by gcongr; exact m1.trans (by gcongr))) (hh.trans (mul_le_mul_of_nonneg_left Y.S1 K00)) gn (by positivity)
          linarith
      _ = 2 * CV * smb_y a ^ 9 + (2 * CV * K0 * smb_y a ^ 101 + 32 * (1 + 4 * C₀) ^ 2 * K0 ^ 2 * smb_y a ^ 100) * mn ^ 2 := by ring
      _ ≤ 2 * CV * smb_y a ^ 10 + (2 * CV * K0 * smb_y a ^ 102 + 32 * (1 + 4 * C₀) ^ 2 * K0 ^ 2 * smb_y a ^ 102) * mn ^ 2 := by gcongr <;> norm_num
      _ = 2 * CV * smb_y a ^ 10 + (2 * CV * K0 + 32 * (1 + 4 * C₀) ^ 2 * K0 ^ 2) * (smb_y a ^ 102 * mn ^ 2) := by ring
      _ ≤ c * smb_y a ^ 10 + c * (smb_y a ^ 102 * mn ^ 2) := by
          have v1 : 0 ≤ 2 * CV * K0 := by positivity
          have v2 : 0 ≤ 32 * (1 + 4 * C₀) ^ 2 * K0 ^ 2 := by positivity
          have v3 : 0 ≤ CV * (1 + K0 ^ 3) := by positivity
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) (mul_le_mul_of_nonneg_right ?_ (by positivity))
          · linarith
          · linarith
      _ ≤ c ^ 2 * smb_y a ^ 10 + c ^ 2 * (smb_y a ^ 102 * mn ^ 2) := by gcongr
      _ ≤ (c * (smb_y a ^ 5 + smb_y a ^ 51 * mn)) ^ 2 := by
          have : 0 ≤ c ^ 2 * (2 * smb_y a ^ 5 * (smb_y a ^ 51 * mn)) := by positivity
          have e : (c * (smb_y a ^ 5 + smb_y a ^ 51 * mn)) ^ 2 = c ^ 2 * (smb_y a ^ 5) ^ 2 + c ^ 2 * ((smb_y a ^ 51) ^ 2 * mn ^ 2) + c ^ 2 * (2 * smb_y a ^ 5 * (smb_y a ^ 51 * mn)) := by ring
          rw [e, ← pow_mul, ← pow_mul, show 5 * 2 = 10 by norm_num, show 51 * 2 = 102 by norm_num]; linarith
      _ = _ := by unfold smc_vx; rfl
  · refine (G1 x hx).trans ?_
    have o1 : min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4) ≤ K0 ^ 2 / smb_y a ^ 116 := by
      refine (min_le_right _ _).trans ?_
      have h1 : smb_y a ^ 250 ≤ (1 + F.nr a x) ^ 4 := by
        calc smb_y a ^ 250 = sm_A a ^ 4 := by rw [show sm_A a ^ 4 = (sm_A a ^ 2) ^ 2 by ring, eA, ← pow_mul]
          _ ≤ _ := by gcongr; linarith
      have z0 : 0 ≤ F.zs a := by linarith [Y.z1]
      calc _ ≤ (K0 * smb_y a ^ 67) ^ 2 / smb_y a ^ 250 := by gcongr; exact Y.z2
        _ = K0 ^ 2 * smb_y a ^ 134 / (smb_y a ^ 134 * smb_y a ^ 116) := by rw [mul_pow, ← pow_mul, ← pow_add]
        _ = _ := by field_simp
    have Vx : smc_Vx F a t x ≤ smb_y a ^ 8 * (1 + K0 ^ 3) := by
      unfold smc_Vx; rw [Ri]
      have h1 : (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4) ≤ K0 ^ 3 := by
        calc _ ≤ K0 * smb_y a ^ 100 * (K0 ^ 2 / smb_y a ^ 116) := by
              refine mul_le_mul Y.S1 o1 (le_min zero_le_one ?_) (by positivity)
              have := smb_nr0 x; positivity
          _ = K0 ^ 3 / smb_y a ^ 16 := by rw [show 116 = 100 + 16 by norm_num, pow_add]; field_simp
          _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ y1)
      have h2 : K0 ^ 3 ≤ smb_y a ^ 8 * K0 ^ 3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ y1)
      linarith
    calc _ ≤ CV * smb_y a * (smb_y a ^ 8 * (1 + K0 ^ 3)) := by gcongr
      _ = CV * (1 + K0 ^ 3) * smb_y a ^ 9 := by ring
      _ ≤ _ := by
          have v1 : 0 ≤ 2 * CV * (1 + K0) := by positivity
          have v2 : 0 ≤ 32 * (1 + 4 * C₀) ^ 2 * K0 ^ 2 := by positivity
          gcongr; linarith
  · have o := smb_Om_pos x
    have v1 : 0 ≤ 2 * CV * (1 + K0) := by positivity
    have v2 : 0 ≤ 32 * (1 + 4 * C₀) ^ 2 * K0 ^ 2 := by positivity
    have v3 : 0 ≤ CV * (1 + K0 ^ 3) := by positivity
    gcongr; linarith
end Rg
