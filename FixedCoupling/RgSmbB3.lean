import FixedCoupling.RgSmbA17
/-!
# P5, part 3: the direction `u_x` of the local propagator at the radius `ρ = R_b/a`

`smb_Lq` : what is used of `sm_LP`; `smb_LPl.u_dir`, `smb_Hw` : the majorant `H` of `u_x` and `∑ W H ≤ C ρ² W(x)` for slowly varying `W`; `smb_LPl.u_ph`; row and column sums.
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
variable {F : sm_Fam} {a : ℝ}

structure smb_Lq (F : sm_Fam) (a C ρ : ℝ) (J u : F.Site a → F.Site a → ℝ) : Prop extends smb_LPl F a C ρ J u where
  J0 : ∀ x y, 0 ≤ J x y
  J1 : ∀ x, ∑ y, J x y ≤ 2
  trJ : ∀ x y z, J (x + z) (y + z) = J x y
  uc : ∀ x, |u x x - F.C1 a 0 0| ≤ C / ρ ^ 2
  ul : ∀ x, ∑ y, |∑ μ : Fin 4, st_L μ (u x) y| ≤ C

lemma smb_lq {R C : ℝ} {J u : F.Site a → F.Site a → ℝ} (H : sm_LP F a R C J u) (P2 : 2 ≤ F.q.P) (a0 : 0 < a) (s1 : 1 ≤ smb_s F a) (Ra : a ≤ R) (C1 : 1 ≤ C) (sd : C * R ^ 2 ≤ F.side a ^ 2) (s0 : 0 < F.side a) :
    smb_Lq F a C (R / a) J u where
  tosmb_LPl := smb_lp H P2 a0 s1 Ra C1
  J0 := H.J0
  J1 x := by
    have h := (abs_le.1 (H.Jm x)).2
    have : C * R ^ 2 / F.side a ^ 2 ≤ 1 := (div_le_one (by positivity)).2 sd
    linarith
  trJ := H.trJ
  uc x := (H.uc x).trans (le_of_eq (by rw [div_pow]; field_simp))
  ul x := by
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (H.ul x)
    rw [← abs_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun μ _ => ?_
    unfold st_L; ring

variable {C ρ : ℝ} {J u : F.Site a → F.Site a → ℝ}

lemma smb_tr0 {n : ℕ} [NeZero n] {f : norm_Site 4 n → norm_Site 4 n → ℝ} (h : ∀ x y z, f (x + z) (y + z) = f x y) (x y : norm_Site 4 n) : f x y = f 0 (y - x) := by
  have := h 0 (y - x) x
  rwa [zero_add, sub_add_cancel] at this
lemma smb_row {n : ℕ} [NeZero n] {f : norm_Site 4 n → norm_Site 4 n → ℝ} (h : ∀ x y z, f (x + z) (y + z) = f x y) (φ : ℝ → ℝ) (x : norm_Site 4 n) : ∑ y, φ (f x y) = ∑ z, φ (f 0 z) := by
  rw [← smb_shift (fun z => φ (f 0 z)) x]
  exact sum_congr rfl fun y _ => by rw [smb_tr0 h x y]
lemma smb_colm {n : ℕ} [NeZero n] {f : norm_Site 4 n → norm_Site 4 n → ℝ} (h : ∀ x y z, f (x + z) (y + z) = f x y) (φ : ℝ → ℝ) (y : norm_Site 4 n) : ∑ x, φ (f x y) = ∑ z, φ (f 0 z) := by
  rw [← Equiv.sum_comp (Equiv.subLeft y) fun z => φ (f 0 z)]
  exact sum_congr rfl fun x _ => by rw [smb_tr0 h x y]; rfl

lemma smb_LPl.u_row (H : smb_LPl F a C ρ J u) (s1 : 1 ≤ smb_s F a) (x : F.Site a) : ∑ y, |u x y| ≤ 16000 * C ^ 3 * ρ ^ 2 := (smb_row H.tru (fun r => |r|) x).trans_le (H.u_sum s1)
lemma smb_LPl.u_colm (H : smb_LPl F a C ρ J u) (s1 : 1 ≤ smb_s F a) (y : F.Site a) : ∑ x, |u x y| ≤ 16000 * C ^ 3 * ρ ^ 2 := (smb_colm H.tru (fun r => |r|) y).trans_le (H.u_sum s1)
lemma smb_Lq.J_colm (H : smb_Lq F a C ρ J u) (y : F.Site a) : ∑ x, J x y ≤ 2 := (smb_colm H.trJ (fun r => r) y).trans_le (by simpa using H.J1 0)
/-- `(u_x, J_x) ≤ C/ρ²`. -/
lemma smb_Lq.ju (H : smb_Lq F a C ρ J u) (s1 : 1 ≤ smb_s F a) (x : F.Site a) : |∑ y, J x y * u x y| ≤ 16000 * C ^ 4 / ρ ^ 2 := by
  have C1 := H.C1; have ρ1 := H.ρ1
  calc _ ≤ ∑ y, C / ρ ^ 4 * |u x y| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (H.jb x y) (abs_nonneg _))
    _ ≤ C / ρ ^ 4 * (16000 * C ^ 3 * ρ ^ 2) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (H.u_row s1 x) (by positivity)
    _ = _ := by field_simp
/-- `|u_x(y)| ≤ C/s²`. -/
lemma smb_LPl.u_sup (H : smb_LPl F a C ρ J u) (s1 : 1 ≤ smb_s F a) (x y : F.Site a) : |u x y| ≤ C / (smb_s F a : ℝ) ^ 2 := by
  have h := H.ud 0 (Nat.zero_le _) Fin.elim0 x y
  simp only [norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, pow_zero, one_mul] at h
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast s1
  have C1 := H.C1
  exact h.trans (div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ s0.le (le_max_left _ _) 2))

/-- The majorant of `u_x`. -/
noncomputable def smb_H (C ρ : ℝ) (P s : ℕ) {n : ℕ} [NeZero n] (x y : norm_Site 4 n) : ℝ := smb_c4 C P 1 * smb_h ρ⁻¹ s (y - x)
lemma smb_H_nn {C ρ : ℝ} (C0 : 0 ≤ C) {P s : ℕ} {n : ℕ} [NeZero n] (x y : norm_Site 4 n) : 0 ≤ smb_H C ρ P s x y := mul_nonneg (by unfold smb_c4; positivity) (smb_h_nn _ _ _)

theorem smb_LPl.u_dir (H : smb_LPl F a C ρ J u) (s1 : 1 ≤ smb_s F a) (as : (200 * smb_s F a : ℝ) ≤ ρ) (x : F.Site a) : sh_SmDir (F.par a) (F.m a) (u x) (smb_H C ρ F.q.P (smb_s F a) x) := by
  have s1' : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast s1
  have C1 := H.C1
  have ρ1 := H.ρ1
  have ρ0 : 0 < ρ := by linarith
  have i0 : 0 < ρ⁻¹ := inv_pos.2 ρ0
  have i1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ρ1
  have as' : ρ⁻¹ * smb_s F a ≤ 1 / 200 := by rw [inv_mul_le_iff₀ ρ0]; linarith
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have c0 : 0 < smb_c4 C F.q.P 1 := by unfold smb_c4; positivity
  refine ⟨fun y y' => ?_, fun n hn w y => ?_⟩
  · rw [es]; unfold smb_H
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ c0.le
    have := smb_h_slow i0 (by linarith) as' (y - x) (y' - x)
    rwa [sub_sub_sub_cancel_right] at this
  · rw [es]; unfold smb_H
    by_cases h0 : norm_diffs w (u x) y = 0
    · rw [h0, abs_zero, mul_zero]; exact mul_nonneg c0.le (smb_h_nn _ _ _)
    obtain ⟨z, hz, hu⟩ := smb_diffs_loc w (u x) y h0
    have d1 := H.us x z hu
    have d2 : (cov_len (y - z) : ℝ) ≤ 4 * F.q.P := by
      have := smb_len_cu (smb_cu_symm.1 hz)
      exact_mod_cast this.trans (Nat.mul_le_mul_left 4 hn)
    have d3 : (cov_len (y - x) : ℝ) ≤ cov_len (y - z) + cov_len (z - x) := by
      have := cov_len_ok.add (y - z) (z - x)
      rw [sub_add_sub_cancel] at this; exact_mod_cast this
    have d4 : ρ⁻¹ * cov_len (y - x) ≤ C * 1 + 4 * F.q.P := by
      have h1 : ρ⁻¹ * cov_len (y - x) ≤ ρ⁻¹ * (4 * F.q.P + C * ρ) := mul_le_mul_of_nonneg_left (by linarith) i0.le
      have h2 : ρ⁻¹ * (4 * F.q.P) ≤ 1 * (4 * (F.q.P : ℝ)) := mul_le_mul_of_nonneg_right i1 (by positivity)
      have h3 : ρ⁻¹ * (C * ρ) = C := by field_simp
      rw [mul_add, h3] at h1; linarith
    refine (H.ud n hn w x y).trans ?_
    set d : ℝ := (cov_len (y - x) : ℝ) with hd
    have m0 : 0 < max (smb_s F a : ℝ) d := lt_max_of_lt_left (by linarith)
    have m1 : max (400 * (smb_s F a : ℝ)) d ≤ 400 * max (smb_s F a : ℝ) d := by
      rw [mul_max_of_nonneg _ _ (by norm_num)]; exact max_le_max le_rfl (by have : 0 ≤ d := Nat.cast_nonneg _; linarith)
    have m2 : 0 < max (400 * (smb_s F a : ℝ)) d := lt_max_of_lt_left (by linarith)
    unfold smb_h smb_c4
    rw [← hd]
    calc C / max (smb_s F a : ℝ) d ^ 2 = C * 160000 * ((400 * max (smb_s F a : ℝ) d) ^ 2)⁻¹ * 1 := by field_simp; norm_num
      _ ≤ C * 160000 * (max (400 * (smb_s F a : ℝ)) d ^ 2)⁻¹ * (Real.exp (C * 1 + 4 * F.q.P) * Real.exp (-(ρ⁻¹ * d))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ m2.le m1 2)) (by positivity)) ?_ zero_le_one (by positivity)
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      _ = _ := by ring

/-- The size of the direction in the norm of the typical fields. -/
theorem smb_LPl.u_ph (H : smb_LPl F a C ρ J u) (s1 : 1 ≤ smb_s F a) (x : F.Site a) {v : ℝ} (v0 : 0 < v) : sh_Ph (F.par a) (F.m a) (v / smb_s F a) (u x) ≤ C / (v * smb_s F a) := by
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast s1
  have C1 := H.C1
  have h0 : 0 < v / (smb_s F a : ℝ) := by positivity
  have hh : (v / (smb_s F a : ℝ)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 h0).ne'
  unfold sh_Ph
  rw [norm_Phi_le_iff hh _ (by positivity)]
  intro n hn w y
  rw [Real.coe_toNNReal _ h0.le]
  have e : C / (v * smb_s F a) * (v / smb_s F a) = C / (smb_s F a : ℝ) ^ 2 := by field_simp
  rw [e]
  change (smb_s F a : ℝ) ^ n * |norm_diffs w (u x) y| ≤ _
  exact (H.ud n hn w x y).trans (div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ s0.le (le_max_left _ _) 2))

lemma smb_h_w {n : ℕ} [NeZero n] {a ρ s : ℝ} (a0 : 0 < a) (ρ0 : 0 < ρ) (h : a * ρ ≤ 1) (z : norm_Site 4 n) : (1 + a * cov_len z) ^ 4 * smb_h ρ⁻¹ s z ≤ 768 * smb_h (2 * ρ)⁻¹ s z := by
  set d : ℝ := (cov_len z : ℝ) with hd
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  have h1 : a * d ≤ d / ρ := by rw [le_div_iff₀ ρ0]; nlinarith
  set v := d / ρ with hv
  have v0 : 0 ≤ v := by positivity
  have h2 : (1 + v) ^ 4 ≤ 768 * Real.exp (v / 2) := by
    have := Real.pow_div_factorial_le_exp ((1 + v) / 2) (by positivity) 4
    have e1 : Real.exp ((1 + v) / 2) = Real.exp (1 / 2) * Real.exp (v / 2) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h3 : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      exact (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 h3
    rw [e1] at this
    have e4 : ((1 + v) / 2) ^ 4 / (Nat.factorial 4 : ℝ) = (1 + v) ^ 4 / 384 := by norm_num [Nat.factorial]; ring
    rw [e4, div_le_iff₀ (by norm_num)] at this
    nlinarith [mul_le_mul_of_nonneg_right e2 (Real.exp_pos (v / 2)).le]
  unfold smb_h
  rw [← hd]
  have e3 : Real.exp (-(ρ⁻¹ * d)) = Real.exp (-(v / 2)) * Real.exp (-((2 * ρ)⁻¹ * d)) := by rw [← Real.exp_add]; congr 1; rw [hv]; field_simp; ring
  have e5 : Real.exp (v / 2) * Real.exp (-(v / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h5 : (1 + a * d) ^ 4 ≤ 768 * Real.exp (v / 2) := (pow_le_pow_left₀ (by positivity) (by linarith) 4).trans h2
  calc _ ≤ 768 * Real.exp (v / 2) * ((max (400 * s) d ^ 2)⁻¹ * Real.exp (-(ρ⁻¹ * d))) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = 768 * (Real.exp (v / 2) * Real.exp (-(v / 2))) * ((max (400 * s) d ^ 2)⁻¹ * Real.exp (-((2 * ρ)⁻¹ * d))) := by rw [e3]; ring
    _ = _ := by rw [e5, mul_one]

/-- The constant. -/
noncomputable def smb_c7 (C Cω : ℝ) (P : ℕ) : ℝ := smb_c4 C P 1 * Cω * (768 * (8 * 10 ^ 7))
/-- `∑ W H ≤ C ρ² W(x)`. -/
lemma smb_Hw {n : ℕ} [NeZero n] {C a ρ Cω : ℝ} {P s : ℕ} (C0 : 0 ≤ C) (a0 : 0 < a) (ρ1 : 1 ≤ ρ) (h : a * ρ ≤ 1) (s1 : 1 ≤ s) (Cω0 : 0 ≤ Cω) {W : norm_Site 4 n → ℝ} (W0 : ∀ x, 0 ≤ W x)
    (hW : ∀ x y, W y ≤ Cω * (1 + a * cov_len (y - x)) ^ 4 * W x) (x : norm_Site 4 n) : ∑ y, W y * smb_H C ρ P s x y ≤ smb_c7 C Cω P * ρ ^ 2 * W x := by
  have ρ0 : 0 < ρ := by linarith
  have c0 : 0 ≤ smb_c4 C P 1 := by unfold smb_c4; positivity
  have h1 := smb_h_sum (n := n) (a := (2 * ρ)⁻¹) (s := s) (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by exact_mod_cast s1)
  rw [← smb_shift _ x] at h1
  calc _ ≤ ∑ y, smb_c4 C P 1 * Cω * W x * (768 * smb_h (2 * ρ)⁻¹ s (y - x)) := sum_le_sum fun y _ => by
        unfold smb_H
        have h2 := smb_h_w (s := s) a0 ρ0 h (y - x)
        have hh := smb_h_nn ρ⁻¹ s (y - x)
        calc _ ≤ Cω * (1 + a * cov_len (y - x)) ^ 4 * W x * (smb_c4 C P 1 * smb_h ρ⁻¹ s (y - x)) := mul_le_mul_of_nonneg_right (hW x y) (mul_nonneg c0 hh)
          _ = smb_c4 C P 1 * Cω * W x * ((1 + a * cov_len (y - x)) ^ 4 * smb_h ρ⁻¹ s (y - x)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg c0 Cω0) (W0 x))
    _ = smb_c4 C P 1 * Cω * W x * 768 * ∑ y, smb_h (2 * ρ)⁻¹ s (y - x) := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ ≤ smb_c4 C P 1 * Cω * W x * 768 * (2 * 10 ^ 7 / (2 * ρ)⁻¹ ^ 2) := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (mul_nonneg c0 Cω0) (W0 x)) (by norm_num))
    _ = _ := by unfold smb_c7; field_simp; ring
end Rg
