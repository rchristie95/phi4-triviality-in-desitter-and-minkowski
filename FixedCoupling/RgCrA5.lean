import FixedCoupling.RgCrA4
import FixedCoupling.RgStDef4
/-!
# Package COEF, part 5: the sums `9 ∑ w_j²`

`crA_sb`: `|9 ∑ w_j² - β' j| ≤ T` with `T` depending on `L` and the cutoff only. `crA_low`: the lower bound (A1).
-/
open MeasureTheory Filter Topology Polynomial
open scoped Real
namespace Rg

/-- `w_j(0,x)` for `a_Δ = 0`. -/
lemma crA_w_eq {Nc : ℕ} (hN : 2 ≤ Nc) (L N j : ℕ) [NeZero L] {σ : ℝ} (hσ : 0 ≤ σ) (m2 : ℝ) (x : norm_Site 4 (L ^ N)) :
    st_wj Nc L N j σ 0 m2 0 x = cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit (L ^ N)) 0 m2 0 (cov_Tj L σ j) x := by
  rw [st_wj_eq hN L N j hσ]; beta_reduce; rw [sub_zero]

section
variable {N : ℕ} {h f : ℝ → ℝ}
lemma crA_ss (H : cov_Cut N h f) (n : ℕ) [NeZero n] (m2 : ℝ) {S1 S2 T1 T2 : ℝ} (h1 : 0 ≤ S1) (h2 : 0 ≤ T1) (h3 : 0 ≤ S2) (h4 : 0 ≤ T2)
    (hn : 2 * (S2 + T2) < n) :
    ∑ x, cov_Gam h f (cov_unit n) 0 m2 S1 S2 x * cov_Gam h f (cov_unit n) 0 m2 T1 T2 x = ((2 * π) ^ 4)⁻¹ * ∫ s in cov_box4,
      (crA_Q h f S1 S2).eval (cov_sym (1/7) m2 s) * (crA_Q h f T1 T2).eval (cov_sym (1/7) m2 s) := by
  simp only [crA_Q_ker H _ _ h1, crA_Q_ker H _ _ h2]
  refine crA_pars n m2 _ _ ?_
  have a1 := crA_Q_deg h f (T1 := S1) h3
  have a2 := crA_Q_deg h f (T1 := T1) h4
  have : (2 * (((crA_Q h f S1 S2).natDegree : ℝ) + ((crA_Q h f T1 T2).natDegree : ℝ))) < n := by linarith
  exact_mod_cast this

lemma crA_ss_nonneg (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) (n : ℕ) [NeZero n] {m2 : ℝ} (hm : 0 ≤ m2) (hm1 : m2 ≤ 1)
    {S1 S2 T1 T2 : ℝ} (h1 : 0 ≤ S1) (h2 : 0 ≤ T1) (h3 : 0 ≤ S2) (h4 : 0 ≤ T2) (hn : 2 * (S2 + T2) < n) :
    0 ≤ ∑ x, cov_Gam h f (cov_unit n) 0 m2 S1 S2 x * cov_Gam h f (cov_unit n) 0 m2 T1 T2 x := by
  rw [crA_ss H n m2 h1 h2 h3 h4 hn]
  refine mul_nonneg (by positivity) (setIntegral_nonneg cov_box4_meas fun p _ => ?_)
  have hs : 0 ≤ cov_sym (1/7) m2 p ∧ cov_sym (1/7) m2 p ≤ 4 := by simpa using cov_sym_mem (aD := 0) (by norm_num) hm hm1 p
  exact mul_nonneg (crA_Q_nonneg H hN h0 h1 hs.1 hs.2) (crA_Q_nonneg H hN h0 h2 hs.1 hs.2)
end

/-- The scales: what is used of `σ`, `m²`, `j < N`. -/
lemma crA_scale {L N j : ℕ} (hL : 81 ≤ L) {σ m2 : ℝ} (hj : j < N) (h1 : (L : ℝ)⁻¹ < σ) (h2 : σ ≤ 1) (h4 : m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹) :
    0 < σ ∧ 0 ≤ cov_Tj L σ j ∧ cov_Tj L σ j ≤ (L : ℝ) ^ j / 2 ∧ 81 * (L : ℝ) ^ j ≤ ((L ^ N : ℕ) : ℝ) ∧ m2 ≤ 1 ∧
      m2 * ((L : ℝ) ^ j) ^ 2 ≤ 1 / 81 ∧ 1 ≤ σ * L := by
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  have hσ : 0 < σ := (inv_pos.2 hL0).trans h1
  have hj1 : (1:ℝ) ≤ (L:ℝ) ^ j := one_le_pow₀ (by linarith)
  have hN : 81 * (L : ℝ) ^ j ≤ (L : ℝ) ^ N := by
    calc _ ≤ (L:ℝ) * (L:ℝ) ^ j := by gcongr
      _ = (L:ℝ) ^ (j + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hj
  have hN1 : (1:ℝ) ≤ (L:ℝ) ^ N := by linarith
  have h5 : m2 ≤ 1 := h4.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  refine ⟨hσ, mom_Tj_nonneg hL0.le hσ.le j, ?_, by push_cast; exact hN, h5, ?_, ?_⟩
  · unfold cov_Tj; split_ifs
    · positivity
    · have : σ * (L:ℝ) ^ j ≤ (L:ℝ) ^ j := mul_le_of_le_one_left (by positivity) h2
      linarith
  · have h6 : m2 * ((L : ℝ) ^ j) ^ 2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ * ((L : ℝ) ^ j) ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
    refine h6.trans ?_
    rw [pow_mul', inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_self_le_mul_self (by positivity) hN]
  · have := mul_lt_mul_of_pos_right h1 hL0
    rw [inv_mul_cancel₀ hL0.ne'] at this; exact this.le

/-- **The sum of the `β_i` up to a constant**, uniformly in `N`, `j`, `σ`, `m²`. -/
theorem crA_sb {Nc : ℕ} (hN : 2 ≤ Nc) {L : ℕ} (hL : 81 ≤ L) : ∃ T : ℝ, 0 ≤ T ∧ ∀ (N j : ℕ) (σ m2 : ℝ), j < N → (L : ℝ)⁻¹ < σ → σ ≤ 1 →
    0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ _ : NeZero L,
    |9 * ∑ x : norm_Site 4 (L ^ N), st_wj Nc L N j σ 0 m2 0 x ^ 2 - 9 * Real.log L / (8 * π ^ 2) * j| ≤ T := by
  obtain ⟨B, hB⟩ := crA_four (cov_cut_f0 hN) hN (cov_f0_zero Nc)
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  have hl : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  refine ⟨|B| + 2 * Real.log L, by positivity, fun N j σ m2 hj h1 h2 h3 h4 _ => ?_⟩
  obtain ⟨hσ, s1, s2, s3, s4, s5, s6⟩ := crA_scale hL hj h1 h2 h4
  simp only [crA_w_eq hN L N j hσ.le]
  by_cases h0 : j = 0
  · subst h0
    simp [cov_Tj, cov_Gam]; positivity
  have hj1 : (1:ℝ) ≤ (L:ℝ) ^ j := one_le_pow₀ (by linarith)
  have hT : cov_Tj L σ j = σ * (L:ℝ) ^ j / 2 := by rw [cov_Tj, ite_eq_right h0]
  have hT1 : 1/2 ≤ cov_Tj L σ j := by
    have : (L:ℝ) ≤ (L:ℝ) ^ j := le_self_pow₀ (by linarith) h0
    rw [hT]; nlinarith
  have hb := hB (cov_Tj L σ j) m2 hT1 h3 s4 (by
    have : cov_Tj L σ j ^ 2 ≤ ((L:ℝ) ^ j) ^ 2 := pow_le_pow_left₀ s1 (by linarith) 2
    nlinarith)
  rw [← crA_ss (cov_cut_f0 hN) (L ^ N) m2 le_rfl le_rfl s1 s1 (by linarith)] at hb
  have hlT : Real.log (cov_Tj L σ j) = Real.log σ + j * Real.log L - Real.log 2 := by
    rw [hT, Real.log_div (by positivity) (by norm_num), Real.log_mul hσ.ne' (by positivity), Real.log_pow]
  rw [hlT] at hb
  have g1 : Real.log σ ≤ 0 := Real.log_nonpos hσ.le h2
  have g2 : -Real.log L ≤ Real.log σ := by
    have := Real.log_nonneg s6
    rw [Real.log_mul hσ.ne' hL0.ne'] at this; linarith
  have g3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have g4 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
  have k5 : 9 / (8 * π ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have k6 : 0 ≤ 9 / (8 * π ^ 2) := by positivity
  have k7 : |9 / (8 * π ^ 2) * (Real.log σ - Real.log 2)| ≤ 2 * Real.log L := by
    rw [abs_mul, abs_of_nonneg k6]
    have : |Real.log σ - Real.log 2| ≤ 2 * Real.log L := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (Real.log σ - Real.log 2)]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (hb.trans (le_abs_self B)) k7))
  congr 1
  simp only [sq]; ring

/-! ### (A1) -/
/-- The number of points of the torus with small coordinates. -/
lemma crA_card (n : ℕ) [NeZero n] (R : ℕ) :
    ((Finset.univ.filter fun x : Fin 4 → ZMod n => cov_len x ≤ R).card : ℝ) ≤ (2 * R + 1) ^ 4 := by
  have h1 : (Finset.univ.filter fun x : Fin 4 → ZMod n => cov_len x ≤ R).card ≤
      (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(R:ℤ)) R).card := by
    refine Finset.card_le_card_of_injOn (fun x i => (x i).valMinAbs) (fun x hx => ?_) (fun x _ y _ hxy => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have h2 : ((x i).valMinAbs.natAbs) ≤ cov_len x :=
        Finset.single_le_sum (f := fun i => (x i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have := hx.2
      rw [Finset.mem_Icc]; beta_reduce; omega
    · funext i
      have h3 : (x i).valMinAbs = (y i).valMinAbs := congrFun hxy i
      rw [← ZMod.coe_valMinAbs (x i), h3, ZMod.coe_valMinAbs]
  have h2 : (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(R:ℤ)) R).card = (2 * R + 1) ^ 4 := by
    rw [Fintype.card_piFinset]; simp
    congr 1; omega
  rw [h2] at h1; exact_mod_cast h1

theorem crA_low {Nc : ℕ} (hN : 2 ≤ Nc) {L : ℕ} (hL : 81 ≤ L) : ∃ c : ℝ, 0 < c ∧ ∀ (N j : ℕ) (σ m2 : ℝ), j + 1 < N → (L : ℝ)⁻¹ < σ → σ ≤ 1 →
    0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ _ : NeZero L,
    c ≤ ∑ x : norm_Site 4 (L ^ N), (st_wj Nc L N (j + 1) σ 0 m2 0 x ^ 2 - st_wj Nc L N j σ 0 m2 0 x ^ 2) := by
  obtain ⟨c, hc, hC⟩ := crA_Q_low hN
  have H := cov_cut_f0 hN
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  refine ⟨(c / 8) ^ 2 / (81 * (L:ℝ) ^ 4), by positivity, fun N j σ m2 hj h1 h2 h3 h4 _ => ?_⟩
  obtain ⟨hσ, s1, s2, s3, s4, s5, s6⟩ := crA_scale hL hj h1 h2 h4
  obtain ⟨-, r1, r2, r3, -, r5, -⟩ := crA_scale hL (by omega : j < N) h1 h2 h4
  have hm := (st_Tj_mono (L := L) hσ.le j).2
  set T := cov_Tj L σ j
  set T' := cov_Tj L σ (j + 1) with hT'
  have hP : (0:ℝ) < (L:ℝ) ^ j := by positivity
  set w : norm_Site 4 (L ^ N) → ℝ := cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit (L ^ N)) 0 m2 0 T with hw
  set G : norm_Site 4 (L ^ N) → ℝ := cov_Gam (st_cuth Nc) (cov_f0 Nc) (cov_unit (L ^ N)) 0 m2 T T' with hG
  have hadd : ∀ x, st_wj Nc L N (j + 1) σ 0 m2 0 x = w x + G x := fun x => by
    rw [crA_w_eq hN L N (j + 1) hσ.le, st_Gam_add H _ 0 m2 le_rfl r1 hm]
  simp only [hadd, crA_w_eq hN L N j hσ.le]
  have e1 : ∑ x, ((w x + G x) ^ 2 - w x ^ 2) = ∑ x, G x ^ 2 + 2 * ∑ x, G x * w x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : 0 ≤ ∑ x, G x * w x := crA_ss_nonneg H hN (cov_f0_zero Nc) (L ^ N) h3 s4 r1 le_rfl s1 r1 (by linarith)
  change _ ≤ ∑ x, ((w x + G x) ^ 2 - w x ^ 2)
  rw [e1]
  -- the sum of `Γ`
  have e3 : ∑ x, G x = (crA_Q (st_cuth Nc) (cov_f0 Nc) T T').eval (1/7 * m2) := by
    simp only [hG, crA_Q_ker H _ _ r1]; exact crA_sum _ _ _ _
  have e4 : c * (T' ^ 2 - T ^ 2) ≤ ∑ x, G x := by
    rw [e3]
    refine hC T T' _ r1 hm (by positivity) (by linarith) ?_
    have : (T' * √(1/7 * m2)) ^ 2 ≤ (1/2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : T' ^ 2 ≤ ((L:ℝ) ^ (j + 1)) ^ 2 := pow_le_pow_left₀ s1 (by linarith [pow_pos hL0 (j + 1)]) 2
      nlinarith
    exact le_of_sq_le_sq this (by norm_num)
  have e5 : ((L:ℝ) ^ j) ^ 2 / 8 ≤ T' ^ 2 - T ^ 2 := by
    have t1 : T' = σ * (L:ℝ) ^ j * L / 2 := by rw [hT', cov_Tj, ite_eq_right (Nat.succ_ne_zero j), pow_succ]; ring
    have t2 : T ≤ σ * (L:ℝ) ^ j / 2 := by
      simp only [T, cov_Tj]; split_ifs
      · positivity
      · exact le_rfl
    have t3 : T ^ 2 ≤ (σ * (L:ℝ) ^ j / 2) ^ 2 := pow_le_pow_left₀ r1 t2 2
    have t4 : 1 ≤ (σ * L) ^ 2 := one_le_pow₀ s6
    have t5 : σ ^ 2 ≤ (σ * L) ^ 2 / 2 := by
      have : (2:ℝ) ≤ L ^ 2 := by nlinarith
      rw [mul_pow]; nlinarith [sq_nonneg σ]
    have t6 : 0 < ((L:ℝ) ^ j) ^ 2 := by positivity
    rw [t1]
    have t7 : ((L:ℝ) ^ j) ^ 2 * (1/2) ≤ ((L:ℝ) ^ j) ^ 2 * ((σ * L) ^ 2 - σ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) t6.le
    nlinarith
  have e6 : c / 8 * ((L:ℝ) ^ j) ^ 2 ≤ ∑ x, G x := by nlinarith
  -- Cauchy-Schwarz
  set S := Finset.univ.filter fun x : norm_Site 4 (L ^ N) => cov_len x ≤ L ^ (j + 1) with hS
  have hsup : ∀ x, x ∉ S → G x = 0 := fun x hx => by
    refine cov_Gam_range cov_len_ok 0 m2 r1 x ?_
    rw [hS, Finset.mem_filter] at hx
    have hx' : L ^ (j + 1) ≤ cov_len x := by by_contra h; exact hx ⟨Finset.mem_univ _, by omega⟩
    have : (((L ^ (j + 1) : ℕ)) : ℝ) ≤ cov_len x := by exact_mod_cast hx'
    push_cast at this
    linarith [pow_pos hL0 (j + 1)]
  have e7 : ∑ x, G x = ∑ x ∈ S, G x := (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hsup x hx).symm
  have e8 : (∑ x, G x) ^ 2 ≤ S.card * ∑ x, G x ^ 2 := by
    rw [e7]
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have e9 : (S.card : ℝ) ≤ 81 * ((L:ℝ) ^ 4 * (((L:ℝ) ^ j) ^ 2) ^ 2) := by
    refine (crA_card (L ^ N) (L ^ (j + 1))).trans ?_
    have : (1:ℝ) ≤ (L:ℝ) ^ (j + 1) := one_le_pow₀ (by linarith)
    push_cast
    calc _ ≤ (3 * (L:ℝ) ^ (j + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by rw [pow_succ]; ring
  have e10 : 0 ≤ ∑ x, G x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have e11 : (c / 8 * ((L:ℝ) ^ j) ^ 2) ^ 2 ≤ 81 * ((L:ℝ) ^ 4 * (((L:ℝ) ^ j) ^ 2) ^ 2) * ∑ x, G x ^ 2 :=
    (pow_le_pow_left₀ (by positivity) e6 2).trans (e8.trans (mul_le_mul_of_nonneg_right e9 e10))
  have e12 : (c / 8) ^ 2 / (81 * (L:ℝ) ^ 4) ≤ ∑ x, G x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 < (((L:ℝ) ^ j) ^ 2) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ this
    calc _ = (c / 8 * ((L:ℝ) ^ j) ^ 2) ^ 2 := by ring
      _ ≤ _ := e11
      _ = _ := by ring
  linarith

end Rg
