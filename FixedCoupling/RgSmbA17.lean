import FixedCoupling.RgSmbA16
/-!
# P4, part 17: the local propagator in lattice units; the direction `U = ∑ β_x u_x`

`smb_LPl` : what is used of `sm_LP`, `ρ = R/a`. `smb_U_dir` : `sh_SmDir` with `∑ H ≤ C/a²`; `smb_U_ph` : `|U|_Φ ≤ C/(u s)`; `smb_U_β` : `(U,β) ≤ C/r²`; `smb_u_sum` : `∑ |u_0| ≤ C ρ²`.
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
variable {F : sm_Fam} {a : ℝ}

structure smb_LPl (F : sm_Fam) (a C ρ : ℝ) (J u : F.Site a → F.Site a → ℝ) : Prop where
  C1 : 1 ≤ C
  ρ1 : 1 ≤ ρ
  eq : ∀ x y, (F.C1 a)⁻¹.mulVec (u x) y = (if y = x then 1 else 0) - J x y
  jb : ∀ x y, |J x y| ≤ C / ρ ^ 4
  js : ∀ x y, J x y ≠ 0 → (cov_len (y - x) : ℝ) ≤ C * ρ
  tru : ∀ x y z, u (x + z) (y + z) = u x y
  us : ∀ x y, u x y ≠ 0 → (cov_len (y - x) : ℝ) ≤ C * ρ
  ud : ∀ n ≤ F.q.P, ∀ (w : Fin n → Fin 4 × Bool) (x y : F.Site a), (smb_s F a : ℝ) ^ n * |norm_diffs w (u x) y| ≤ C / max (smb_s F a : ℝ) (cov_len (y - x)) ^ 2

lemma smb_lp {R C : ℝ} {J u : F.Site a → F.Site a → ℝ} (H : sm_LP F a R C J u) (P2 : 2 ≤ F.q.P) (a0 : 0 < a) (s1 : 1 ≤ smb_s F a) (Ra : a ≤ R) (C1 : 1 ≤ C) : smb_LPl F a C (R / a) J u := by
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast s1
  have R0 : 0 < R := by linarith
  have Le : F.Li a = a * smb_s F a := by unfold sm_Fam.Li smb_s; push_cast; rfl
  have ds : ∀ x y, F.dst a x y = a * cov_len (y - x) := fun x y => rfl
  refine ⟨C1, (one_le_div₀ a0).2 Ra, H.eq, fun x y => ?_, fun x y h => ?_, H.tru, fun x y h => ?_, fun n hn w x y => ?_⟩
  · have := H.Jd 0 (by omega) Fin.elim0 x y
    simp only [norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, add_zero] at this
    refine this.trans (le_of_eq ?_); rw [div_pow, div_pow]; field_simp
  · have := H.Js x y h
    rw [ds] at this
    rw [← mul_div_assoc, le_div_iff₀ a0]; linarith
  · have := H.us x y h
    rw [ds] at this
    rw [← mul_div_assoc, le_div_iff₀ a0]; linarith
  · have h := H.ud n hn w x y
    have e1 : a * F.Lam a = (smb_s F a : ℝ)⁻¹ := by unfold sm_Fam.Lam; rw [Le]; field_simp
    have e2 : max (F.Li a) (F.dst a x y) = a * max (smb_s F a : ℝ) (cov_len (y - x)) := by rw [Le, ds, mul_max_of_nonneg _ _ a0.le]
    have m0 : 0 < max (smb_s F a : ℝ) (cov_len (y - x)) := lt_max_of_lt_left s0
    rw [e1, e2] at h
    calc _ ≤ (smb_s F a : ℝ) ^ n * (C * ((smb_s F a : ℝ)⁻¹) ^ n * a ^ 2 / (a * max (smb_s F a : ℝ) (cov_len (y - x))) ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [inv_pow]; field_simp

variable {C ρ : ℝ} {J u : F.Site a → F.Site a → ℝ}

lemma smb_max_ge {n : ℕ} [NeZero n] {s : ℝ} (s1 : 1 ≤ s) (z : norm_Site 4 n) : (1 + (cov_len z : ℝ)) / 2 ≤ max s (cov_len z) := by
  have := le_max_left s (cov_len z : ℝ); have := le_max_right s (cov_len z : ℝ); linarith

lemma smb_LPl.ub (H : smb_LPl F a C ρ J u) (s1 : 1 ≤ smb_s F a) (x y : F.Site a) : |u x y| ≤ 4 * C * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ := by
  have h := H.ud 0 (Nat.zero_le _) Fin.elim0 x y
  simp only [norm_diffs, List.ofFn_zero, List.foldr_nil, LinearMap.id_apply, pow_zero, one_mul] at h
  have s1' : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast s1
  have C1 := H.C1
  calc _ ≤ C / ((1 + (cov_len (y - x) : ℝ)) / 2) ^ 2 := h.trans (div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ (by positivity) (smb_max_ge s1' _) 2))
    _ = _ := by field_simp; norm_num

/-- `∑_y |u_x(y)| ≤ C ρ²`. -/
lemma smb_LPl.u_sum (H : smb_LPl F a C ρ J u) (s1 : 1 ≤ smb_s F a) : ∑ z, |u 0 z| ≤ 16000 * C ^ 3 * ρ ^ 2 := by
  classical
  have C1 := H.C1; have ρ1 := H.ρ1
  have Cρ : 1 ≤ C * ρ := one_le_mul_of_one_le_of_one_le C1 ρ1
  calc _ = ∑ z with (cov_len z : ℝ) < 2 * (C * ρ), |u 0 z| := by
        refine (sum_subset (filter_subset _ _) fun z _ hz => ?_).symm
        by_contra k
        have := H.us 0 z (fun h => k (by rw [h, abs_zero]))
        rw [sub_zero] at this
        exact hz (mem_filter.2 ⟨mem_univ z, by linarith⟩)
    _ ≤ ∑ z with (cov_len z : ℝ) < 2 * (C * ρ), 4 * C * ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ := sum_le_sum fun z _ => by have := H.ub s1 0 z; rwa [sub_zero] at this
    _ ≤ 4 * C * (1000 * (2 * (C * ρ)) ^ 2) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (smb_len_sum (by linarith) _ fun z hz => (mem_filter.1 hz).2) (by positivity)
    _ = _ := by ring

lemma smb_shift {n : ℕ} [NeZero n] (f : norm_Site 4 n → ℝ) (x : norm_Site 4 n) : ∑ y, f (y - x) = ∑ z, f z := Equiv.sum_comp (Equiv.subRight x) f

/-- The direction. -/
noncomputable def smb_U (r : ℕ) (u : F.Site a → F.Site a → ℝ) (y : F.Site a) : ℝ := ∑ x, smb_β r x * u x y
variable {r : ℕ}
lemma smb_U_diffs {n : ℕ} (w : Fin n → Fin 4 × Bool) (y : F.Site a) : norm_diffs w (smb_U r u) y = ∑ x, smb_β r x * norm_diffs w (u x) y := by
  have e : smb_U r u = ∑ x, smb_β r x • u x := by funext y; simp [smb_U, Finset.sum_apply]
  rw [e, map_sum, Finset.sum_apply]
  exact sum_congr rfl fun x _ => by rw [map_smul]; rfl

/-- The constant of the majorant. -/
noncomputable def smb_c4 (C : ℝ) (P : ℕ) (b : ℝ) : ℝ := C * 160000 * Real.exp (C * b + 4 * P)

theorem smb_LPl.U_dir (H : smb_LPl F a C ρ J u) (a0 : 0 < a) (a1 : a ≤ 1) (s1 : 1 ≤ smb_s F a) (as : a * smb_s F a ≤ 1 / 200) {b : ℝ} (hρ : a * ρ ≤ b) (r1 : 1 ≤ r) :
    sh_SmDir (F.par a) (F.m a) (smb_U r u) (fun y => smb_c4 C F.q.P b * ∑ x, smb_β r x * smb_h a (smb_s F a) (y - x)) ∧
      ∑ y : F.Site a, smb_c4 C F.q.P b * ∑ x : F.Site a, smb_β r x * smb_h a (smb_s F a) (y - x) ≤ smb_c4 C F.q.P b * (1.25 * 10 ^ 10) / a ^ 2 := by
  have s1' : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast s1
  have C1 := H.C1
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have c0 : 0 < smb_c4 C F.q.P b := by unfold smb_c4; positivity
  refine ⟨⟨fun x y => ?_, fun n hn w y => ?_⟩, ?_⟩
  · rw [es]; dsimp only
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ c0.le
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (smb_β_nn z)
    have := smb_h_slow a0 (by linarith) as (x - z) (y - z)
    rwa [sub_sub_sub_cancel_right] at this
  · rw [es, smb_U_diffs, mul_sum]
    have key : ∀ x, (smb_s F a : ℝ) ^ n * |norm_diffs w (u x) y| ≤ smb_c4 C F.q.P b * smb_h a (smb_s F a) (y - x) := fun x => by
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
      have d4 : a * cov_len (y - x) ≤ C * b + 4 * F.q.P := by
        have h1 : a * cov_len (y - x) ≤ a * (4 * F.q.P + C * ρ) := mul_le_mul_of_nonneg_left (by linarith) a0.le
        have h2 : a * (4 * F.q.P) ≤ 1 * (4 * (F.q.P : ℝ)) := mul_le_mul_of_nonneg_right a1 (by positivity)
        have h3 : C * (a * ρ) ≤ C * b := mul_le_mul_of_nonneg_left hρ (by linarith)
        nlinarith
      refine (H.ud n hn w x y).trans ?_
      set d : ℝ := (cov_len (y - x) : ℝ) with hd
      have m0 : 0 < max (smb_s F a : ℝ) d := lt_max_of_lt_left (by linarith)
      have m1 : max (400 * (smb_s F a : ℝ)) d ≤ 400 * max (smb_s F a : ℝ) d := by
        rw [mul_max_of_nonneg _ _ (by norm_num)]; exact max_le_max le_rfl (by have : 0 ≤ d := Nat.cast_nonneg _; linarith)
      have m2 : 0 < max (400 * (smb_s F a : ℝ)) d := lt_max_of_lt_left (by linarith)
      unfold smb_h smb_c4
      rw [← hd]
      calc C / max (smb_s F a : ℝ) d ^ 2 = C * 160000 * ((400 * max (smb_s F a : ℝ) d) ^ 2)⁻¹ * 1 := by field_simp; norm_num
        _ ≤ C * 160000 * (max (400 * (smb_s F a : ℝ)) d ^ 2)⁻¹ * (Real.exp (C * b + 4 * F.q.P) * Real.exp (-(a * d))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ m2.le m1 2)) (by positivity)) ?_ zero_le_one (by positivity)
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        _ = _ := by ring
    calc _ ≤ (smb_s F a : ℝ) ^ n * ∑ x, |smb_β r x * norm_diffs w (u x) y| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ x, smb_β r x * ((smb_s F a : ℝ) ^ n * |norm_diffs w (u x) y|) := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (smb_β_nn x)]; ring
      _ ≤ ∑ x, smb_β r x * (smb_c4 C F.q.P b * smb_h a (smb_s F a) (y - x)) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (key x) (smb_β_nn x)
      _ = _ := sum_congr rfl fun x _ => by ring
  · rw [← mul_sum, sum_comm, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0.le
    have e : ∀ x : F.Site a, ∑ y, smb_β r x * smb_h a (smb_s F a) (y - x) = smb_β r x * ∑ z : F.Site a, smb_h a (smb_s F a) z := fun x => by
      exact (mul_sum _ _ _).symm.trans (congrArg (smb_β r x * ·) (smb_shift (smb_h a (smb_s F a)) x))
    rw [sum_congr rfl fun x _ => e x, ← sum_mul]
    have h1 := smb_β_sum (n := F.L ^ F.N a) r1
    have h2 := smb_h_sum (n := F.L ^ F.N a) a0 a1 s1'
    have h3 := mul_le_mul h1 h2 (sum_nonneg fun z _ => smb_h_nn _ _ _) (by norm_num)
    refine h3.trans (le_of_eq ?_)
    ring

/-- The size of the direction in the norm of the typical fields. -/
theorem smb_LPl.U_ph (H : smb_LPl F a C ρ J u) (s1 : 1 ≤ smb_s F a) (r1 : 1 ≤ r) {v : ℝ} (v0 : 0 < v) : sh_Ph (F.par a) (F.m a) (v / smb_s F a) (smb_U r u) ≤ 625 * C / (v * smb_s F a) := by
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast s1
  have C1 := H.C1
  have h0 : 0 < v / (smb_s F a : ℝ) := by positivity
  have hh : (v / (smb_s F a : ℝ)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 h0).ne'
  unfold sh_Ph
  rw [norm_Phi_le_iff hh _ (by positivity)]
  intro n hn w y
  rw [Real.coe_toNNReal _ h0.le]
  have e : 625 * C / (v * smb_s F a) * (v / smb_s F a) = 625 * (C / (smb_s F a : ℝ) ^ 2) := by field_simp
  rw [e]
  change (smb_s F a : ℝ) ^ n * |norm_diffs w (smb_U r u) y| ≤ _
  rw [smb_U_diffs]
  calc _ ≤ (smb_s F a : ℝ) ^ n * ∑ x, |smb_β r x * norm_diffs w (u x) y| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ x, smb_β r x * ((smb_s F a : ℝ) ^ n * |norm_diffs w (u x) y|) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (smb_β_nn x)]; ring
    _ ≤ ∑ x : F.Site a, smb_β r x * (C / (smb_s F a : ℝ) ^ 2) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ((H.ud n hn w x y).trans (by
        refine div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ s0.le (le_max_left _ _) 2))) (smb_β_nn x)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (smb_β_sum r1) (by positivity)

/-- `(U,β) ≤ C/r²`. -/
theorem smb_LPl.U_β (H : smb_LPl F a C ρ J u) (s1 : 1 ≤ smb_s F a) (r1 : 1 ≤ r) : |∑ y, smb_β r y * smb_U r u y| ≤ 10 ^ 9 * C / (r : ℝ) ^ 2 := by
  classical
  have r1' : (1 : ℝ) ≤ r := by exact_mod_cast r1
  have C1 := H.C1
  have key : ∀ x : F.Site a, x ∈ smb_cu (0 : F.Site a) (2 * r) → ∑ y, smb_β r y * |u x y| ≤ 1156000 * C / (r : ℝ) ^ 2 := fun x hx => by
    calc _ ≤ ∑ y with (cov_len (y - x) : ℝ) < 17 * r, ((r : ℝ) ^ 4)⁻¹ * (4 * C * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹) := by
          rw [← sum_subset (filter_subset (fun y => (cov_len (y - x) : ℝ) < 17 * r) univ) fun y _ hy => ?_]
          · exact sum_le_sum fun y _ => mul_le_mul (smb_β_le y) (H.ub s1 x y) (abs_nonneg _) (by positivity)
          · have : smb_β r y = 0 := by
              by_contra k
              have h1 := smb_len_cu (smb_cu_tri (smb_cu_symm.1 hx) (smb_β_sp r1 k))
              have h2 : (cov_len (y - x) : ℝ) ≤ 16 * r := by exact_mod_cast h1.trans (le_of_eq (by ring))
              exact hy (mem_filter.2 ⟨mem_univ y, by linarith⟩)
            rw [this, zero_mul]
      _ = ((r : ℝ) ^ 4)⁻¹ * (4 * C) * ∑ z ∈ (univ.filter fun y : F.Site a => (cov_len (y - x) : ℝ) < 17 * r).image (fun y => y - x), ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ := by
          rw [sum_image fun y _ z _ h => sub_left_injective h, mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ ≤ ((r : ℝ) ^ 4)⁻¹ * (4 * C) * (1000 * (17 * r) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (smb_len_sum (by linarith) _ fun z hz => ?_) (by positivity)
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; exact (mem_filter.1 hy).2
      _ = _ := by field_simp; norm_num
  calc _ ≤ ∑ y, ∑ x, smb_β r x * (smb_β r y * |u x y|) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (smb_β_nn y)]
        calc _ ≤ smb_β r y * ∑ x, |smb_β r x * u x y| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (smb_β_nn y)
          _ = _ := by rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (smb_β_nn x)]; ring
    _ = ∑ x, smb_β r x * ∑ y, smb_β r y * |u x y| := by rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [mul_sum]
    _ ≤ ∑ x : F.Site a, smb_β r x * (1156000 * C / (r : ℝ) ^ 2) := sum_le_sum fun x _ => by
        by_cases h : smb_β r x = 0
        · rw [h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (key x (smb_β_sp r1 h)) (smb_β_nn x)
    _ ≤ 625 * (1156000 * C / (r : ℝ) ^ 2) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (smb_β_sum r1) (by positivity)
    _ = 722500000 * C / (r : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr; norm_num
end Rg
