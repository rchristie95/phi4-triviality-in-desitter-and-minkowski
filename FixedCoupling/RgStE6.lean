import FixedCoupling.RgStE1
/-!
# Package 5, file 6: 5f (absorption with mixed decay), 5g (gluing)
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg

/-- **5g.** -/
theorem st_5g : Spec5g := stE_mk fun P Nc k₀ κ hP hNc hk0 hk1 hκ => by
  obtain ⟨gs, hgs, Hg⟩ := stE_small k₀ 1 zero_le_one
  have h1C : 1 ≤ sob_C7 P := by
    have : 0 ≤ sob_C P := by unfold sob_C; positivity
    unfold sob_C7; exact one_le_pow₀ (by linarith)
  refine ⟨sob_C7 P, h1C, 0, fun _ l => min (gs l) ((((l : ℝ) / k₀) ^ 10 * 6 + 1)⁻¹ ^ 8), fun _ l => lt_min (hgs l) (by positivity), ?_⟩
  rintro E hE rfl - rfl rfl - hg X F hF hdep M M' γ hM hM' hγ hγ' h0 hh φ
  have hs := (Hg E hE rfl (hg.trans (min_le_left _ _))).2
  have hg2 := hg.trans (min_le_right _ _)
  have hL := stE_L hE
  have hL0 := hE.g0; have hgp := stE_gp hE; have hk := hE.k0
  have hle : E.Hp false ≤ E.Hp true := by
    have h5 := (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 (by linarith : ((E.Hp false : ℝ) / E.Hp true) ^ 2 ≤ 1)
    rw [div_le_one (stE_Hp_pos hE true)] at h5; exact h5
  have hδ : ((E.Hp false : ℝ) / E.Hp true) ^ 10 ≤ E.g ^ (19 / 8 : ℝ) := by
    have e1 : ((E.Hp false : ℝ) / E.Hp true) ^ 10 = ((E.q.l₀ : ℝ) / E.q.k₀) ^ 10 * E.gp ^ (5 / 2 : ℝ) := by
      rw [stE_Hp_false, stE_Hp_true hE, show 10 = 2 * 5 by norm_num, pow_mul, norm_scale_ratio hgp (by positivity), mul_pow, ← pow_mul,
        ← Real.rpow_natCast (E.gp ^ (1 / 2 : ℝ)), ← Real.rpow_mul hgp.le]
      norm_num
    have e2 : E.gp ^ (5 / 2 : ℝ) ≤ 6 * E.g ^ (5 / 2 : ℝ) := by
      calc E.gp ^ (5 / 2 : ℝ) ≤ (2 * E.g) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow hgp.le hE.gp1 (by norm_num)
        _ = (2 : ℝ) ^ (5 / 2 : ℝ) * E.g ^ (5 / 2 : ℝ) := Real.mul_rpow (by norm_num) hL0.le
        _ ≤ _ := by
          gcongr
          have h2 : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 ≤ 6 ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h2
    have e3 : E.g ^ (1 / 8 : ℝ) ≤ (((E.q.l₀ : ℝ) / E.q.k₀) ^ 10 * 6 + 1)⁻¹ := by
      calc E.g ^ (1 / 8 : ℝ) ≤ ((((E.q.l₀ : ℝ) / E.q.k₀) ^ 10 * 6 + 1)⁻¹ ^ 8) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hL0.le hg2 (by norm_num)
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    set A := ((E.q.l₀ : ℝ) / E.q.k₀) ^ 10
    have hA : 0 ≤ A := by positivity
    rw [e1]
    calc A * E.gp ^ (5 / 2 : ℝ) ≤ A * (6 * E.g ^ (5 / 2 : ℝ)) := by gcongr
      _ = (A * 6) * E.g ^ (1 / 8 : ℝ) * E.g ^ (19 / 8 : ℝ) := by
          rw [mul_assoc (A * 6), ← Real.rpow_add hL0]; norm_num; ring
      _ ≤ 1 * E.g ^ (19 / 8 : ℝ) := by
          gcongr
          calc (A * 6) * E.g ^ (1 / 8 : ℝ) ≤ (A * 6) * (A * 6 + 1)⁻¹ := by gcongr
            _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  have h := sob_lemma7_gen (M := E.L ^ E.N) (R := E.L ^ (E.j + 1)) (pow_pos (NeZero.pos E.L) _) E.q.P 15 (st_co : E.Bp → Fin 4 → ℤ) X (stE_Hp_ne hE false) hle hδ
    hE.κ0.le st_bl st_cht hF hdep hγ (S := ENNReal.ofReal M') (fun ψ => (hh ψ).trans_eq (ENNReal.ofReal_mul hM')) φ
  have hG : 0 ≤ st_RG E.q X φ ^ γ := (stE_RG_pos _ _ _ _).le
  change _ ≤ ENNReal.ofReal (sob_C7 E.q.P * (M + E.g ^ (19 / 8 : ℝ) * M') * st_RG E.q X φ ^ γ)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hM (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact h.trans (mul_le_mul' (mul_le_mul' le_rfl (add_le_add h0 le_rfl)) le_rfl)

section sums
variable {L N j : ℕ} [NeZero L]
open Classical in
theorem stE_sites (hj : j ≤ N) (S : Finset (st_Blk L N j)) (f : norm_Site 4 (L ^ N) → ℝ) : ∑ x ∈ st_sites S, f x = ∑ b ∈ S, ∑ x ∈ st_bl b, f x := by
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x; simp [st_sites, st_mem_bl hj]
  · intro b _ b' _ hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    rw [← (st_mem_bl hj).1 hx, (st_mem_bl hj).1 hx']
theorem stE_sites_pre (hj : j + 1 ≤ N) (X : Finset (st_Blk L N (j + 1))) : st_sites (st_pre X : Finset (st_Blk L N j)) = st_sites X := by
  ext x; simp [st_sites, st_pre, st_up_bk hj]
theorem stE_card (hj : j ≤ N) (b : st_Blk L N j) : (st_bl b).card = (L ^ j) ^ 4 := by rw [st_bl_eq, sob_blk_card hj]
theorem stE_avg (hj : j ≤ N) (S : Finset (st_Blk L N j)) (h : ℝ≥0) (φ : st_Fld L N) :
    ∑ b ∈ S, norm_avg (st_bl b) h φ = (((L : ℝ) ^ j) ^ 4)⁻¹ * ∑ x ∈ st_sites S, (φ x / h) ^ 2 := by
  rw [stE_sites hj, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [norm_avg, stE_card hj, div_eq_inv_mul]; push_cast; rfl
end sums

theorem stE_u2_nn (E : st_Env) (S : Finset E.Bk) (φ : E.Fld) : 0 ≤ E.u2 S φ :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
theorem stE_u2_pre {E : st_Env} (hE : E.Ok) (X : Finset E.Bp) (φ : E.Fld) :
    E.u2 (st_pre X) φ = ∑ B ∈ X, norm_avg (st_bl B) (E.Hp true) φ := by
  rw [stE_avg (stE_j hE).le, st_Env.u2, stE_sites_pre (stE_j hE).le]
open Classical in
theorem stE_u2_split {E : st_Env} (hE : E.Ok) {S Y : Finset E.Bk} (h : Y ⊆ S) (φ : E.Fld) : E.u2 S φ = E.u2 (S \ Y) φ + E.u2 Y φ := by
  have hj := stE_j hE
  simp only [st_Env.u2]
  rw [← mul_add, stE_sites (by omega), stE_sites (by omega), stE_sites (by omega), sum_sdiff h]
/-- The decay of scale `j` in terms of scale `j+1`: factor `L²/4` (the exact factor is `L² (g/g₊)^½`). -/
theorem stE_u2_le {E : st_Env} (hE : E.Ok) (Y : Finset E.Bk) (φ : E.Fld) :
    (E.L : ℝ) ^ 2 / 4 * E.u2 Y φ ≤ ∑ b ∈ Y, norm_avg (st_bl b) (E.H true) φ := by
  have hj := stE_j hE; have hL := stE_L hE; have hg := hE.g0; have hgp := stE_gp hE; have hk := hE.k0
  have hp := stE_H_pos hE true; have hpp := stE_Hp_pos hE true
  have h1 : (E.H true : ℝ) ≤ 2 * E.L * E.Hp true := by
    rw [stE_H_true hE, stE_Hp_true hE, pow_succ, mul_inv]
    have h2 : E.g ^ (-1 / 4 : ℝ) ≤ 2 * E.gp ^ (-1 / 4 : ℝ) := by
      calc E.g ^ (-1 / 4 : ℝ) ≤ (E.gp / 2) ^ (-1 / 4 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hE.gp1]) (by norm_num)
        _ = E.gp ^ (-1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (-1 / 4 : ℝ) := by rw [← Real.mul_rpow hgp.le (by norm_num)]; congr 1; ring
        _ ≤ E.gp ^ (-1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)) (by positivity)
        _ = _ := by rw [Real.rpow_neg_one]; ring
    calc _ ≤ E.q.k₀ * (2 * E.gp ^ (-1 / 4 : ℝ)) * ((E.L : ℝ) ^ E.j)⁻¹ := by gcongr
      _ = _ := by field_simp
  rw [stE_avg (by omega), st_Env.u2, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h3 : (φ x / E.Hp true) ^ 2 ≤ 4 * (E.L : ℝ) ^ 2 * (φ x / E.H true) ^ 2 := by
    have h4 : φ x / E.Hp true = φ x / E.H true * (E.H true / E.Hp true) := by field_simp
    have h5 : (E.H true : ℝ) / E.Hp true ≤ 2 * E.L := by rw [div_le_iff₀ hpp]; exact h1
    rw [h4, mul_pow]
    calc _ ≤ (φ x / E.H true) ^ 2 * (2 * E.L) ^ 2 := by gcongr
      _ = _ := by ring
  calc _ ≤ (E.L : ℝ) ^ 2 / 4 * ((((E.L : ℝ) ^ (E.j + 1)) ^ 4)⁻¹ * (4 * (E.L : ℝ) ^ 2 * (φ x / E.H true) ^ 2)) := by gcongr
    _ = _ := by rw [pow_succ (E.L : ℝ) E.j]; field_simp

/-- **5f.** -/
theorem st_5f : Spec5f := fun q hq => stE_mk fun P Nc k₀ κ hP hNc hk0 hk1 hκ => by
  obtain ⟨C₅, hC₅, H5⟩ := stE_sob P
  obtain ⟨C₆, hC₆, H6⟩ := sob_lemma6a_reg P 16 (by omega)
  obtain ⟨gs, hgs, Hg⟩ := stE_small k₀ 1 zero_le_one
  set C := Real.exp 2 + 2 * C₅ / min κ (1 / 8) with hC
  have hm : 0 < min κ (1 / 8) := by positivity
  have hCe : Real.exp 2 ≤ C := by rw [hC]; have : 0 ≤ 2 * C₅ / min κ (1 / 8) := by positivity
                                  linarith
  have hC1 : 1 ≤ C := (Real.one_le_exp (by norm_num)).trans hCe
  have hC0 : 0 < C := by linarith
  have hCc : C⁻¹ * (2 * C₅) ≤ min κ (1 / 8) := by
    rw [inv_mul_le_iff₀ hC0, ← div_le_iff₀ hm, hC]; linarith [Real.exp_pos 2]
  refine ⟨C, hC1, ⌈C₆ * (4 * q) + 12 * q⌉₊, fun _ l => gs l, fun _ l => hgs l, ?_⟩
  rintro E hE rfl - hEk rfl hL' hg X Y hY φ
  have hs := (Hg E hE hEk hg).2
  have hj := stE_j hE
  have hL := stE_L hE
  have hL2 : C₆ * (4 * q) + 12 * q ≤ (E.L : ℝ) ^ 2 := by
    have h1 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hL')
    nlinarith
  have hq0 : 0 < q := by linarith
  -- the growing part
  have hG : q / 2 * ∑ b ∈ Y, norm_PhiA (E.H false) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) (st_cht b) φ ^ 2 ≤
      1 / 8 * ∑ B ∈ X, norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ ^ 2 := by
    have h1 := H6 E.L E.N E.j (by have := hE.sc.hL; omega) hj.le
      ((Nat.mul_le_mul_right _ (by omega)).trans (sob_wind (k := 16) hj (by have := hE.sc.hL; omega))) (E.H false) (E.Hp false) (stE_H_ne hE _)
      (by rw [stE_H_false, stE_Hp_false, pow_succ]; field_simp) (4 * q) (by positivity) (by nlinarith) (Y.map (st_e E.L E.N E.j).symm.toEmbedding) φ
    have h2 := h1.trans (sob_Gt_mono (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (sob_nbd 16) (sob_cht 16)
      (Y := X.map (st_e E.L E.N (E.j + 1)).symm.toEmbedding) (fun B hB => by
        simp only [sob_clos, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm] at hB ⊢
        obtain ⟨b, hb, hb'⟩ := hB
        have h3 := (st_up_iff hj.le (st_e E.L E.N E.j b) (st_e E.L E.N (E.j + 1) B)).2 (by simpa using hb')
        have h4 := hY hb
        rw [st_pre, mem_filter, h3] at h4; exact h4.2) φ)
    rw [norm_Gt, norm_Gt, ← Real.exp_mul, Real.exp_le_exp, sum_map, sum_map] at h2
    simp only [Equiv.coe_toEmbedding, ← st_nb_eq, ← st_cht_eq] at h2
    linarith
  -- the decay
  have hD := stE_u2_le hE Y φ
  have hD2 : 3 * E.q.κ * E.u2 Y φ ≤ E.q.κ / q * ∑ b ∈ Y, norm_avg (st_bl b) (E.H true) φ := by
    have h1 : 3 * q * E.u2 Y φ ≤ ∑ b ∈ Y, norm_avg (st_bl b) (E.H true) φ := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (stE_u2_nn E Y φ)) hD
      have : 0 ≤ C₆ * (4 * q) := by positivity
      linarith
    calc 3 * E.q.κ * E.u2 Y φ = E.q.κ / q * (3 * q * E.u2 Y φ) := by field_simp
      _ ≤ _ := by gcongr
  have hS := stE_u2_split hE hY φ
  rw [stE_u2_pre hE] at hS
  -- the powers
  have hP1 : C⁻¹ * ∑ B ∈ X, E.PB B φ ^ 2 ≤ C⁻¹ * 2 * X.card + E.q.κ * ∑ B ∈ X, norm_avg (st_bl B) (E.Hp true) φ +
      1 / 8 * ∑ B ∈ X, norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← nsmul_eq_mul', ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun B _ => ?_
    have h1 := H5 E hE rfl hs B φ
    set a := norm_avg (st_bl B) (E.Hp true) φ
    set v := norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ
    have ha : 0 ≤ a := stE_avg_nn _ _ _
    have hx : E.PB B φ ^ 2 ≤ 2 + 2 * C₅ * (a + v ^ 2) := by
      change (1 + E.php true (st_nb 15 B) φ) ^ 2 ≤ _
      nlinarith [sq_nonneg (1 - E.php true (st_nb 15 B) φ)]
    have h2 := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hC0.le)
    have h3 := mul_le_mul_of_nonneg_right hCc (add_nonneg ha (sq_nonneg v))
    have h4 := mul_le_mul_of_nonneg_right (min_le_left E.q.κ (1 / 8)) ha
    have h5 := mul_le_mul_of_nonneg_right (min_le_right E.q.κ (1 / 8)) (sq_nonneg v)
    nlinarith
  have hcard : Real.exp (C⁻¹ * 2 * X.card) ≤ C ^ X.card := by
    rw [mul_comm, Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le (le_trans (Real.exp_le_exp.2 ?_) hCe) _
    have := inv_le_one_of_one_le₀ hC1
    linarith
  change _ * st_RcG E.q E.g q Y φ ≤ _ * st_RcG E.q E.gp (1 / 2) X φ
  rw [stE_RcG, stE_RcG]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    show E.q.κ / (1 / 2) = 2 * E.q.κ by ring]
  change _ + (q / 2 * ∑ b ∈ Y, norm_PhiA (E.H false) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) (st_cht b) φ ^ 2 -
    E.q.κ / q * ∑ b ∈ Y, norm_avg (st_bl b) (E.H true) φ) ≤ _ + (1 / 2 / 2 * ∑ B ∈ X, norm_PhiA (E.Hp false) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 16 B) (st_cht B) φ ^ 2 -
    2 * E.q.κ * ∑ B ∈ X, norm_avg (st_bl B) (E.Hp true) φ)
  have hS' : 3 * E.q.κ * ∑ B ∈ X, norm_avg (st_bl B) (E.Hp true) φ = 3 * E.q.κ * E.u2 (st_pre X \ Y) φ + 3 * E.q.κ * E.u2 Y φ := by
    rw [← mul_add]; congr 1
  linarith
end Rg
