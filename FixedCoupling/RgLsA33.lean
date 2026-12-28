import FixedCoupling.RgLsA32
import FixedCoupling.RgLsA31
import FixedCoupling.RgCrS7
/-!
Package S4b (first half), part 33: **`sh_LastStep'` from the gas hypotheses** (`lsA_assemble`).
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
/-- `QW Y`: the mean of `W`. -/
noncomputable def lsA_oW (E : fl_Par) (m : ℕ) (V : E.Pot) (Y : Finset (E.Blk (E.J + m))) (χ : E.Fld) : ℝ := lsA_QV (mom_ga (sh_Γ E m)) (lsA_vf E m V) Y χ
/-- `Q3 Y`: all other cumulants of orders `1` to `11`, without the second cumulant of `V`. -/
noncomputable def lsA_o3 (E : fl_Par) (m : ℕ) (V : E.Pot) (Y : Finset (E.Blk (E.J + m))) (χ : E.Fld) : ℝ :=
  lsA_QT (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) Y χ - lsA_oW E m V Y χ - lsA_QA (mom_ga (sh_Γ E m)) (lsA_Af E m V) Y χ
open Classical in
/-- `EY Y`: the remainder. -/
noncomputable def lsA_oE (E : fl_Par) (m : ℕ) (V : E.Pot) (K : E.Act E.J) (Y : Finset (E.Blk (E.J + m))) (χ : E.Fld) : ℝ :=
  if Conn (st_G E.L E.N (E.J + m)) Y then lsA_ER (st_G E.L E.N (E.J + m)) (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) (lsA_af E m V K) Y χ else 0

variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} {C a s δ g G lam A₁ τ₀ : ℝ}
lemma lsA_Ph_cont (h : ℝ) : Continuous (sh_Ph E m h) := continuousOn_univ.1 ((sh_Ph E m h).convexOn.continuousOn isOpen_univ)
lemma lsA_Ph_C {h : ℝ} (hh : 0 < h) : ∃ C : ℝ, ∀ x : E.Fld, ‖x‖ ≤ C * sh_Ph E m h x := ⟨h.toNNReal, fun x => norm_sup_le_Phi (by simpa using hh) _ x⟩

/-- `log Z₁`. -/
theorem lsA_log (H : lsA_Bd E m V K C a s δ g G lam A₁ τ₀) (hl : E.q.l₀ ≠ 0) (hτ : 16 ≤ τ₀) {χ : E.Fld} {F : Finset (E.Blk (E.J + m)) → ℂ}
    (hF : ln_Xi (st_G E.L E.N (E.J + m)) (fun Z => lsA_af E m V K Z χ) univ = Complex.exp (∑ Z, F Z)) (hZ : st_E (sh_Γ E m) (st_Z (E.w E.J) V K) χ = (sh_Z1 E m V K χ : ℂ)) (h0 : 0 < sh_Z1 E m V K χ) :
    Real.log (sh_Z1 E m V K χ) = -(∑ x, (st_EV (sh_Γ E m) V x .one).re) - sh_V1 E m V χ + ∑ Z, (F Z).re := by
  have h1 := lsA_Zid H hl hτ χ
  rw [hF, hZ] at h1
  have h2 := congrArg norm h1
  simp only [lsA_df] at h2
  rw [← Complex.exp_sum, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg h0.le, Complex.re_sum, Complex.re_sum, lsA_EV_univ H.pr] at h2
  have h3 : 3 ≤ E.L ^ E.N := by
    have := H.pr.hL; have := H.pr.hJm
    calc 3 ≤ E.L ^ 1 := by rw [pow_one]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : (st_E (sh_Γ E m) (st_VX V univ) χ).re = sh_V1 E m V χ + ∑ x, (st_EV (sh_Γ E m) V x .one).re := by
    rw [← crS_VX_EV h3 H.pr.psd, sh_V1, sh_U]
    simp only [st_VX, Finset.sum_apply, Complex.re_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have : st_Vx (st_EV (sh_Γ E m) V) x χ = st_Vx (st_drop (st_EV (sh_Γ E m) V)) x χ + st_EV (sh_Γ E m) V x .one := by
      unfold st_Vx
      rw [← sum_erase_add _ _ (mem_univ sY_Idx.one), ← sum_erase_add (univ : Finset (sY_Idx 4)) _ (mem_univ sY_Idx.one)]
      have q : ∑ S ∈ univ.erase sY_Idx.one, st_drop (st_EV (sh_Γ E m) V) x S * (st_mon S χ x : ℂ) = ∑ S ∈ univ.erase sY_Idx.one, st_EV (sh_Γ E m) V x S * (st_mon S χ x : ℂ) :=
        sum_congr rfl fun S hS => by rw [st_drop, if_neg (ne_of_mem_erase hS)]
      rw [q]; simp [st_drop, st_mon]
    rw [this, Complex.add_re]
  have h5 := congrArg Real.log h2
  rw [Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp, Real.log_exp, h4] at h5
  linarith

theorem lsA_assemble (H : lsA_Bd E m V K C a s δ g G lam A₁ τ₀) (hl : E.q.l₀ ≠ 0) (hτ : 16 ≤ τ₀) (hWe : ∀ (b : E.Blk E.J) φ, st_WB (E.w E.J) V b (-φ) = st_WB (E.w E.J) V b φ)
    {C₀ B g' : ℝ} {V₀ : E.Pot} (O : sh_One E C₀ B δ g' G (E.w E.J) V₀ V K) (hr : ∀ x S, (V₀ x S).im = 0) (hw : (E.w E.J).PosSemidef)
    {M g₁ C' : ℝ} (hu : 0 < sh_u M g₁) {ρ₁ σ₁ ρ₂ δ₃ : ℝ} (r1 : 1 ≤ ρ₁) (s1 : 1 ≤ σ₁) (r2 : 2 ≤ ρ₂)
    (h1 : ∀ Y, Conn (st_G E.L E.N (E.J + m)) Y → ∀ χ ∈ sh_Typ E m M g₁, ∑ x ∈ lsA_I (E.Blk (E.J + m)), ENNReal.ofReal (ρ₁ ^ x.1 * σ₁ ^ x.2) *
      norm_T (sh_Ph E m (sh_u M g₁ / sh_S E m)) (lsA_c (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) x Y) χ ≤ ENNReal.ofReal (lsA_x0 ^ Y.card))
    (h2 : ∀ Y, Conn (st_G E.L E.N (E.J + m)) Y → ∀ χ ∈ sh_Typ E m M g₁, ∑ x ∈ lsA_I (E.Blk (E.J + m)), ENNReal.ofReal (ρ₂ ^ x.1 * ρ₂ ^ x.2) *
      norm_T (sh_Ph E m ((E.L : ℝ) ^ E.J)⁻¹) (lsA_c (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) x Y) χ ≤ ENNReal.ofReal (lsA_x0 ^ Y.card))
    (d0 : 0 < δ₃) (d1 : δ₃ ≤ 1 / 2)
    (h3 : ∀ Y, Conn (st_G E.L E.N (E.J + m)) Y → ∀ χ ∈ sh_Typ E m M g₁, norm_T (sh_Ph E m ((E.L : ℝ) ^ E.J)⁻¹) (fun χ => lsA_af E m V K Y χ -
      ∫ o, ∏ b ∈ Y, lsA_P (lsA_Af E m V b χ o) (lsA_vf E m V b χ o) ∂(mom_ga (sh_Γ E m))) χ ≤ ENNReal.ofReal (δ₃ * lsA_x0 ^ Y.card))
    (hW : ∀ Y, ∀ χ ∈ sh_Typ E m M g₁, sh_T E m ((E.L : ℝ) ^ E.J)⁻¹ (lsA_oW E m V Y) χ ≤ ENNReal.ofReal (C' * g₁ ^ 2 * (E.L : ℝ) ^ (4 * m) * (1 / 10) ^ (5 * Y.card)))
    (n3 : 144 * (ρ₁⁻¹ ^ 3 + ρ₁⁻¹ * σ₁⁻¹ + σ₁⁻¹ ^ 2) ≤ C' * g₁ ^ 3 * (E.L : ℝ) ^ (6 * m) * sh_u M g₁ ^ 6)
    (nE : 2 * δ₃ + 2 * ρ₂⁻¹ ^ 12 ≤ C' * g₁ ^ 3 * (E.L : ℝ) ^ (4 * m) * sh_u M g₁ ^ 9) :
    sh_LastStep' E m C' M g₁ V₀ V K (lsA_oW E m V) (lsA_o3 E m V) (lsA_oE E m V K) := by
  classical
  have L0 : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have hS : 0 < sh_S E m := by unfold sh_S; positivity
  have hyp := fun {h : ℝ} (hh : 0 < h) => lsA_hyp H.pr (lsA_Ph_cont (E := E) (m := m) h) (lsA_Ph_C hh)
  have H1 := hyp (div_pos hu hS)
  have H2 := hyp (inv_pos.2 (pow_pos L0 E.J))
  obtain ⟨hU, -, -, h00⟩ := sh_Typ_ok E m M g₁
  obtain ⟨ex, pos, ev, eZ⟩ := lsA_exact H hτ O hr hw
  have gE := lsA_gas_E H2 hU r2 h2 (fun Y => lsA_af_sm H hl hτ Y) d0 d1 h3
  have gC := fun {Y} (hY : ¬ Conn (st_G E.L E.N (E.J + m)) Y) {χ} (hχ : χ ∈ sh_Typ E m M g₁) => lsA_gas_conn H2 hU r2 h2 hY hχ
  have pol := fun Y => lsA_Q_pol H.pr Y
  have p3 : ∀ Y, mom_pol 67 (lsA_o3 E m V Y) := fun Y => lsA_pol_sub (lsA_pol_sub (pol Y).2.2 (pol Y).1) (pol Y).2.1
  have dep := fun Y => lsA_Q_dep H.pr Y
  have dm : ∀ Y {A : Type} {F : E.Fld → A}, norm_Dep F (lsA_YU Y) → norm_Dep F (norm_nbU (st_nb 1) Y) := fun Y A F h a b e => h a b fun x hx => e x (lsA_YU_sub H.pr Y hx)
  have e5 : ∀ n : ℕ, (4 / 400000 : ℝ) ^ n = (1 / 10) ^ (5 * n) := fun n => by rw [pow_mul]; norm_num
  have sQ : ∀ χ, sh_Q2 E m V χ + ∑ Y, lsA_oW E m V Y χ + ∑ Y, lsA_o3 E m V Y χ = ∑ i ∈ Icc 1 11, sh_cum (sh_mom E m V χ) i / i.factorial := fun χ => by
    simp only [lsA_o3, sum_sub_distrib]
    rw [lsA_sumA H.pr, lsA_sumT H.pr]; ring
  refine ⟨ex, pos, lsA_Z1_smooth H hτ, ev, ⟨-(∑ x, (st_EV (sh_Γ E m) V x .one).re), fun χ hχ => ?_⟩, fun Y hY => ⟨?_, ?_, ?_⟩, fun Y => ⟨dm Y (dep Y).1, dm Y ?_, dm Y ?_⟩, fun Y => ⟨(pol Y).1, p3 Y, fun χ => ?_⟩, fun Y => ?_, hW, fun Y χ hχ => ?_, fun Y χ hχ => ?_,
    fun χ => lsA_sumW H.pr χ, sQ⟩
  · obtain ⟨q1, -⟩ := (gE ∅).2.2 χ hχ
    rw [lsA_log H hl hτ q1 (eZ χ) (pos χ), sQ, ← lsA_sumT H.pr, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun Y _ => ?_
    by_cases hY : Conn (st_G E.L E.N (E.J + m)) Y
    · simp only [lsA_oE, if_pos hY, lsA_ER]; ring
    · rw [((gE Y).2.2 χ hχ).2 hY, (gC hY hχ).1]; simp [lsA_oE, if_neg hY]
  · exact lsA_pol_zero (pol Y).1 hU h00 fun χ hχ => (gC hY hχ).2.1
  · refine lsA_pol_zero (p3 Y) hU h00 fun χ hχ => ?_
    have := gC hY hχ
    simp only [lsA_o3, lsA_oW, this.1, this.2.1, this.2.2, sub_zero]
  · funext χ; simp [lsA_oE, if_neg hY]
  · intro χ χ' h
    have := dep Y
    simp only [lsA_o3, lsA_oW, this.1 χ χ' h, this.2.1 χ χ' h, this.2.2 χ χ' h]
  · intro χ χ' h
    have e1 : ln_F (st_G E.L E.N (E.J + m)) (fun Z => lsA_af E m V K Z χ) Y = ln_F (st_G E.L E.N (E.J + m)) (fun Z => lsA_af E m V K Z χ') Y :=
      ln_F_congr fun Z hZ => lsA_af_dep H.pr Z χ χ' fun x ⟨a, ha, hx⟩ => h x ⟨a, hZ ha, hx⟩
    simp only [lsA_oE, lsA_ER, e1, (dep Y).2.2 χ χ' h]
  · have := lsA_Q_even H.pr hWe Y χ
    exact ⟨this.1, by simp only [lsA_o3, lsA_oW, this.1, this.2.1, this.2.2]⟩
  · by_cases hY : Conn (st_G E.L E.N (E.J + m)) Y
    · have : lsA_oE E m V K Y = lsA_ER (st_G E.L E.N (E.J + m)) (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) (lsA_af E m V K) Y := by funext χ; simp [lsA_oE, if_pos hY]
      rw [this]; exact (gE Y).1
    · have : lsA_oE E m V K Y = fun _ => 0 := by funext χ; simp [lsA_oE, if_neg hY]
      rw [this]; exact contDiffOn_const
  · refine (lsA_gas_Q H1 hU r1 s1 (by linarith) h1 h2 Y χ hχ).trans ?_
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul' (by positivity), e5]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right n3 (by positivity))
  · by_cases hY : Conn (st_G E.L E.N (E.J + m)) Y
    · have : lsA_oE E m V K Y = lsA_ER (st_G E.L E.N (E.J + m)) (mom_ga (sh_Γ E m)) (lsA_Af E m V) (lsA_vf E m V) (lsA_af E m V K) Y := by funext χ; simp [lsA_oE, if_pos hY]
      rw [this]
      refine ((gE Y).2.1 χ hχ).trans ?_
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul' (by positivity), e5]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right nE (by positivity))
    · have : lsA_oE E m V K Y = fun _ => 0 := by funext χ; simp [lsA_oE, if_neg hY]
      rw [this, sh_T, norm_T_const]; simp
end Rg
