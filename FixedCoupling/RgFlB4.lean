import FixedCoupling.RgFlDef
import FixedCoupling.RgStRep
/-!
# Package F5a: exactness of the whole flow, and integrability of the initial weight

* `flB_E_add`: `E_{S₁+S₂} F = E_{S₂} (E_{S₁} F)` for bounded measurable `F`.
* `flB_low`: a potential of the domain is bounded below on the torus, so `e^{-V₀}` is bounded.
* `flB_chain`: clause (i) of the step along any sequence gives `E_{w_m} e^{-V₀(Λ)} = e^{-u_m} Z_m`.
* `flB_F5a`: the same for the flow, from `fl_StepOK` and the bounds of the flow; `u_m` is real and given explicitly.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section gauss
variable {L N : ℕ} [NeZero L]
/-- **Two integrations in one.** -/
theorem flB_E_add {S₁ S₂ : st_Cov L N} (h1 : S₁.PosSemidef) (h2 : S₂.PosSemidef) {F : st_Fn L N} (hF : Measurable F) {C : ℝ}
    (hC : ∀ φ, ‖F φ‖ ≤ C) : st_E (S₁ + S₂) F = st_E S₂ (st_E S₁ F) := by
  funext φ
  have hm : Measurable fun p : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => F (φ + WithLp.ofLp p) :=
    hF.comp (measurable_const.add (WithLp.measurable_ofLp 2 _))
  have ha : Measurable fun p : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) × EuclideanSpace ℝ (norm_Site 4 (L ^ N)) => p.1 + p.2 :=
    measurable_fst.add measurable_snd
  have hi : Integrable (fun p : EuclideanSpace ℝ (norm_Site 4 (L ^ N)) × EuclideanSpace ℝ (norm_Site 4 (L ^ N)) =>
      F (φ + WithLp.ofLp (p.1 + p.2))) ((st_P S₁).prod (st_P S₂)) :=
    Integrable.of_bound (hm.comp ha).aestronglyMeasurable C (.of_forall fun _ => hC _)
  unfold st_E st_P
  rw [← cov_gauss_add h1 h2, integral_map ha.aemeasurable hm.aestronglyMeasurable, integral_prod_symm _ hi]
  refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
  show F _ = F _
  congr 1
  rw [WithLp.ofLp_add]; abel
end gauss

/-! ### `e^{-V₀}` is bounded -/
theorem flB_mon_le {M : ℕ} [NeZero M] (S : sY_Idx 4) (h1 : S ≠ one) (h4 : S ≠ four) (φ : norm_Site 4 M → ℝ) (x) :
    |st_mon S φ x| ≤ 4 * ‖φ‖ ^ 2 := by
  have h : ∀ y, |φ y| ≤ ‖φ‖ := fun y => norm_le_pi_norm φ y
  have n0 := norm_nonneg φ
  have hD : ∀ (f : norm_Site 4 M → ℝ) μ y, (∀ z, |f z| ≤ ‖φ‖) → |st_D μ f y| ≤ ‖φ‖ := fun f μ y hf => by
    have a := abs_le.1 (hf (y + Pi.single μ 1)); have b := abs_le.1 (hf (y - Pi.single μ 1))
    unfold st_D; exact abs_le.2 ⟨by linarith, by linarith⟩
  have m1 : ∀ {a b c d : ℝ}, |a| ≤ c → |b| ≤ d → |a * b| ≤ c * d := fun ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  cases S with
  | one => exact absurd rfl h1
  | four => exact absurd rfl h4
  | two => simp only [st_mon]; rw [abs_pow]; nlinarith [pow_le_pow_left₀ (abs_nonneg _) (h x) 2, sq_nonneg ‖φ‖]
  | d1 μ => simp only [st_mon]; exact (m1 (h x) (hD φ μ x h)).trans (by nlinarith)
  | dd p =>
    simp only [st_mon]
    refine (m1 (d := 4 * ‖φ‖) (h x) ?_).trans (by nlinarith)
    split_ifs
    · have a := abs_le.1 (h (x + Pi.single p.1.1 1)); have b := abs_le.1 (h (x - Pi.single p.1.1 1)); have c := abs_le.1 (h x)
      unfold st_L; exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact (hD _ _ _ fun z => hD φ _ z h).trans (by linarith)
  | gg p =>
    simp only [st_mon]
    split_ifs
    · have a := abs_le.1 (h (x + Pi.single p.1.1 1)); have b := abs_le.1 (h (x - Pi.single p.1.1 1)); have c := abs_le.1 (h x)
      rw [abs_of_nonneg (by positivity)]
      have e1 : (φ (x + Pi.single p.1.1 1) - φ x) ^ 2 ≤ (2 * ‖φ‖) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have e2 : (φ (x - Pi.single p.1.1 1) - φ x) ^ 2 ≤ (2 * ‖φ‖) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith
    · exact (m1 (hD φ _ x h) (hD φ _ x h)).trans (by nlinarith)

section low
variable {L N : ℕ} [NeZero L]
theorem flB_low {j : ℕ} {g B Cp : ℝ} (hg : 0 < g) {V : st_Pot L N} (h : st_DB j g B Cp V) : ∃ c : ℝ, ∀ φ, c ≤ (st_VX V univ φ).re := by
  set M : ℝ := ∑ x, ∑ S, 4 * ‖V x S‖
  refine ⟨-(4 * M ^ 2 / g), fun φ => ?_⟩
  have key : ∀ x S, (if S = four then g / 16 * φ x ^ 4 else 0) - 4 * ‖V x S‖ * ‖φ‖ ^ 2 ≤ (V x S * (st_mon S φ x : ℂ)).re := fun x S => by
    rw [Complex.re_mul_ofReal]
    have n0 : 0 ≤ 4 * ‖V x S‖ * ‖φ‖ ^ 2 := by positivity
    by_cases h4 : S = four
    · subst h4
      have a : g / 16 ≤ (V x four).re := by have := h.g_lo x; simp at this; linarith
      have := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ φ x ^ 4)
      rw [ite_eq_left rfl]; simp only [st_mon]; linarith
    · rw [ite_eq_right h4]
      by_cases h1 : S = one
      · subst h1; rw [h.u x]; simp
      · have a := mul_le_mul (Complex.abs_re_le_norm (V x S)) (flB_mon_le S h1 h4 φ x) (abs_nonneg _) (norm_nonneg _)
        rw [← abs_mul] at a
        have := (abs_le.1 a).1; linarith
  have h1 : g / 16 * ∑ x, φ x ^ 4 - M * ‖φ‖ ^ 2 ≤ (st_VX V univ φ).re := by
    simp only [st_VX, st_Vx, Finset.sum_apply, Complex.re_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun x _ => sum_le_sum fun S _ => key x S)
    simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, M, sum_mul, mul_sum]
  set t := √(∑ x, φ x ^ 4)
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have t2 : t ^ 2 = ∑ x, φ x ^ 4 := Real.sq_sqrt (sum_nonneg fun x _ => by positivity)
  have hn : ‖φ‖ ^ 2 ≤ t := by
    refine (Real.le_sqrt (norm_nonneg _) t0).1 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun x => ?_)
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    rw [← pow_mul, Real.norm_eq_abs, show 2 * 2 = 4 by rfl, Even.pow_abs ⟨2, rfl⟩]
    exact single_le_sum (f := fun x => φ x ^ 4) (fun x _ => by positivity) (mem_univ x)
  have hM : 0 ≤ M := sum_nonneg fun x _ => sum_nonneg fun S _ => by positivity
  refine le_trans ?_ h1
  rw [← t2, neg_le_iff_add_nonneg]
  have e := mul_le_mul_of_nonneg_left hn hM
  have : 0 ≤ (g * t / 4 - 2 * M) ^ 2 / g := by positivity
  have e2 : (g * t / 4 - 2 * M) ^ 2 / g = g / 16 * t ^ 2 - M * t + 4 * M ^ 2 / g := by field_simp; ring
  linarith

theorem flB_exp_bd {j : ℕ} {g B Cp : ℝ} (hg : 0 < g) {V : st_Pot L N} (h : st_DB j g B Cp V) :
    (∃ C : ℝ, ∀ φ, ‖Complex.exp (-st_VX V univ φ)‖ ≤ C) ∧ Measurable fun φ : st_Fld L N => Complex.exp (-st_VX V univ φ) := by
  constructor
  · obtain ⟨c, hc⟩ := flB_low hg h
    exact ⟨Real.exp (-c), fun φ => by rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.2 (neg_le_neg (hc φ))⟩
  · have : Continuous (st_VX V univ) := by
      unfold st_VX; rw [show (∑ x, st_Vx V x) = fun φ => ∑ x, st_Vx V x φ from funext fun φ => Finset.sum_apply _ _ _]
      exact continuous_finsetSum _ fun x _ => (stA_Vx_reg V x).smooth.continuous
    exact (Complex.continuous_exp.comp this.neg).measurable

/-- At scale `0` the weight is `e^{-V₀(Λ)}`. -/
theorem flB_Z0 (V : st_Pot L N) : st_Z (j := 0) 0 V 0 = fun φ => Complex.exp (-st_VX V univ φ) := by
  funext φ
  rw [st_Z, show (0 : st_Act L N 0) = fun _ => 0 from rfl, alg_circ_zero, Finset.prod_apply]
  simp only [st_I, stG_WB_zero, Pi.zero_apply, add_zero, mul_one]
  rw [← Complex.exp_sum, sum_neg_distrib]
  congr 2
  have h1 := st_sum_sites (L := L) (N := N) (j := 0) (Nat.zero_le _) univ fun x => st_Vx V x φ
  have h2 : st_sites (univ : Finset (st_Blk L N 0)) = univ := by ext x; simp [st_sites]
  rw [h2] at h1
  simp only [st_Vb, st_VX, Finset.sum_apply]
  exact h1.symm
end low

/-! ### The flow -/
variable (E : fl_Par)
/-- The constant of the flow after `m` steps. -/
noncomputable def flB_u (γ : ℕ → ℂ) (V₀ : E.Pot) (m : ℕ) : ℂ :=
  ∑ j ∈ range m, ∑ x, st_oU (E.w j) (E.Γ j) (E.flow γ V₀ j).1 (E.flow γ V₀ j).2 x

/-- **Exactness of `m` steps.** The hypothesis `hs` is clause (i) of prop:step at the scales `j < m`. -/
theorem flB_chain (hN : 2 ≤ E.Nc) (hE : E.Ok) {γ : ℕ → ℂ} {V₀ : E.Pot} {C : ℝ} (hC : ∀ φ, ‖Complex.exp (-st_VX V₀ univ φ)‖ ≤ C)
    (hm : Measurable fun φ : E.Fld => Complex.exp (-st_VX V₀ univ φ)) {m : ℕ} (hmJ : m ≤ E.J + 1)
    (hs : ∀ j < m, (j = 0 → (E.flow γ V₀ j).2 = 0) → ∀ φ, st_E (E.Γ j) (st_Z (E.w j) (E.flow γ V₀ j).1 (E.flow γ V₀ j).2) φ =
      Complex.exp (-∑ x, st_oU (E.w j) (E.Γ j) (E.flow γ V₀ j).1 (E.flow γ V₀ j).2 x) *
        st_Z (E.w j + E.Γ j) (st_oV (E.w j) (E.Γ j) (γ j) (E.flow γ V₀ j).1 (E.flow γ V₀ j).2)
          (st_oK (E.w j) (E.Γ j) (γ j) (E.flow γ V₀ j).1 (E.flow γ V₀ j).2) φ) (φ : E.Fld) :
    st_E (E.w m) (fun ψ => Complex.exp (-st_VX V₀ univ ψ)) φ =
      Complex.exp (-flB_u E γ V₀ m) * st_Z (E.w m) (E.flow γ V₀ m).1 (E.flow γ V₀ m).2 φ := by
  have psd : ∀ i ≤ E.J, (E.Γ i).PosSemidef := fun i hi => (hE.sc i hi).psd (cov_cut_f0 hN) hN (cov_f0_zero _)
  induction m generalizing φ with
  | zero =>
    have h0 : E.w 0 = 0 := by simp [fl_Par.w, st_wj]
    rw [h0]
    simp only [flB_u, range_zero, sum_empty, neg_zero, Complex.exp_zero, one_mul, fl_Par.flow]
    rw [flB_Z0]
    have h1 : st_P (0 : st_Cov E.L E.N) = Measure.dirac 0 := by
      refine Measure.ext_of_charFun ?_
      ext x
      rw [charFun_multivariateGaussian Matrix.PosSemidef.zero, charFun_dirac]; simp
    unfold st_E
    rw [h1, integral_dirac]; simp
  | succ m ih =>
    have hw : E.w (m + 1) = E.w m + E.Γ m := st_wj_succ _ _ _ _ _ _ _
    have pw : (E.w m).PosSemidef := by
      show (∑ i ∈ range m, E.Γ i).PosSemidef
      exact Matrix.posSemidef_sum _ fun i hi => psd i (by have := mem_range.1 hi; omega)
    rw [hw, flB_E_add pw (psd m (by omega)) hm hC, funext fun φ => ih (by omega) (fun j hj => hs j (by omega)) φ]
    have e : st_E (E.Γ m) (fun φ => Complex.exp (-flB_u E γ V₀ m) * st_Z (E.w m) (E.flow γ V₀ m).1 (E.flow γ V₀ m).2 φ) φ =
        Complex.exp (-flB_u E γ V₀ m) * st_E (E.Γ m) (st_Z (E.w m) (E.flow γ V₀ m).1 (E.flow γ V₀ m).2) φ := by
      unfold st_E; exact integral_const_mul _ _
    rw [e, hs m (by omega) (by rintro rfl; rfl) φ, ← mul_assoc, ← Complex.exp_add]
    have e2 : -flB_u E γ V₀ (m + 1) = -flB_u E γ V₀ m + -∑ x, st_oU (E.w m) (E.Γ m) (E.flow γ V₀ m).1 (E.flow γ V₀ m).2 x := by
      unfold flB_u; rw [sum_range_succ]; ring
    rw [e2]; rfl

/-- Real data stay real along the flow. -/
theorem flB_real {γ : ℕ → ℂ} {V₀ : E.Pot} (hV : ∀ x S, (V₀ x S).im = 0) {m : ℕ} (hγ : ∀ j < m, (γ j).im = 0) :
    (∀ x S, ((E.flow γ V₀ m).1 x S).im = 0) ∧ (∀ X φ, ((E.flow γ V₀ m).2 X φ).im = 0) ∧ (flB_u E γ V₀ m).im = 0 := by
  induction m with
  | zero => exact ⟨hV, fun _ _ => rfl, by simp [flB_u]⟩
  | succ m ih =>
    obtain ⟨a, b, c⟩ := ih fun j hj => hγ j (by omega)
    obtain ⟨r1, r2, r3⟩ := st_real (w := E.w m) (Γ := E.Γ m) (hγ m (by omega)) a b
    refine ⟨r1, r3, ?_⟩
    unfold flB_u at c ⊢
    rw [sum_range_succ, Complex.add_im, c, zero_add, Complex.im_sum]
    exact sum_eq_zero fun x _ => r2 x

/-- **Package F5a.** For the constants of the step and every `B`: along a flow that stays in the domain, over a background, `e^{-V₀(Λ)}` is
integrable, and the integral over `w_m`, `m ≤ J`, is `e^{-u_m} Z_m` with `u_m` real. The three bounds on the flow are `dom`, `adm`, `bdK` of
`fl_AtScale` (with `C ≤ C_RG (1+B)³`; the domain grows with `B`). -/
theorem flB_F5a {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CL CR Cc : ℝ} {Mc : ℕ → ℕ → ℝ} (hN : 2 ≤ Nc)
    (hS : fl_StepOK Nc L q Cp CL CR Cc Mc) {B : ℝ} (hB : 1 ≤ B) : ∃ gs : ℝ, 0 < gs ∧ ∀ (N J : ℕ) (σ aD a : ℝ),
    let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
    E.Ok → ∀ (Cb : ℝ) (g : ℕ → ℝ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → fl_Bgd E CR Cb g Vb Kb γ → ∀ V₀ : E.Pot,
      (∀ j ≤ J, st_DB j (g j) B Cp (E.flow γ V₀ j).1 ∧ st_Adm (E.flow γ V₀ j).2 ∧
        st_nK q 1 (g j) (E.flow γ V₀ j).2 ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g j ^ 3)) → ∀ m ≤ J,
      (∀ φ : E.Fld, Integrable (fun ζ => Complex.exp (-st_VX V₀ univ (φ + WithLp.ofLp ζ))) (st_P (E.w m))) ∧
      (flB_u E γ V₀ m).im = 0 ∧ ∀ φ, st_E (E.w m) (fun ψ => Complex.exp (-st_VX V₀ univ ψ)) φ =
        Complex.exp (-flB_u E γ V₀ m) * st_Z (E.w m) (E.flow γ V₀ m).1 (E.flow γ V₀ m).2 φ := by
  obtain ⟨gs, CB, h1, h2, H⟩ := hS B hB
  refine ⟨gs, h1, fun N J σ aD a => ?_⟩
  intro E hE Cb g Vb Kb γ hg0 hb V₀ hf m hm
  have hg : ∀ j ≤ J, g j ≤ gs := fun j => by
    induction j with
    | zero => exact fun _ => hg0
    | succ j ih => exact fun hj => (hb.gr j hj).2.trans (ih (by omega))
  obtain ⟨⟨C, hC⟩, hmeas⟩ := flB_exp_bd (L := L) (N := N) (hb.g0 0 (Nat.zero_le _)) (hf 0 (Nat.zero_le _)).1
  refine ⟨fun φ => ?_, ?_, ?_⟩
  · exact Integrable.of_bound (hmeas.comp (measurable_const.add (WithLp.measurable_ofLp 2 _))).aestronglyMeasurable C (.of_forall fun _ => hC _)
  · refine (flB_real E (hf 0 (Nat.zero_le _)).1.real fun j hj => ?_).2.2
    have hj' : j ≤ E.J := hj.le.trans hm
    rw [(hb.bg j hj').gam]; exact st_real_gam (hb.bg j hj').dom.real (hb.real j hj') _ _
  · refine flB_chain E hN hE hC hmeas (by show m ≤ J + 1; omega) fun j hj h0 => ?_
    have hj' : j ≤ J := by omega
    obtain ⟨d1, d2, d3⟩ := hf j hj'
    have hr := hb.gr j (by show j < J; omega)
    have p0 := hb.g0 j hj'
    exact (H N j σ aD a _ (hE.sc j hj') (g j) (g (j + 1)) p0 (hg j hj') hr.1 (hr.2.trans (by linarith)) (Vb j) (Kb j) (γ j) (hb.bg j hj')
      _ _ d1 d2 d3).1.exact h0
end Rg
