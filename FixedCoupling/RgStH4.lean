import FixedCoupling.RgStH3
import FixedCoupling.RgStC6
/-!
# Package 8, file 4: algebra for 8e
* `stH_van`: order of vanishing at zero field. `stH_beta_van`: `e^{-v}(1+v+v²/2) - 1` has no Taylor coefficients of order `≤ 5`.
* `stH_Lin1_drop`: the constant part of `V` does not enter `Lin1`. `stH_Lin1_split`: the splitting with `β`.
-/
open Finset
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section van
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
def stH_van (n : ℕ) (f : F → A) : Prop := ∀ i < n, iteratedFDeriv ℝ i f 0 = 0
theorem stH_van_smul [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] {a b : ℕ} {f : F → ℂ} {g : F → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : stH_van a f) (h' : stH_van b g) :
    stH_van (a + b) (fun x => f x • g x) := fun n hn => by
  rw [← norm_eq_zero]
  refine le_antisymm ((norm_iteratedFDeriv_smul_le hf hg 0 (by exact_mod_cast le_top)).trans (le_of_eq ?_)) (norm_nonneg _)
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  by_cases h1 : i < a
  · rw [h i h1]; simp
  · rw [h' (n - i) (by omega)]; simp
theorem stH_beta_van {v : F → ℂ} (hv : ContDiff ℝ ∞ v) (h0 : v 0 = 0) (he : ∀ x, v (-x) = v x) :
    stH_van 6 (fun x => Complex.exp (-v x) * (1 + v x + v x ^ 2 / 2) - 1) := by
  have h1 : fderiv ℝ v 0 = 0 := by
    have d := (hv.differentiable (by norm_num) 0).hasFDerivAt
    have d0 : HasFDerivAt v (fderiv ℝ v 0) (-(0:F)) := by rw [neg_zero]; exact d
    have d2 := d0.comp (0:F) (hasFDerivAt_id (0:F)).neg
    have e : (v ∘ Neg.neg) = v := funext he
    rw [e] at d2
    have this := d.unique d2
    exact ContinuousLinearMap.ext fun y => self_eq_neg.1 ((DFunLike.congr_fun this y).trans ((fderiv ℝ v 0).map_neg y))
  have v2 : stH_van 2 v := fun i hi => by
    interval_cases i
    · rw [← norm_eq_zero, norm_iteratedFDeriv_zero, h0, norm_zero]
    · rw [← norm_eq_zero, ← zero_add 1, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, h1, norm_zero]
  have dv : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by exact_mod_cast le_top)
  have v1 : stH_van 1 (fderiv ℝ v) := fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, h1, norm_zero]
  have hexp : ContDiff ℝ ∞ fun x => -(Complex.exp (-v x) / 2) := (hv.neg.cexp.div_const 2).neg
  have key := stH_van_smul hv (hv.smul (hexp.smul dv)) v2 (stH_van_smul hv (hexp.smul dv) v2 (stH_van_smul hexp dv (a := 0) (fun _ h => absurd h (by omega)) v1))
  intro n hn
  cases n with
  | zero => rw [← norm_eq_zero, norm_iteratedFDeriv_zero]; simp [h0]
  | succ n =>
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (fun x => Complex.exp (-v x) * (1 + v x + v x ^ 2 / 2) - 1) = fun x => v x • v x • (-(Complex.exp (-v x) / 2)) • fderiv ℝ v x := by
      funext x
      have d := (hv.differentiable (by norm_num) x).hasFDerivAt
      have d1 := d.neg.cexp
      have d2 := (d.const_add 1).add ((d.pow 2).mul_const (1 / 2 : ℂ))
      have := ((d1.mul d2).sub_const 1).fderiv
      have e2 : (fun x => Complex.exp (-v x) * (1 + v x + v x ^ 2 / 2) - 1) = fun x => Complex.exp (-v x) * ((1 + v x) + v x ^ 2 * (1 / 2)) - 1 := by
        funext x; ring
      rw [e2]; refine this.trans ?_
      ext y
      simp; ring
    rw [e, norm_eq_zero]; exact key n (by omega)
end van

section loc
variable {L N j : ℕ} [NeZero L]
theorem stH_loc_sub {F G : st_Fn L N} (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0) (z X) : st_loc z X (F - G) = st_loc z X F - st_loc z X G := by
  have h := stC_loc_lin (-1 : ℂ) hG hF z X
  rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at h; exact h
/-- The constant part. -/
theorem stH_Vb_drop (V : st_Pot L N) (b : st_Blk L N j) (φ) : st_Vb V b φ = st_Vb (st_drop V) b φ + ∑ x ∈ st_bl b, V x .one := by
  have h : V = st_drop V + st_cst V := by funext x S; by_cases hS : S = .one <;> simp [st_drop, st_cst, hS]
  conv_lhs => rw [h]
  rw [st_Vb, st_VX_add, Pi.add_apply]
  congr 1
  simp only [st_VX, Finset.sum_apply, st_Vx_cst]
theorem stH_Vb_drop_zero (V : st_Pot L N) (b : st_Blk L N j) : st_Vb (st_drop V) b 0 = 0 := by
  simp only [st_Vb, st_VX, st_Vx, Finset.sum_apply, stH_mon_zero]
  refine sum_eq_zero fun x _ => sum_eq_zero fun S _ => ?_
  by_cases hS : S = .one <;> simp [st_drop, hS]
theorem stH_I_drop {w : st_Cov L N} (hk : ∀ (A A' : st_Pot L N) x, st_Wb w (st_drop A) (st_drop A') x = st_Wb w A A' x) (V : st_Pot L N) (b : st_Blk L N j) (φ) :
    st_I w V b φ = Complex.exp (-∑ x ∈ st_bl b, V x .one) * st_I w (st_drop V) b φ := by
  have e : st_WB w (st_drop V) b = st_WB w V b := sum_congr rfl fun x _ => hk _ _ _
  simp only [st_I, e, stH_Vb_drop V, neg_add, Complex.exp_add]; ring
end loc

section env
variable {E : st_Env}
theorem stH_Lin1_drop (h1g : Spec1g) (h1k : Spec1k) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) (V : E.Pot) {k : E.Act} (hk : st_Adm k) {Y} (hY : Small E.G Y) :
    E.Lin1 (st_drop V) k Y = E.Lin1 V k Y := by
  obtain ⟨hl, hs⟩ := stH_Wfacts h1g h2a h2e E hE
  have hk1 := h1k E hE E.w (h2a E hE).2.1
  set c : ℂ := ∏ b ∈ Y, Complex.exp (-∑ x ∈ st_bl b, V x .one) with hc
  have c0 : c ≠ 0 := prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _
  have eP : ∀ φ, ∏ b ∈ Y, st_I E.w V b φ = c * ∏ b ∈ Y, st_I E.w (st_drop V) b φ := fun φ => by
    rw [hc, ← prod_mul_distrib]; exact prod_congr rfl fun b _ => stH_I_drop hk1 V b φ
  have eK : st_KI E.w V k Y = c⁻¹ • st_KI E.w (st_drop V) k Y := by
    funext φ; simp only [st_KI, eP, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm c, ← div_div, div_eq_inv_mul]
  have eL : st_LocX Y (st_KI E.w V k Y) = c⁻¹ • st_LocX Y (st_KI E.w (st_drop V) k Y) := by
    funext x S
    simp only [st_LocX, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [eK]; exact stH_loc_smul _ (stH_KI_smooth hs _ hk hY.1) _ _ _
    · simp
  have eV : ∀ φ, st_VX (st_LocX Y (st_KI E.w V k Y)) (st_sites Y) φ = c⁻¹ * st_VX (st_LocX Y (st_KI E.w (st_drop V) k Y)) (st_sites Y) φ := fun φ => by
    rw [eL]; simp only [st_VX, st_Vx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  funext φ
  simp only [st_Env.Lin1, hY, ite_true, eP, eV]
  field_simp

/-- `v = V'(Y)`, `β = 1 + v + v²/2`. -/
noncomputable def stH_v (V : E.Pot) (Y : Finset E.Bk) : E.Fn := ∑ b ∈ Y, st_Vb (st_drop V) b
noncomputable def stH_be (V : E.Pot) (Y : Finset E.Bk) : E.Fn := fun φ => 1 + stH_v V Y φ + stH_v V Y φ ^ 2 / 2
theorem stH_nb_sq {Y : Finset E.Bk} {b : E.Bk} (hb : b ∈ Y) : (st_nb 15 b : Set E.Site) ⊆ st_sq Y := stF_nb_sq hb
theorem stH_v_reg (h1a : Spec1a) (hE : E.Ok) (V : E.Pot) (Y : Finset E.Bk) : st_Reg (stH_v V Y) (st_sq Y) :=
  stF_Reg_sum _ _ fun b hb => stF_Reg_mono (stF_Reg_mono (stF_Vb_reg h1a hE (stC_ok hE).1 _ b) (stF_nb_mono (by norm_num) b)) (stH_nb_sq hb)
theorem stH_be_reg (h1a : Spec1a) (hE : E.Ok) (V : E.Pot) (Y : Finset E.Bk) : st_Reg (stH_be V Y) (st_sq Y) := by
  have h := stH_v_reg h1a hE V Y
  exact ⟨(contDiff_const.add h.smooth).add ((h.smooth.pow 2).div_const 2), fun φ => by simp only [stH_be, h.even], fun φ ψ e => by simp only [stH_be, h.dep φ ψ e]⟩
noncomputable def stH_IY (V : E.Pot) (Y : Finset E.Bk) : E.Fn := ∏ b ∈ Y, st_I E.w (st_drop V) b
theorem stH_IY_reg (h1a : Spec1a) (h2e : Spec2e) (hE : E.Ok) (V : E.Pot) (Y : Finset E.Bk) : st_Reg (stH_IY V Y) (st_sq Y) :=
  stF_Reg_prod _ _ fun b hb => stF_Reg_mono (stF_Iw_reg h1a h2e hE _ b) (stH_nb_sq hb)

/-- `Loc_Y(I^Y β - 1) = 0`. -/
theorem stH_null_beta (h1a : Spec1a) (h2e : Spec2e) (h3b : Spec3b) (h3c : Spec3c) (hE : E.Ok) (V : E.Pot) {Y : Finset E.Bk} (hY : Small E.G Y) :
    st_loc (st_base Y) (st_sites Y) (stH_IY V Y * stH_be V Y - 1) = 0 := by
  classical
  have hj := (stC_ok hE).1
  obtain ⟨c1, c2⟩ := h3c E hE Y hY
  have rW : ∀ b, st_Reg (1 + st_WB E.w (st_drop V) b) (st_nb 15 b) := fun b => stF_Reg_add stF_Reg_one (stF_WB_reg h2e hE _ b)
  have rP : ∀ T ⊆ Y, st_Reg (∏ b ∈ T, (1 + st_WB E.w (st_drop V) b)) (st_sq Y) := fun T hT =>
    stF_Reg_prod _ _ fun b hb => stF_Reg_mono (rW b) (stH_nb_sq (hT hb))
  have n0 : ∀ b ∈ Y, st_loc (st_base Y) (st_sites Y) (st_WB E.w (st_drop V) b) = 0 := fun b hb => by
    have : ∀ s ⊆ st_bl b, st_loc (st_base Y) (st_sites Y) (∑ x ∈ s, st_W E.w (st_drop V) x) = 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => intro _; rw [sum_empty]; exact stC_loc_zero _ _
      | insert a s ha ih =>
        intro hs
        rw [sum_insert ha]
        have hr : ∀ x, ContDiff ℝ ∞ (st_W E.w (st_drop V) x) := fun x => (h2e E hE _ _ x).2.2.1.smooth
        have hr' : ContDiff ℝ ∞ (∑ x ∈ s, st_W E.w (st_drop V) x) := by
          have : (∑ x ∈ s, st_W E.w (st_drop V) x) = fun φ => ∑ x ∈ s, st_W E.w (st_drop V) x φ := by funext φ; simp
          rw [this]; exact ContDiff.sum fun x _ => hr x
        have h := stC_loc_lin (1 : ℂ) (hr a).contDiffAt hr'.contDiffAt (st_base Y) (st_sites Y)
        rw [one_smul, one_smul] at h
        rw [h, ih ((subset_insert a s).trans hs), add_zero]
        refine c1 _ _ a ?_
        have := (st_mem_bl hj).1 (hs (mem_insert_self a s))
        simp [st_sites, this, hb]
    exact this _ subset_rfl
  have n1 : ∀ T ⊆ Y, st_loc (st_base Y) (st_sites Y) (∏ b ∈ T, (1 + st_WB E.w (st_drop V) b) - 1) = 0 := fun T => by
    induction T using Finset.induction_on with
    | empty => intro _; rw [prod_empty, sub_self]; exact stC_loc_zero _ _
    | insert a T ha ih =>
      intro hT
      have hT' := (subset_insert a T).trans hT
      have haY := hT (mem_insert_self a T)
      have r1 := stF_Reg_mono (stF_WB_reg h2e hE (st_drop V) a) (stH_nb_sq haY)
      have r2 := rP T hT'
      have e : ∏ b ∈ insert a T, (1 + st_WB E.w (st_drop V) b) - 1 = (1 : ℂ) • (st_WB E.w (st_drop V) a * ∏ b ∈ T, (1 + st_WB E.w (st_drop V) b)) +
          (∏ b ∈ T, (1 + st_WB E.w (st_drop V) b) - 1) := by rw [prod_insert ha, one_smul]; ring
      rw [e, stC_loc_lin (1 : ℂ) (stF_Reg_mul r1 r2).smooth.contDiffAt (stF_Reg_sub r2 stF_Reg_one).smooth.contDiffAt, ih hT',
        h3b E hE Y hY _ _ r1.germ r2.germ (n0 a haY)]
      simp
  have rv := stH_v_reg h1a hE V Y
  have r2 := rP Y subset_rfl
  set b₀ : E.Fn := fun x => Complex.exp (-stH_v V Y x) * (1 + stH_v V Y x + stH_v V Y x ^ 2 / 2) - 1 with hb
  have rb : st_Reg b₀ (st_sq Y) := ⟨((rv.smooth.neg.cexp).mul (stH_be_reg h1a hE V Y).smooth).sub contDiff_const, fun φ => by simp only [hb, rv.even],
    fun φ ψ e => by simp only [hb, rv.dep φ ψ e]⟩
  have nb : st_loc (st_base Y) (st_sites Y) b₀ = 0 := c2 _ rb.smooth.contDiffAt fun i hi =>
    stH_beta_van rv.smooth (by simp only [stH_v, Finset.sum_apply]; exact sum_eq_zero fun b _ => stH_Vb_drop_zero V b) rv.even i (by omega)
  have e : stH_IY V Y * stH_be V Y - 1 = (1 : ℂ) • (b₀ * ∏ b ∈ Y, (1 + st_WB E.w (st_drop V) b)) + (∏ b ∈ Y, (1 + st_WB E.w (st_drop V) b) - 1) := by
    funext φ
    have : Complex.exp (-stH_v V Y φ) = ∏ b ∈ Y, Complex.exp (-st_Vb (st_drop V) b φ) := by
      rw [← Complex.exp_sum, sum_neg_distrib, stH_v, Finset.sum_apply]
    simp only [stH_IY, st_I, hb, stH_be, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, Finset.prod_apply, prod_mul_distrib, this, one_smul]
    ring
  rw [e, stC_loc_lin (1 : ℂ) (stF_Reg_mul rb r2).smooth.contDiffAt (stF_Reg_sub r2 stF_Reg_one).smooth.contDiffAt, n1 Y subset_rfl, h3b E hE Y hY _ _ rb.germ r2.germ nb]
  simp
/-- **The splitting.** -/
theorem stH_Lin1_split (h1a : Spec1a) (h2e : Spec2e) (h3b : Spec3b) (h3c : Spec3c) (hE : E.Ok) (V : E.Pot) {k : E.Act} (hk : st_Adm k) {Y : Finset E.Bk}
    (hY : Small E.G Y) : E.Lin1 (st_drop V) k Y = k Y * ((1 - stH_IY V Y * stH_be V Y) - st_VX (st_LocX Y (1 - stH_IY V Y * stH_be V Y)) (st_sites Y)) +
      stH_IY V Y * (stH_be V Y * k Y - st_VX (st_LocX Y (stH_be V Y * k Y)) (st_sites Y)) := by
  have hn := stH_null_beta h1a h2e h3b h3c hE V hY
  have rI := stH_IY_reg h1a h2e hE V Y
  have rb := stH_be_reg h1a hE V Y
  have rk : st_Reg (k Y) (st_sq Y) := stF_adm_reg hk hY.1
  obtain ⟨-, gK⟩ := stC_KI_germ (w := E.w) (V := st_drop V) hk hY (stF_Iw_reg h1a h2e hE _) fun b => stH_I_ne _ _ _
  have r1 : st_Reg (stH_IY V Y * stH_be V Y - 1) (st_sq Y) := stF_Reg_sub (stF_Reg_mul rI rb) stF_Reg_one
  have e1 : st_loc (st_base Y) (st_sites Y) (1 - stH_IY V Y * stH_be V Y) = 0 := by
    have := stC_loc_lin (-1 : ℂ) r1.smooth.contDiffAt (contDiffAt_const (c := (0 : ℂ))) (st_base Y) (st_sites Y)
    rw [hn, smul_zero, zero_add] at this
    rw [show (1 - stH_IY V Y * stH_be V Y) = (-1 : ℂ) • (stH_IY V Y * stH_be V Y - 1) + fun _ => 0 by funext φ; simp, this]
    exact stC_loc_zero _ _
  have e2 : st_LocX Y (st_KI E.w (st_drop V) k Y) = st_LocX Y (stH_be V Y * k Y) := by
    have g0 : ∀ᶠ φ in 𝓝 (0 : E.Fld), stH_IY V Y φ ≠ 0 := by
      have : stH_IY V Y 0 ≠ 0 := by rw [stH_IY, Finset.prod_apply]; exact prod_ne_zero_iff.2 fun b _ => stH_I_ne _ _ _
      exact rI.smooth.continuous.continuousAt.eventually_ne this
    have e : stH_be V Y * k Y =ᶠ[𝓝 0] st_KI E.w (st_drop V) k Y + (stH_IY V Y * stH_be V Y - 1) * st_KI E.w (st_drop V) k Y := by
      filter_upwards [g0] with φ h
      have hI : ∏ b ∈ Y, st_I E.w (st_drop V) b φ = stH_IY V Y φ := by rw [stH_IY, Finset.prod_apply]
      simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, st_KI, hI]
      field_simp; ring
    have g := gK.smooth.self_of_nhds
    have h := stC_loc_lin (1 : ℂ) g (st_Germ_mul r1.germ gK).smooth.self_of_nhds (st_base Y) (st_sites Y)
    rw [one_smul, one_smul, h3b E hE Y hY _ _ r1.germ gK hn, add_zero] at h
    funext x S
    simp only [st_LocX]; rw [stC_loc_germ e, h]
  have e3 : st_LocX Y (1 - stH_IY V Y * stH_be V Y) = 0 := by funext x S; simp [st_LocX, e1]
  have e4 : st_VX (0 : E.Pot) (st_sites Y) = 0 := by funext φ; simp [st_VX, st_Vx]
  rw [e3, e4]
  funext φ
  have hI : ∏ b ∈ Y, st_I E.w (st_drop V) b φ = stH_IY V Y φ := by rw [stH_IY, Finset.prod_apply]
  simp only [st_Env.Lin1, hY, ite_true, e2, hI, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply]
  ring
end env
end Rg
