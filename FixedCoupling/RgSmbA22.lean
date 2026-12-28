import FixedCoupling.RgSmbA21
/-!
# P4, part 22: the average at the scale `r ≥ C₂ s`: `smb_scale`

`a²Q(r)/r⁸ ≤ K(a²(1+S)+r⁻²)` with `K` that does not depend on the size `M` of the typical fields, if the fields are typical up to probability `𝖫⁻³`.
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam}

lemma smb_LP_mono {a R C C' : ℝ} {J u : F.Site a → F.Site a → ℝ} (H : sm_LP F a R C J u) (h : C ≤ C') (a0 : 0 < a) (R0 : 0 < R) : sm_LP F a R C' J u := by
  have O0 : ∀ x : F.Site a, 0 < F.Om a x := fun x => bx_conf_pos _
  have L0 : 0 ≤ F.Lam a := by unfold sm_Fam.Lam sm_Fam.Li; positivity
  exact ⟨H.eq, H.trJ, H.tru, H.J0, fun x y h0 => (H.Js x y h0).trans (by gcongr), fun n hn w x y => (H.Jd n hn w x y).trans (by gcongr), fun x => (H.Jm x).trans (by gcongr),
    fun x hx => (H.JO x hx).trans (by have := O0 x; gcongr), fun x y h0 => (H.us x y h0).trans (by gcongr), fun n hn w x y => (H.ud n hn w x y).trans (by gcongr), fun x => (H.ul x).trans h, fun x => (H.uc x).trans (by gcongr)⟩

lemma smb_Rb_ev {R : ℝ} (R0 : 0 < R) : ∀ᶠ a : ℝ in 𝓝[>] 0, sm_Rb a ≤ R := by
  have h1 : Tendsto (fun a : ℝ => sh_Rb2 a) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 * sh_e by unfold sh_e; norm_num)).comp sm_LL
    refine this.congr fun a => ?_
    simp only [Function.comp]; unfold sh_Rb2; congr 1; ring
  filter_upwards [h1.eventually (gt_mem_nhds (show 0 < R ^ 2 by positivity))] with a h
  unfold sm_Rb
  exact (Real.sqrt_le_sqrt h.le).trans_eq (Real.sqrt_sq R0.le)

lemma smb_as_ev (B : sm_Base F) {R : ℝ} (R0 : 0 < R) : ∀ᶠ a : ℝ in 𝓝[>] 0, a * smb_s F a ≤ R := by
  have h1 : Tendsto (fun a : ℝ => (F.L : ℝ) ^ 2 * (F.g a) ^ (1 - sh_k)) (𝓝[>] 0) (𝓝 0) := by
    have g0 : Tendsto (fun a => F.g a) (𝓝[>] 0) (𝓝 0) := by
      have := B.g.mul sm_LL.inv_tendsto_atTop
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [smb_sz B] with a Z
      have := Z.l1
      simp only [Pi.inv_apply]; field_simp
    have := (g0.rpow_const (p := 1 - sh_k) (Or.inr (by unfold sh_k sh_e; norm_num))).const_mul ((F.L : ℝ) ^ 2)
    rwa [Real.zero_rpow (by unfold sh_k sh_e; norm_num), mul_zero] at this
  filter_upwards [h1.eventually (gt_mem_nhds (show 0 < R ^ 2 by positivity)), smb_sz B] with a h Z
  have := Z.a0
  exact (sq_le_sq₀ (by positivity) R0.le).1 (Z.s1.trans h.le)

/-- The lump. -/
lemma smb_lump (B : sm_Base F) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → 0 < F.p a ∧ ∀ x, (0 ≤ F.p a * F.om a x ∧ F.p a * F.om a x ≤ 6 * F.Ct * a ^ 2) ∧ |F.p a * F.tl a t x| ≤ 6 * F.Ct * a ^ 2 := by
  obtain ⟨c, C, c0, hz⟩ := B.zs
  obtain ⟨Cω, hl⟩ := B.lump
  filter_upwards [hz, hl, smb_sz B, B.side] with a hz hl Z sd t ht
  have a0 := Z.a0
  have l1 := Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have z0 : 0 < F.zs a := lt_of_lt_of_le (by positivity) hz.1
  have p0 : 0 < F.p a := by unfold sm_Fam.zs at z0; exact inv_pos.1 z0
  have pz : F.p a * F.zs a = 1 := mul_inv_cancel₀ p0.ne'
  have Ct := B.Ct
  have main : ∀ x, 0 ≤ F.p a * F.om a x ∧ F.p a * F.om a x ≤ 6 * F.Ct * a ^ 2 := fun x => by
    have e : F.p a * F.om a x = F.Ct * a ^ 2 * F.th a x := by unfold sm_Fam.om; linear_combination (F.Ct * a ^ 2 * F.th a x) * pz
    have n0 : 0 ≤ F.nr a x := by unfold sm_Fam.nr bx_nr; positivity
    have s1 : 1 ≤ F.side a := (one_le_pow₀ (by linarith)).trans sd.1
    have t1 : F.Om a x ≤ 2 := by rw [smb_Om_eq, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (F.nr a x)]
    have t2 := smb_Om_pos (a := a) x
    have t3 : (bx_LL a ^ (2 * F.pw))⁻¹ * min 1 (F.nr a x / bx_LL a ^ F.pw) ^ 4 ≤ 1 := by
      have m0 : 0 ≤ min 1 (F.nr a x / bx_LL a ^ F.pw) := le_min zero_le_one (by positivity)
      exact mul_le_one₀ (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) (by positivity) (pow_le_one₀ m0 (min_le_left _ _))
    have t4 : bx_LL a ^ 3 / F.side a ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc _ ≤ bx_LL a ^ (F.pw + 3) := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ F.side a := sd.1
        _ ≤ _ := by nlinarith
    have t5 : 0 ≤ (bx_LL a ^ (2 * F.pw))⁻¹ * min 1 (F.nr a x / bx_LL a ^ F.pw) ^ 4 := by
      have m0 : 0 ≤ min 1 (F.nr a x / bx_LL a ^ F.pw) := le_min zero_le_one (by positivity)
      positivity
    have t6 : 0 ≤ bx_LL a ^ 3 / F.side a ^ 2 := by positivity
    have th0 : 0 ≤ F.th a x ∧ F.th a x ≤ 6 := by unfold sm_Fam.th; constructor <;> nlinarith
    rw [e]
    refine ⟨mul_nonneg (by positivity) th0.1, ?_⟩
    calc _ ≤ F.Ct * a ^ 2 * 6 := mul_le_mul_of_nonneg_left th0.2 (by positivity)
      _ = _ := by ring
  refine ⟨p0, fun x => ⟨main x, ?_⟩⟩
  rw [abs_mul, abs_of_pos p0]
  exact (mul_le_mul_of_nonneg_left ((hl t ht).le x) p0.le).trans (main x).2
end Rg
