import RealTime.AdsTOS

/-!
# The theory in real time on the half-space, with dilatations

`theory_rep`: the theory for given realisations of the two kernels; `real_time_half`, `real_time_scale`.
-/

open Filter Topology Complex
open scoped ComplexOrder Matrix
open FlatTriviality DSTriviality.OS

namespace RealTime.AdsT

/-! ### Dilatations -/

lemma dl_add (p : ℕ) (s t : ℝ) (f : PH) : dl p (s + t) f = dl p s (dl p t f) := Subtype.ext (dil_dil p s t f.1).symm
lemma dl_zero (p : ℕ) (f : PH) : dl p 0 f = f := Subtype.ext (dil_zero p f.1)

section rep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {K : Matrix PH PH ℂ} {v : PH → H} (R : Rep K H v) (S : Shift K tau)
  (sy : ∀ a ha f g, K (sig a ha f) (sig a ha g) = K f g) (p : ℕ) (sd : ∀ t f g, K (dl p t f) (dl p t g) = K f g)
include R sd

lemma dl_act (t : ℝ) (f : PH) : op v (dl p t) (v f) = v (dl p t f) := R.op_v (R.contr_sym (sd t)) f

lemma dl_mul (s t : ℝ) : op v (dl p (s + t)) = op v (dl p s) * op v (dl p t) := R.ext fun f => by
  change _ = op v (dl p s) (op v (dl p t) (v f))
  rw [dl_act R p sd, dl_act R p sd, dl_act R p sd, dl_add]

lemma dl_near (nd : ∀ f, Tendsto (fun t => K f (dl p t f)) (𝓝 0) (𝓝 (K f f))) (x : H) : Tendsto (fun t => op v (dl p t) x) (𝓝 0) (𝓝 x) := by
  refine strong_of (v := v) (Eventually.of_forall fun t y => R.op_norm (R.contr_sym (sd t)) y) R.dense (fun f => ?_) x
  have n : ∀ y, ‖v y‖ ^ 2 = (K y y).re := fun y => by rw [← R.ip]; exact (inner_self_eq_norm_sq (𝕜 := ℂ) (v y)).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l : Tendsto (fun t => √(2 * (K f f).re - 2 * (K f (dl p t f)).re)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp ((((continuous_re.tendsto _).comp (nd f)).const_mul 2).const_sub (2 * (K f f).re))
    rwa [sub_self, Real.sqrt_zero] at this
  refine l.congr fun t => ?_
  rw [dl_act R p sd, ← Real.sqrt_sq (norm_nonneg (v (dl p t f) - v f)), norm_sub_rev, norm_sub_sq (𝕜 := ℂ), n, n, sd, R.ip]
  congr 1
  change _ = _ - 2 * (K f (dl p t f)).re + _
  ring

include S sy

/-- The dilatations. -/
theorem dilates (nd : ∀ f, Tendsto (fun t => K f (dl p t f)) (𝓝 0) (𝓝 (K f f))) : Dilates p (ext0 v) (Eop v) (Wop v) fun t => op v (dl p t) := by
  have Wv : ∀ a (ha : a 0 = 0) f, Wop v a (v f) = v (sig a ha f) := fun a ha f => by rw [Wop_eq v ha]; exact R.op_v (R.contr_sym (sy a ha)) f
  refine ⟨fun t f hf => ?_, fun t => R.op_inner (sd t), R.ext fun f => ?_, dl_mul R p sd, fun x => ?_, fun t z hz => ?_, fun t a ha => R.ext fun f => ?_⟩
  · rw [ext0_pos v hf, dl_act R p sd, ext0_pos v (pos_dil p t hf)]; rfl
  · rw [dl_act R p sd, dl_zero]; rfl
  · refine continuous_iff_continuousAt.2 fun t => ?_
    have z : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by simpa using (continuous_id.sub continuous_const).tendsto (f := fun s : ℝ => s - t) t
    refine (((op v (dl p t)).continuous.tendsto x).comp ((dl_near R p sd nd x).comp z)).congr fun s => ?_
    have := dl_mul R p sd t (s - t)
    rw [add_sub_cancel] at this
    rw [this]; rfl
  · refine Eop_unique R S (Real.exp t) (Real.exp_pos t) (fun s hs f => ?_) hz
    have e0 := mul_pos (Real.exp_pos t) hs
    rw [Eop_real R S hs.le, dl_act R p sd, dl_act R p sd, Eop_real R S e0.le]
    refine congrArg v (Subtype.ext ?_)
    change dil p t (tau s f).1 = _
    rw [tau_val hs.le, tau_val e0.le, dil_slide, tvec_smul]; rfl
  · change op v (dl p t) (Wop v a (v f)) = Wop v _ (op v (dl p t) (v f))
    rw [Wv a ha, dl_act R p sd, dl_act R p sd, Wv _ (by simp [ha])]
    exact congrArg v (Subtype.ext (dil_slide p t a f.1))

end rep

section cov
variable {C : HTest → HTest → ℝ} (h : HalfCov C)
include h

/-- The theory in given realisations of the two kernels. -/
theorem theory_rep {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {v : PH → H} {k : PH → K}
    (R : Rep (KF C) H v) (Q : Rep (K1 C) K k) : Theory C (ext0 v) (Eop v) (Wop v) (ext0 k) (Eop k) (Wop k) := by
  have S := shiftF h
  have S1 := shift1 h
  have T := R.csemi S
  have T1 := Q.csemi S1
  have D := dynamics R S (symF h) (nearF h)
  have D1 := dynamics Q S1 (sym1 h) (near1 h)
  have z0 : trefl 0 = 0 := rfl
  refine ⟨fun f g hf hg => ?_, D, ?_, fun z hz => ?_, fun a ha => ?_, fun f g hf hg => ?_, D1, fun z hz f g hf hg => ?_⟩
  · rw [ext0_pos v hf, ext0_pos v hg, R.ip, KF_eq]
    congr 2
    simp only [sub_l h, sub_r h, refl_inv h, h.symm g (trefl f)]; ring
  · have n := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v ⟨0, posT_zero⟩)
    rw [R.ip, KF_eq] at n
    simp only [z0, zero_l h, add_zero, neg_zero, zero_div, Real.exp_zero, ofReal_one] at n
    have n : (1 : ℝ) = ‖v ⟨0, posT_zero⟩‖ ^ 2 := ofReal_injective (by rw [ofReal_pow]; exact n)
    rw [ext0_pos v posT_zero]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 n.symm
  · rw [ext0_pos v posT_zero]
    refine ext_inner_left ℂ fun x => sub_eq_zero.1 ?_
    refine half_unique (F := fun z => inner ℂ x (Eop v z (v ⟨0, posT_zero⟩)) - inner ℂ x (v ⟨0, posT_zero⟩)) (fun z hz => ?_) ?_ (fun t ht => ?_) hz
    · have d2 := (T.E_diff z hz).clm_apply (differentiableWithinAt_const (v ⟨0, posT_zero⟩))
      exact (((innerSL ℂ x).differentiableAt.comp_differentiableWithinAt z d2)).sub_const _
    · exact ((innerSL ℂ x).continuous.comp_continuousOn (T.E_cont _)).sub continuousOn_const
    · rw [Eop_real R S ht.le]
      have : tau t ⟨0, posT_zero⟩ = ⟨0, posT_zero⟩ := Subtype.ext (by rw [tau_val ht.le]; exact ext_val fun _ => rfl)
      rw [this, sub_self]
  · rw [D.space a ha 0 posT_zero]
    exact congrArg (ext0 v) (ext_val fun _ => rfl)
  · rw [ext0_pos k hf, ext0_pos k hg, Q.ip]; rfl
  · rw [ext0_pos v hf, ext0_pos v hg, ext0_pos k hf, ext0_pos k hg]
    refine sub_eq_zero.1 ?_
    refine half_unique (F := fun z => inner ℂ (v ⟨f, hf⟩) (Eop v z (v ⟨g, hg⟩)) - Real.exp (-(C f f + C g g) / 2) * exp (inner ℂ (k ⟨f, hf⟩) (Eop k z (k ⟨g, hg⟩))))
      (fun z hz => ?_) ?_ (fun t ht => ?_) hz
    · have d := (T.E_diff z hz).clm_apply (differentiableWithinAt_const (v ⟨g, hg⟩))
      have d1 := (T1.E_diff z hz).clm_apply (differentiableWithinAt_const (k ⟨g, hg⟩))
      exact ((innerSL ℂ (v ⟨f, hf⟩)).differentiableAt.comp_differentiableWithinAt z d).sub ((((innerSL ℂ (k ⟨f, hf⟩)).differentiableAt.comp_differentiableWithinAt z d1).cexp).const_mul _)
    · exact ((innerSL ℂ (v ⟨f, hf⟩)).continuous.comp_continuousOn (T.E_cont _)).sub (continuousOn_const.mul (continuous_exp.comp_continuousOn ((innerSL ℂ (k ⟨f, hf⟩)).continuous.comp_continuousOn (T1.E_cont _))))
    · rw [Eop_real R S ht.le, Eop_real Q S1 ht.le, R.ip, Q.ip, KF_eq, tau_self h ht.le]
      simp only [K1, Matrix.of_apply]
      rw [← ofReal_exp, ← ofReal_mul, ← Real.exp_add, sub_self]

/-- **Real time in anti-de Sitter space.** -/
theorem real_time_half : HRealTime C := by
  obtain ⟨H, i1, i2, i3, v, R⟩ := exists_hilbert (KF C) (KF_psd h)
  obtain ⟨K, j1, j2, j3, k, Q⟩ := exists_hilbert (K1 C) (K1_psd h)
  exact ⟨H, i1, i2, i3, K, j1, j2, j3, _, _, _, _, _, _, theory_rep h R Q⟩

/-- **Real time in anti-de Sitter space, with dilatations.** -/
theorem real_time_scale {p : ℕ} (hd : DilInv p C) : HScaleTime p C := by
  obtain ⟨H, i1, i2, i3, v, R⟩ := exists_hilbert (KF C) (KF_psd h)
  obtain ⟨K, j1, j2, j3, k, Q⟩ := exists_hilbert (K1 C) (K1_psd h)
  refine ⟨H, i1, i2, i3, K, j1, j2, j3, _, _, _, _, _, _, _, _, theory_rep h R Q, dilates R (shiftF h) (symF h) p (fun t f g => ?_) fun f => ?_, dilates Q (shift1 h) (sym1 h) p (fun t f g => ?_) fun f => ?_⟩
  · simp only [KF_eq, dl, trefl_dil, hd t]
  · simp only [KF_eq, dl, hd _ f.1 f.1]
    exact (continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((cov_dil h p (trefl f.1) f.1).const_add _))
  · simp only [K1, Matrix.of_apply, dl, trefl_dil, hd t]
  · simp only [K1, Matrix.of_apply, dl]
    exact (continuous_ofReal.tendsto _).comp (cov_dil h p (trefl f.1) f.1)

end cov

end RealTime.AdsT
