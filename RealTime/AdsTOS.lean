import RealTime.AdsTTest

/-!
# From a reflection-positive Gaussian field on the half-space to real time

`real_time_half`: every covariance `C` with `HalfCov C` has a quantum theory in real Poincaré time (`HRealTime C`).  The construction is the one of `DSTriviality/OSGauss.lean`, for test functions
with support in the open half-space.  `real_time_scale`: if `C` is invariant under dilatations, these act by unitary operators.
-/

open Filter Topology Complex
open scoped ComplexOrder Matrix
open FlatTriviality DSTriviality.OS

namespace RealTime.AdsT

/-- The functionals at positive times. -/
abbrev PH := {f : HTest // PosT f}

/-- The kernel of the one-particle space. -/
def K1 (C : HTest → HTest → ℝ) : Matrix PH PH ℂ := .of fun f g => (C (trefl f.1) g.1 : ℂ)

/-- The kernel of the Hilbert space of the field. -/
noncomputable def KF (C : HTest → HTest → ℝ) : Matrix PH PH ℂ := .of fun f g => (Real.exp (-C f.1 f.1 / 2) : ℂ) * Real.exp (-C g.1 g.1 / 2) * exp (K1 C f g)

lemma KF_eq (C : HTest → HTest → ℝ) (f g : PH) : KF C f g = Real.exp (-(C f.1 f.1 + C g.1 g.1) / 2 + C (trefl f.1) g.1) := by
  simp only [KF, K1, Matrix.of_apply]
  rw [← ofReal_exp, ← ofReal_mul, ← ofReal_mul, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- The shift in time. -/
noncomputable def tau (t : ℝ) (f : PH) : PH := ⟨slide (tvec (max t 0)) f.1, pos_slide (by simp) f.2⟩

lemma tau_val {t : ℝ} (ht : 0 ≤ t) (f : PH) : (tau t f).1 = slide (tvec t) f.1 := by
  change slide (tvec (max t 0)) f.1 = _; rw [max_eq_left ht]

/-- The shift in space. -/
def sig (a : Fin 3 → ℝ) (ha : a 0 = 0) (f : PH) : PH := ⟨slide a f.1, pos_slide ha.ge f.2⟩

/-- The dilatation. -/
noncomputable def dl (p : ℕ) (t : ℝ) (f : PH) : PH := ⟨dil p t f.1, pos_dil p t f.2⟩

lemma tau_zero (f : PH) : tau 0 f = f := Subtype.ext (by rw [tau_val le_rfl, tvec_zero, slide_zero])

lemma tau_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : PH) : tau (s + t) f = tau s (tau t f) := Subtype.ext (by
  rw [tau_val (add_nonneg hs ht), tau_val hs, tau_val ht, slide_slide, tvec_add])

section cov
variable {C : HTest → HTest → ℝ} (h : HalfCov C)
include h

theorem K1_psd : (K1 C).PosSemidef := by
  refine ⟨?_, fun c => ?_⟩
  · ext f g; simp only [K1, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, conj_ofReal, refl_symm h g.1 f.1]
  · set F : (PH → ℝ) → HTest := fun a => ∑ f ∈ c.support, a f • f.1 with hF
    have P : ∀ a, PosT (F a) := fun a => Finset.sum_induction _ PosT (fun _ _ => posT_add) posT_zero fun f _ => posT_smul _ f.2
    have rs : ∀ (s : Finset PH) (a : PH → ℝ), trefl (∑ f ∈ s, a f • f.1) = ∑ f ∈ s, a f • trefl f.1 := fun s a => by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, trefl_add, trefl_smul, ih]
    have q : ∀ a b, C (trefl (F a)) (F b) = ∑ f ∈ c.support, ∑ g ∈ c.support, a f * b g * C (trefl f.1) g.1 := fun a b => by
      rw [hF]; beta_reduce
      rw [rs, sum_l h]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [h.smul, sum_r h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [smul_r h]; ring
    have a1 := h.refl_pos _ (P fun f => (c f).re)
    have a2 := h.refl_pos _ (P fun f => (c f).im)
    have a3 := refl_symm h (F fun f => (c f).re) (F fun f => (c f).im)
    rw [q] at a1 a2
    rw [q, q] at a3
    simp only [Finsupp.sum, K1, Matrix.of_apply]
    rw [Complex.le_def]
    constructor
    · refine (add_nonneg a1 a2).trans_eq ?_
      rw [re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp; ring
    · rw [zero_im, im_sum]
      have : ∑ f ∈ c.support, (∑ g ∈ c.support, star (c f) * (C (trefl f.1) g.1 : ℂ) * c g).im
          = ∑ f ∈ c.support, ∑ g ∈ c.support, (c f).re * (c g).im * C (trefl f.1) g.1 - ∑ f ∈ c.support, ∑ g ∈ c.support, (c f).im * (c g).re * C (trefl f.1) g.1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [im_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp; ring
      rw [this, a3, sub_self]

theorem KF_psd : (KF C).PosSemidef := psd_diag (psd_exp (K1_psd h)) fun f => Real.exp (-C f.1 f.1 / 2)

lemma tau_symm {t : ℝ} (ht : 0 ≤ t) (f g : PH) : C (trefl (tau t f).1) g.1 = C (trefl f.1) (tau t g).1 := by
  rw [tau_val ht, tau_val ht, trefl_slide_time, ← h.transl (tvec t), slide_slide, tvec_neg, slide_zero]

lemma tau_cont (f g : PH) : Tendsto (fun t => C (trefl f.1) (tau t g).1) (𝓝[>] 0) (𝓝 (C (trefl f.1) g.1)) := by
  have c : Tendsto tvec (𝓝[>] 0) (𝓝 0) := by
    have := (tvec_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [tvec_zero] at this
  refine ((cov_cont h (trefl f.1) g.1).comp c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [tau_val (le_of_lt ht)]; rfl

lemma tau_self {t : ℝ} (ht : 0 ≤ t) (f : PH) : C (tau t f).1 (tau t f).1 = C f.1 f.1 := by rw [tau_val ht, h.transl]

lemma refl_le (f g : PH) : C (trefl f.1) g.1 ≤ (C f.1 f.1 + C g.1 g.1) / 2 := by
  have := cov_le h (trefl f.1) g.1
  rwa [refl_inv h] at this

theorem shift1 : Shift (K1 C) tau where
  zero := tau_zero
  add _ _ hs ht f := tau_add hs ht f
  symm t ht f g := by simp only [K1, Matrix.of_apply, tau_symm h ht]
  bdd f := ⟨C f.1 f.1, fun t ht => by
    simp only [K1, Matrix.of_apply]
    rw [norm_real, Real.norm_eq_abs, abs_le]
    have a := refl_le h f (tau t f)
    rw [tau_self h ht] at a
    have b := h.nonneg (trefl f.1 + (tau t f).1)
    rw [h.add, add_r h, add_r h, refl_inv h, tau_self h ht, h.symm (tau t f).1] at b
    constructor <;> linarith⟩
  cont f := by
    simp only [K1, Matrix.of_apply]
    exact (continuous_ofReal.tendsto _).comp (tau_cont h f f)

theorem shiftF : Shift (KF C) tau where
  zero := tau_zero
  add _ _ hs ht f := tau_add hs ht f
  symm t ht f g := by rw [KF_eq, KF_eq, tau_symm h ht, tau_self h ht, tau_self h ht]
  bdd f := ⟨1, fun t ht => by
    rw [KF_eq, norm_real, Real.norm_eq_abs, Real.abs_exp]
    have a := refl_le h f (tau t f)
    exact Real.exp_le_one_iff.2 (by linarith)⟩
  cont f := by
    simp only [KF_eq]
    refine (continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    refine Tendsto.congr' ?_ ((tau_cont h f f).const_add (-(C f.1 f.1 + C f.1 f.1) / 2))
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [tau_self h (le_of_lt ht)]

/-! ### Symmetries of the two kernels -/

lemma sym1 (a : Fin 3 → ℝ) (ha : a 0 = 0) (f g : PH) : K1 C (sig a ha f) (sig a ha g) = K1 C f g := by
  simp only [K1, Matrix.of_apply, sig, trefl_slide_space ha, h.transl]

lemma symF (a : Fin 3 → ℝ) (ha : a 0 = 0) (f g : PH) : KF C (sig a ha f) (sig a ha g) = KF C f g := by
  simp only [KF_eq, sig, trefl_slide_space ha, h.transl]

lemma near1 (f : PH) : ∀ ε > 0, ∃ δ > 0, ∀ a (ha : a 0 = 0), ‖a‖ < δ → ‖K1 C f (sig a ha f) - K1 C f f‖ < ε := fun ε hε => by
  obtain ⟨δ, d0, hd⟩ := Metric.tendsto_nhds_nhds.1 (cov_cont h (trefl f.1) f.1) ε hε
  refine ⟨δ, d0, fun a ha k => ?_⟩
  have := hd (x := a) (by simpa using k)
  simpa only [K1, Matrix.of_apply, sig, ← ofReal_sub, norm_real, Real.norm_eq_abs, Real.dist_eq] using this

lemma nearF (f : PH) : ∀ ε > 0, ∃ δ > 0, ∀ a (ha : a 0 = 0), ‖a‖ < δ → ‖KF C f (sig a ha f) - KF C f f‖ < ε := fun ε hε => by
  have c : Tendsto (fun a => Real.exp (-(C f.1 f.1 + C f.1 f.1) / 2 + C (trefl f.1) (slide a f.1))) (𝓝 0) (𝓝 (Real.exp (-(C f.1 f.1 + C f.1 f.1) / 2 + C (trefl f.1) f.1))) :=
    (Real.continuous_exp.tendsto _).comp ((cov_cont h (trefl f.1) f.1).const_add _)
  obtain ⟨δ, d0, hd⟩ := Metric.tendsto_nhds_nhds.1 c ε hε
  refine ⟨δ, d0, fun a ha k => ?_⟩
  have := hd (x := a) (by simpa using k)
  simpa only [KF_eq, sig, h.transl, ← ofReal_sub, norm_real, Real.norm_eq_abs, Real.dist_eq] using this

end cov

/-! ### Extension by zero -/

open Classical in
/-- Extension of the vectors by zero to all test functions. -/
noncomputable def ext0 {H : Type*} [Zero H] (v : PH → H) (f : HTest) : H := if k : PosT f then v ⟨f, k⟩ else 0

lemma ext0_pos {H : Type*} [Zero H] (v : PH → H) {f : HTest} (k : PosT f) : ext0 v f = v ⟨f, k⟩ := dite_eq_left k

open Classical in
/-- The translations of space. -/
noncomputable def Wop {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : PH → H) (a : Fin 3 → ℝ) : H →L[ℂ] H := if ha : a 0 = 0 then op v (sig a ha) else 0

/-- The time evolution. -/
noncomputable def Eop {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : PH → H) : ℂ → H →L[ℂ] H := E fun t => op v (tau t)

section rep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {K : Matrix PH PH ℂ} {v : PH → H} (R : Rep K H v) (S : Shift K tau)
  (sy : ∀ a ha f g, K (sig a ha f) (sig a ha g) = K f g)

lemma Wop_eq (v : PH → H) {a : Fin 3 → ℝ} (ha : a 0 = 0) : Wop v a = op v (sig a ha) := dite_eq_left ha

omit [CompleteSpace H] in
include R in
lemma dense_ext : Dense (Submodule.span ℂ (ext0 v '' {f | PosT f}) : Set H) := by
  have e : ext0 v '' {f | PosT f} = Set.range v := by
    ext x; constructor
    · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, (ext0_pos v hf).symm⟩
    · rintro ⟨f, rfl⟩; exact ⟨f.1, f.2, ext0_pos v f.2⟩
  rw [e, ← Finsupp.range_linearCombination, LinearMap.coe_range]
  exact R.dense

include R S in
lemma Eop_real {t : ℝ} (ht : 0 ≤ t) (f : PH) : Eop v t (v f) = v (tau t f) := by
  unfold Eop
  rw [(R.csemi S).E_ofReal ht, R.op_v (R.contr_shift S ht)]

include R S in
/-- Two holomorphic families of operators that agree for positive times on the vectors `v f` are equal. -/
lemma Eop_unique {A B : H →L[ℂ] H} (c : ℝ) (c0 : 0 < c) (hAB : ∀ t : ℝ, 0 < t → ∀ f, A (Eop v t (v f)) = Eop v ((c * t : ℝ) : ℂ) (B (v f))) {z : ℂ} (hz : 0 ≤ z.re) : A * Eop v z = Eop v (c * z) * B := by
  have T := R.csemi S
  have cz : ∀ {z : ℂ}, 0 < z.re → 0 < ((c : ℂ) * z).re := fun {z} hz => by simpa using mul_pos c0 hz
  have cz' : ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ ((c : ℂ) * z).re := fun {z} hz => by simpa using mul_nonneg c0.le hz
  refine R.ext fun f => ext_inner_left ℂ fun x => sub_eq_zero.1 ?_
  refine half_unique (F := fun z => inner ℂ x ((A * Eop v z) (v f)) - inner ℂ x ((Eop v (c * z) * B) (v f))) (fun z hz => ?_) ?_ (fun t ht => ?_) hz
  · have d := T.E_diff z hz
    have d' : DifferentiableWithinAt ℂ (fun z : ℂ => Eop v (c * z)) {z | 0 < z.re} z :=
      (T.E_diff (c * z) (cz hz)).comp z ((differentiableAt_id.const_mul (c : ℂ)).differentiableWithinAt) fun w hw => cz hw
    have d1 := A.differentiableAt.comp_differentiableWithinAt z (d.clm_apply (differentiableWithinAt_const (v f)))
    have d2 := d'.clm_apply (differentiableWithinAt_const (B (v f)))
    exact ((innerSL ℂ x).differentiableAt.comp_differentiableWithinAt z d1).sub ((innerSL ℂ x).differentiableAt.comp_differentiableWithinAt z d2)
  · have c2 : ContinuousOn (fun z : ℂ => Eop v (c * z) (B (v f))) {z | 0 ≤ z.re} := (T.E_cont (B (v f))).comp (by fun_prop) fun w hw => cz' hw
    exact ((innerSL ℂ x).continuous.comp_continuousOn (A.continuous.comp_continuousOn (T.E_cont _))).sub ((innerSL ℂ x).continuous.comp_continuousOn c2)
  · change inner ℂ x (A (Eop v t (v f))) - inner ℂ x (Eop v (c * t) (B (v f))) = 0
    rw [hAB t ht, ofReal_mul, sub_self]

include R S sy

/-- The evolution and the translations of space. -/
theorem dynamics (nr : ∀ f, ∀ ε > 0, ∃ δ > 0, ∀ a (ha : a 0 = 0), ‖a‖ < δ → ‖K f (sig a ha f) - K f f‖ < ε) : Dynamics (ext0 v) (Eop v) (Wop v) := by
  have T := R.csemi S
  have Wv : ∀ a (ha : a 0 = 0) f, Wop v a (v f) = v (sig a ha f) := fun a ha f => by rw [Wop_eq v ha]; exact R.op_v (R.contr_sym (sy a ha)) f
  have Wi : ∀ a, a 0 = 0 → ∀ x y, inner ℂ (Wop v a x) (Wop v a y) = inner ℂ x y := fun a ha => by rw [Wop_eq v ha]; exact R.op_inner (sy a ha)
  have Wn : ∀ a, a 0 = 0 → ∀ x, ‖Wop v a x‖ = ‖x‖ := fun a ha x => by
    have := Wi a ha x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have : ‖Wop v a x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have Wa : ∀ a b, a 0 = 0 → b 0 = 0 → Wop v (a + b) = Wop v a * Wop v b := fun a b ha hb => R.ext fun f => by
    change _ = Wop v a (Wop v b (v f))
    rw [Wv _ (by rw [Pi.add_apply, ha, hb, add_zero]), Wv b hb, Wv a ha]
    exact congrArg v (Subtype.ext (slide_slide a b f.1).symm)
  refine ⟨dense_ext R, fun t ht f hf => ?_, T.E_zero, fun z w hz hw => T.E_add hz hw, fun z hz => T.E_norm hz, fun z hz => T.E_adj hz, T.E_diff, T.E_cont, T.U_inner,
    fun a ha f hf => ?_, Wi, Wa, fun a ha z hz => ?_, fun x a ha => ?_⟩
  · rw [ext0_pos v hf, Eop_real R S ht, ext0_pos v (pos_slide (by simpa using ht) hf)]
    exact congrArg v (Subtype.ext (tau_val ht _))
  · rw [ext0_pos v hf, Wv a ha, ext0_pos v (pos_slide ha.ge hf)]; rfl
  · have := Eop_unique R S (A := Wop v a) (B := Wop v a) 1 one_pos (fun t ht f => ?_) hz
    · simpa only [ofReal_one, one_mul] using this
    · rw [Wv a ha, one_mul, Eop_real R S ht.le, Eop_real R S ht.le, Wv a ha]
      refine congrArg v (Subtype.ext ?_)
      change slide a (tau t f).1 = _
      rw [tau_val ht.le, tau_val ht.le]
      change _ = slide _ (slide a f.1)
      rw [slide_slide, slide_slide, add_comm]
  · have ha : a 0 = 0 := ha
    have near : Tendsto (fun b => Wop v (b - a) x) (𝓝[{a | a 0 = 0}] a) (𝓝 x) := by
      refine strong_of (v := v) ?_ R.dense (fun f => ?_) x
      · filter_upwards [self_mem_nhdsWithin] with b hb y
        have hb : b 0 = 0 := hb
        exact (Wn _ (by rw [Pi.sub_apply, ha, hb, sub_self]) y).le
      · refine Metric.tendsto_nhds.2 fun ε hε => ?_
        obtain ⟨δ, d0, hd⟩ := nr f (ε ^ 2 / 4) (by positivity)
        have z : Tendsto (fun b => b - a) (𝓝[{a | a 0 = 0}] a) (𝓝 0) := by
          have : Continuous fun b : Fin 3 → ℝ => b - a := by fun_prop
          simpa using (this.tendsto a).mono_left nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, z (Metric.ball_mem_nhds 0 d0)] with b hb hb2
        have hb : b 0 = 0 := hb
        have g : (b - a) 0 = 0 := by rw [Pi.sub_apply, ha, hb, sub_self]
        have k := hd _ g (by simpa using hb2)
        have n : ∀ y, ‖v y‖ ^ 2 = (K y y).re := fun y => by rw [← R.ip]; exact (inner_self_eq_norm_sq (𝕜 := ℂ) (v y)).symm
        have sm : ‖v (sig (b - a) g f) - v f‖ ^ 2 < ε ^ 2 := by
          rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), n, n, sy, R.ip]
          change _ - 2 * (K f (sig (b - a) g f)).re + _ < _
          have := (abs_le.1 ((abs_re_le_norm _).trans k.le)).1
          rw [sub_re] at this
          nlinarith [sq_pos_of_pos hε]
        rw [Wv _ g, dist_eq_norm]
        exact lt_of_pow_lt_pow_left₀ 2 hε.le sm
    refine (((Wop v a).continuous.tendsto x).comp near).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hb : b 0 = 0 := hb
    have g : (b - a) 0 = 0 := by rw [Pi.sub_apply, ha, hb, sub_self]
    have m := Wa a (b - a) ha g
    rw [add_sub_cancel] at m
    rw [m]; rfl

end rep

end RealTime.AdsT
