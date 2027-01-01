import RealTime.GapMass1

/-!
# Decay in Euclidean time gives a mass gap in real time

If `C(θf, τ_t f) ≤ e^{-Mt} C(θf, f)` for all test functions at positive times then the energy is at least `M` on the one-particle space, and at least `M` on the vectors orthogonal to the vacuum.
-/

open Filter Topology

namespace RealTime.Gap

open FlatTriviality DSTriviality.OS

/-- The decay of the reflected covariance. -/
def Dec (C : Test → Test → ℝ) (M : ℝ) : Prop := ∀ f : Test, PosTime f → ∀ t : ℝ, 0 ≤ t → C (timeRefl f) (shift (timeVec t) f) ≤ C (timeRefl f) f * Real.exp (-(M * t))

variable {C : Test → Test → ℝ} (h : EuclidCov C) {M : ℝ}

lemma pos_tv {t : ℝ} (ht : 0 ≤ t) {f : Test} (hf : PosTime f) : PosTime (shift (timeVec t) f) := pos_shift (by simpa [timeVec] using ht) hf

lemma tv_add (s t : ℝ) : timeVec s + timeVec t = timeVec (s + t) := by unfold timeVec; rw [← Pi.single_add]

include h in
/-- Both translations collected. -/
lemma two_tr (t : ℝ) (f g : Test) : C (timeRefl (shift (timeVec t) f)) (shift (timeVec t) g) = C (timeRefl f) (shift (timeVec (2 * t)) g) := by
  rw [← h.transl (timeVec t), refl_shift_time, shift_shift, shift_shift, tv_add, tv_add, add_neg_cancel, show timeVec 0 = 0 from Pi.single_zero 0, shift_zero, two_mul]

section one
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : Test → K} {E : ℂ → K →L[ℂ] K} (ip : ∀ f g, PosTime f → PosTime g → inner ℂ (k f) (k g) = (C (timeRefl f) g : ℂ)) (ev : Evolution k E)
include h ip

lemma k_norm {f : Test} (hf : PosTime f) : ‖k f‖ ^ 2 = C (timeRefl f) f := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (k f), ip f f hf hf]
  exact Complex.ofReal_re _

lemma k_add {f g : Test} (hf : PosTime f) (hg : PosTime g) : k (f + g) = k f + k g := by
  have hs := pos_add hf hg
  have : inner ℂ (k (f + g) - (k f + k g)) (k (f + g) - (k f + k g)) = (0 : ℂ) := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, ip _ _ hs hs, ip _ _ hs hf, ip _ _ hs hg, ip _ _ hf hs, ip _ _ hg hs, ip _ _ hf hf, ip _ _ hf hg, ip _ _ hg hf, ip _ _ hg hg,
      refl_add, h.add, add_r h]
    push_cast; ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

lemma k_smul (c : ℝ) {f : Test} (hf : PosTime f) : k (c • f) = (c : ℂ) • k f := by
  have hs := pos_smul c hf
  have : inner ℂ (k (c • f) - (c : ℂ) • k f) (k (c • f) - (c : ℂ) • k f) = (0 : ℂ) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, ip _ _ hs hs, ip _ _ hs hf, ip _ _ hf hs, ip _ _ hf hf, refl_smul, h.smul, smul_r h, Complex.conj_ofReal]
    push_cast; ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- The vectors of the span. -/
lemma span_form {x : K} (hx : x ∈ Submodule.span ℂ (k '' {f | PosTime f})) : ∃ u w : Test, PosTime u ∧ PosTime w ∧ x = k u + Complex.I • k w := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    refine ⟨f, 0, hf, pos_zero, ?_⟩
    have := k_smul h ip 0 hf
    rw [zero_smul] at this
    rw [this]; simp
  | zero =>
    refine ⟨0, 0, pos_zero, pos_zero, ?_⟩
    have := k_smul h ip 0 pos_zero
    rw [zero_smul] at this
    rw [this]; simp
  | add x y _ _ hx hy =>
    obtain ⟨u, w, hu, hw, rfl⟩ := hx
    obtain ⟨u', w', hu', hw', rfl⟩ := hy
    refine ⟨u + u', w + w', pos_add hu hu', pos_add hw hw', ?_⟩
    rw [k_add h ip hu hu', k_add h ip hw hw', smul_add]; abel
  | smul c x _ hx =>
    obtain ⟨u, w, hu, hw, rfl⟩ := hx
    refine ⟨c.re • u + (-c.im) • w, c.im • u + c.re • w, pos_add (pos_smul _ hu) (pos_smul _ hw), pos_add (pos_smul _ hu) (pos_smul _ hw), ?_⟩
    rw [k_add h ip (pos_smul _ hu) (pos_smul _ hw), k_add h ip (pos_smul _ hu) (pos_smul _ hw), k_smul h ip _ hu, k_smul h ip _ hw, k_smul h ip _ hu, k_smul h ip _ hw]
    have e : c = (c.re : ℂ) + Complex.I * c.im := by rw [mul_comm]; exact (Complex.re_add_im c).symm
    nth_rewrite 1 [e]
    simp only [smul_add, add_smul, smul_smul, add_mul]
    have i2 : Complex.I * (c.im : ℂ) * Complex.I = ((-c.im : ℝ) : ℂ) := by
      push_cast; linear_combination (c.im : ℂ) * Complex.I_mul_I
    rw [i2, mul_comm (c.re : ℂ) Complex.I]
    abel

lemma form_norm {u w : Test} (hu : PosTime u) (hw : PosTime w) : ‖k u + Complex.I • k w‖ ^ 2 = C (timeRefl u) u + C (timeRefl w) w := by
  rw [@norm_add_sq ℂ, norm_smul, Complex.norm_I, one_mul, k_norm h ip hu, k_norm h ip hw, inner_smul_right, ip u w hu hw]
  simp

include ev in
/-- **The gap on the one-particle space.** -/
theorem one_gap (d : Dec C M) {t : ℝ} (t0 : 0 ≤ t) (x : K) : ‖E t x‖ ≤ Real.exp (-(M * t)) * ‖x‖ := by
  have cl : IsClosed {x : K | ‖E t x‖ ≤ Real.exp (-(M * t)) * ‖x‖} := isClosed_le (E t).continuous.norm (continuous_const.mul continuous_norm)
  refine cl.closure_subset_iff.2 (fun x hx => ?_) (ev.dense x)
  obtain ⟨u, w, hu, hw, rfl⟩ := span_form h ip hx
  change ‖E t _‖ ≤ _
  rw [map_add, map_smul, ev.euclid t t0 u hu, ev.euclid t t0 w hw]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, form_norm h ip (pos_tv t0 hu) (pos_tv t0 hw), form_norm h ip hu hw, two_tr h, two_tr h, ← Real.exp_natCast_mul]
  have a := d u hu (2 * t) (by positivity)
  have b := d w hw (2 * t) (by positivity)
  rw [show ((2 : ℕ) : ℝ) * -(M * t) = -(M * (2 * t)) by push_cast; ring]
  linarith

end one

section fock
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : Test → H} {E : ℂ → H →L[ℂ] H}
  (ip : ∀ f g, PosTime f → PosTime g → inner ℂ (v f) (v g) = (Real.exp (-(C (g - timeRefl f) (g - timeRefl f)) / 2) : ℂ)) (ev : Evolution v E)
include h ip

lemma v_ip {f g : Test} (hf : PosTime f) (hg : PosTime g) : inner ℂ (v f) (v g) = (Real.exp (-(C f f + C g g) / 2 + C (timeRefl f) g) : ℂ) := by
  rw [ip f g hf hg]
  congr 2
  rw [sub_l h, sub_r h, sub_r h, h.symm g (timeRefl f), refl_inv h]; ring

lemma v0_ip {g : Test} (hg : PosTime g) : inner ℂ (v 0) (v g) = (Real.exp (-(C g g) / 2) : ℂ) := by
  have r0 : timeRefl (0 : Test) = 0 := by ext y; simp [refl_apply]
  rw [v_ip h ip pos_zero hg, r0, zero_l h, zero_l h]; simp

lemma v0_norm : ‖v 0‖ = 1 := by
  have e : ‖v 0‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (v 0), v0_ip h ip pos_zero, zero_l h]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e

/-- The vector of `exp(iφ(f))` without its vacuum part. -/
lemma vp_norm {f : Test} (hf : PosTime f) : ‖v f - (Real.exp (-(C f f) / 2) : ℂ) • v 0‖ ^ 2 = Real.exp (-(C f f)) * (Real.exp (C (timeRefl f) f) - 1) := by
  have n1 : ‖v f‖ ^ 2 = Real.exp (-(C f f) + C (timeRefl f) f) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (v f), v_ip h ip hf hf, show -(C f f + C f f) / 2 = -(C f f) by ring]
    exact Complex.ofReal_re _
  have i : inner ℂ (v f) (v 0) = (Real.exp (-(C f f) / 2) : ℂ) := by rw [← inner_conj_symm, v0_ip h ip hf, Complex.conj_ofReal]
  rw [@norm_sub_sq ℂ, norm_smul, v0_norm h ip, mul_one, inner_smul_right, i, n1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e : RCLike.re ((Real.exp (-(C f f) / 2) : ℂ) * (Real.exp (-(C f f) / 2) : ℂ)) = Real.exp (-(C f f) / 2) * Real.exp (-(C f f) / 2) := by rw [← Complex.ofReal_mul]; exact Complex.ofReal_re _
  have s : Real.exp (-(C f f) / 2) * Real.exp (-(C f f) / 2) = Real.exp (-(C f f)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e, sq, s, Real.exp_add]; ring

include ev

omit h ip in
lemma E_v0 {t : ℝ} (t0 : 0 ≤ t) : E t (v 0) = v 0 := by
  rw [ev.euclid t t0 0 pos_zero]; congr 1

/-- The decay with a constant that depends on the vector. -/
lemma span_dec (d : Dec C M) {y : H} (hy : y ∈ Submodule.span ℂ (v '' {f | PosTime f})) :
    ∃ A : ℝ, ∀ s : ℝ, 0 ≤ s → ‖E s (y - inner ℂ (v 0) y • v 0)‖ ≤ A * Real.exp (-(M * s)) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hf, rfl⟩ := hy
    have hf : PosTime f := hf
    refine ⟨√(C (timeRefl f) f), fun s s0 => ?_⟩
    rw [map_sub, map_smul, E_v0 ev s0, ev.euclid s s0 f hf, v0_ip h ip hf]
    have hg := pos_tv s0 hf
    have cg : C (shift (timeVec s) f) (shift (timeVec s) f) = C f f := h.transl _ _ _
    have n := vp_norm h ip hg
    rw [cg, two_tr h] at n
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [n, mul_pow, Real.sq_sqrt (h.refl_pos f hf), ← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * -(M * s) = -(M * (2 * s)) by push_cast; ring]
    have a := d f hf (2 * s) (by positivity)
    set u := C (timeRefl f) (shift (timeVec (2 * s)) f) with hu
    have u0 : 0 ≤ u := by rw [hu, ← two_tr h]; exact h.refl_pos _ hg
    have u1 : u ≤ C f f := by
      have := cov_le h (timeRefl f) (shift (timeVec (2 * s)) f)
      rw [refl_inv h, h.transl] at this; linarith
    have b : Real.exp u - 1 ≤ u * Real.exp u := by
      have := Real.add_one_le_exp (-u)
      have e : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos u]
    have g1 : Real.exp (-(C f f)) * Real.exp u ≤ 1 := by rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
    calc _ ≤ Real.exp (-(C f f)) * (u * Real.exp u) := mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
      _ = u * (Real.exp (-(C f f)) * Real.exp u) := by ring
      _ ≤ u * 1 := mul_le_mul_of_nonneg_left g1 u0
      _ ≤ _ := by rw [mul_one]; exact a
  | zero => exact ⟨0, fun s _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨A, hA⟩ := hx
    obtain ⟨B, hB⟩ := hy
    refine ⟨A + B, fun s s0 => ?_⟩
    have e : x + y - inner ℂ (v 0) (x + y) • v 0 = (x - inner ℂ (v 0) x • v 0) + (y - inner ℂ (v 0) y • v 0) := by rw [inner_add_right, add_smul]; abel
    rw [e, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hA s s0) (hB s s0))
  | smul c x _ hx =>
    obtain ⟨A, hA⟩ := hx
    refine ⟨‖c‖ * A, fun s s0 => ?_⟩
    have e : c • x - inner ℂ (v 0) (c • x) • v 0 = c • (x - inner ℂ (v 0) x • v 0) := by rw [inner_smul_right, smul_sub, smul_smul]
    rw [e, map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA s s0) (norm_nonneg _)

/-- **The gap above the vacuum.** -/
theorem fock_gap (d : Dec C M) {t : ℝ} (t0 : 0 ≤ t) {x : H} (hx : inner ℂ (v 0) x = 0) : ‖E t x‖ ≤ Real.exp (-(M * t)) * ‖x‖ := by
  have cP : Continuous fun y : H => y - inner ℂ (v 0) y • v 0 := by fun_prop
  have cl : IsClosed {y : H | ‖E t (y - inner ℂ (v 0) y • v 0)‖ ≤ Real.exp (-(M * t)) * ‖y - inner ℂ (v 0) y • v 0‖} :=
    isClosed_le ((E t).continuous.comp cP).norm (continuous_const.mul cP.norm)
  have key := cl.closure_subset_iff.2 (fun y hy => ?_) (ev.dense x)
  · change ‖E t (x - inner ℂ (v 0) x • v 0)‖ ≤ Real.exp (-(M * t)) * ‖x - inner ℂ (v 0) x • v 0‖ at key
    rwa [hx, zero_smul, sub_zero] at key
  obtain ⟨A, hA⟩ := span_dec h ip ev d hy
  set z := y - inner ℂ (v 0) y • v 0 with hz
  change ‖E t z‖ ≤ Real.exp (-(M * t)) * ‖z‖
  have := dbl (q := ‖z‖) (r := Real.exp (-(M * t))) (C := A) (b := fun j => ‖E ((2 ^ j * t : ℝ) : ℂ) z‖) (norm_nonneg _) (Real.exp_pos _) (fun j => ?_) fun j => ?_
  · simpa [mul_comm] using this
  · set s : ℝ := 2 ^ j * t with hs
    have s0 : 0 ≤ s := by positivity
    have s0' : 0 ≤ ((s : ℝ) : ℂ).re := s0
    have e1 : ((2 ^ (j + 1) * t : ℝ) : ℂ) = (s : ℂ) + s := by rw [hs]; push_cast; ring
    have i : inner ℂ z (E ((2 ^ (j + 1) * t : ℝ) : ℂ) z) = ((‖E s z‖ ^ 2 : ℝ) : ℂ) := by
      rw [e1, ev.add _ _ s0' s0']
      change inner ℂ z (E s (E s z)) = _
      have := ev.adj s s0' z (E s z)
      rw [show star (s : ℂ) = s from Complex.conj_ofReal s] at this
      rw [← this, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have c := norm_inner_le_norm (𝕜 := ℂ) z (E ((2 ^ (j + 1) * t : ℝ) : ℂ) z)
    rw [i, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at c
    exact c
  · refine (hA _ (by positivity)).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 2; push_cast; ring

end fock
end RealTime.Gap
