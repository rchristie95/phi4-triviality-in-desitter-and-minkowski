module

public import Mathlib

/-!
# Contraction semigroups of symmetric operators and real time

`T t`, `t ≥ 0`, is a strongly continuous semigroup of symmetric contractions on a complex Hilbert space: the Euclidean time evolution `exp(-tH)` with `H ≥ 0`.
It extends to `CSemi.E z = exp(-zH)` for `Re z ≥ 0`, with `‖E z‖ ≤ 1`, holomorphic for `Re z > 0` and strongly continuous up to the boundary (`E_diff`, `E_cont`).
On the boundary `U t = E (i t)` is a strongly continuous group of unitary operators, `exp(-itH)`: the time evolution in real time (`U_add`, `U_inner`, `U_cont`).
This is the analytic step of the reconstruction of Osterwalder and Schrader.  Only Mathlib is used.

`E` is built from the continuous functional calculus of `A = T 1`: for `Re z > 0` it is `A ^ z`.
-/

@[expose] public section

open Filter Topology Complex
open scoped ComplexOrder

namespace DSTriviality.OS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A strongly continuous semigroup of symmetric contractions. -/
structure CSemi (T : ℝ → H →L[ℂ] H) : Prop where
  zero : T 0 = 1
  add : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t
  symm : ∀ t, 0 ≤ t → ∀ x y, inner ℂ (T t x) y = inner ℂ x (T t y)
  contr : ∀ t, 0 ≤ t → ∀ x, ‖T t x‖ ≤ ‖x‖
  cont : ∀ x, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x)

/-! ### Powers of a positive contraction -/

/-- `A ^ w`. -/
noncomputable def pw (A : H →L[ℂ] H) (w : ℂ) : H →L[ℂ] H := cfc (fun s : ℂ => s ^ w) A

section pw
variable {A : H →L[ℂ] H} (A0 : 0 ≤ A) (A1 : ‖A‖ ≤ 1)
include A0 A1

lemma spec {s : ℂ} (hs : s ∈ spectrum ℂ A) : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ s = r := by
  have h0 : 0 ≤ s := spectrum_nonneg_of_nonneg A0 hs
  have h1 : ‖s‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial H with h | h
    · have : A = 0 := Subsingleton.elim _ _
      rw [spectrum.of_subsingleton] at hs
      exact absurd hs (Set.notMem_empty _)
    · exact (spectrum.norm_le_norm_of_mem hs).trans A1
  refine ⟨s.re, (Complex.le_def.1 h0).1, (re_le_norm s).trans h1, ?_⟩
  exact Complex.ext rfl (Complex.le_def.1 h0).2.symm

omit A1 in
lemma pw_co {w : ℂ} (hw : 0 < w.re) : ContinuousOn (fun s : ℂ => s ^ w) (spectrum ℂ A) := fun s hs =>
  (continuousAt_cpow_const_of_re_pos (Or.inl (Complex.le_def.1 (spectrum_nonneg_of_nonneg A0 hs)).1) hw).continuousWithinAt

omit A1 in
lemma pw_add {v w : ℂ} (hv : 0 < v.re) (hw : 0 < w.re) : pw A (v + w) = pw A v * pw A w := by
  have sa : IsStarNormal A := (IsSelfAdjoint.of_nonneg A0).isStarNormal
  unfold pw
  rw [← cfc_mul _ _ A (pw_co A0 hv) (pw_co A0 hw)]
  refine cfc_congr fun s _ => ?_
  by_cases h : s = 0
  · subst h
    have n : ∀ {u : ℂ}, 0 < u.re → u ≠ 0 := fun h e => by rw [e] at h; simp at h
    rw [zero_cpow (n (by rw [add_re]; linarith)), zero_cpow (n hv), zero_mul]
  · exact cpow_add _ _ h

omit A1 in
lemma pw_one : pw A 1 = A := by
  have sa : IsStarNormal A := (IsSelfAdjoint.of_nonneg A0).isStarNormal
  unfold pw
  simp only [cpow_one]
  exact cfc_id' ℂ A

lemma pw_norm {w : ℂ} (hw : 0 < w.re) : ‖pw A w‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun s hs => ?_
  obtain ⟨r, r0, r1, rfl⟩ := spec A0 A1 hs
  rcases r0.eq_or_lt with h | h
  · rw [← h, ofReal_zero, zero_cpow (fun e => by rw [e] at hw; simp at hw)]; simp
  · rw [norm_cpow_eq_rpow_re_of_pos h]; exact Real.rpow_le_one r0 r1 hw.le

omit A1 in
lemma pw_star (w : ℂ) : star (pw A w) = pw A (star w) := by
  unfold pw
  rw [← cfc_star]
  refine cfc_congr fun s hs => ?_
  have h := spectrum_nonneg_of_nonneg A0 hs
  have e : s = (s.re : ℂ) := Complex.ext rfl (Complex.le_def.1 h).2.symm
  rw [e]
  have a : (s.re : ℂ).arg ≠ Real.pi := by rw [arg_ofReal_of_nonneg (Complex.le_def.1 h).1]; exact Real.pi_pos.ne
  have := cpow_conj (s.re : ℂ) w a
  simp only [conj_ofReal] at this
  exact this.symm

omit A0 A1 in
/-- The derivative in the exponent, on the interval `[0, 1]`. -/
lemma der_bound {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) {w h : ℂ} (hh : ‖h‖ ≤ w.re / 2) (hw : 0 < w.re) :
    ‖(r : ℂ) ^ (w + h) - (r : ℂ) ^ w - h * ((r : ℂ) ^ w * Complex.log r)‖ ≤ 16 / w.re ^ 2 * ‖h‖ ^ 2 := by
  have rn : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  set u : ℂ := h * Complex.log r with hu
  have lr : ‖Complex.log r‖ = |Real.log r| := by rw [← ofReal_log r0.le, norm_real, Real.norm_eq_abs]
  have l0 : Real.log r ≤ 0 := Real.log_nonpos r0.le r1
  have e : (r : ℂ) ^ (w + h) - (r : ℂ) ^ w - h * ((r : ℂ) ^ w * Complex.log r) = (r : ℂ) ^ w * (Complex.exp u - (1 + u)) := by
    rw [cpow_add _ _ rn, cpow_def_of_ne_zero rn h, hu, mul_comm (Complex.log r) h]; ring
  have b := norm_exp_sub_sum_le_norm_mul_exp u 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add] at b
  have eu : Real.exp ‖u‖ ≤ r ^ (-(w.re / 2)) := by
    rw [Real.rpow_def_of_pos r0]
    refine Real.exp_le_exp.2 ?_
    rw [hu, norm_mul, lr, abs_of_nonpos l0]
    nlinarith
  have nu : ‖u‖ ^ 2 = ‖h‖ ^ 2 * Real.log r ^ 2 := by rw [hu, norm_mul, lr, mul_pow, sq_abs]
  have lg := (Real.abs_log_mul_self_rpow_lt r (w.re / 4) r0 r1 (by linarith)).le
  have lg2 : Real.log r ^ 2 * r ^ (w.re / 2) ≤ 16 / w.re ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) lg 2
    rw [sq_abs, mul_pow, ← Real.rpow_natCast (r ^ (w.re / 4)), ← Real.rpow_mul r0.le] at this
    have e1 : w.re / 4 * ((2 : ℕ) : ℝ) = w.re / 2 := by push_cast; ring
    rw [e1] at this
    refine this.trans_eq ?_
    field_simp; norm_num
  have p : r ^ w.re * r ^ (-(w.re / 2)) = r ^ (w.re / 2) := by rw [← Real.rpow_add r0]; congr 1; ring
  rw [e, norm_mul, norm_cpow_eq_rpow_re_of_pos r0]
  calc _ ≤ r ^ w.re * (‖u‖ ^ 2 * r ^ (-(w.re / 2))) := by
        refine mul_le_mul_of_nonneg_left (b.trans ?_) (Real.rpow_nonneg r0.le _)
        exact mul_le_mul_of_nonneg_left eu (by positivity)
    _ = ‖h‖ ^ 2 * (Real.log r ^ 2 * (r ^ w.re * r ^ (-(w.re / 2)))) := by rw [nu]; ring
    _ ≤ ‖h‖ ^ 2 * (16 / w.re ^ 2) := by rw [p]; exact mul_le_mul_of_nonneg_left lg2 (by positivity)
    _ = _ := by ring

omit A1 in
/-- `s ^ w log s`, zero at `s = 0`, is continuous on the spectrum. -/
lemma log_co {w : ℂ} (hw : 0 < w.re) : ContinuousOn (fun s : ℂ => s ^ w * Complex.log s) (spectrum ℂ A) := by
  intro s hs
  have h := Complex.le_def.1 (spectrum_nonneg_of_nonneg A0 hs)
  rcases h.1.eq_or_lt with k | k
  · have s0 : s = 0 := Complex.ext k.symm h.2.symm
    subst s0
    have w0 : w ≠ 0 := fun e => by rw [e] at hw; simp at hw
    unfold ContinuousWithinAt
    simp only [zero_cpow w0, zero_mul]
    -- bounded by `r ^ (σ/2) · 2/σ` near zero
    have l : Tendsto (fun s : ℂ => ‖s‖ ^ (w.re / 2) * (1 / (w.re / 2))) (𝓝[spectrum ℂ A] 0) (𝓝 0) := by
      have c : Continuous fun s : ℂ => ‖s‖ ^ (w.re / 2) * (1 / (w.re / 2)) := (continuous_norm.rpow_const fun _ => Or.inr (by linarith)).mul_const _
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := spectrum ℂ A))
      rwa [norm_zero, Real.zero_rpow (by linarith : w.re / 2 ≠ 0), zero_mul] at this
    refine squeeze_zero_norm' ?_ l
    have near : ∀ᶠ s : ℂ in 𝓝[spectrum ℂ A] 0, ‖s‖ < 1 := by
      have : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < 1 := (continuous_norm.tendsto (0 : ℂ)).eventually (gt_mem_nhds (by simp))
      exact this.filter_mono nhdsWithin_le_nhds
    filter_upwards [near, self_mem_nhdsWithin] with s h1 h2
    have g := Complex.le_def.1 (spectrum_nonneg_of_nonneg A0 h2)
    have e : s = (s.re : ℂ) := Complex.ext rfl g.2.symm
    rcases g.1.eq_or_lt with q | q
    · have : s = 0 := Complex.ext q.symm g.2.symm
      rw [this, zero_cpow w0, zero_mul, norm_zero]; positivity
    · have q : 0 < s.re := q
      have n : ‖s‖ = s.re := by rw [e, norm_real, Real.norm_eq_abs, abs_of_pos (by simpa using q)]; simp
      rw [n]
      rw [n] at h1
      have b := (Real.abs_log_mul_self_rpow_lt s.re (w.re / 2) q h1.le (by linarith)).le
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos q _)] at b
      rw [norm_mul, e, norm_cpow_eq_rpow_re_of_pos (by simpa using q), ← ofReal_log (by simpa using q.le), norm_real, Real.norm_eq_abs]
      simp only [ofReal_re]
      calc _ = s.re ^ (w.re / 2) * (|Real.log s.re| * s.re ^ (w.re / 2)) := by
            rw [show w.re = w.re / 2 + w.re / 2 by ring, Real.rpow_add q]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left b (Real.rpow_nonneg q.le _)
  · refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_cpow_const_of_re_pos (Or.inl k.le) hw).mul (continuousAt_clog (Or.inl k))

/-- `w ↦ A ^ w` is holomorphic, in the operator norm. -/
lemma pw_diff {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (pw A) w := by
  have w0 : ∀ {u : ℂ}, 0 < u.re → u ≠ 0 := fun h e => by rw [e] at h; simp at h
  refine HasDerivAt.differentiableAt (f' := cfc (fun s : ℂ => s ^ w * Complex.log s) A) ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℂ => ‖h‖ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (16 / w.re ^ 2) ?_
    have : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ < w.re / 2 := (continuous_norm.tendsto (0 : ℂ)).eventually (gt_mem_nhds (by simpa using hw))
    filter_upwards [this] with h hh
    have wh : 0 < (w + h).re := by
      have := (abs_le.1 (abs_re_le_norm h)).1
      rw [add_re]; linarith
    have e : pw A (w + h) - pw A w - h • cfc (fun s : ℂ => s ^ w * Complex.log s) A
        = cfc (fun s : ℂ => s ^ (w + h) - s ^ w - h * (s ^ w * Complex.log s)) A := by
      unfold pw
      have c1 := pw_co A0 wh
      have c2 := pw_co A0 hw
      have c3 := log_co A0 hw
      rw [cfc_sub (fun s : ℂ => s ^ (w + h) - s ^ w) (fun s : ℂ => h * (s ^ w * Complex.log s)) A (c1.sub c2) (c3.const_smul h),
        cfc_sub (fun s : ℂ => s ^ (w + h)) (fun s : ℂ => s ^ w) A c1 c2, cfc_const_mul h (fun s : ℂ => s ^ w * Complex.log s) A c3]
    rw [e, norm_pow, norm_norm]
    refine norm_cfc_le (by positivity) fun s hs => ?_
    obtain ⟨r, r0, r1, rfl⟩ := spec A0 A1 hs
    rcases r0.eq_or_lt with q | q
    · rw [← q, ofReal_zero, zero_cpow (w0 wh), zero_cpow (w0 hw)]; simp; positivity
    · exact der_bound q r1 hh.le hw
  · simp only [sq]
    refine (Asymptotics.isLittleO_norm_right.1 ?_)
    simpa using ((Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using continuous_norm.tendsto (0 : ℂ)) : (fun h : ℂ => ‖h‖) =o[𝓝 0] fun _ => (1 : ℝ)).mul_isBigO
      (Asymptotics.isBigO_refl (fun h : ℂ => ‖h‖) (𝓝 0))

end pw

/-! ### The holomorphic extension -/

/-- `exp(-zH)` for `Re z ≥ 0`, defined on the dense range of `T 1` by `E z (T 1 x) = (T 1) ^ (1 + z) x`. -/
noncomputable def E (T : ℝ → H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H := (pw (T 1) (1 + z)).toLinearMap.extendOfNorm (T 1).toLinearMap

/-- The time evolution `exp(-itH)`. -/
noncomputable def U (T : ℝ → H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H := E T (I * t)

lemma re_I (t : ℝ) : (I * (t : ℂ)).re = 0 := by simp

namespace CSemi
variable {T : ℝ → H →L[ℂ] H} (S : CSemi T)
include S

lemma sa {t : ℝ} (ht : 0 ≤ t) : IsSelfAdjoint (T t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; exact S.symm t ht

omit [CompleteSpace H] in
lemma half {t : ℝ} (ht : 0 ≤ t) : T t = T (t / 2) * T (t / 2) := by
  rw [← S.add _ _ (by linarith) (by linarith), add_halves]

lemma nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ T t := by
  rw [S.half ht]; exact (S.sa (by linarith)).mul_self_nonneg

omit [CompleteSpace H] in
lemma nrm1 {t : ℝ} (ht : 0 ≤ t) : ‖T t‖ ≤ 1 := (T t).opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact S.contr t ht x

lemma dyad (n : ℕ) : T (1 / 2 ^ n) = pw (T 1) (((1 / 2 ^ n : ℝ)) : ℂ) := by
  have A0 := S.nonneg zero_le_one
  induction n with
  | zero => simp [pw_one A0]
  | succ n ih =>
    have p : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
    have h2 : (1 : ℝ) / 2 ^ n = 1 / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) := by rw [pow_succ]; field_simp; norm_num
    have q : ∀ u : ℝ, IsSelfAdjoint (pw (T 1) u) := fun u => by
      unfold IsSelfAdjoint; rw [pw_star A0]; congr 1; exact Complex.conj_ofReal u
    have pn : 0 ≤ pw (T 1) ((1 / 2 ^ (n + 1) : ℝ) : ℂ) := by
      have e : ((1 / 2 ^ (n + 1) : ℝ) : ℂ) = ((1 / 2 ^ (n + 1) / 2 : ℝ) : ℂ) + ((1 / 2 ^ (n + 1) / 2 : ℝ) : ℂ) := by rw [← ofReal_add, add_halves]
      rw [e, pw_add A0 (by rw [ofReal_re]; positivity) (by rw [ofReal_re]; positivity)]
      exact (q _).mul_self_nonneg
    refine (CFC.mul_self_eq_mul_self_iff _ _ (S.nonneg p.le) pn).1 ?_
    rw [← S.add _ _ p.le p.le, ← h2, ih, h2, ofReal_add, pw_add A0 (by rw [ofReal_re]; exact p) (by rw [ofReal_re]; exact p)]

lemma dyad' (n m : ℕ) : T ((m + 1) / 2 ^ n) = pw (T 1) (((m + 1) / 2 ^ n : ℝ) : ℂ) := by
  have A0 := S.nonneg zero_le_one
  induction m with
  | zero => simpa using S.dyad n
  | succ m ih =>
    have e : ((m + 1 : ℕ) + 1 : ℝ) / 2 ^ n = (m + 1) / 2 ^ n + 1 / 2 ^ n := by push_cast; ring
    rw [e, S.add _ _ (by positivity) (by positivity), ih, S.dyad, ofReal_add ((m + 1) / 2 ^ n : ℝ), pw_add A0 (by rw [ofReal_re]; positivity) (by rw [ofReal_re]; positivity)]

omit [CompleteSpace H] in
lemma right {t : ℝ} (ht : 0 ≤ t) (x : H) {u : ℕ → ℝ} (hu : ∀ n, t < u n) (l : Tendsto u atTop (𝓝 t)) : Tendsto (fun n => T (u n) x) atTop (𝓝 (T t x)) := by
  have k : Tendsto (fun n => u n - t) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by simpa using l.sub_const t, Eventually.of_forall fun n => sub_pos.2 (hu n)⟩
  have := ((T t).continuous.tendsto _).comp ((S.cont x).comp k)
  refine this.congr fun n => ?_
  have e := S.add t (u n - t) ht (sub_pos.2 (hu n)).le
  rw [add_sub_cancel] at e
  rw [e]; rfl

/-- `T t = (T 1) ^ t`. -/
lemma eq_pw {t : ℝ} (ht : 0 < t) : T t = pw (T 1) t := by
  have A0 := S.nonneg zero_le_one
  have A1 := S.nrm1 zero_le_one
  ext x
  set u : ℕ → ℝ := fun n => (⌊t * 2 ^ n⌋₊ + 1) / 2 ^ n with hu
  have u1 : ∀ n, t < u n := fun n => by rw [hu]; beta_reduce; rw [lt_div_iff₀ (by positivity)]; exact Nat.lt_floor_add_one _
  have u2 : ∀ n, u n ≤ t + 1 / 2 ^ n := fun n => by
    rw [hu]; beta_reduce
    rw [div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
    linarith [Nat.floor_le (show 0 ≤ t * 2 ^ n by positivity)]
  have p : Tendsto (fun n : ℕ => t + 1 / (2 : ℝ) ^ n) atTop (𝓝 t) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_add t
    simpa using this
  have l : Tendsto u atTop (𝓝 t) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds p (fun n => (u1 n).le) u2
  refine tendsto_nhds_unique (S.right ht.le x u1 l) ?_
  have c := ((pw_diff A0 A1 (w := (t : ℂ)) (by rwa [ofReal_re])).continuousAt.tendsto.comp ((continuous_ofReal.tendsto t).comp l))
  have := ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto _).comp c
  refine this.congr fun n => ?_
  change pw (T 1) ((u n : ℝ) : ℂ) x = _
  rw [hu]; beta_reduce
  rw [S.dyad']

omit [CompleteSpace H] in
lemma ker {x : H} (h : T 1 x = 0) : x = 0 := by
  have k : ∀ n : ℕ, T (1 / 2 ^ n) x = 0 := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have p : (0 : ℝ) ≤ 1 / 2 ^ (n + 1) := by positivity
      have h2 : (1 : ℝ) / 2 ^ n = 1 / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) := by rw [pow_succ]; field_simp; norm_num
      rw [← inner_self_eq_zero (𝕜 := ℂ), S.symm _ p]
      rw [h2, S.add _ _ p p] at ih
      change inner ℂ x ((T (1 / 2 ^ (n + 1)) * T (1 / 2 ^ (n + 1))) x) = 0
      rw [ih, inner_zero_right]
  have l : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num), Eventually.of_forall fun n => by simp⟩
  have := (S.cont x).comp l
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (k n).symm) this).symm

lemma dense : DenseRange (T 1) := by
  have h : (LinearMap.range (T 1).toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    refine S.ker (ext_inner_left ℂ fun y => ?_)
    rw [← S.symm 1 zero_le_one, inner_zero_right]
    exact (Submodule.mem_orthogonal _ x).1 hx _ ⟨y, rfl⟩
  have := Submodule.dense_iff_topologicalClosure_eq_top.2 h
  rwa [LinearMap.coe_range] at this

lemma bd {z : ℂ} (hz : 0 ≤ z.re) (x : H) : ‖pw (T 1) (1 + z) x‖ ≤ ‖T 1 x‖ := by
  have A0 := S.nonneg zero_le_one
  have A1 := S.nrm1 zero_le_one
  -- for `Re z > 0`, then the limit
  have pos : ∀ w : ℂ, 0 < w.re → ‖pw (T 1) (1 + w) x‖ ≤ ‖T 1 x‖ := fun w hw => by
    rw [add_comm, pw_add A0 hw (by simp), pw_one A0]
    exact ((pw (T 1) w).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (pw_norm A0 A1 hw))
  have c : Tendsto (fun e : ℝ => pw (T 1) (1 + (z + e)) x) (𝓝[>] 0) (𝓝 (pw (T 1) (1 + z) x)) := by
    have d := (pw_diff A0 A1 (w := 1 + z) (by rw [add_re, one_re]; linarith)).continuousAt
    have i : Tendsto (fun e : ℝ => 1 + (z + (e : ℂ))) (𝓝[>] 0) (𝓝 (1 + z)) := by
      have : Continuous fun e : ℝ => 1 + (z + (e : ℂ)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto _).comp (d.tendsto.comp i)
  refine le_of_tendsto c.norm ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact pos _ (by rw [add_re, ofReal_re]; exact add_pos_of_nonneg_of_pos hz he)

lemma E_T {z : ℂ} (hz : 0 ≤ z.re) (x : H) : E T z (T 1 x) = pw (T 1) (1 + z) x :=
  LinearMap.extendOfNorm_eq (e := (T 1).toLinearMap) S.dense ⟨1, fun x => by rw [one_mul]; exact S.bd hz x⟩ x

/-- `E z` is a contraction for `Re z ≥ 0`. -/
theorem E_norm {z : ℂ} (hz : 0 ≤ z.re) (x : H) : ‖E T z x‖ ≤ ‖x‖ := by
  have := LinearMap.norm_extendOfNorm_apply_le (f := (pw (T 1) (1 + z)).toLinearMap) (e := (T 1).toLinearMap) S.dense 1 (fun x => by rw [one_mul]; exact S.bd hz x) x
  rwa [one_mul] at this

lemma ext_T {P Q : H →L[ℂ] H} (h : ∀ x, P (T 1 x) = Q (T 1 x)) : P = Q :=
  DFunLike.coe_injective (S.dense.equalizer P.continuous Q.continuous (funext h))

/-- `E` extends the semigroup. -/
theorem E_ofReal {t : ℝ} (ht : 0 ≤ t) : E T t = T t := S.ext_T fun x => by
  have := S.eq_pw (t := t + 1) (by linarith)
  rw [S.add _ _ ht zero_le_one, ofReal_add, ofReal_one, add_comm (t : ℂ)] at this
  rw [S.E_T (by rwa [ofReal_re]), ← this]; rfl

theorem E_zero : E T 0 = 1 := by simpa [S.zero] using S.E_ofReal le_rfl

theorem E_pw {z : ℂ} (hz : 0 < z.re) : E T z = pw (T 1) z := S.ext_T fun x => by
  have A0 := S.nonneg zero_le_one
  rw [S.E_T hz.le, add_comm, pw_add A0 hz (by simp), pw_one A0]; rfl

theorem E_add {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) : E T (z + w) = E T z * E T w := by
  have A0 := S.nonneg zero_le_one
  have r : ∀ {u : ℂ}, 0 ≤ u.re → 0 < (1 + u).re := fun h => by rw [add_re, one_re]; linarith
  have o : (0 : ℝ) < (1 : ℂ).re := by simp
  have zw : 0 ≤ (z + w).re := by rw [add_re]; linarith
  have h : ∀ x, E T (z + w) (T 1 (T 1 x)) = (E T z * E T w) (T 1 (T 1 x)) := fun x => by
    have c : pw (T 1) (1 + w) (T 1 x) = T 1 (pw (T 1) (1 + w) x) := by
      have a := pw_add A0 (r hw) o
      have b := pw_add A0 o (r hw)
      rw [add_comm, b, pw_one A0] at a
      exact (congrArg (fun P : H →L[ℂ] H => P x) a).symm
    change _ = E T z (E T w _)
    rw [S.E_T zw, S.E_T hw, c, S.E_T hz]
    have a := pw_add A0 (r zw) o
    have b := pw_add A0 (r hz) (r hw)
    rw [show 1 + (z + w) + 1 = 1 + z + (1 + w) by ring, b, pw_one A0] at a
    exact (congrArg (fun P : H →L[ℂ] H => P x) a).symm
  exact S.ext_T fun y => congrFun ((S.dense.comp S.dense (T 1).continuous).equalizer (((E T (z + w)).continuous)) ((E T z * E T w).continuous) (funext h)) (T 1 y)

theorem E_adj {z : ℂ} (hz : 0 ≤ z.re) (x y : H) : inner ℂ (E T z x) y = inner ℂ x (E T (star z) y) := by
  have A0 := S.nonneg zero_le_one
  have hz' : 0 ≤ (star z).re := by simpa using hz
  refine S.dense.induction_on₂ (p := fun x y => inner ℂ (E T z x) y = inner ℂ x (E T (star z) y)) ?_ (fun a b => ?_) x y
  · exact isClosed_eq (((E T z).continuous.comp continuous_fst).inner continuous_snd) (continuous_fst.inner ((E T (star z)).continuous.comp continuous_snd))
  · have o : (0 : ℝ) < (1 : ℂ).re := by simp
    have r : 0 < (1 + z).re := by rw [add_re, one_re]; linarith
    have a1 := pw_add A0 r o
    have b1 := pw_add A0 o r
    rw [add_comm, b1, pw_one A0] at a1
    rw [S.E_T hz, S.E_T hz', ← S.symm 1 zero_le_one]
    have st : pw (T 1) (1 + star z) = ContinuousLinearMap.adjoint (pw (T 1) (1 + z)) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, pw_star A0, star_add, star_one]
    rw [st, ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun P : H →L[ℂ] H => inner ℂ (P a) b) a1

/-- `z ↦ exp(-zH)` is holomorphic for `Re z > 0`, in the operator norm. -/
theorem E_diff : DifferentiableOn ℂ (E T) {z | 0 < z.re} := fun z hz => by
  have o : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine ((pw_diff (S.nonneg zero_le_one) (S.nrm1 zero_le_one) hz).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [o.mem_nhds hz] with w hw using S.E_pw hw

/-- `z ↦ exp(-zH) x` is continuous for `Re z ≥ 0`. -/
theorem E_cont (x : H) : ContinuousOn (fun z => E T z x) {z | 0 ≤ z.re} := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨y, hy⟩ := S.dense.exists_dist_lt x ε0
  refine ⟨fun z => E T z (T 1 y), ?_, fun z hz => hε ?_⟩
  · have : ContinuousOn (fun z => pw (T 1) (1 + z) y) {z | 0 ≤ z.re} := fun z hz => by
      have hz : 0 ≤ z.re := hz
      have d := (pw_diff (S.nonneg zero_le_one) (S.nrm1 zero_le_one) (w := 1 + z) (by rw [add_re, one_re]; linarith)).continuousAt
      have i : ContinuousAt (fun z : ℂ => 1 + z) z := by fun_prop
      exact (((ContinuousLinearMap.apply ℂ H y).continuous.continuousAt).comp (ContinuousAt.comp (f := fun z : ℂ => 1 + z) d i)).continuousWithinAt
    exact this.congr fun z hz => S.E_T hz y
  · rw [dist_eq_norm, ← map_sub]
    exact (S.E_norm hz _).trans_lt (by rwa [← dist_eq_norm])

/-! ### Real time -/

theorem U_zero : U T 0 = 1 := by unfold U; rw [ofReal_zero, mul_zero, S.E_zero]

theorem U_add (s t : ℝ) : U T (s + t) = U T s * U T t := by
  unfold U; rw [ofReal_add, mul_add, S.E_add (re_I s).ge (re_I t).ge]

/-- The time evolution is unitary. -/
theorem U_inner (t : ℝ) (x y : H) : inner ℂ (U T t x) (U T t y) = inner ℂ x y := by
  have e : star (I * (t : ℂ)) = -(I * t) := by simp
  unfold U
  rw [S.E_adj (re_I t).ge, e]
  have := S.E_add (z := -(I * (t : ℂ))) (w := I * t) (by simp) (re_I t).ge
  rw [neg_add_cancel, S.E_zero] at this
  exact congrArg (fun P : H →L[ℂ] H => inner ℂ x (P y)) this.symm

theorem U_cont (x : H) : Continuous fun t => U T t x := by
  have : ContinuousOn (fun t : ℝ => E T (I * t) x) Set.univ := (S.E_cont x).comp (Continuous.continuousOn (by fun_prop)) fun t _ => (re_I t).ge
  exact continuousOn_univ.1 this

end CSemi

/-! ### Uniqueness -/

omit [CompleteSpace H] in
/-- A function on `Re z ≥ 0` that is holomorphic inside, continuous up to the boundary and zero for real `z > 0` is zero. -/
theorem half_unique {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F {z | 0 < z.re}) (hc : ContinuousOn F {z | 0 ≤ z.re}) (h0 : ∀ t : ℝ, 0 < t → F t = 0) {z : ℂ} (hz : 0 ≤ z.re) : F z = 0 := by
  have o : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have cv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have a := hd.analyticOnNhd o
  have fr : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = 0 := by
    have l : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (continuous_ofReal.tendsto _).comp ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1)
        simpa [Function.comp_def] using this
      · have p : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        intro e
        have e : ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using e
        have := ofReal_injective e
        linarith
    exact l.frequently (Frequently.of_forall fun n => h0 _ (by positivity))
  have inner := a.eqOn_zero_of_preconnected_of_frequently_eq_zero cv.isPreconnected (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}) fr
  have l : Tendsto (fun e : ℝ => F (z + e)) (𝓝[>] 0) (𝓝 (F z)) := by
    refine (hc z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Continuous fun e : ℝ => z + (e : ℂ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      change 0 ≤ (z + e).re
      rw [add_re, ofReal_re]; exact add_nonneg hz (le_of_lt he)
  refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (inner (show 0 < (z + e).re by rw [add_re, ofReal_re]; exact add_pos_of_nonneg_of_pos hz he)).symm

end DSTriviality.OS
