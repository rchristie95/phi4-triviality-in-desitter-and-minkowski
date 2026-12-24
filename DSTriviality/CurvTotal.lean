module

public import DSTriviality.CurvField

/-!
# The vectors of the test functions are total, and matrix elements decay

`wS_total`: only zero is orthogonal to all vectors `wS f`.  The test functions in the chart see all of Minkowski space except a hyperplane, and the positivity of the energy
(in the form `edge`: a function that is holomorphic in the half-plane and vanishes on a half-line of the boundary is zero) removes the hyperplane.
`US_decay`: matrix elements of a one-parameter group of isometries tend to zero, which gives the uniqueness of the vacuum.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix ContDiff SchwartzMap

namespace DSTriviality.Mink

open FlatTriviality

variable {N : ℝ} {S : Space}

/-- **Uniqueness at the boundary.** -/
theorem edge {F : ℂ → ℂ} (d : DifferentiableOn ℂ F {z | 0 < z.re}) (c : ContinuousOn F {z | 0 ≤ z.re}) {T : ℝ} (z : ∀ t : ℝ, T ≤ t → F (Complex.I * t) = 0) : F 0 = 0 := by
  set o : ℂ := 1 / 2 + Complex.I * ((T + 1 / 2 : ℝ) : ℂ) with ho
  have o1 : o.re = 1 / 2 := by simp [ho]
  have o2 : o.im = T + 1 / 2 := by simp [ho]
  set Q : Set ℂ := {z | |z.re - 1 / 2| < 1 / 2 ∧ |z.im - (T + 1 / 2)| < 1 / 2} with hQ
  set Q' : Set ℂ := {z | |z.re - 1 / 2| ≤ 1 / 2 ∧ |z.im - (T + 1 / 2)| ≤ 1 / 2} with hQ'
  have cr1 : Continuous fun z : ℂ => |z.re - 1 / 2| := (Complex.continuous_re.sub continuous_const).abs
  have cr2 : Continuous fun z : ℂ => |z.im - (T + 1 / 2)| := (Complex.continuous_im.sub continuous_const).abs
  have Qo : IsOpen Q := (isOpen_lt cr1 continuous_const).and (isOpen_lt cr2 continuous_const)
  have Qc' : IsClosed Q' := (isClosed_le cr1 continuous_const).and (isClosed_le cr2 continuous_const)
  have sub : Q ⊆ Q' := fun z h => ⟨h.1.le, h.2.le⟩
  have cl : closure Q ⊆ Q' := closure_minimal sub Qc'
  set r : ℕ → ℂ → ℂ := fun k z => o + Complex.I ^ k * (z - o) with hr
  have re0 : ∀ z, (r 0 z).re = z.re ∧ (r 0 z).im = z.im := fun z => by simp [hr]
  have re1 : ∀ z, (r 1 z).re = 1 / 2 - (z.im - (T + 1 / 2)) ∧ (r 1 z).im = (T + 1 / 2) + (z.re - 1 / 2) := fun z => by
    simp only [hr, pow_one, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, o1, o2]; constructor <;> ring
  have re2 : ∀ z, (r 2 z).re = 1 / 2 - (z.re - 1 / 2) ∧ (r 2 z).im = (T + 1 / 2) - (z.im - (T + 1 / 2)) := fun z => by
    simp only [hr, Complex.I_sq, Complex.add_re, Complex.add_im, neg_mul, one_mul, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im, o1, o2]; constructor <;> ring
  have re3 : ∀ z, (r 3 z).re = 1 / 2 + (z.im - (T + 1 / 2)) ∧ (r 3 z).im = (T + 1 / 2) - (z.re - 1 / 2) := fun z => by
    simp only [hr, Complex.I_pow_three, Complex.add_re, Complex.add_im, neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, o1, o2]
    constructor <;> ring
  have rd : ∀ k, Differentiable ℂ (r k) := fun k => by simp only [hr]; fun_prop
  have m : ∀ k < 4, ∀ z ∈ Q', 0 ≤ (r k z).re := fun k hk z h => by
    have a := abs_le.1 h.1; have b := abs_le.1 h.2
    interval_cases k
    · rw [(re0 z).1]; linarith [a.1]
    · rw [(re1 z).1]; linarith [b.2]
    · rw [(re2 z).1]; linarith [a.2]
    · rw [(re3 z).1]; linarith [b.1]
  have m' : ∀ k < 4, ∀ z ∈ Q, 0 < (r k z).re := fun k hk z h => by
    have a := abs_lt.1 h.1; have b := abs_lt.1 h.2
    interval_cases k
    · rw [(re0 z).1]; linarith [a.1]
    · rw [(re1 z).1]; linarith [b.2]
    · rw [(re2 z).1]; linarith [a.2]
    · rw [(re3 z).1]; linarith [b.1]
  have fd : ∀ k < 4, DiffContOnCl ℂ (fun z => F (r k z)) Q := fun k hk =>
    ⟨d.comp (rd k).differentiableOn (m' k hk), c.comp (rd k).continuous.continuousOn fun z h => m k hk z (cl h)⟩
  have side : ∀ w : ℂ, w.re = 0 → T ≤ w.im → F w = 0 := fun w h1 h2 => by
    have : w = Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [h1]
    rw [this]; exact z _ h2
  have P : Set.EqOn (fun z => F (r 0 z) * F (r 1 z) * (F (r 2 z) * F (r 3 z))) (fun _ => 0) (closure Q) := by
    have mu : ∀ {f g : ℂ → ℂ}, DiffContOnCl ℂ f Q → DiffContOnCl ℂ g Q → DiffContOnCl ℂ (fun z => f z * g z) Q := fun hf hg => ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
    refine Complex.eqOn_closure_of_eqOn_frontier ?_ (mu (mu (fd 0 (by norm_num)) (fd 1 (by norm_num))) (mu (fd 2 (by norm_num)) (fd 3 (by norm_num)))) diffContOnCl_const fun w hw => ?_
    · refine (Metric.isBounded_closedBall (x := o) (r := 1)).subset fun w h => ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, o1, o2]; linarith [h.1, h.2]
    · have w1 : w ∈ Q' := cl hw.1
      have w2 : w ∉ Q := fun h => hw.2 (by rwa [Qo.interior_eq])
      have a := abs_le.1 w1.1; have b := abs_le.1 w1.2
      by_cases h : |w.re - 1 / 2| < 1 / 2
      · have h2 : |w.im - (T + 1 / 2)| = 1 / 2 := le_antisymm w1.2 (not_lt.1 fun k => w2 ⟨h, k⟩)
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 h2 with q | q
        · rw [side (r 1 w) (by rw [(re1 w).1, q]; norm_num) (by rw [(re1 w).2]; linarith [a.1])]; ring
        · rw [side (r 3 w) (by rw [(re3 w).1, q]; norm_num) (by rw [(re3 w).2]; linarith [a.2])]; ring
      · have h2 : |w.re - 1 / 2| = 1 / 2 := le_antisymm w1.1 (not_lt.1 h)
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 h2 with q | q
        · rw [side (r 2 w) (by rw [(re2 w).1, q]; norm_num) (by rw [(re2 w).2]; linarith [b.2])]; ring
        · rw [side (r 0 w) (by rw [(re0 w).1]; linarith) (by rw [(re0 w).2]; linarith [b.1])]; ring
  have So : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have fr : ∃ᶠ w in 𝓝[≠] o, F w = 0 := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    set s : ℝ := min (ε / 2) (1 / 4) with hs
    have s0 : 0 < s := lt_min (by positivity) (by norm_num)
    have s1 : s ≤ 1 / 4 := min_le_right _ _
    have s2 : s < ε := (min_le_left _ _).trans_lt (by linarith)
    have mem : o + (s : ℂ) ∈ Q := by
      refine ⟨?_, ?_⟩
      · rw [Complex.add_re, o1, Complex.ofReal_re, add_sub_cancel_left, abs_of_pos s0]; linarith
      · rw [Complex.add_im, o2, Complex.ofReal_im, add_zero, sub_self, abs_zero]; norm_num
    have k := P (subset_closure mem)
    simp only at k
    have near : ∀ j, r j (o + s) ∈ Metric.ball o ε ∧ r j (o + s) ≠ o := fun j => by
      have e : r j (o + s) - o = Complex.I ^ j * s := by simp only [hr]; ring
      refine ⟨?_, fun h => ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, e, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg s0.le]; exact s2
      · rw [h, sub_self] at e
        exact mul_ne_zero (pow_ne_zero j Complex.I_ne_zero) (by exact_mod_cast s0.ne') e.symm
    rcases mul_eq_zero.1 k with k | k <;> rcases mul_eq_zero.1 k with k | k
    exacts [⟨_, (near 0).1, k, (near 0).2⟩, ⟨_, (near 1).1, k, (near 1).2⟩, ⟨_, (near 2).1, k, (near 2).2⟩, ⟨_, (near 3).1, k, (near 3).2⟩]
  have conv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have E := (d.analyticOnNhd So).eqOn_zero_of_preconnected_of_frequently_eq_zero conv.isPreconnected (by change 0 < o.re; rw [o1]; norm_num) fr
  have l : Tendsto (fun s : ℝ => F s) (𝓝[>] 0) (𝓝 (F 0)) := by
    have a : ContinuousWithinAt F {z | 0 ≤ z.re} 0 := c 0 (by simp)
    refine a.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using (Set.mem_Ioi.1 hs).le
  refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (E (by simpa using hs)).symm

/-- A boost, used to cross the hyperplanes that are not in the chart. -/
noncomputable def Bt : Matrix (Fin 4) (Fin 4) ℝ := !![5 / 4, 0, 0, 3 / 4; 0, 1, 0, 0; 0, 0, 1, 0; 3 / 4, 0, 0, 5 / 4]

lemma Bt_lor : Lor Bt := by
  refine ⟨?_, by simp [Bt]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bt, eta, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- If matrix elements vanish along a half-line of translations in a timelike direction, they vanish. -/
lemma half_line {φ ψ : OneP} {T : ℝ} (h : ∀ t : ℝ, T ≤ t → inner ℂ ψ (U (Bt *ᵥ timeVec (-t)) 1 φ) = 0) : inner ℂ ψ φ = 0 := by
  have b := Bt_lor
  have bi := b.inv
  set φ' := U 0 Bt⁻¹ φ with hφ
  set ψ' := U 0 Bt⁻¹ ψ with hψ
  have k : ∀ χ, U 0 Bt (U 0 Bt⁻¹ χ) = χ := fun χ => by
    have := U_mul b bi 0 0
    rw [Matrix.mulVec_zero, add_zero, Matrix.mul_nonsing_inv _ b.det, U_one] at this
    exact congrArg (fun A : OneP →L[ℂ] OneP => A χ) this
  have e : ∀ t : ℝ, U (Bt *ᵥ timeVec (-t)) 1 φ = U 0 Bt (U (timeVec (-t)) 1 φ') := fun t => by
    have a1 := U_mul b lor_one 0 (timeVec (-t))
    have a2 := U_mul (lor_one) b (Bt *ᵥ timeVec (-t)) 0
    rw [zero_add, Matrix.mul_one] at a1
    rw [Matrix.mulVec_zero, add_zero, Matrix.one_mul, ← a1] at a2
    have a3 := congrArg (fun A : OneP →L[ℂ] OneP => A φ') a2
    change U (Bt *ᵥ timeVec (-t)) 1 (U 0 Bt φ') = U 0 Bt (U (timeVec (-t)) 1 φ') at a3
    rw [hφ, k] at a3; rw [← hφ] at a3; exact a3
  have O := one_evolution
  have z := edge (F := fun z => inner ℂ ψ' (mE z φ')) (T := T)
    (fun z hz => (innerSL ℂ ψ').differentiableAt.comp_differentiableWithinAt z ((O.holo z hz).clm_apply (differentiableWithinAt_const φ')))
    ((innerSL ℂ ψ').continuous.comp_continuousOn (O.cont φ')) fun t ht => by
      have := h t ht
      rw [e, ← k ψ, U_iso b, U_time] at this
      exact this
  simp only [O.zero] at z
  change inner ℂ (U 0 Bt⁻¹ ψ) (U 0 Bt⁻¹ φ) = 0 at z
  rwa [U_iso bi] at z

/-! ### Test functions on Minkowski space come from the curved space -/

/-- The coordinates of a real point. -/
noncomputable def rch (S : Space) (X : Fin 5 → ℝ) : Fin 4 → ℝ := match S with
  | .dS => ![-1 / rlc .dS X, X 1 / rlc .dS X, X 2 / rlc .dS X, X 3 / rlc .dS X]
  | .adS => ![X 0 / rlc .adS X, X 1 / rlc .adS X, X 2 / rlc .adS X, 1 / rlc .adS X]

lemma rel_rch (S : Space) (X) : rel S (rch S X) = (rlc S X)⁻¹ := by cases S <;> simp [rel, rch, neg_div]

lemma rch_rhc {S : Space} {x : Fin 4 → ℝ} (h : rel S x ≠ 0) : rch S (rhc S x) = x := by
  cases S
  · have h0 : x 0 ≠ 0 := fun k => h (by simp [rel, k])
    funext i; fin_cases i <;> simp only [rch, rlc_rhc] <;> simp [rhc, rel] <;> field_simp
  · have h0 : x 3 ≠ 0 := h
    funext i; fin_cases i <;> simp only [rch, rlc_rhc] <;> simp [rhc, rel] <;> field_simp

lemma rhc_rch {S : Space} {X : Fin 5 → ℝ} (hX : Pt S X) (u : rlc S X ≠ 0) : rhc S (rch S X) = X := by
  cases S
  · have u : X 0 + X 4 ≠ 0 := u
    simp only [Pt, form, Space.sgn, one_mul] at hX
    funext i; fin_cases i <;> simp [rhc, rch, rlc] <;> field_simp
    · linear_combination hX
    · linear_combination -hX
  · have u : X 3 + X 4 ≠ 0 := u
    simp only [Pt, form, Space.sgn] at hX
    funext i; fin_cases i <;> simp [rhc, rch, rlc] <;> field_simp
    · linear_combination -hX
    · linear_combination hX

lemma prj5 (i : Fin 5) : ContDiff ℝ ∞ fun x : Fin 5 → ℝ => x i := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff

lemma rlc_smooth (S : Space) : ContDiff ℝ ∞ (rlc S) := by
  cases S
  · exact (prj5 0).add (prj5 4)
  · exact (prj5 3).add (prj5 4)

lemma rch_smooth {S : Space} {X : Fin 5 → ℝ} (h : rlc S X ≠ 0) : ContDiffAt ℝ ∞ (rch S) X := by
  have p : ∀ i : Fin 5, ContDiffAt ℝ ∞ (fun x : Fin 5 → ℝ => x i) X := fun i => (prj5 i).contDiffAt
  have l := (rlc_smooth S).contDiffAt (x := X)
  refine contDiffAt_pi.2 fun i => ?_
  cases S <;> fin_cases i
  · exact contDiffAt_const.div l h
  · exact (p 1).div l h
  · exact (p 2).div l h
  · exact (p 3).div l h
  · exact (p 0).div l h
  · exact (p 1).div l h
  · exact (p 2).div l h
  · exact contDiffAt_const.div l h

lemma rel_le (S : Space) (x : Fin 4 → ℝ) : |rel S x| ≤ ‖x‖ := by
  cases S
  · simp only [rel, abs_neg]; simpa using norm_le_pi_norm x 0
  · simpa [rel] using norm_le_pi_norm x 3

theorem exists_inCh (S : Space) (h : 𝓢(R4, ℝ)) {B r : ℝ} (r0 : 0 < r) (hB : ∀ x, cr h x ≠ 0 → ‖x‖ ≤ B ∧ r ≤ |rel S x|) : ∃ f, InCh S f ∧ ∀ x, cr h x = hch S f x := by
  set B' : ℝ := |B| + 1 with hB'
  have B0 : 0 < B' := by positivity
  set K : Set (Fin 4 → ℝ) := Metric.closedBall 0 B' ∩ {x | r ≤ |rel S x|} with hK
  have Kc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (rel_cont S).abs)
  have kc : ContinuousOn (rhc S) K := fun x hx => (rhc_smooth (abs_pos.1 (r0.trans_le hx.2))).continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := Kc.exists_bound_of_continuousOn kc
  set b : ContDiffBump (0 : Fin 5 → ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩ with hb
  have inK : ∀ x, cr h x ≠ 0 → x ∈ K := fun x hx => ⟨mem_closedBall_zero_iff.2 ((hB x hx).1.trans (by rw [hB']; linarith [le_abs_self B])), (hB x hx).2⟩
  set f : (Fin 5 → ℝ) → ℝ := fun X => b X * (cr h (rch S X) * (rlc S X ^ 3)⁻¹) with hf
  have low : ∀ X, f X ≠ 0 → B'⁻¹ ≤ |rlc S X| := fun X hX => by
    have k := inK _ (left_ne_zero_of_mul (right_ne_zero_of_mul hX))
    have u : rlc S X ≠ 0 := fun q => by
      have := right_ne_zero_of_mul (right_ne_zero_of_mul hX)
      rw [q] at this; simp at this
    have a := (rel_le S (rch S X)).trans (mem_closedBall_zero_iff.1 k.1)
    rw [rel_rch, abs_inv] at a
    exact inv_le_of_inv_le₀ (abs_pos.2 u) a
  have crs : ContDiff ℝ ∞ (cr h) := h.smooth'.comp (PiLp.contDiff_toLp)
  refine ⟨f, ⟨⟨contDiff_iff_contDiffAt.2 fun X => ?_, b.hasCompactSupport.mul_right⟩, fun X hX => ?_⟩, fun x => ?_⟩
  · by_cases u : rlc S X = 0
    · have ev : ∀ᶠ Y in 𝓝 X, |rlc S Y| < B'⁻¹ := by
        have := (rlc_cont S).abs.tendsto X
        rw [u, abs_zero] at this
        exact this.eventually (gt_mem_nhds (by positivity))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ev] with Y hY
      by_contra q; exact absurd (low Y q) (not_le.2 hY)
    · exact b.contDiffAt.mul ((crs.contDiffAt.comp X (rch_smooth u)).mul (((rlc_smooth S).contDiffAt.pow 3).inv (pow_ne_zero 3 u)))
  · have : tsupport f ⊆ {X | B'⁻¹ ≤ |rlc S X|} := closure_minimal (fun X hX => low X hX) (isClosed_le continuous_const (rlc_cont S).abs)
    exact abs_pos.1 ((by positivity : 0 < B'⁻¹).trans_le (this hX))
  · unfold hch
    by_cases q : rel S x = 0
    · rw [q, mul_zero, mul_zero]
      by_contra k
      have := (hB x k).2; rw [q, abs_zero] at this; linarith
    · simp only [hf, rch_rhc q, rlc_rhc]
      by_cases k : cr h x = 0
      · rw [k]; simp
      · have a : b (rhc S x) = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ((hR x (inK x k)).trans (by change R ≤ |R| + 1; linarith [le_abs_self R])))
        rw [a, show |rel S x| ^ 4 = rel S x ^ 4 from (by decide : Even 4).pow_abs _]
        field_simp

/-! ### The vectors are total -/

lemma U_wv (a : Fin 4 → ℝ) (h : 𝓢(R4, ℝ)) : U a 1 (wv h) = wv (SchwartzMap.compSubConstCLM ℝ (WithLp.toLp 2 a) h) :=
  wv_cov lor_one a fun x => by rw [SchwartzMap.compSubConstCLM_apply, Matrix.one_mulVec, WithLp.toLp_add, add_sub_cancel_right]

/-- Only zero is orthogonal to the vectors of all test functions. -/
theorem wS_orth (hN : 0 < N) {ψ : OneP} (h : ∀ f : TestFn, inner ℂ (wS N S f) ψ = 0) : ψ = 0 := by
  have a : ∀ (g : 𝓢(R4, ℝ)) (B r : ℝ), 0 < r → (∀ x, cr g x ≠ 0 → ‖x‖ ≤ B ∧ r ≤ |rel S x|) → inner ℂ (wv g) ψ = 0 := fun g B r r0 hg => by
    obtain ⟨f, hf, e⟩ := exists_inCh S g r0 hg
    have k := h ⟨f, hf.1⟩
    rw [wS_eq (S := S) hN (f := ⟨f, hf.1⟩) (v := (cn N : ℂ) • (wf_mem g).toLp (wf g)) fun Z hZ => wS_chart hN hf e hZ, inner_smul_left] at k
    have c : (cn N : ℂ) ≠ 0 := by exact_mod_cast (cn_pos hN).ne'
    unfold wv
    rw [inner_smul_left, (mul_eq_zero.1 k).resolve_left ((map_ne_zero _).2 c), mul_zero]
  have near : ∀ n x, cr (sbs n) x ≠ 0 → ‖x‖ ≤ 1 := fun n x hx => by
    have a : WithLp.toLp 2 x ∈ Function.support (sb n) := hx
    rw [(sb n).support_eq] at a
    have a : ‖WithLp.toLp 2 x‖ < 1 / ((n : ℝ) + 1) := by simpa [sb] using a
    have b : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 x))).2 fun i => PiLp.norm_apply_le (WithLp.toLp 2 x) i).trans (a.le.trans b)
  have lin : ∀ x y, rel S (x + y) = rel S x + rel S y := fun x y => by cases S <;> simp [rel]; ring
  have far : ∀ n v, 2 ≤ |rel S v| → inner ℂ (U v 1 (wv (sbs n))) ψ = 0 := fun n v hv => by
    rw [U_wv]
    refine a _ (‖v‖ + 1) 1 one_pos fun x hx => ?_
    have hx : cr (sbs n) (x - v) ≠ 0 := by
      unfold cr at hx ⊢; rwa [SchwartzMap.compSubConstCLM_apply, ← WithLp.toLp_sub] at hx
    have k := near n _ hx
    have e : x = v + (x - v) := by abel
    refine ⟨?_, ?_⟩
    · calc ‖x‖ = ‖v + (x - v)‖ := by rw [← e]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    · have q := lin v (x - v)
      rw [← e] at q
      have p := (rel_le S (x - v)).trans k
      have w := abs_sub_abs_le_abs_add (rel S v) (rel S (x - v))
      rw [← q] at w; linarith
  have all : ∀ n v, inner ℂ (U v 1 (wv (sbs n))) ψ = 0 := fun n v => by
    rw [← inner_conj_symm, map_eq_zero]
    refine half_line (T := 2 * (2 + |rel S v|)) fun t ht => ?_
    rw [← inner_conj_symm, map_eq_zero]
    have e : U (Bt *ᵥ timeVec (-t)) 1 (U v 1 (wv (sbs n))) = U (Bt *ᵥ timeVec (-t) + v) 1 (wv (sbs n)) := by
      have := U_mul lor_one lor_one (Bt *ᵥ timeVec (-t)) v
      rw [Matrix.one_mulVec, Matrix.mul_one] at this
      exact congrArg (fun A : OneP →L[ℂ] OneP => A (wv (sbs n))) this
    rw [e]
    refine far n _ ?_
    rw [lin]
    have t0 : 0 < t := by have := abs_nonneg (rel S v); linarith
    have b : 3 / 4 * t ≤ |rel S (Bt *ᵥ timeVec (-t))| := by
      cases S
      · have : rel .dS (Bt *ᵥ timeVec (-t)) = 5 / 4 * t := by simp [rel, Bt, timeVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        rw [this, abs_of_pos (by positivity)]; linarith
      · have : rel .adS (Bt *ᵥ timeVec (-t)) = -(3 / 4 * t) := by simp [rel, Bt, timeVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        rw [this, abs_neg, abs_of_pos (by positivity)]
    have w := abs_sub_abs_le_abs_add (rel S (Bt *ᵥ timeVec (-t))) (rel S v)
    linarith [abs_nonneg (rel S v)]
  have z : ∀ n, ∀ᵐ p : P, conj (wf (sbs n) p) * ψ p = 0 := fun n => by
    have I : Integrable (fun p => conj (wf (sbs n) p) * ψ p) cone := ((Lp.memLp ψ).integrable_mul (wf_mem (sbs n)).star).congr (ae_of_all _ fun p => mul_comm _ _)
    refine re_inj I fun v => ?_
    have k := all n (-v)
    have e : inner ℂ (U (-v) 1 (wv (sbs n))) ψ = (c0 : ℂ) * ∫ p, conj (wf (sbs n) p) * ψ p * ph v p ∂cone := by
      rw [ip_eq, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [lor_one' (-v) (wv (sbs n)), wv_ae (sbs n)] with p h1 h2
      rw [h1, h2, map_mul, map_mul, Complex.conj_ofReal, ph_conj, neg_neg]; ring
    rw [e] at k
    rw [(mul_eq_zero.1 k).resolve_left (by exact_mod_cast c0_pos.ne')]; rfl
  refine Lp.ext ?_
  have a1 : ∀ᵐ p : P, ψ p = 0 := by
    filter_upwards [ae_all_iff.2 z] with p hp
    obtain ⟨n, hn⟩ := sbs_ne p
    exact (mul_eq_zero.1 (hp n)).resolve_left ((map_ne_zero _).2 hn)
  have a2 : ∀ᵐ p ∂cone, ψ p = 0 := (withDensity_absolutelyContinuous _ _).ae_le a1
  filter_upwards [a2, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := cone)] with p h1 h2
  rw [h1, h2]; rfl

/-- **Total**: the complex span of the vectors `φ(f)Ω` is dense. -/
theorem wS_total (hN : 0 < N) : Dense (Submodule.span ℂ (Set.range (wS N S)) : Set OneP) :=
  dense_of_orth fun _ h => wS_orth hN fun f => h _ ⟨f, rfl⟩

/-! ### Translations -/

/-- A one-parameter group of isometries that acts as a translation of Minkowski space. -/
noncomputable def Tr (S : Space) (a : ℝ) : Matrix (Fin 5) (Fin 5) ℝ := match S with
  | .dS => !![1 + a ^ 2 / 2, a, 0, 0, a ^ 2 / 2; a, 1, 0, 0, a; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; -(a ^ 2 / 2), -a, 0, 0, 1 - a ^ 2 / 2]
  | .adS => !![1, 0, 0, 0, 0; 0, 1, 0, a, a; 0, 0, 1, 0, 0; 0, -a, 0, 1 - a ^ 2 / 2, -(a ^ 2 / 2); 0, a, 0, a ^ 2 / 2, 1 + a ^ 2 / 2]

lemma Tr_isom (S : Space) (a : ℝ) : Isom S (Tr S a) := by
  cases S
  · refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Tr, gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn] <;> ring
    · change 0 < Tr .dS a 0 0; simp [Tr]; positivity
  · refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Tr, gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn] <;> ring
    · change 0 < Tr .adS a 0 0 * Tr .adS a 4 4 - Tr .adS a 0 4 * Tr .adS a 4 0; simp [Tr]; positivity

lemma Tr_lc (S : Space) (a : ℝ) (Z) : lc S (mv (Tr S a) Z) = lc S Z := by
  cases S <;> simp [lc, mv, Tr, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

lemma Tr_ch (S : Space) (a : ℝ) {Z} (u : lc S Z ≠ 0) : ch S (mv (Tr S a) Z) = fun i => ch S Z i + (![0, a, 0, 0] : Fin 4 → ℝ) i := by
  have e := Tr_lc S a Z
  cases S
  · have e1 : mv (Tr .dS a) Z 1 = Z 1 + a * lc .dS Z := by simp [lc, mv, Tr, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
    have e2 : mv (Tr .dS a) Z 2 = Z 2 := by simp [mv, Tr, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have e3 : mv (Tr .dS a) Z 3 = Z 3 := by simp [mv, Tr, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    funext i; simp only [ch, e, e1, e2, e3]
    fin_cases i <;> simp
    field_simp
  · have e0 : mv (Tr .adS a) Z 0 = Z 0 := by simp [mv, Tr, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have e1 : mv (Tr .adS a) Z 1 = Z 1 + a * lc .adS Z := by simp [lc, mv, Tr, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
    have e2 : mv (Tr .adS a) Z 2 = Z 2 := by simp [mv, Tr, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    funext i; simp only [ch, e, e0, e1, e2]
    fin_cases i <;> simp
    field_simp

lemma U_kpt {w : Fin 4 → ℂ} (h : Tb w) (a : Fin 4 → ℝ) : Tb (fun i => w i + a i) ∧ U a 1 (kpt w) = kpt fun i => w i + a i := by
  have t : Tb fun i => w i + a i := by
    unfold Tb spi at *; simpa using h
  refine ⟨t, Lp.ext ?_⟩
  filter_upwards [lor_one' a (kpt w), kpt_ae h, kpt_ae t] with p h1 h2 h3
  rw [h1, h2, h3, ← phc_real, phc, phc, phc, ← Complex.exp_add]; congr 1; ring

theorem US_Tr (hN : 0 < N) (a : ℝ) : US N S (Tr S a) = U ![0, a, 0, 0] 1 := kc_ext (S := S) hN fun Z hZ => by
  rw [US_kc hN (Tr_isom S a) hZ]
  unfold kc
  rw [Tr_lc, Tr_ch S a (lc_ne hZ), map_smul, (U_kpt (ch_tube hZ) _).2]

/-- **Decay of matrix elements.** -/
theorem US_decay (hN : 0 < N) (χ ψ : OneP) : Tendsto (fun a : ℝ => inner ℂ χ (US N S (Tr S a) ψ)) atTop (𝓝 0) := by
  have t : Tendsto (fun a : ℝ => (WithLp.toLp 2 ![a, 0, 0] : P)) atTop (cocompact P) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    refine tendsto_atTop_mono (fun a => ?_) tendsto_id
    rw [dist_zero_right]
    have := PiLp.norm_apply_le (WithLp.toLp 2 ![a, 0, 0] : P) 0
    exact (le_abs_self a).trans (by simpa using this)
  refine ((decay χ ψ).comp t).congr fun a => ?_
  rw [US_Tr hN]
  simp [emb, Function.comp]

end DSTriviality.Mink
