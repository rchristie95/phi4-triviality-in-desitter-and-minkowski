import RealTime.DsMReal

/-!
# The smeared vectors are total

`wM_orth`: a vector of the one-particle space that is orthogonal to the vectors of all test functions supported in `x₀ ≠ 0` vanishes.  Proof: for a test function `g` with support in
`x₀ < 0` the function `s ↦ ⟨ψ, wM m g s⟩` is holomorphic in the upper half-plane, continuous up to the negative real axis, and vanishes there; so it vanishes (`edge'`).
-/

open MeasureTheory Filter Topology DSTriviality.Mink
open scoped RealInnerProductSpace ComplexConjugate ContDiff

namespace RealTime.DsM

variable {m : ℝ}

/-- **Uniqueness at the boundary**, as `DSTriviality.Mink.edge`, with continuity at a half-line only. -/
theorem edge' {F : ℂ → ℂ} (d : DifferentiableOn ℂ F {z | 0 < z.re}) {T : ℝ} (c : ContinuousOn F {z | 0 ≤ z.re ∧ T ≤ z.im}) (z : ∀ t : ℝ, T ≤ t → F (Complex.I * t) = 0) : ∀ z : ℂ, 0 < z.re → F z = 0 := by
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
  have m : ∀ k < 4, ∀ z ∈ Q', 0 ≤ (r k z).re ∧ T ≤ (r k z).im := fun k hk z h => by
    have a := abs_le.1 h.1; have b := abs_le.1 h.2
    interval_cases k
    · rw [(re0 z).1, (re0 z).2]; constructor <;> linarith [a.1, b.1]
    · rw [(re1 z).1, (re1 z).2]; constructor <;> linarith [b.2, a.1]
    · rw [(re2 z).1, (re2 z).2]; constructor <;> linarith [a.2, b.2]
    · rw [(re3 z).1, (re3 z).2]; constructor <;> linarith [b.1, a.2]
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
  exact fun z hz => E hz

/-- Uniqueness in the tube: a function that is holomorphic along holomorphic curves and vanishes at the points with real space components vanishes. -/
lemma tb_unique {G : (Fin 4 → ℂ) → ℂ} (gen : ∀ {Ω : Set ℂ} (_ : IsOpen Ω) {W : ℂ → Fin 4 → ℂ} (_ : ∀ z ∈ Ω, Tb (W z)) (_ : ∀ i, DifferentiableOn ℂ (fun z => W z i) Ω), DifferentiableOn ℂ (fun z => G (W z)) Ω)
    (s1 : ∀ (x : P) (z : ℂ), 0 < z.im → G ![z, x 0, x 1, x 2] = 0) {w : Fin 4 → ℂ} (hw : Tb w) : G w = 0 := by
  set a := (w 0).im with ha
  have a0 : 0 < a := Tb_im hw
  set n := ‖spi w‖ with hn
  have na : n < a := hw
  set W : ℂ → Fin 4 → ℂ := fun z => ![w 0, (w 1).re + z * (w 1).im, (w 2).re + z * (w 2).im, (w 3).re + z * (w 3).im] with hW
  have sW : ∀ z, spi (W z) = z.im • spi w := fun z => by ext i; fin_cases i <;> simp [spi, sp, hW]
  set Ω : Set ℂ := {z | n * z.im < a} ∩ {z | -a < n * z.im} with hΩ
  have o : IsOpen Ω := (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  have cv : Convex ℝ Ω := by
    refine Convex.inter ?_ ?_
    · exact convex_halfSpace_lt (f := fun z : ℂ => n * z.im) ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ a
    · exact convex_halfSpace_gt (f := fun z : ℂ => n * z.im) ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ (-a)
  have t : ∀ z ∈ Ω, Tb (W z) := fun z hz => by
    unfold Tb; rw [sW, norm_smul, Real.norm_eq_abs]
    change |z.im| * n < a
    have h1 : n * z.im < a := hz.1
    have h2 : -a < n * z.im := hz.2
    rw [← abs_of_nonneg (show 0 ≤ n from norm_nonneg (spi w)), ← abs_mul, abs_lt]; constructor <;> linarith
  have g := gen o t fun i => by fin_cases i <;> simp [hW] <;> fun_prop
  have wW : W Complex.I = w := by
    funext i; fin_cases i <;> simp only [hW] <;> simp <;> (rw [mul_comm]; exact Complex.re_add_im _)
  have := ident o cv g (z0 := 0) (e := 1) ⟨by simpa using a0, by simpa using a0⟩ one_ne_zero (Eventually.of_forall fun s => ?_) Complex.I ⟨by simpa using na, by have : 0 ≤ n := norm_nonneg _; simp; linarith⟩
  · rwa [wW] at this
  · have := s1 (sp fun i => (w i).re + s * (w i).im) (w 0) a0
    have e : (![w 0, ((sp fun i => (w i).re + s * (w i).im) 0 : ℝ), ((sp fun i => (w i).re + s * (w i).im) 1 : ℝ), ((sp fun i => (w i).re + s * (w i).im) 2 : ℝ)] : Fin 4 → ℂ) = W (0 + s * 1) := by
      funext i; fin_cases i <;> simp [hW, sp]
    rw [e] at this; exact this

lemma kM_contOn (km : kap m < 3 / 2) : ContinuousOn (kM m) {w | Tb w} := by
  refine continuousOn_iff_continuous_domRestrict.2 (cont_of_ip ?_)
  have e : ∀ x : {w | Tb w} × {w | Tb w}, inner ℂ (Set.domRestrict {w | Tb w} (kM m) x.1) (Set.domRestrict {w | Tb w} (kM m) x.2) = FM m (Bb x.1.1 x.2.1) := fun x => kM_ip km x.1.2 x.2.2
  simp only [e]
  have n : ∀ {w : Fin 4 → ℂ}, Tb w → w 0 ≠ 0 := fun h k => by have := Tb_im h; rw [k] at this; simp at this
  have c : ContinuousOn (fun x : {w | Tb w} × {w | Tb w} => Bb x.1.1 x.2.1) Set.univ :=
    Bb_cont (continuous_subtypeVal.comp continuous_fst).continuousOn (continuous_subtypeVal.comp continuous_snd).continuousOn fun x _ => ⟨n x.2.2, n x.1.2⟩
  exact (FM_holo km).continuousOn.comp_continuous (continuousOn_univ.1 c) fun x => Bb_cut x.1.2 x.2.2

lemma tpt_cont' : Continuous fun z : ℂ × (Fin 4 → ℝ) => tpt z.1 z.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [tpt] <;> simp <;> fun_prop

/-- The smeared matrix elements are holomorphic in the upper half-plane. -/
lemma smear_holo (km : kap m < 3 / 2) {g : (Fin 4 → ℝ) → ℝ} (h : Tf g) (ψ : OneP) : DifferentiableOn ℂ (fun s => ∫ x, (g x : ℂ) * inner ℂ ψ (kM m (tpt s x))) {s | 0 < s.im} := by
  have cK : ContinuousOn (fun z : ℂ × (Fin 4 → ℝ) => inner ℂ ψ (kM m (tpt z.1 z.2))) ({s | 0 < s.im} ×ˢ Set.univ) :=
    (innerSL ℂ ψ).continuous.comp_continuousOn ((kM_contOn km).comp tpt_cont'.continuousOn fun z hz => tpt_tb hz.1 _)
  have cs : ∀ s : ℂ, 0 < s.im → Continuous fun x => inner ℂ ψ (kM m (tpt s x)) := fun s hs =>
    continuousOn_univ.1 (ContinuousOn.comp (g := fun z : ℂ × (Fin 4 → ℝ) => inner ℂ ψ (kM m (tpt z.1 z.2))) (f := fun x => (s, x)) cK (by fun_prop : Continuous fun x : Fin 4 → ℝ => (s, x)).continuousOn fun x _ => ⟨hs, trivial⟩)
  refine holo_int (fun s hs => ((Complex.continuous_ofReal.comp h.1.continuous).mul (cs s hs)).aestronglyMeasurable) (fun x => ?_) fun s0 h0 => ?_
  · refine (kM_holo km ψ (isOpen_lt continuous_const Complex.continuous_im) (fun s hs => tpt_tb hs x) fun i => ?_).const_mul _
    fin_cases i <;> simp [tpt] <;> fun_prop
  · have h0 : 0 < s0.im := h0
    have sub : Metric.closedBall s0 (s0.im / 2) ⊆ {s | 0 < s.im} := fun s hs => by
      have := (Complex.abs_im_le_norm (s - s0)).trans (mem_closedBall_iff_norm.1 hs)
      rw [Complex.sub_im, abs_le] at this
      change 0 < s.im; linarith [this.1]
    obtain ⟨C, hC⟩ := ((isCompact_closedBall s0 (s0.im / 2)).prod h.2.isCompact).exists_bound_of_continuousOn (cK.mono (Set.prod_mono sub (Set.subset_univ _)))
    refine ⟨s0.im / 2, half_pos h0, fun x => C * ‖g x‖, h.int.norm.const_mul C, Metric.ball_subset_closedBall.trans sub, fun s hs x => ?_⟩
    rw [norm_mul, Complex.norm_real, mul_comm]
    by_cases k : g x = 0
    · simp [k]
    · exact mul_le_mul_of_nonneg_right (hC (s, x) ⟨Metric.ball_subset_closedBall hs, subset_tsupport _ k⟩) (norm_nonneg _)

lemma supp_neg {g : (Fin 4 → ℝ) → ℝ} (h : Tf g) (n : ∀ x ∈ tsupport g, x 0 < 0) : ∃ δ B, 0 < δ ∧ ∀ x ∈ tsupport g, x 0 ≤ -δ ∧ -B ≤ x 0 := by
  rcases (tsupport g).eq_empty_or_nonempty with k | k
  · exact ⟨1, 1, one_pos, fun x hx => by rw [k] at hx; exact hx.elim⟩
  have c : Continuous fun x : Fin 4 → ℝ => x 0 := by fun_prop
  obtain ⟨x0, h0, m0⟩ := h.2.isCompact.exists_isMaxOn k c.continuousOn
  obtain ⟨x1, h1, m1⟩ := h.2.isCompact.exists_isMinOn k c.continuousOn
  exact ⟨-x0 0, -x1 0, neg_pos.2 (n x0 h0), fun x hx => ⟨by simpa using m0 hx, by simpa using m1 hx⟩⟩

lemma shift_tf {g : (Fin 4 → ℝ) → ℝ} (h : Tf g) (c : ℝ) : Tf (fun x => g (x - Pi.single 0 c)) ∧ ∀ x ∈ tsupport (fun x : Fin 4 → ℝ => g (x - Pi.single 0 c)), x - Pi.single 0 c ∈ tsupport g := by
  refine ⟨⟨h.1.comp (contDiff_id.sub contDiff_const), h.2.comp_homeomorph (Homeomorph.subRight (Pi.single 0 c))⟩, fun x hx => ?_⟩
  exact closure_minimal (t := (fun x => x - Pi.single 0 c) ⁻¹' tsupport g) (fun y hy => subset_tsupport g hy) ((isClosed_tsupport g).preimage (by fun_prop)) hx

/-- **The smeared vectors are total.** -/
theorem wM_orth (km : kap m < 3 / 2) {ψ : Ks m} (h : ∀ g, Tf g → (∀ x ∈ tsupport g, x 0 ≠ 0) → inner ℂ (ψ : OneP) (wM m g 0) = 0) : ψ = 0 := by
  -- the integrals over test functions at negative times vanish
  have z1 : ∀ g, Tf g → (∀ x ∈ tsupport g, x 0 < 0) → ∀ s : ℂ, 0 < s.im → ∫ x, (g x : ℂ) * inner ℂ (ψ : OneP) (kM m (tpt s x)) = 0 := fun g hg n s hs => by
    obtain ⟨δ, B, d, hB⟩ := supp_neg hg n
    have ok : ∀ R : ℝ, ∀ s ∈ {s : ℂ | 0 ≤ s.im ∧ s.re ≤ 0 ∧ ‖s‖ ≤ R}, Ok g s δ (|B| + R) := fun R s hs => ⟨hs.1, fun x hx => by
      obtain ⟨b1, b2⟩ := hB x hx
      constructor
      · have := Complex.abs_re_le_norm ((x 0 : ℂ) + s)
        rw [Complex.add_re, Complex.ofReal_re] at this
        have q := neg_abs_le (x 0 + s.re); have := hs.2.1; linarith
      · refine (norm_add_le _ _).trans (add_le_add ?_ hs.2.2)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith [le_abs_self B]⟩
    have up : ∀ s : ℂ, 0 < s.im → ∃ δ' B', 0 < δ' ∧ Ok g s δ' B' := fun s hs => ⟨s.im, |B| + ‖s‖, hs, hs.le, fun x hx => by
      obtain ⟨b1, b2⟩ := hB x hx
      constructor
      · have := Complex.abs_im_le_norm ((x 0 : ℂ) + s)
        rw [Complex.add_im, Complex.ofReal_im, zero_add] at this
        exact (le_abs_self _).trans this
      · refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith [le_abs_self B]⟩
    have d1 : DifferentiableOn ℂ (fun s => inner ℂ (ψ : OneP) (wM m g s)) {s | 0 < s.im} := (smear_holo km hg ψ).congr fun s hs => by
      obtain ⟨δ', B', d', o⟩ := up s hs; exact wM_eq km hg d' o hs ψ
    have c1 : ContinuousOn (fun s => inner ℂ (ψ : OneP) (wM m g s)) {s : ℂ | 0 ≤ s.im ∧ s.re ≤ 0} := fun s0 h0 => by
      have := wM_cont km hg d (ok (‖s0‖ + 1)) (ψ : OneP) s0 ⟨h0.1, h0.2, (le_add_iff_nonneg_right _).2 zero_le_one⟩
      refine this.mono_of_mem_nhdsWithin ?_
      have n1 : {s : ℂ | ‖s‖ < ‖s0‖ + 1} ∈ 𝓝 s0 := (isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one ‖s0‖)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds n1] with s h1 h2 using ⟨h1.1, h1.2, h2.le⟩
    have E := edge' (F := fun z => inner ℂ (ψ : OneP) (wM m g (Complex.I * z))) (T := 0)
      (d1.comp (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.I * z).differentiableOn fun z hz => by simpa using hz)
      (c1.comp (by fun_prop : Continuous fun z : ℂ => Complex.I * z).continuousOn fun z hz => ⟨by simpa using hz.1, by simpa using hz.2⟩)
      (fun t ht => by
        have e : Complex.I * (Complex.I * t) = ((-t : ℝ) : ℂ) := by rw [← mul_assoc, Complex.I_mul_I]; push_cast; ring
        change inner ℂ (ψ : OneP) (wM m g (Complex.I * (Complex.I * t))) = 0
        rw [e, wM_shift]
        obtain ⟨t1, t2⟩ := shift_tf hg (-t)
        refine h _ t1 fun x hx => ?_
        have := (hB _ (t2 x hx)).1
        simp only [Pi.sub_apply, Pi.single_eq_same] at this; linarith) (-Complex.I * s) (by simpa using hs)
    rw [show Complex.I * (-Complex.I * s) = s by rw [← mul_assoc]; simp] at E
    obtain ⟨δ', B', d', o⟩ := up s hs
    rw [← wM_eq km hg d' o hs]; exact E
  -- so the matrix elements vanish at negative times
  have z2 : ∀ s : ℂ, 0 < s.im → ∀ x : Fin 4 → ℝ, x 0 < 0 → inner ℂ (ψ : OneP) (kM m (tpt s x)) = 0 := fun s hs x hx => by
    have c : Continuous fun x => inner ℂ (ψ : OneP) (kM m (tpt s x)) := continuousOn_univ.1
      ((innerSL ℂ (ψ : OneP)).continuous.comp_continuousOn ((kM_contOn km).comp (tpt_cont'.comp (by fun_prop : Continuous fun x : Fin 4 → ℝ => (s, x))).continuousOn fun x _ => tpt_tb hs _))
    have U : IsOpen {x : Fin 4 → ℝ | x 0 < 0} := isOpen_lt (by fun_prop) continuous_const
    have a := U.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := fun x => inner ℂ (ψ : OneP) (kM m (tpt s x))) (c.locallyIntegrable.locallyIntegrableOn _) fun g g1 g2 g3 => by
      simpa only [Complex.real_smul] using z1 g ⟨g1, g2⟩ (fun x hx => g3 hx) s hs
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' U.measurableSet).2 a) U c.continuousOn continuousOn_const hx
  refine kv_orth fun w hw => ?_
  rw [← inner_conj_symm, map_eq_zero, Submodule.coe_inner, kv_val hw]
  refine tb_unique (G := fun w => inner ℂ (ψ : OneP) (kM m w)) (fun {_} o {_} t d => kM_holo km _ o t d) (fun x z hz => ?_) hw
  have o : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have t : ∀ z ∈ {z : ℂ | 0 < z.im}, Tb ![z, (x 0 : ℂ), x 1, x 2] := fun z hz => by unfold Tb; rw [eu_spi]; simpa using hz
  have g := kM_holo km (ψ : OneP) o t fun i => by fin_cases i <;> simp <;> fun_prop
  refine ident o (convex_halfSpace_im_gt 0) g (z0 := -1 + Complex.I) (e := 1) (by simp) one_ne_zero ?_ z hz
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
  have := z2 Complex.I (by simp) ![-1 + r, x 0, x 1, x 2] (by have : r < 1 := hr; simp; linarith)
  rw [show tpt Complex.I ![-1 + r, x 0, x 1, x 2] = ![-1 + Complex.I + r * 1, (x 0 : ℂ), x 1, x 2] by funext i; fin_cases i <;> simp [tpt]; ring] at this
  exact this

end RealTime.DsM
