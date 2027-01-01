import RealTime.DsMTotal

/-!
# The vectors of real test functions on de Sitter space

`wd m f` is the vector `φ(f)Ω` of the field of mass `√m`: `⟨kd m Z, wd m f⟩ = ∫ f(X) FM m (X·Z̄) dX` (`wd_ip`).  It depends linearly on `f`, is covariant (`wd_cov`), and these vectors are
total (`wd_total`).
-/

open MeasureTheory Filter Topology DSTriviality.Mink FlatTriviality
open scoped RealInnerProductSpace ComplexConjugate ContDiff Matrix SchwartzMap

namespace RealTime.DsM

variable {m : ℝ}

lemma FM_meas (m : ℝ) : Measurable (FM m) := by
  have a : StronglyMeasurable (Ia m (3 / 2)) := by
    refine StronglyMeasurable.integral_prod_right (f := fun (b : ℂ) (t : ℝ) => (cM m t : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ)) (Measurable.stronglyMeasurable ?_)
    have c := (cM_cont m).measurable
    unfold Function.uncurry; fun_prop
  exact a.measurable.const_mul _

/-- The two-point function between a complex and a real point. -/
noncomputable def wk (m : ℝ) (Z : Fin 5 → ℂ) (X : Fin 5 → ℝ) : ℂ := FM m (formC .dS (cx X) (cj Z))

lemma wk_meas (m Z) : Measurable (wk m Z) := by
  have : Measurable fun X : Fin 5 → ℝ => formC .dS (cx X) (cj Z) := by unfold formC cx; fun_prop
  exact (FM_meas m).comp this

/-- `f` times the kernel is integrable. -/
lemma wk_int (km : kap m < 3 / 2) {f : (Fin 5 → ℝ) → ℝ} (h : f ∈ TestFn) {Z : Fin 5 → ℂ} (hZ : Tube .dS Z) : Integrable (fun X => (f X : ℂ) * wk m Z X) (vol .dS) := by
  have fc : Continuous fun X => formC .dS (cx X) (cj Z) := by unfold formC cx cj; fun_prop
  refine (lim_int (G := f) (H := fun _ X => wk m Z X) h.1.continuous (DSTriviality.Mink.Ks_comp (S := .dS) h) ?_ (test_vint h) ?_).2 0 (by simp)
  · filter_upwards [vol_pt .dS] with X hX n using ⟨subset_tsupport _ n, hX⟩
  · exact (FM_holo km).continuousOn.comp (fc.comp continuous_snd).continuousOn fun z hz => real_cut hZ hz.2.2

/-- `v` is the vector of `f`. -/
def IsVm (m : ℝ) (f : (Fin 5 → ℝ) → ℝ) (v : Ks m) : Prop := ∀ Z, Tube .dS Z → inner ℂ (kd m Z) v = ∫ X, (f X : ℂ) * wk m Z X ∂vol .dS

lemma isVm_unique {f} {v v' : Ks m} (h : IsVm m f v) (h' : IsVm m f v') : v = v' :=
  sub_eq_zero.1 (kd_orth fun Z hZ => by rw [inner_sub_right, h Z hZ, h' Z hZ, sub_self])

lemma isVm_congr {f f' : (Fin 5 → ℝ) → ℝ} {v : Ks m} (h : IsVm m f v) (e : ∀ X, Pt .dS X → f X = f' X) : IsVm m f' v := fun Z hZ => by
  rw [h Z hZ]
  refine integral_congr_ae ?_
  filter_upwards [vol_pt .dS] with X hX
  rw [e X hX]

lemma isVm_add (km : kap m < 3 / 2) {f f' : (Fin 5 → ℝ) → ℝ} (hf : f ∈ TestFn) (hf' : f' ∈ TestFn) {v v' : Ks m} (h : IsVm m f v) (h' : IsVm m f' v') : IsVm m (f + f') (v + v') := fun Z hZ => by
  rw [inner_add_right, h Z hZ, h' Z hZ, ← integral_add (wk_int km hf hZ) (wk_int km hf' hZ)]
  exact integral_congr_ae (ae_of_all _ fun X => by simp only [Pi.add_apply]; push_cast; ring)

lemma isVm_smul {f : (Fin 5 → ℝ) → ℝ} {v : Ks m} (c : ℝ) (h : IsVm m f v) : IsVm m (c • f) ((c : ℂ) • v) := fun Z hZ => by
  rw [show inner ℂ (kd m Z) ((c : ℂ) • v) = (c : ℂ) * inner ℂ (kd m Z) v from inner_smul_right (𝕜 := ℂ) (E := Ks m) (kd m Z) v (c : ℂ), h Z hZ, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun X => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring)

lemma isVm_zero : IsVm m 0 0 := fun Z hZ => by simp

lemma isVm_sum (km : kap m < 3 / 2) {ι : Type*} (F : Finset ι) {f : ι → (Fin 5 → ℝ) → ℝ} {v : ι → Ks m} (t : ∀ i ∈ F, f i ∈ TestFn) (h : ∀ i ∈ F, IsVm m (f i) (v i)) : IsVm m (∑ i ∈ F, f i) (∑ i ∈ F, v i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using isVm_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isVm_add km (t a (Finset.mem_insert_self _ _)) (Submodule.sum_mem _ fun i hi => t i (Finset.mem_insert_of_mem hi)) (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => t i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma wk_inv {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (Z X) : wk m (mv Λ Z) (Λ *ᵥ X) = wk m Z X := by
  unfold wk; rw [← mv_cx, mv_cj, iso_formC l]

/-- Isometries act on the vectors. -/
lemma isVm_move (km : kap m < 3 / 2) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f : (Fin 5 → ℝ) → ℝ} {v : Ks m} (h : IsVm m (fun X => f (Λ *ᵥ X)) v) : IsVm m f (UM m Λ v) := fun Z hZ => by
  obtain ⟨M, n, a, b⟩ := isom_inv l
  have e : Z = mv Λ (mv M Z) := by rw [← mv_mul, a, mv_one]
  rw [← (vol_inv l).integral_comp (mulVec_emb b)]
  conv_lhs => rw [e]
  rw [← UM_kd km l (iso_tube n hZ), UM_iso km l, h _ (iso_tube n hZ)]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only
  conv_rhs => rw [e, wk_inv l]

/-! ### Test functions in the chart -/

/-- The test function on Minkowski space: `|x₀|⁻⁴ f(X(x))`. -/
noncomputable def gch (f : (Fin 5 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ := hch .dS fun X => f X * rlc .dS X

lemma gch_val (f : (Fin 5 → ℝ) → ℝ) (x : Fin 4 → ℝ) : gch f x = (|rel .dS x| ^ 4)⁻¹ * f (rhc .dS x) := by
  unfold gch hch
  by_cases k : rel .dS x = 0
  · simp [k]
  · simp only [rlc_rhc]; field_simp

lemma rlc_test {f : (Fin 5 → ℝ) → ℝ} (h : InCh .dS f) : InCh .dS fun X => f X * rlc .dS X :=
  ⟨⟨h.1.1.mul (rlc_smooth .dS), h.1.2.mul_right⟩, fun X hX => h.2 X (tsupport_mul_subset_left hX)⟩

lemma gch_tf {f : (Fin 5 → ℝ) → ℝ} (h : InCh .dS f) : Tf (gch f) ∧ ∀ x ∈ tsupport (gch f), x 0 ≠ 0 := by
  have h' := rlc_test h
  obtain ⟨B, hB⟩ := hch_supp h'
  refine ⟨⟨hch_smooth h'.1, HasCompactSupport.intro (isCompact_closedBall 0 B) fun x hx => by
    by_contra k; exact hx (mem_closedBall_zero_iff.2 (hB x k))⟩, fun x hx => ?_⟩
  obtain ⟨R, R0, hR⟩ := supp_bound h'.1.2
  have sub : tsupport (gch f) ⊆ {x | (2 * R)⁻¹ ≤ |rel .dS x|} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const (rel_cont .dS).abs)
    have q : rel .dS x ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hx)
    have a := (rlc_le .dS _).trans (mul_le_mul_of_nonneg_left (hR _ (left_ne_zero_of_mul hx)) (by norm_num : (0 : ℝ) ≤ 2))
    rw [rlc_rhc, abs_inv] at a
    exact inv_le_of_inv_le₀ (abs_pos.2 q) a
  have := (by positivity : 0 < (2 * R)⁻¹).trans_le (sub hx)
  simpa [rel] using this

/-- The vector of a test function in the chart. -/
theorem isVm_chart (km : kap m < 3 / 2) {f : (Fin 5 → ℝ) → ℝ} (h : InCh .dS f) : IsVm m f ⟨wM m (gch f) 0, wM_mem km (gch_tf h).1 (gch_tf h).2⟩ := fun Z hZ => by
  obtain ⟨t, n⟩ := gch_tf h
  rw [Submodule.coe_inner, kd, kv_val (ch_tube hZ), wM_kM km t n (ch_tube hZ)]
  have mf : Measurable fun X => (f X : ℂ) * wk m Z X := (Complex.measurable_ofReal.comp h.1.1.continuous.measurable).mul (wk_meas m Z)
  rw [vol_int mf]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  by_cases k : gch f x = 0
  · rw [k, Complex.ofReal_zero, zero_mul, ← mul_assoc, ← Complex.ofReal_mul, ← gch_val, k, Complex.ofReal_zero, zero_mul]
  · rw [Bb_real hZ (n x (subset_tsupport _ k)), gch_val, wk]; push_cast; ring

theorem exists_isVm (km : kap m < 3 / 2) {f : (Fin 5 → ℝ) → ℝ} (h : f ∈ TestFn) : ∃ v, IsVm m f v := by
  obtain ⟨F, g, hg, e⟩ := split (S := .dS) h
  have k : ∀ i : {Λ // Isom .dS Λ}, ∃ v, IsVm m (g i) v := fun i => ⟨_, isVm_move km i.2 (isVm_chart km (hg i).2.2)⟩
  choose v hv using k
  exact ⟨_, isVm_congr (isVm_sum km F (fun i _ => (hg i).1) fun i _ => hv i) fun X hX => (e X hX).symm⟩

/-- **The vector of a test function**, `φ(f)Ω`. -/
noncomputable def wd (m : ℝ) (f : TestFn) : Ks m := open Classical in if h : kap m < 3 / 2 then Classical.choose (exists_isVm h f.2) else 0

theorem wd_ip (km : kap m < 3 / 2) (f : TestFn) : IsVm m f.1 (wd m f) := by
  unfold wd; rw [dite_eq_left km]; exact Classical.choose_spec (exists_isVm km f.2)

lemma wd_eq (km : kap m < 3 / 2) {f : TestFn} {v : Ks m} (h : IsVm m f.1 v) : wd m f = v := isVm_unique (wd_ip km f) h

lemma wd_add (km : kap m < 3 / 2) (f g : TestFn) : wd m (f + g) = wd m f + wd m g := wd_eq km (isVm_add km f.2 g.2 (wd_ip km f) (wd_ip km g))

lemma wd_smul (km : kap m < 3 / 2) (c : ℝ) (f : TestFn) : wd m (c • f) = (c : ℂ) • wd m f := wd_eq km (isVm_smul c (wd_ip km f))

/-- **Covariance.** -/
theorem wd_cov (km : kap m < 3 / 2) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {f f' : TestFn} (h : ∀ X, Pt .dS X → f'.1 (Λ *ᵥ X) = f.1 X) : UM m Λ (wd m f) = wd m f' :=
  (wd_eq km (isVm_move km l (isVm_congr (wd_ip km f) fun X hX => (h X hX).symm))).symm

/-- Every test function on Minkowski space supported away from `x₀ = 0` comes from de Sitter space. -/
lemma exists_gch {g : (Fin 4 → ℝ) → ℝ} (h : Tf g) (n : ∀ x ∈ tsupport g, x 0 ≠ 0) : ∃ f, InCh .dS f ∧ gch f = g := by
  have hs : Tf fun x => g x * rel .dS x := ⟨h.1.mul (rel_smooth .dS), h.2.mul_right⟩
  let e : R4 ≃L[ℝ] (Fin 4 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ fun _ => ℝ
  have cs' : HasCompactSupport ((fun x => g x * rel .dS x) ∘ e) := hs.2.comp_homeomorph e.toHomeomorph
  set σ : 𝓢(R4, ℝ) := cs'.toSchwartzMap (hs.1.comp e.contDiff) with hσ
  have val : ∀ x, cr σ x = g x * rel .dS x := fun x => rfl
  obtain ⟨B, hB⟩ := h.2.isCompact.isBounded.exists_norm_le
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ tsupport g, r ≤ |rel .dS x| := by
    rcases (tsupport g).eq_empty_or_nonempty with k | k
    · exact ⟨1, one_pos, fun x hx => by rw [k] at hx; exact hx.elim⟩
    · obtain ⟨x0, h0, m0⟩ := h.2.isCompact.exists_isMinOn k (rel_cont .dS).abs.continuousOn
      exact ⟨_, abs_pos.2 (by simpa [rel] using n x0 h0), fun x hx => m0 hx⟩
  obtain ⟨f, hf, q⟩ := exists_inCh .dS σ r0 (B := B) fun x hx => by
    have : g x ≠ 0 := left_ne_zero_of_mul (by rwa [val] at hx)
    exact ⟨hB x (subset_tsupport _ this), hr x (subset_tsupport _ this)⟩
  refine ⟨f, hf, funext fun x => ?_⟩
  rw [gch_val]
  have k := q x
  rw [val, hch] at k
  by_cases z : rel .dS x = 0
  · have : g x = 0 := by by_contra w; exact n x (subset_tsupport _ w) (by simpa [rel] using z)
    rw [this, z]; simp
  · have : g x * rel .dS x = (f (rhc .dS x) * (|rel .dS x| ^ 4)⁻¹) * rel .dS x := by rw [k]; ring
    rw [mul_right_cancel₀ z this]; ring

/-- Only zero is orthogonal to the vectors of all test functions. -/
theorem wd_orth (km : kap m < 3 / 2) {ψ : Ks m} (h : ∀ f : TestFn, inner ℂ (wd m f) ψ = 0) : ψ = 0 := by
  refine wM_orth km fun g hg n => ?_
  obtain ⟨f, hf, rfl⟩ := exists_gch hg n
  have := h ⟨f, hf.1⟩
  rw [wd_eq km (f := ⟨f, hf.1⟩) (isVm_chart km hf), Submodule.coe_inner] at this
  rw [← inner_conj_symm, this, map_zero]

/-- **Total**: the complex span of the vectors `φ(f)Ω` is dense. -/
theorem wd_total (km : kap m < 3 / 2) : Dense (Submodule.span ℂ (Set.range (wd m)) : Set (Ks m)) :=
  dense_of_orth fun _ h => wd_orth km fun f => h _ ⟨f, rfl⟩

end RealTime.DsM
