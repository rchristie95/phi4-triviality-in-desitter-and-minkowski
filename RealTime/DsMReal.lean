import RealTime.DsMSmear
import DSTriviality.CurvLocal

/-!
# The two-point function at real points

`wM_kM`: the inner product of the vector of a point with a smeared vector is the two-point function integrated against the test function.
-/

open MeasureTheory Filter Topology DSTriviality.Mink FlatTriviality
open scoped RealInnerProductSpace ComplexConjugate ContDiff Matrix

namespace RealTime.DsM

variable {m : ℝ}

/-! ### The argument stays away from the cut -/

/-- Vectors orthogonal to a timelike vector are spacelike. -/
lemma perp_space {v Y : Fin 5 → ℝ} (h : form .dS v Y = 0) (n : form .dS Y Y < 0) : 0 ≤ form .dS v v := by
  simp only [form, Space.sgn, one_mul] at *
  by_contra k
  have k := not_le.1 k
  set a := v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 with ha
  set b := Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2 + Y 4 ^ 2 with hb
  have cs : (v 1 * Y 1 + v 2 * Y 2 + v 3 * Y 3 + v 4 * Y 4) ^ 2 ≤ a * b := by
    rw [ha, hb]
    nlinarith [sq_nonneg (v 1 * Y 2 - v 2 * Y 1), sq_nonneg (v 1 * Y 3 - v 3 * Y 1), sq_nonneg (v 1 * Y 4 - v 4 * Y 1), sq_nonneg (v 2 * Y 3 - v 3 * Y 2), sq_nonneg (v 2 * Y 4 - v 4 * Y 2), sq_nonneg (v 3 * Y 4 - v 4 * Y 3)]
  have e : v 1 * Y 1 + v 2 * Y 2 + v 3 * Y 3 + v 4 * Y 4 = v 0 * Y 0 := by linarith
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  have h1 : a < v 0 ^ 2 := by rw [ha]; nlinarith
  have h2 : b < Y 0 ^ 2 := by rw [hb]; nlinarith
  rw [e, mul_pow] at cs
  have : a * b < v 0 ^ 2 * Y 0 ^ 2 := mul_lt_mul'' h1 h2 a0 b0
  linarith

/-- A complex and a real point. -/
lemma real_cut {Z : Fin 5 → ℂ} (hZ : Tube .dS Z) {X : Fin 5 → ℝ} (hX : Pt .dS X) : formC .dS (cx X) (cj Z) ∈ Cut := by
  refine Cut_iff.2 fun ⟨h1, h2⟩ => ?_
  obtain ⟨q1, q2⟩ := form_parts .dS hZ.1
  have y : form .dS (ip Z) (ip Z) < 0 := hZ.2.1
  have e1 : (formC .dS (cx X) (cj Z)).im = -form .dS X (ip Z) := by simp [formC, form, cx, cj, ip, Space.sgn]; ring
  have e2 : (formC .dS (cx X) (cj Z)).re = form .dS X (rp Z) := by simp [formC, form, cx, cj, rp, Space.sgn]
  rw [e1] at h1; rw [e2] at h2
  unfold Pt at hX
  simp only [Space.sgn] at hX q1
  set b := form .dS X (rp Z) with hb
  have o : form .dS (fun i => rp Z i - b * X i) (ip Z) = 0 := by
    have : form .dS (fun i => rp Z i - b * X i) (ip Z) = form .dS (rp Z) (ip Z) - b * form .dS X (ip Z) := by simp only [form]; ring
    rw [this, q2]; have : form .dS X (ip Z) = 0 := by linarith
    rw [this]; ring
  have s := perp_space o y
  have e : form .dS (fun i => rp Z i - b * X i) (fun i => rp Z i - b * X i) = form .dS (rp Z) (rp Z) - 2 * b * form .dS X (rp Z) + b ^ 2 * form .dS X X := by simp only [form]; ring
  rw [e, ← hb, hX] at s
  nlinarith

/-- The product in the two coordinates, for general complex points. -/
lemma Bb_gen {V Z : Fin 5 → ℂ} (hV : formC .dS V V = 1) (hZ : formC .dS Z Z = 1) (uV : lc .dS V ≠ 0) (uz : lc .dS Z ≠ 0) : Bb (ch .dS V) (ch .dS Z) = formC .dS Z (cj V) := by
  have uv : conj (lc .dS V) ≠ 0 := (map_ne_zero _).2 uV
  have k := ch_ker .dS (Z := Z) (V := cj V) (by rw [hZ]; simp [Space.sgn]) (by rw [formC_cj, hV]; simp [Space.sgn]) uz (by rw [lc_cj]; exact uv)
  rw [lc_cj, ch_cj] at k
  unfold Bb
  change 1 + Qc (fun i => ch .dS Z i - cj (ch .dS V) i) / _ = _
  have e1 : ch .dS Z 0 = -1 / lc .dS Z := rfl
  have e2 : ch .dS V 0 = -1 / lc .dS V := rfl
  have e : 2 * ch .dS Z 0 * conj (ch .dS V 0) = 2 / (lc .dS Z * conj (lc .dS V)) := by
    rw [e1, e2, map_div₀, map_neg, map_one]; field_simp
  rw [e, div_div_eq_mul_div, mul_comm, k]
  simp only [Space.sgn, Complex.ofReal_one]; ring

lemma el_cx0 {x : Fin 4 → ℝ} (h : x 0 ≠ 0) : el .dS (cx x) ≠ 0 := by simpa [el, cx] using h

/-- The point with real coordinates. -/
lemma real_pt {x : Fin 4 → ℝ} (h : x 0 ≠ 0) : Pt .dS (rhc .dS x) ∧ lc .dS (cx (rhc .dS x)) ≠ 0 ∧ ch .dS (cx (rhc .dS x)) = cx x := by
  have e := el_cx0 h
  exact ⟨rhc_pt (by simpa [rel] using h), by rw [← hc_cx, lc_hc]; exact inv_ne_zero e, by rw [← hc_cx, ch_hc e]⟩

lemma cx_one {X : Fin 5 → ℝ} (h : Pt .dS X) : formC .dS (cx X) (cx X) = 1 := by rw [formC_cx, h]; simp [Space.sgn]

lemma Bb_real {Z : Fin 5 → ℂ} (hZ : Tube .dS Z) {x : Fin 4 → ℝ} (h : x 0 ≠ 0) : Bb (ch .dS Z) (cx x) = formC .dS (cx (rhc .dS x)) (cj Z) := by
  obtain ⟨a, b, c⟩ := real_pt h
  rw [← Bb_gen (by rw [hZ.1]; simp [Space.sgn]) (cx_one a) (lc_ne hZ) b, c]

lemma Bb_rr {x y : Fin 4 → ℝ} (hx : x 0 ≠ 0) (hy : y 0 ≠ 0) : Bb (cx x) (cx y) = (form .dS (rhc .dS x) (rhc .dS y) : ℝ) := by
  obtain ⟨a, b, c⟩ := real_pt hx
  obtain ⟨a', b', c'⟩ := real_pt hy
  have e : cj (cx (rhc .dS x)) = cx (rhc .dS x) := by funext j; simp [cj, cx]
  have k := Bb_gen (cx_one a) (cx_one a') b b'
  rw [c, c', e, formC_cx] at k
  rw [k]; congr 1; simp only [form]; ring

lemma Bb_cutr {w : Fin 4 → ℂ} (hw : Tb w) {x : Fin 4 → ℝ} (h : x 0 ≠ 0) : Bb w (cx x) ∈ Cut := by
  have t := hc_tube hw (el_ne hw)
  have := Bb_real t h
  rw [ch_hc (el_ne hw)] at this
  rw [this]; exact real_cut t (real_pt h).1

/-! ### The limit from the tube -/

lemma tpt_zero (x : Fin 4 → ℝ) : tpt 0 x = cx x := by funext i; fin_cases i <;> simp [tpt, cx]

/-- A limit under the integral.  `K` is a compact set outside of which `G` vanishes almost everywhere. -/
lemma lim_int {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α] {μ : Measure α} {G : α → ℝ} (c : Continuous G) {K : Set α} (hK : IsCompact K)
    (k : ∀ᵐ x ∂μ, G x ≠ 0 → x ∈ K) (i : Integrable G μ) {H : ℝ → α → ℂ} (cH : ContinuousOn (fun z : ℝ × α => H z.1 z.2) (Set.Icc 0 1 ×ˢ K)) :
    Tendsto (fun ε => ∫ x, (G x : ℂ) * H ε x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, (G x : ℂ) * H 0 x ∂μ)) ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, Integrable (fun x => (G x : ℂ) * H ε x) μ := by
  have ms : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn cH
  have bd : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ x ∂μ, ‖(G x : ℂ) * H ε x‖ ≤ C * ‖G x‖ := fun ε he => by
    filter_upwards [k] with x hx
    rw [norm_mul, Complex.norm_real, mul_comm]
    by_cases k : G x = 0
    · simp [k]
    · exact mul_le_mul_of_nonneg_right (hC (ε, x) ⟨he, hx k⟩) (norm_nonneg _)
  have me : ∀ ε ∈ Set.Icc (0 : ℝ) 1, AEStronglyMeasurable (fun x => (G x : ℂ) * H ε x) μ := fun ε he => by
    have e : (K.indicator fun x => (G x : ℂ) * H ε x) =ᵐ[μ] fun x => (G x : ℂ) * H ε x := by
      filter_upwards [k] with x hx
      by_cases k : x ∈ K
      · rw [Set.indicator_of_mem k]
      · have : G x = 0 := by by_contra q; exact k (hx q)
        rw [Set.indicator_of_notMem k, this]; simp
    refine AEStronglyMeasurable.congr ?_ e
    refine (aestronglyMeasurable_indicator_iff ms).2 (ContinuousOn.aestronglyMeasurable ?_ ms)
    exact (Complex.continuous_ofReal.comp c).continuousOn.mul (cH.comp (by fun_prop : Continuous fun x : α => (ε, x)).continuousOn fun x hx => ⟨he, hx⟩)
  refine ⟨tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖G x‖) ?_ ?_ (i.norm.const_mul C) ?_, fun ε he => (i.norm.const_mul C).mono' (me ε he) (bd ε he)⟩
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε he using me ε ⟨he.1.le, he.2.le⟩
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε he using bd ε ⟨he.1.le, he.2.le⟩
  · filter_upwards [k] with x hx
    by_cases k : G x = 0
    · simp [k]
    · have c1 : ContinuousOn (fun ε => H ε x) (Set.Icc 0 1) := cH.comp (by fun_prop : Continuous fun ε : ℝ => (ε, x)).continuousOn fun ε he => ⟨he, hx k⟩
      exact ((c1 0 (by simp)).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))).const_mul _

lemma Bb_cont {X : Type*} [TopologicalSpace X] {S : Set X} {v w : X → Fin 4 → ℂ} (hv : ContinuousOn v S) (hw : ContinuousOn w S) (n : ∀ x ∈ S, w x 0 ≠ 0 ∧ v x 0 ≠ 0) : ContinuousOn (fun x => Bb (v x) (w x)) S := by
  have a : ∀ i, ContinuousOn (fun x => w x i) S := fun i => (continuous_apply i).comp_continuousOn hw
  have b : ∀ i, ContinuousOn (fun x => conj (v x i)) S := fun i =>
    Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn hv)
  unfold Bb
  refine continuousOn_const.add (ContinuousOn.div₀ ?_ ((continuousOn_const.mul (a 0)).mul (b 0)) fun x hx => ?_)
  · exact Qc_cont.comp_continuousOn (continuousOn_pi.2 fun i => (a i).sub (b i))
  · exact mul_ne_zero (mul_ne_zero two_ne_zero (n x hx).1) ((map_ne_zero _).2 (n x hx).2)

lemma tpt_cont : Continuous fun z : ℝ × (Fin 4 → ℝ) => tpt (Complex.I * z.1) z.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [tpt] <;> simp <;> fun_prop

lemma tpt_ne {ε : ℝ} {x : Fin 4 → ℝ} (h : x 0 ≠ 0) : tpt (Complex.I * ε) x 0 ≠ 0 := fun k => h (by simpa [tpt] using congrArg Complex.re k)

lemma tptI_tb {ε : ℝ} (h : 0 < ε) (x) : Tb (tpt (Complex.I * ε) x) := tpt_tb (by simpa using h) x

/-- **One real point.** -/
theorem wM_kM (km : kap m < 3 / 2) {g : (Fin 4 → ℝ) → ℝ} (h : Tf g) (n : ∀ x ∈ tsupport g, x 0 ≠ 0) {w : Fin 4 → ℂ} (hw : Tb w) :
    inner ℂ (kM m w) (wM m g 0) = ∫ x, (g x : ℂ) * FM m (Bb w (cx x)) := by
  have w0 : w 0 ≠ 0 := fun k => by have := Tb_im hw; rw [k] at this; simp at this
  have cH : ContinuousOn (fun z : ℝ × (Fin 4 → ℝ) => FM m (Bb w (tpt (Complex.I * z.1) z.2))) (Set.Icc 0 1 ×ˢ tsupport g) := by
    refine (FM_holo km).continuousOn.comp (Bb_cont continuousOn_const tpt_cont.continuousOn fun z hz => ⟨tpt_ne (n _ hz.2), w0⟩) fun z hz => ?_
    rcases hz.1.1.eq_or_lt with k | k
    · rw [← k, Complex.ofReal_zero, mul_zero, tpt_zero]; exact Bb_cutr hw (n _ hz.2)
    · exact Bb_cut hw (tptI_tb k _)
  have l := (lim_int (H := fun ε x => FM m (Bb w (tpt (Complex.I * ε) x))) h.1.continuous h.2.isCompact (ae_of_all _ fun x hx => subset_tsupport _ hx) h.int cH).1
  simp only [Complex.ofReal_zero, mul_zero, tpt_zero] at l
  refine tendsto_nhds_unique ((wM_lim km h n _).congr' ?_) l
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact integral_congr_ae (ae_of_all _ fun x => by simp only; rw [kM_ip km hw (tptI_tb he x)])

end RealTime.DsM
