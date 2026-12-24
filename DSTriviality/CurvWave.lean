module

public import DSTriviality.CurvVol
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The smeared field on de Sitter and anti-de Sitter space

For every real test function `f` there is exactly one vector `wS N S f` whose inner product with the vector of a complex point `Z` is `∫ f(X) W(Z, X) dX`, the two-point function
integrated against `f` over the invariant volume (`wS_ip`).  If `f` lives where the Minkowski coordinates are defined, `wS f` is the vector of a test function on Minkowski space
(`wS_chart`); the general case follows with isometries and a partition of unity.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix ContDiff SchwartzMap Manifold

namespace DSTriviality.Mink

open FlatTriviality

variable {N : ℝ} {S : Space}

/-! ### Real points of Minkowski space -/

lemma half_split {w : Fin 4 → ℂ} (h : Tb w) (x : Fin 4 → ℝ) : Tb (fun i => w i / 2) ∧ Tb (fun i => (x i : ℂ) - conj (w i) / 2) ∧ (∀ i, (x i : ℂ) - conj (w i) / 2 - conj (w i / 2) = x i - conj (w i)) ∧
    ∀ p, conj (phc (fun i => w i / 2) p) * phc (fun i => (x i : ℂ) - conj (w i) / 2) p = conj (phc w p) * ph x p := by
  have e : ∀ z : ℂ, (z / 2).im = z.im / 2 := fun z => by simp
  refine ⟨?_, ?_, fun i => ?_, fun p => ?_⟩
  · unfold Tb spi at *
    have : sp (fun i => (w i / 2).im) = (1 / 2 : ℝ) • sp fun i => (w i).im := by rw [← sp_smul]; congr 1; funext i; simp [e]; ring
    rw [this, norm_smul, e, Real.norm_of_nonneg (by norm_num)]; linarith
  · unfold Tb spi at *
    have : sp (fun i => ((x i : ℂ) - conj (w i) / 2).im) = (1 / 2 : ℝ) • sp fun i => (w i).im := by rw [← sp_smul]; congr 1; funext i; simp [e]; ring
    rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have : ((x 0 : ℂ) - conj (w 0) / 2).im = (w 0).im / 2 := by simp [e]; ring
    rw [this]; linarith
  · rw [map_div₀, map_ofNat]; ring
  · rw [← phc_real]
    unfold phc
    rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [map_mul, map_sub, map_add, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring

lemma phr_int {w : Fin 4 → ℂ} (h : Tb w) (x : Fin 4 → ℝ) : Integrable (fun p => conj (phc w p) * ph x p) cone ∧ Qc (fun i => x i - conj (w i)) ≠ 0 ∧
    ∫ p, conj (phc w p) * ph x p ∂cone = 2 * Real.pi / -Qc (fun i => x i - conj (w i)) := by
  obtain ⟨a, b, c, d⟩ := half_split h x
  have k := phc_int a b
  have n := Qc_ne a b
  simp only [c] at k n
  simp only [d] at k
  exact ⟨k.1, n, by rw [eq_div_iff (neg_ne_zero.2 n), mul_comm]; exact k.2⟩

/-- The inner product of a plane wave with the vector of a Schwartz function. -/
lemma phc_wf {w : Fin 4 → ℂ} (h : Tb w) (g : 𝓢(R4, ℝ)) : ∫ p, conj (phc w p) * wf g p ∂cone = ∫ x, (cr g x : ℂ) * (2 * Real.pi / -Qc (fun i => x i - conj (w i))) := by
  have : SFinite cone := by unfold cone; infer_instance
  have I : Integrable (Function.uncurry fun p x => (cr g x : ℂ) * (conj (phc w p) * ph x p)) (cone.prod volume) := by
    have a : Integrable (fun p => ‖phc w p‖) cone := by
      refine (phr_int h 0).1.norm.congr (ae_of_all _ fun p => ?_)
      simp only [norm_mul, Complex.norm_conj, ph_norm, mul_one]
    refine (a.mul_prod (cr_int g).norm).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun z => le_of_eq ?_)
    · have c1 := cr_cont g
      have c2 := phc_c2 w
      have c3 : Continuous fun z : P × (Fin 4 → ℝ) => ph z.2 z.1 := by have := sp_cont; unfold ph; fun_prop
      unfold Function.uncurry
      exact (Complex.continuous_ofReal.comp (c1.comp continuous_snd)).mul ((Complex.continuous_conj.comp (c2.comp continuous_fst)).mul c3)
    · simp only [Function.uncurry, norm_mul, Complex.norm_conj, ph_norm, mul_one, Complex.norm_real]; ring
  have e : ∀ p, conj (phc w p) * wf g p = ∫ x, (cr g x : ℂ) * (conj (phc w p) * ph x p) := fun p => by
    unfold wf; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  simp only [e]
  rw [integral_integral_swap I]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_const_mul, (phr_int h x).2.2]

/-! ### The kernel at real points -/

/-- The two-point function between a complex and a real point. -/
noncomputable def wrr (N : ℝ) (S : Space) (Z : Fin 5 → ℂ) (X : Fin 5 → ℝ) : ℂ := wight S (formC S (cx X) (cj Z)) / N

lemma ker_alg (hN : 0 < N) {a b A b' : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hA : A ≠ 0) (k : a * b * A = 2 * (b' - S.sgn)) :
    (cn N * b⁻¹) * ((cn N * a⁻¹) * (2 * Real.pi / -A)) = wight S b' / N := by
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have c : (cn N : ℂ) * cn N * (8 * Real.pi ^ 3 * N) = 1 := by exact_mod_cast cn_sq hN
  have d : (S.sgn : ℂ) - b' ≠ 0 := fun h => by
    rw [(sub_eq_zero.1 h).symm, sub_self, mul_zero] at k
    exact mul_ne_zero (mul_ne_zero ha hb) hA k
  have e : A = -(2 * (S.sgn - b')) / (a * b) := by rw [eq_div_iff (mul_ne_zero ha hb)]; linear_combination k
  rw [e, wight]
  field_simp
  linear_combination c

lemma lc_rhc (S : Space) (x : Fin 4 → ℝ) : lc S (cx (rhc S x)) = ((rel S x)⁻¹ : ℝ) := by rw [← hc_cx, lc_hc, el_cx, Complex.ofReal_inv]

lemma rlc_rhc (S : Space) (x : Fin 4 → ℝ) : rlc S (rhc S x) = (rel S x)⁻¹ := by
  have := lc_rhc S x
  have e : lc S (cx (rhc S x)) = (rlc S (rhc S x) : ℂ) := by cases S <;> simp [lc, rlc, cx]
  rw [e] at this; exact_mod_cast this

lemma wrr_chart (hN : 0 < N) {Z : Fin 5 → ℂ} (hZ : Tube S Z) {x : Fin 4 → ℝ} (h : rel S x ≠ 0) :
    wrr N S Z (rhc S x) = (cn N * (conj (lc S Z))⁻¹) * ((cn N * rel S x) * (2 * Real.pi / -Qc (fun i => x i - conj (ch S Z i)))) := by
  have h' : el S (cx x) ≠ 0 := by rw [el_cx]; exact_mod_cast h
  have u' : lc S (cj Z) ≠ 0 := by rw [lc_cj]; exact (map_ne_zero _).2 (lc_ne hZ)
  have ux : lc S (cx (rhc S x)) ≠ 0 := by rw [← hc_cx, lc_hc]; exact inv_ne_zero h'
  have k := ch_ker S (Z := cx (rhc S x)) (V := cj Z) (by rw [← hc_cx]; exact hc_form h') (by rw [formC_cj, hZ.1, sgn_conj]) ux u'
  rw [ch_cj, ← hc_cx, ch_hc h', hc_cx, lc_cj] at k
  rw [lc_cj] at u'
  have := ker_alg (S := S) hN ux u' (A := Qc fun i => cx x i - cj (ch S Z) i) (phr_int (ch_tube hZ) x).2.1 k
  rw [wrr, ← this, lc_rhc, Complex.ofReal_inv, inv_inv]; rfl

/-! ### Test functions in the chart -/

/-- `f` is a test function supported where the coordinates are defined. -/
def InCh (S : Space) (f : (Fin 5 → ℝ) → ℝ) : Prop := f ∈ TestFn ∧ ∀ X ∈ tsupport f, rlc S X ≠ 0

/-- The test function on Minkowski space. -/
noncomputable def hch (S : Space) (f : (Fin 5 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := f (rhc S x) * ((|rel S x| ^ 4)⁻¹ * rel S x)

lemma rlc_le (S : Space) (X : Fin 5 → ℝ) : |rlc S X| ≤ 2 * ‖X‖ := by
  have a : ∀ i, |X i| ≤ ‖X‖ := fun i => by simpa using norm_le_pi_norm X i
  cases S <;> simp only [rlc]
  · linarith [abs_add_le (X 0) (X 4), a 0, a 4]
  · linarith [abs_add_le (X 3) (X 4), a 3, a 4]

lemma rlc_cont (S : Space) : Continuous (rlc S) := by
  cases S
  · exact (continuous_apply 0).add (continuous_apply 4)
  · exact (continuous_apply 3).add (continuous_apply 4)

/-- The coordinates in terms of the point. -/
lemma chart_le (S : Space) {x : Fin 4 → ℝ} (h : rel S x ≠ 0) : ‖x‖ ≤ (‖rhc S x‖ + 1) * |rel S x| := by
  have a : ∀ i, |rhc S x i| ≤ ‖rhc S x‖ := fun i => by simpa using norm_le_pi_norm (rhc S x) i
  have r0 : 0 < |rel S x| := abs_pos.2 h
  have n := norm_nonneg (rhc S x)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have one : |rel S x| ≤ (‖rhc S x‖ + 1) * |rel S x| := le_mul_of_one_le_left r0.le (by linarith)
  have two : ∀ j, |rhc S x j * rel S x| ≤ (‖rhc S x‖ + 1) * |rel S x| := fun j => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by linarith [a j]) r0.le
  cases S
  · have h0 : x 0 ≠ 0 := fun k => h (by simp [rel, k])
    fin_cases i
    · simpa [rel] using one
    · have := two 1; simpa [rhc, rel, h0, div_mul_cancel₀] using this
    · have := two 2; simpa [rhc, rel, h0, div_mul_cancel₀] using this
    · have := two 3; simpa [rhc, rel, h0, div_mul_cancel₀] using this
  · have h0 : x 3 ≠ 0 := h
    fin_cases i
    · have := two 0; simpa [rhc, rel, h0, div_mul_cancel₀] using this
    · have := two 1; simpa [rhc, rel, h0, div_mul_cancel₀] using this
    · have := two 2; simpa [rhc, rel, h0, div_mul_cancel₀] using this
    · simpa [rel] using one

lemma prj (i : Fin 4) : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => x i := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

lemma rhc_smooth {S : Space} {x : Fin 4 → ℝ} (h : rel S x ≠ 0) : ContDiffAt ℝ ∞ (rhc S) x := by
  have p : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun x : Fin 4 → ℝ => x i) x := fun i => (prj i).contDiffAt
  have k : ∀ c : ℝ, ContDiffAt ℝ ∞ (fun _ : Fin 4 → ℝ => c) x := fun c => contDiffAt_const
  refine contDiffAt_pi.2 fun i => ?_
  cases S
  · have h0 : x 0 ≠ 0 := fun k => h (by simp [rel, k])
    have a := (k (-1)).div (p 0) h0
    have b := (p 0).neg.add (((((p 1).pow 2).add ((p 2).pow 2)).add ((p 3).pow 2)).div (p 0) h0)
    fin_cases i
    · exact (a.sub b).div_const 2
    · exact (p 1).neg.div (p 0) h0
    · exact (p 2).neg.div (p 0) h0
    · exact (p 3).neg.div (p 0) h0
    · exact (a.add b).div_const 2
  · have h0 : x 3 ≠ 0 := h
    have a := (k 1).div (p 3) h0
    have b := (p 3).neg.add (((((p 0).pow 2).sub ((p 1).pow 2)).sub ((p 2).pow 2)).div (p 3) h0)
    fin_cases i
    · exact (p 0).div (p 3) h0
    · exact (p 1).div (p 3) h0
    · exact (p 2).div (p 3) h0
    · exact (a.add b).div_const 2
    · exact (a.sub b).div_const 2

lemma rel_smooth (S : Space) : ContDiff ℝ ∞ (rel S) := by
  cases S
  · exact (prj 0).neg
  · exact prj 3

lemma supp_bound {f : (Fin 5 → ℝ) → ℝ} (h : HasCompactSupport f) : ∃ R, 0 < R ∧ ∀ X, f X ≠ 0 → ‖X‖ ≤ R := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.exists_norm_le
  exact ⟨|R| + 1, by positivity, fun X hX => (hR X (subset_tsupport _ hX)).trans (by linarith [le_abs_self R])⟩

lemma hch_smooth {f : (Fin 5 → ℝ) → ℝ} (h : f ∈ TestFn) : ContDiff ℝ ∞ (hch S f) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases k : rel S x = 0
  · obtain ⟨R, R0, hR⟩ := supp_bound h.2
    have ev : ∀ᶠ y in 𝓝 x, |rel S y| < 1 / (2 * R) := by
      have := ((rel_cont S).abs.tendsto x)
      rw [k, abs_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ev] with y hy
    unfold hch
    by_cases q : rel S y = 0
    · rw [q, mul_zero, mul_zero]
    · by_contra z
      have a := (rlc_le S _).trans (mul_le_mul_of_nonneg_left (hR _ (left_ne_zero_of_mul z)) (by norm_num : (0 : ℝ) ≤ 2))
      rw [rlc_rhc, abs_inv] at a
      have q0 := abs_pos.2 q
      rw [lt_div_iff₀ (by positivity)] at hy
      rw [inv_le_iff_one_le_mul₀ q0] at a
      linarith
  · have r := (rel_smooth S).contDiffAt (x := x)
    have e : (fun y => (|rel S y| ^ 4)⁻¹ * rel S y) = fun y => (rel S y ^ 4)⁻¹ * rel S y := by
      funext y; rw [show |rel S y| ^ 4 = rel S y ^ 4 from (by decide : Even 4).pow_abs _]
    have g : ContDiffAt ℝ ∞ (fun y => (|rel S y| ^ 4)⁻¹ * rel S y) x := by
      rw [e]; exact ((r.pow 4).inv (pow_ne_zero 4 k)).mul r
    exact ((h.1.contDiffAt).comp x (rhc_smooth k)).mul g

lemma hch_supp {f : (Fin 5 → ℝ) → ℝ} (h : InCh S f) : ∃ B, ∀ x, hch S f x ≠ 0 → ‖x‖ ≤ B := by
  obtain ⟨R, R0, hR⟩ := supp_bound h.1.2
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ X ∈ tsupport f, r ≤ |rlc S X| := by
    rcases (tsupport f).eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, fun X hX => by rw [e] at hX; exact hX.elim⟩
    · obtain ⟨X0, h0, m⟩ := h.1.2.isCompact.exists_isMinOn e (rlc_cont S).abs.continuousOn
      exact ⟨_, abs_pos.2 (h.2 X0 h0), fun X hX => m hX⟩
  refine ⟨(R + 1) * r⁻¹, fun x hx => ?_⟩
  have q : rel S x ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hx)
  have fx := left_ne_zero_of_mul hx
  have a := hr _ (subset_tsupport _ fx)
  rw [rlc_rhc, abs_inv, le_inv_comm₀ r0 (abs_pos.2 q)] at a
  exact (chart_le S q).trans (mul_le_mul (by linarith [hR _ fx]) a (abs_nonneg _) (by positivity))

/-- The Schwartz function on Minkowski space. -/
lemma hch_schwartz {f : (Fin 5 → ℝ) → ℝ} (h : InCh S f) : ∃ g : 𝓢(R4, ℝ), HasCompactSupport g ∧ ∀ x, cr g x = hch S f x := by
  obtain ⟨B, hB⟩ := hch_supp h
  have cs : HasCompactSupport (hch S f) := HasCompactSupport.intro (isCompact_closedBall 0 B) fun x hx => by
    by_contra k; exact hx (mem_closedBall_zero_iff.2 (hB x k))
  let e : R4 ≃L[ℝ] (Fin 4 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ fun _ => ℝ
  have cs' : HasCompactSupport (hch S f ∘ e) := cs.comp_homeomorph e.toHomeomorph
  exact ⟨cs'.toSchwartzMap ((hch_smooth h.1).comp e.contDiff), cs', fun x => rfl⟩

lemma wrr_meas (Z) : Measurable (wrr N S Z) := by
  unfold wrr wight formC cx; fun_prop

/-- The integral over the volume in the chart. -/
lemma vol_int {F : (Fin 5 → ℝ) → ℂ} (hF : Measurable F) : ∫ X, F X ∂vol S = ∫ x, (((|rel S x| ^ 4)⁻¹ : ℝ) : ℂ) * F (rhc S x) := by
  have dm : Measurable fun x => ENNReal.ofReal ((|rel S x| ^ 4)⁻¹) := by have := (rel_cont S).measurable; fun_prop
  rw [vol_chart, integral_map (rhc_meas S).aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

/-- The vector of a test function in the chart. -/
theorem wS_chart (hN : 0 < N) {f : (Fin 5 → ℝ) → ℝ} (h : InCh S f) {g : 𝓢(R4, ℝ)} (hg : ∀ x, cr g x = hch S f x) {Z : Fin 5 → ℂ} (hZ : Tube S Z) :
    inner ℂ (kc N S Z) ((cn N : ℂ) • (wf_mem g).toLp (wf g)) = ∫ X, (f X : ℂ) * wrr N S Z X ∂vol S := by
  have m : Measurable fun X => (f X : ℂ) * wrr N S Z X := (Complex.measurable_ofReal.comp h.1.1.continuous.measurable).mul (wrr_meas Z)
  have t := ch_tube hZ
  have a : inner ℂ (kpt (ch S Z)) ((wf_mem g).toLp (wf g)) = ∫ p, conj (phc (ch S Z) p) * wf g p ∂cone := by
    rw [ip_eq]
    refine integral_congr_ae ?_
    filter_upwards [kpt_ae t, (wf_mem g).coeFn_toLp] with p h1 h2
    rw [h1, h2]
  rw [vol_int m, kc, inner_smul_left, inner_smul_right, a, phc_wf t, map_mul, Complex.conj_ofReal, map_inv₀, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [hg, hch]
  by_cases k : rel S x = 0
  · rw [k]; simp
  · rw [wrr_chart hN hZ k]; push_cast; ring

/-! ### All test functions -/

/-- `v` is the vector of `f`. -/
def IsV (N : ℝ) (S : Space) (f : (Fin 5 → ℝ) → ℝ) (v : OneP) : Prop := ∀ Z, Tube S Z → inner ℂ (kc N S Z) v = ∫ X, (f X : ℂ) * wrr N S Z X ∂vol S

lemma isV_unique (hN : 0 < N) {f} {v v' : OneP} (h : IsV N S f v) (h' : IsV N S f v') : v = v' :=
  sub_eq_zero.1 (kc_orth (S := S) hN fun Z hZ => by rw [inner_sub_right, h Z hZ, h' Z hZ, sub_self])

/-! ### Isometries that move a point into the chart -/

lemma isom_inv {Λ : Matrix (Fin 5) (Fin 5) ℝ} (h : Isom S Λ) : ∃ M, Isom S M ∧ Λ * M = 1 ∧ M * Λ = 1 := by
  set M := gm S * Λᵀ * gm S with hM
  have a : M * Λ = 1 := by rw [hM, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Λᵀ, h.1, gm_mul]
  have b : Λ * M = 1 := mul_eq_one_comm.1 a
  refine ⟨M, ⟨?_, ?_⟩, b, a⟩
  · calc Mᵀ * gm S * M = Mᵀ * (Λᵀ * gm S * Λ) * M := by rw [h.1]
      _ = (Λ * M)ᵀ * gm S * (Λ * M) := by rw [Matrix.transpose_mul Λ M]; simp only [Matrix.mul_assoc]
      _ = gm S := by rw [b]; simp
  · have e : ∀ i j, M i j = (![-1, 1, 1, 1, S.sgn] : Fin 5 → ℝ) i * Λ j i * (![-1, 1, 1, 1, S.sgn] : Fin 5 → ℝ) j := fun i j => by
      rw [hM, gm, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    cases S
    · have := h.2
      change 0 < M 0 0
      rw [e]; simpa using this
    · have : 0 < Λ 0 0 * Λ 4 4 - Λ 0 4 * Λ 4 0 := h.2
      change 0 < M 0 0 * M 4 4 - M 0 4 * M 4 0
      simp only [e, Space.sgn, Matrix.cons_val]; linarith

/-- Every point can be moved into the chart. -/
lemma exists_chart {X : Fin 5 → ℝ} (h : Pt S X) : ∃ Λ, Isom S Λ ∧ rlc S (Λ *ᵥ X) ≠ 0 := by
  by_contra c
  push Not at c
  cases S
  · have a0 := c 1 isom_one
    have a1 := c !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, -1] ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn], by simp⟩
    have a2 := c !![1, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 1, 0, 0, 0] ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn], by simp⟩
    have a3 := c !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0; 0, 0, 1, 0, 0] ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn], by simp⟩
    have a4 := c !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0] ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn], by simp⟩
    simp [rlc, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at a0 a1 a2 a3 a4
    have z0 : X 0 = 0 := by linarith
    simp only [z0, zero_add] at a0 a2 a3 a4
    unfold Pt form at h
    rw [z0, a0, a2, a3, a4] at h
    simp [Space.sgn] at h
  · have a0 := c 1 isom_one
    have a1 := c !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, 1] ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn], by simp⟩
    have a2 := c !![0, 0, 0, 0, -1; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 1, 0, 0, 0, 0] ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn], by simp⟩
    simp [rlc, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at a0 a1 a2
    have z4 : X 4 = 0 := by linarith
    have z3 : X 3 = 0 := by linarith
    have z0 : X 0 = 0 := by linarith
    unfold Pt form at h
    rw [z0, z3, z4] at h
    simp only [Space.sgn] at h
    nlinarith [sq_nonneg (X 1), sq_nonneg (X 2)]

lemma mv_cx (Λ : Matrix (Fin 5) (Fin 5) ℝ) (X) : mv Λ (cx X) = cx (Λ *ᵥ X) := by
  funext i; simp [cx, mv, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

lemma isom_pt {Λ : Matrix (Fin 5) (Fin 5) ℝ} (h : Isom S Λ) {X} (hX : Pt S X) : Pt S (Λ *ᵥ X) := by unfold Pt; rw [iso_form h]; exact hX

/-- The kernel is not singular for complex `Z` and real `X`. -/
lemma wrr_ne {Z : Fin 5 → ℂ} (hZ : Tube S Z) {X : Fin 5 → ℝ} (hX : Pt S X) : (S.sgn : ℂ) - formC S (cx X) (cj Z) ≠ 0 := by
  have main : ∀ {Z : Fin 5 → ℂ}, Tube S Z → ∀ {X : Fin 5 → ℝ}, Pt S X → rlc S X ≠ 0 → (S.sgn : ℂ) - formC S (cx X) (cj Z) ≠ 0 := fun {Z} hZ {X} hX hu h => by
    have e : lc S (cx X) = (rlc S X : ℂ) := by cases S <;> simp [lc, rlc, cx]
    have ux : lc S (cx X) ≠ 0 := by rw [e]; exact_mod_cast hu
    have u' : lc S (cj Z) ≠ 0 := by rw [lc_cj]; exact (map_ne_zero _).2 (lc_ne hZ)
    have k := ch_ker S (Z := cx X) (V := cj Z) (by rw [formC_cx, hX]) (by rw [formC_cj, hZ.1, sgn_conj]) ux u'
    have r : ch S (cx X) = fun i => (((ch S (cx X) i).re : ℝ) : ℂ) := by
      funext i
      have a : cj (cx X) = cx X := by funext j; simp [cj, cx]
      have b := congrFun (ch_cj S (cx X)) i
      rw [a] at b
      exact (Complex.conj_eq_iff_re.1 b.symm).symm
    rw [ch_cj, (sub_eq_zero.1 h).symm, sub_self, mul_zero, r] at k
    exact mul_ne_zero (mul_ne_zero ux u') (phr_int (ch_tube hZ) fun i => (ch S (cx X) i).re).2.1 k
  obtain ⟨Λ, l, hu⟩ := exists_chart hX
  have := main (iso_tube l hZ) (isom_pt l hX) hu
  rwa [← mv_cx, mv_cj, iso_formC l] at this

/-- `f` times the kernel is integrable. -/
lemma wrr_int {f : (Fin 5 → ℝ) → ℝ} (h : f ∈ TestFn) {Z : Fin 5 → ℂ} (hZ : Tube S Z) : Integrable (fun X => (f X : ℂ) * wrr N S Z X) (vol S) := by
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set K : Set (Fin 5 → ℝ) := tsupport f ∩ {X | Pt S X} with hK
  have Kc : IsCompact K := h.2.isCompact.inter_right (isClosed_eq (form_cont S) continuous_const)
  have fc : Continuous fun X => formC S (cx X) (cj Z) := by unfold formC cx cj; fun_prop
  have c : ContinuousOn (fun X => (f X : ℂ) * wrr N S Z X) K := by
    refine (Complex.continuous_ofReal.comp h.1.continuous).continuousOn.mul ?_
    unfold wrr wight
    refine (ContinuousOn.div₀ continuousOn_const (continuous_const.mul (continuous_const.sub fc)).continuousOn fun X hX => ?_).div_const _
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 pi0)) (wrr_ne hZ hX.2)
  have fin : vol S K ≠ ⊤ := (vol_fin S Kc).ne
  have m : Measurable fun X => (f X : ℂ) * wrr N S Z X := (Complex.measurable_ofReal.comp h.1.continuous.measurable).mul (wrr_meas Z)
  have i : IntegrableOn (fun X => (f X : ℂ) * wrr N S Z X) K (vol S) := by
    obtain ⟨C, hC⟩ := Kc.exists_bound_of_continuousOn c
    exact Measure.integrableOn_of_bounded fin m.aestronglyMeasurable (M := C) ((ae_restrict_iff' Kc.measurableSet).2 (ae_of_all _ fun X hX => hC X hX))
  refine i.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [vol_pt S] with X hX n
  have : f X = 0 := by
    by_contra k; exact n ⟨subset_tsupport _ k, hX⟩
  rw [this, Complex.ofReal_zero, zero_mul]

end DSTriviality.Mink
