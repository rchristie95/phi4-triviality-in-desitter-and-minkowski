import RealTime.DsMVec
import DSTriviality.CurvEuclid

/-!
# The two-point function

`kM_ip`: for points `v`, `w` of the forward tube the inner product of the mode functions is `FM m (Bb v w)`, with `FM m b = (16√2π²)⁻¹ ∫ c(t) (cosh t - b)^{-3/2} dt` and
`Bb v w = 1 + (w - v̄)²/(2 w₀ v̄₀)`, which is the product `Z·V̄` of the corresponding points of de Sitter space.
-/

open MeasureTheory Filter Topology DSTriviality.Mink
open scoped RealInnerProductSpace ComplexConjugate

namespace RealTime.DsM

variable {m : ℝ}

/-- The normalisation: `1/(16√2π²)`. -/
noncomputable def C3 : ℝ := (16 * √2 * Real.pi ^ 2)⁻¹

lemma C3_pos : 0 < C3 := by have := Real.pi_pos; unfold C3; positivity

/-- **The two-point function of the field of mass `√m`** as a function of `b = X·Y`. -/
noncomputable def FM (m : ℝ) (b : ℂ) : ℂ := C3 * Ia m (3 / 2) b

/-- The product of two points of de Sitter space in the coordinates of Minkowski space. -/
noncomputable def Bb (v w : Fin 4 → ℂ) : ℂ := 1 + Qc (fun i => w i - conj (v i)) / (2 * w 0 * conj (v 0))

lemma FM_holo (h : kap m < 3 / 2) : DifferentiableOn ℂ (FM m) Cut := (Ia_holo h).const_mul _

lemma FM_conj (m : ℝ) {b : ℂ} (hb : b ∈ Cut) : conj (FM m b) = FM m (conj b) := by
  unfold FM Ia
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  have a := Cut_cosh hb t
  have e := Complex.conj_cpow ((Real.cosh t : ℂ) - b) ((-(3 / 2) : ℝ) : ℂ) (Complex.slitPlane_arg_ne_pi a)
  rw [map_sub, Complex.conj_ofReal, Complex.conj_ofReal] at e
  exact e.symm

/-- The algebraic core: `(Im A)(Im B) > |Im u|²` and `A B = u²` are incompatible. -/
lemma no_null {A B : ℂ} {r i c : ℝ} (hA : 0 < A.im) (hB : 0 < B.im) (hi : i < A.im * B.im) (i0 : 0 ≤ i) (r0 : 0 ≤ r) (hc : c ^ 2 ≤ r * i) (h1 : (A * B).re = r - i) (h2 : (A * B).im = 2 * c) : False := by
  simp only [Complex.mul_re, Complex.mul_im] at h1 h2
  set D := A.im * B.im with hD
  have e1 : A.re * B.re = D - i + r := by linarith
  have pq : (A.re * B.im) * (A.im * B.re) = (D - i + r) * D := by rw [← e1, hD]; ring
  have am : (A.re * B.im) * (A.im * B.re) ≤ c ^ 2 := by
    have : c = (A.re * B.im + A.im * B.re) / 2 := by linarith
    rw [this]; nlinarith [sq_nonneg (A.re * B.im - A.im * B.re)]
  rw [pq] at am
  have : 0 < (D - i) * (D + r) := mul_pos (sub_pos.2 hi) (by linarith)
  nlinarith

lemma Bb_cut {v w : Fin 4 → ℂ} (hv : Tb v) (hw : Tb w) : Bb v w ∈ Cut := by
  refine Cut_iff.2 fun ⟨h1, h2⟩ => ?_
  have v0 := Tb_im hv
  have w0 := Tb_im hw
  have nv : conj (v 0) ≠ 0 := (map_ne_zero _).2 fun k => by rw [k] at v0; simp at v0
  have nw : w 0 ≠ 0 := fun k => by rw [k] at w0; simp at w0
  set b := (Bb v w).re with hb
  have e : Bb v w = b := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1)
  set s := Real.arcosh b with hs
  have cs : Real.cosh s = b := Real.cosh_arcosh h2
  have q : Qc (fun i => w i - conj (v i)) = 2 * (b - 1) * (w 0 * conj (v 0)) := by
    have : Bb v w - 1 = Qc (fun i => w i - conj (v i)) / (2 * w 0 * conj (v 0)) := by unfold Bb; ring
    rw [e, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero nw) nv)] at this
    rw [← this]; ring
  set A := w 0 - Real.exp s * conj (v 0) with hA
  set B := w 0 - Real.exp (-s) * conj (v 0) with hB
  have ee : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have es : Real.exp s + Real.exp (-s) = 2 * b := by rw [← cs, Real.cosh_eq]; ring
  have AB : A * B = (w 1 - conj (v 1)) ^ 2 + (w 2 - conj (v 2)) ^ 2 + (w 3 - conj (v 3)) ^ 2 := by
    have ee' : (Real.exp s : ℂ) * Real.exp (-s) = 1 := by exact_mod_cast ee
    have es' : (Real.exp s : ℂ) + Real.exp (-s) = 2 * b := by exact_mod_cast es
    unfold Qc at q
    rw [hA, hB]
    linear_combination q + conj (v 0) ^ 2 * ee' - w 0 * conj (v 0) * es'
  have iA : A.im = (w 0).im + Real.exp s * (v 0).im := by
    rw [hA, Complex.sub_im, Complex.im_ofReal_mul, Complex.conj_im]; ring
  have iB : B.im = (w 0).im + Real.exp (-s) * (v 0).im := by
    rw [hB, Complex.sub_im, Complex.im_ofReal_mul, Complex.conj_im]; ring
  have pA := Real.exp_pos s
  have pB := Real.exp_pos (-s)
  set U : P := spi w + spi v with hU
  set R : P := spr w - spr v with hR
  have nU : ‖U‖ ^ 2 = ((w 1).im + (v 1).im) ^ 2 + ((w 2).im + (v 2).im) ^ 2 + ((w 3).im + (v 3).im) ^ 2 := by
    rw [hU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [spi, sp]
  have nR : ‖R‖ ^ 2 = ((w 1).re - (v 1).re) ^ 2 + ((w 2).re - (v 2).re) ^ 2 + ((w 3).re - (v 3).re) ^ 2 := by
    rw [hR, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [spr, sp]
  have nRU : ⟪R, U⟫ = ((w 1).re - (v 1).re) * ((w 1).im + (v 1).im) + ((w 2).re - (v 2).re) * ((w 2).im + (v 2).im) + ((w 3).re - (v 3).re) * ((w 3).im + (v 3).im) := by
    rw [hU, hR, PiLp.inner_apply, Fin.sum_univ_three]; simp [spr, spi, sp]; ring
  have lU : ‖U‖ ^ 2 < A.im * B.im := by
    have h3 : ‖U‖ < (w 0).im + (v 0).im := (norm_add_le _ _).trans_lt (add_lt_add hw hv)
    have h4 : A.im * B.im = (w 0).im ^ 2 + (v 0).im ^ 2 + 2 * b * ((w 0).im * (v 0).im) := by
      rw [iA, iB]; linear_combination (v 0).im ^ 2 * ee + (w 0).im * (v 0).im * es
    have h5 : ‖U‖ ^ 2 < ((w 0).im + (v 0).im) ^ 2 := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
    rw [h4]; nlinarith [mul_pos w0 v0]
  refine no_null (A := A) (B := B) (r := ‖R‖ ^ 2) (i := ‖U‖ ^ 2) (c := ⟪R, U⟫) (by rw [iA]; positivity) (by rw [iB]; positivity) lU (by positivity) (by positivity) ?_ ?_ ?_
  · have := abs_real_inner_le_norm R U
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  · rw [AB, nU, nR]; simp [pow_two]; ring
  · rw [AB, nRU]; simp [pow_two]; ring

lemma Bb_conj (v w : Fin 4 → ℂ) : conj (Bb v w) = Bb w v := by
  unfold Bb Qc
  simp only [map_add, map_one, map_div₀, map_mul, map_sub, map_pow, Complex.conj_conj, map_ofNat]
  congr 1
  rw [show 2 * conj (w 0) * v 0 = 2 * v 0 * conj (w 0) by ring]
  congr 1; ring

/-- The Euclidean points. -/
noncomputable def eu (α : ℝ) (x : P) : Fin 4 → ℂ := ![Complex.I * α, x 0, x 1, x 2]

lemma eu_spi (z : ℂ) (x : P) : spi ![z, x 0, x 1, x 2] = 0 := by ext i; fin_cases i <;> simp [spi, sp]

lemma eu_tb {α : ℝ} (h : 0 < α) (x : P) : Tb (eu α x) := by unfold Tb eu; rw [eu_spi]; simpa using h

lemma amp_eu {α : ℝ} (h : 0 < α) : amp (Complex.I * α) = ((α ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  unfold amp
  rw [show -Complex.I * (Complex.I * α) = (α : ℂ) by rw [← mul_assoc]; simp, Complex.ofReal_cpow h.le]

lemma Ph_eu {α : ℝ} (h : 0 < α) (x p : P) : Ph m (eu α x) p = (((4 * Real.pi ^ 2)⁻¹ * α ^ (3 / 2 : ℝ) * √‖p‖ * ∫ t, cM m t * Real.exp (-(α * (‖p‖ * Real.cosh t))) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ⟪x, p⟫)) := by
  unfold Ph ig
  rw [show eu α x 0 = Complex.I * α from rfl, amp_eu h, Complex.ofReal_mul _ (∫ _, _), ← integral_complex_ofReal, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [mo, eu, Matrix.cons_val]
  have e : Complex.I * (Complex.I * α * (‖p‖ * Real.cosh t : ℝ) - ((x 0 : ℂ) * p 0 + x 1 * p 1 + x 2 * p 2)) = ((-(α * (‖p‖ * Real.cosh t)) : ℝ) : ℂ) + -(Complex.I * ⟪x, p⟫) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]
    push_cast; linear_combination (α * (‖p‖ * Complex.cosh t) : ℂ) * Complex.I_mul_I
  rw [e, Complex.exp_add, ← Complex.ofReal_exp]; push_cast; ring

/-- The inner products at Euclidean points. -/
lemma kM_eu (h : kap m < 3 / 2) {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (x y : P) : inner ℂ (kM m (eu β y)) (kM m (eu α x)) = FM m (Bb (eu β y) (eu α x)) := by
  have pi0 := Real.pi_pos
  set Xs := ‖y - x‖ with hX
  set b : ℝ := -(α ^ 2 + β ^ 2 + Xs ^ 2) / (2 * α * β) with hb'
  have b1 : b < 1 := by rw [hb', div_lt_one (by positivity)]; nlinarith [sq_nonneg (α + β), sq_nonneg Xs, mul_pos ha hb]
  have eB : Bb (eu β y) (eu α x) = b := by
    have n : Xs ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
      rw [hX, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp; ring
    have a0 : (α : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have b0 : (β : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have I0 := Complex.I_ne_zero
    rw [hb', n]
    simp only [Bb, Qc, eu, Matrix.cons_val, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    rw [show (2 : ℂ) * (Complex.I * α) * (-Complex.I * β) = 2 * α * β by linear_combination (-2 * α * β : ℂ) * Complex.I_mul_I]
    field_simp
    linear_combination (α + β : ℂ) ^ 2 * Complex.I_sq
  rw [eB, FM, Ia_real m _ b1, ip_eq]
  have st : ∫ p, conj (kM m (eu β y) p) * kM m (eu α x) p ∂cone = (((4 * Real.pi ^ 2)⁻¹ ^ 2 * (α ^ (3 / 2 : ℝ) * β ^ (3 / 2 : ℝ)) : ℝ) : ℂ) *
      ∫ p : P, (‖p‖ : ℂ) * (((∫ s, cM m s * Real.exp (-(β * (‖p‖ * Real.cosh s))) : ℝ) : ℂ) * ((∫ t, cM m t * Real.exp (-(α * (‖p‖ * Real.cosh t))) : ℝ) : ℂ)) * Complex.exp (Complex.I * ⟪y - x, p⟫) ∂cone := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [kM_ae h (eu_tb hb y), kM_ae h (eu_tb ha x)] with p h1 h2
    rw [h1, h2, Ph_eu ha, Ph_eu hb, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have e : Complex.exp (Complex.I * ⟪y - x, p⟫) = Complex.exp (conj (-(Complex.I * ⟪y, p⟫))) * Complex.exp (-(Complex.I * ⟪x, p⟫)) := by
      rw [← Complex.exp_add, inner_sub_left]; congr 1; simp; ring
    have sq : (√‖p‖ : ℂ) * √‖p‖ = ‖p‖ := by exact_mod_cast Real.mul_self_sqrt (norm_nonneg p)
    rw [e, ← sq]; push_cast; ring
  rw [st, mink_int h ha hb, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have q : ∀ u, (α ^ 2 + β ^ 2 + Xs ^ 2 + 2 * α * β * Real.cosh u) ^ (-(3 / 2) : ℝ) = ((2 * √2)⁻¹ * (α ^ (3 / 2 : ℝ) * β ^ (3 / 2 : ℝ))⁻¹) * (Real.cosh u - b) ^ (-(3 / 2) : ℝ) := fun u => by
    have c1 := Real.one_le_cosh u
    have e : α ^ 2 + β ^ 2 + Xs ^ 2 + 2 * α * β * Real.cosh u = 2 * (α * β) * (Real.cosh u - b) := by rw [hb']; field_simp; ring
    have t : (2 : ℝ) ^ (-(3 / 2) : ℝ) = (2 * √2)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
    rw [e, Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by norm_num) (by positivity), t, Real.rpow_neg (by positivity : 0 ≤ α * β), Real.mul_rpow ha.le hb.le]
  have aa : 0 < α ^ (3 / 2 : ℝ) := by positivity
  have bb : 0 < β ^ (3 / 2 : ℝ) := by positivity
  have i : ∫ u, cM m u * (α ^ 2 + β ^ 2 + Xs ^ 2 + 2 * α * β * Real.cosh u) ^ (-(3 / 2) : ℝ) = ((2 * √2)⁻¹ * (α ^ (3 / 2 : ℝ) * β ^ (3 / 2 : ℝ))⁻¹) * ∫ u, cM m u * (Real.cosh u - b) ^ (-(3 / 2) : ℝ) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [q]; ring
  have s2 : 0 < √2 := by positivity
  rw [i, C3]; field_simp; ring

/-- From Euclidean points to the whole tube, in the second argument. -/
lemma kM_cont2 (h : kap m < 3 / 2) {v : Fin 4 → ℂ} (hv : Tb v) (H : ∀ α > 0, ∀ x, inner ℂ (kM m v) (kM m (eu α x)) = FM m (Bb v (eu α x))) {w : Fin 4 → ℂ} (hw : Tb w) :
    inner ℂ (kM m v) (kM m w) = FM m (Bb v w) := by
  have v0 : conj (v 0) ≠ 0 := (map_ne_zero _).2 fun k => by have := Tb_im hv; rw [k] at this; simp at this
  have gen : ∀ {Ω : Set ℂ} (_ : IsOpen Ω) {W : ℂ → Fin 4 → ℂ} (_ : ∀ z ∈ Ω, Tb (W z)) (_ : ∀ i, DifferentiableOn ℂ (fun z => W z i) Ω),
      DifferentiableOn ℂ (fun z => inner ℂ (kM m v) (kM m (W z)) - FM m (Bb v (W z))) Ω := fun {Ω} o {W} t d => by
    refine (kM_holo h _ o t d).sub ((FM_holo h).comp ?_ fun z hz => Bb_cut hv (t z hz))
    have e : ∀ i, DifferentiableOn ℂ (fun z => (W z i - conj (v i)) ^ 2) Ω := fun i => ((d i).sub_const _).pow 2
    have q : DifferentiableOn ℂ (fun z => Qc fun i => W z i - conj (v i)) Ω := by unfold Qc; exact (((e 0).sub (e 1)).sub (e 2)).sub (e 3)
    unfold Bb
    refine (q.div (((d 0).const_mul 2).mul_const _) fun z hz => ?_).const_add _
    refine mul_ne_zero (mul_ne_zero two_ne_zero fun k => ?_) v0
    have := Tb_im (t z hz); rw [k] at this; simp at this
  -- the time component
  have s1 : ∀ (x : P) (z : ℂ), 0 < z.im → inner ℂ (kM m v) (kM m ![z, x 0, x 1, x 2]) = FM m (Bb v ![z, x 0, x 1, x 2]) := fun x z hz => by
    have t : ∀ z ∈ {z : ℂ | 0 < z.im}, Tb ![z, (x 0 : ℂ), x 1, x 2] := fun z hz => by unfold Tb; rw [eu_spi]; simpa using hz
    have g := gen (isOpen_lt continuous_const Complex.continuous_im) t fun i => by fin_cases i <;> simp <;> fun_prop
    refine sub_eq_zero.1 (ident (isOpen_lt continuous_const Complex.continuous_im) (convex_halfSpace_im_gt 0) g (z0 := Complex.I) (e := Complex.I) (by simp) Complex.I_ne_zero ?_ z hz)
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    have hs : 0 < 1 + s := by have : -1 < s := hs; linarith
    have := H (1 + s) hs x
    rw [show eu (1 + s) x = ![Complex.I + s * Complex.I, (x 0 : ℂ), x 1, x 2] by unfold eu; congr 1; push_cast; ring] at this
    exact sub_eq_zero.2 this
  -- the space components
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
  · rw [wW] at this; exact sub_eq_zero.1 this
  · refine sub_eq_zero.2 ?_
    have := s1 (sp fun i => (w i).re + s * (w i).im) (w 0) a0
    have e : (![w 0, ((sp fun i => (w i).re + s * (w i).im) 0 : ℝ), ((sp fun i => (w i).re + s * (w i).im) 1 : ℝ), ((sp fun i => (w i).re + s * (w i).im) 2 : ℝ)] : Fin 4 → ℂ) = W (0 + s * 1) := by
      funext i; fin_cases i <;> simp [hW, sp]
    rw [e] at this; exact this

/-- **The two-point function of the mode functions.** -/
theorem kM_ip (h : kap m < 3 / 2) {v w : Fin 4 → ℂ} (hv : Tb v) (hw : Tb w) : inner ℂ (kM m v) (kM m w) = FM m (Bb v w) := by
  refine kM_cont2 h hv (fun α ha x => ?_) hw
  have s := kM_cont2 h (eu_tb ha x) (fun β hb y => kM_eu h hb ha y x) hv
  rw [← inner_conj_symm, s, FM_conj m (Bb_cut (eu_tb ha x) hv), Bb_conj]

end RealTime.DsM
