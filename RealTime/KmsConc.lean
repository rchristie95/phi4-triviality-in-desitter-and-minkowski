import RealTime.KmsDSF
import RealTime.KmsMinkF
import RealTime.KmsDet
import RealTime.KmsGround
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Mixing, vectors of test functions that do not vanish, and the singular matrix elements

What `KmsMix.lean`, `KmsUniq.lean` and `KmsGround.lean` need, for the boosts in de Sitter space and in Minkowski space.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap Matrix ContDiff

namespace RealTime.Kms

open DSTriviality.Mink
open FlatTriviality hiding cone

lemma exp_decay {A : ℂ} (hA : A ≠ 0) (B C : ℂ) : Tendsto (fun s : ℝ => (A * Real.exp s + B * Real.exp (-s) + C)⁻¹) atTop (𝓝 0) := by
  have t1 : Tendsto (fun s : ℝ => (Real.exp (-s) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
    rw [ofReal_zero] at this; exact this
  have t2 : Tendsto (fun s : ℝ => A + B * ((Real.exp (-s) : ℂ) * Real.exp (-s)) + C * Real.exp (-s)) atTop (𝓝 (A + B * (0 * 0) + C * 0)) :=
    (tendsto_const_nhds.add ((t1.mul t1).const_mul B)).add (t1.const_mul C)
  have t3 := t1.mul (t2.inv₀ (by simpa using hA))
  rw [zero_mul] at t3
  refine t3.congr fun s => ?_
  have e : (Real.exp s : ℂ) * Real.exp (-s) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
  have n : (Real.exp (-s) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have n' : (Real.exp s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have : A + B * ((Real.exp (-s) : ℂ) * Real.exp (-s)) + C * Real.exp (-s) = Real.exp (-s) * (A * Real.exp s + B * Real.exp (-s) + C) := by linear_combination (-A) * e
  rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ n, one_mul]

/-! ### De Sitter space -/

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : sphereE.T → K}

lemma tube_lc {Z : Fin 5 → ℂ} (h : Tube .dS Z) : Z 4 + Z 0 ≠ 0 ∧ Z 4 - Z 0 ≠ 0 := by
  have a := h.2.1
  have b : 0 < (Z 0).im := h.2.2
  simp only [form, Space.sgn, one_mul] at a
  have c : (Z 4).im ^ 2 < (Z 0).im ^ 2 := by nlinarith [sq_nonneg (Z 1).im, sq_nonneg (Z 2).im, sq_nonneg (Z 3).im]
  have d := abs_lt.1 (abs_lt_of_sq_lt_sq c b.le)
  constructor <;> intro h <;> have := congrArg Complex.im h <;> simp at this <;> linarith [d.1, d.2]

lemma boost_mix (P : Particle .dS wDS 0 sphereE k w U q) : Mixing fun s => U (boost s) := by
  have g := particle_grp P isom_one
  have tb : ∀ s, time 1 s = boost s := fun s => by unfold time; rw [inv_one, Matrix.one_mul, Matrix.mul_one]
  simp only [tb] at g
  refine mixing_of g P.k_dense ?_
  rintro _ ⟨V, hV, rfl⟩ _ ⟨Z, hZ, rfl⟩
  have pi1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have nA : -((Z 4 + Z 0) * conj (V 4 - V 0) / 2) ≠ 0 := neg_ne_zero.2 (div_ne_zero (mul_ne_zero (tube_lc hZ).1 ((map_ne_zero _).2 (tube_lc hV).2)) two_ne_zero)
  have t := (exp_decay nA (-((Z 4 - Z 0) * conj (V 4 + V 0) / 2)) (1 - (Z 1 * conj (V 1) + Z 2 * conj (V 2) + Z 3 * conj (V 3)))).const_mul (1 / (8 * Real.pi ^ 2) / (sphN : ℂ))
  rw [mul_zero] at t
  refine t.congr fun s => ?_
  rw [(P.U_k _ Z (boost_isom s) hZ).2, P.k_inner _ _ hV (P.U_k _ Z (boost_isom s) hZ).1]
  have e1 := Complex.cosh_add_sinh s
  have e2 := Complex.cosh_sub_sinh s
  have f : -((Z 4 + Z 0) * conj (V 4 - V 0) / 2) * Real.exp s + -((Z 4 - Z 0) * conj (V 4 + V 0) / 2) * Real.exp (-s) + (1 - (Z 1 * conj (V 1) + Z 2 * conj (V 2) + Z 3 * conj (V 3))) =
      1 - formC .dS (mv (boost s) Z) (bar V) := by
    rw [map_sub, map_add]
    simp [formC, mv, boost, bar, Space.sgn, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    linear_combination ((Z 4 + Z 0) * (conj (V 4) - conj (V 0)) / 2) * e1 + ((Z 4 - Z 0) * (conj (V 4) + conj (V 0)) / 2) * e2
  rw [f]
  unfold wDS
  change _ = _ / (sphN : ℂ)
  simp only [mul_inv, div_eq_mul_inv]; ring

/-- Conjugation by the isometry of the observer. -/
lemma time_split (P : Particle .dS wDS 0 sphereE k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (φ ψ : K) (s : ℝ) :
    inner ℂ φ (U (time Λ s) ψ) = inner ℂ (U Λ⁻¹ φ) (U (boost s) (U Λ⁻¹ ψ)) := by
  obtain ⟨m, a, b⟩ := inv_isom l
  have h1 := (P.U_mul _ _ m (time_isom l s)).2
  have h2 := (P.U_mul _ _ (boost_isom s) m).2
  have e : Λ⁻¹ * time Λ s = boost s * Λ⁻¹ := by unfold time; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, b, Matrix.one_mul]
  rw [e, ← h2] at h1
  rw [← P.U_unitary _ m]
  exact congrArg (fun A : K →L[ℂ] K => inner ℂ (U Λ⁻¹ φ) (A ψ)) h1

/-- **Mixing** for every observer. -/
theorem time_mix (P : Particle .dS wDS 0 sphereE k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : Mixing fun s => U (time Λ s) := fun φ ψ => by
  simp only [time_split P l]
  exact boost_mix P _ _

/-- The matrix element with a singularity at `iπ`. -/
theorem time_sech (P : Particle .dS wDS 0 sphereE k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) :
    ∃ φ : K, ∃ a : ℝ, 0 < a ∧ ∀ s : ℝ, inner ℂ φ (U (time Λ s) φ) = sech a s := by
  have pi0 := Real.pi_pos
  have pi1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast pi0.ne'
  have N0 : 0 < sphN := NS_pos
  have t := fun s : ℝ => path_tube l s (half_pos pi0) (by linarith : Real.pi / 2 < Real.pi)
  have t0 := t 0
  rw [ofReal_zero, zero_add] at t0
  refine ⟨k (path Λ (I * (Real.pi / 2 : ℝ))), 1 / (16 * Real.pi ^ 2 * sphN), by positivity, fun s => ?_⟩
  rw [(P.U_k _ _ (time_isom l s) t0).2, path_shift l, P.k_inner _ _ t0 (by rw [add_comm]; exact t s), path_bar, path_form l, wDS_geo]
  have e : I * ((Real.pi / 2 : ℝ) : ℂ) + s - conj (I * ((Real.pi / 2 : ℝ) : ℂ)) = s + Real.pi * I := by rw [map_mul, conj_I, conj_ofReal]; push_cast; ring
  have e' : Complex.sinh ((s + Real.pi * I) / 2) = Complex.cosh (s / 2) * I := by
    rw [show ((s : ℂ) + Real.pi * I) / 2 = s / 2 + (Real.pi / 2 : ℂ) * I by ring, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
  rw [e, wGeo, e', mul_pow, I_sq, sech]
  push_cast
  rw [mul_neg_one, mul_neg, neg_div_neg_eq, div_div, div_div]; congr 1; ring

/-! ### Vectors of test functions -/

/-- The wave function of a positive test function does not vanish. -/
lemma wf_ne {h : 𝓢(R4, ℝ)} (pos : ∀ x, 0 ≤ cr h x) {x₀ : Fin 4 → ℝ} (h0 : 0 < cr h x₀) : ¬∀ᵐ p ∂cone, wf h p = 0 := fun k => by
  have ac : (volume : Measure P) ≪ cone := by
    refine withDensity_absolutelyContinuous' (by fun_prop) ?_
    have : ∀ᵐ p : P, p ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [this] with p hp
    have : 0 < ‖p‖ := norm_pos_iff.2 hp
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have z : wf h = fun _ => 0 := Continuous.ae_eq_iff_eq (volume : Measure P) (wf_cont h) continuous_const |>.1 (ac.ae_le k)
  have z0 := congrFun z 0
  have e : wf h 0 = ((∫ x, cr h x : ℝ) : ℂ) := by
    unfold wf
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [ph_dt]
    have : q0 0 = 0 := by funext i; fin_cases i <;> simp [q0]
    rw [this]; simp [dt]
  rw [e] at z0
  have c : Continuous (cr h) := (co h).continuous
  have i : Integrable (cr h) := (co h).integrable
  have : 0 < ∫ x, cr h x := (integral_pos_iff_support_of_nonneg pos i).2 (c.isOpen_support.measure_pos _ ⟨x₀, h0.ne'⟩)
  exact this.ne' (by exact_mod_cast z0)

/-- In every static patch there is a test function whose vector does not vanish. -/
theorem patch_ne [CompleteSpace K] (P : Particle .dS wDS 0 sphereE k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : ∃ f ∈ patch Λ, w f ≠ 0 := by
  have hN := NS_pos
  let χ : ContDiffBump (![0, 0, 0, 0, 1] : Fin 5 → ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let f : TestFn := ⟨χ, χ.contDiff, χ.hasCompactSupport⟩
  have sp : ∀ X ∈ tsupport f.1, |X 0| < X 4 := fun X hX => by
    have hX : X ∈ Metric.closedBall (![0, 0, 0, 0, 1] : Fin 5 → ℝ) (1 / 4) := by rw [← χ.tsupport_eq]; exact hX
    have h := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 (mem_closedBall_iff_norm.1 hX)
    have h0 := abs_le.1 (h 0)
    have h4 := abs_le.1 (h 4)
    simp at h0 h4
    rw [abs_lt]; constructor <;> linarith [h0.1, h0.2, h4.1, h4.2]
  have c : InCh .dS f.1 := ⟨f.2, fun X hX => by
    have := (abs_lt.1 (sp X hX)).1
    change X 0 + X 4 ≠ 0
    linarith⟩
  obtain ⟨h, -, hh⟩ := hch_schwartz c
  have ic := patch_chart sp hh
  have ne : wS NS .dS f ≠ 0 := fun z => by
    have e := wS_eq hN (f := f) (v := (cn NS : ℂ) • (wf_mem h).toLp (wf h)) fun Z hZ => wS_chart hN c hh hZ
    rw [z] at e
    have c0 : (cn NS : ℂ) ≠ 0 := by exact_mod_cast (cn_pos hN).ne'
    have z' := (smul_eq_zero.1 e.symm).resolve_left c0
    refine wf_ne (h := h) (fun x => ?_) (x₀ := ![-1, 0, 0, 0]) ?_ ?_
    · by_contra k
      have x0 := (norm_nonneg _).trans (ic x (fun q => k (by rw [q])))
      refine k ?_
      rw [hh]
      exact mul_nonneg (χ.nonneg) (mul_nonneg (by positivity) x0)
    · rw [hh, hch]
      have : rhc .dS ![-1, 0, 0, 0] = ![0, 0, 0, 0, 1] := by funext i; fin_cases i <;> simp [rhc]
      rw [this]
      have one : f.1 ![0, 0, 0, 0, 1] = 1 := χ.one_of_mem_closedBall (by simp [χ])
      rw [one]; simp [rel]
    · have := (wf_mem h).coeFn_toLp
      rw [z'] at this
      filter_upwards [this, Lp.coeFn_zero ℂ 2 cone] with p h1 h2
      rw [← h1, h2]; rfl
  obtain ⟨J, L⟩ := exists_lift P
  have wf0 : w f ≠ 0 := fun z => ne (by rw [← L.test, z, map_zero])
  obtain ⟨M, m, a, b⟩ := isom_inv l
  obtain ⟨t1, t2⟩ := test_comp M b a f.2
  have mem : (⟨_, t1⟩ : TestFn) ∈ patch Λ := fun X hX _ => by
    have s1 := sp _ (t2 X hX)
    have s2 : X = Λ *ᵥ (M *ᵥ X) := by rw [Matrix.mulVec_mulVec, a, Matrix.one_mulVec]
    exact (inPatch_iff l s2).2 s1
  refine ⟨⟨_, t1⟩, mem, fun z => wf0 ?_⟩
  have cov' := P.cov Λ f ⟨_, t1⟩ l fun X _ => by
    change f.1 (M *ᵥ (Λ *ᵥ X)) = f.1 X
    rw [Matrix.mulVec_mulVec, b, Matrix.one_mulVec]
  rw [z] at cov'
  have n := P.U_unitary Λ l (w f) (w f)
  rw [cov', inner_zero_left] at n
  exact inner_self_eq_zero.1 n.symm

end RealTime.Kms
