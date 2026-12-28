import FixedCoupling.RgBxMm

/-!
# The method of moments, second part: means of functions of polynomial growth

`bx_mom_method` : on `ℝ × ℝ^k`, if all mixed moments converge to those of a law `ν` with exponential moments, then `∫ F` converges for every continuous `F` of polynomial growth.
No theorem on the moment problem is used: the characteristic functions converge by Taylor's formula.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Rg

variable {k : ℕ} {μ : ℕ → Measure (ℝ × (Fin k → ℝ))} {ν : Measure (ℝ × (Fin k → ℝ))}

/-- A polynomial in the coordinates. -/
noncomputable def bx_ev (p : MvPolynomial (Option (Fin k)) ℝ) (x : ℝ × (Fin k → ℝ)) : ℝ := p.eval fun o => o.elim x.1 x.2

lemma bx_ev_cont (p : MvPolynomial (Option (Fin k)) ℝ) : Continuous (bx_ev p) := by
  unfold bx_ev
  refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun o => ?_)
  cases o with
  | none => exact continuous_fst
  | some i => exact (continuous_apply i).comp continuous_snd

/-- All polynomials, if all products of coordinates are given. -/
lemma bx_Cv_poly (h : ∀ (m e : ℕ) (i : Fin m → Fin k), bx_Cv μ ν fun x => x.1 ^ e * ∏ j, x.2 (i j)) (p : MvPolynomial (Option (Fin k)) ℝ) : bx_Cv μ ν (bx_ev p) := by
  have key : ∀ (m e : ℕ) (i : Fin m → Fin k), bx_Cv μ ν fun x => (x.1 ^ e * ∏ j, x.2 (i j)) * bx_ev p x := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro m e i
      convert (h m e i).smul a using 2
      unfold bx_ev; rw [MvPolynomial.eval_C]; ring
    | add p q hp hq =>
      intro m e i
      convert (hp m e i).add (hq m e i) using 2
      unfold bx_ev; rw [MvPolynomial.eval_add]; ring
    | mul_X p o hp =>
      intro m e i
      cases o with
      | none =>
        convert hp m (e + 1) i using 2
        unfold bx_ev; rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]; simp only [Option.elim]; ring
      | some l =>
        convert hp (m + 1) e (Fin.cons l i) using 2
        unfold bx_ev; rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, Fin.prod_univ_succ]; simp only [Option.elim, Fin.cons_zero, Fin.cons_succ]; ring
  simpa using key 0 0 Fin.elim0

/-- `2 + |x|²`, with the Euclidean norm. -/
noncomputable def bx_Q (x : ℝ × (Fin k → ℝ)) : ℝ := 2 + x.1 ^ 2 + ∑ i, x.2 i ^ 2

lemma bx_norm_Q (x : ℝ × (Fin k → ℝ)) : 1 + ‖x‖ ≤ bx_Q x := by
  have s0 : 0 ≤ ∑ i, x.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have n : ‖x‖ ≤ √(x.1 ^ 2 + ∑ i, x.2 i ^ 2) := by
    refine norm_prod_le_iff.2 ⟨Real.le_sqrt_of_sq_le ?_, (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_⟩
    · rw [Real.norm_eq_abs, sq_abs]; linarith
    · rw [Real.norm_eq_abs, sq_abs]
      have := Finset.single_le_sum (f := fun i => x.2 i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have := sq_nonneg x.1
      linarith
  have e := Real.sq_sqrt (add_nonneg (sq_nonneg x.1) s0)
  unfold bx_Q
  nlinarith [sq_nonneg (√(x.1 ^ 2 + ∑ i, x.2 i ^ 2) - 1)]

lemma bx_Q_ev (m : ℕ) : (fun x : ℝ × (Fin k → ℝ) => bx_Q x ^ m) = bx_ev ((MvPolynomial.C 2 + MvPolynomial.X none ^ 2 + ∑ i, MvPolynomial.X (some i) ^ 2) ^ m) := by
  ext x; unfold bx_ev bx_Q; simp

/-- A linear function. -/
noncomputable def bx_L (u : ℝ) (v : Fin k → ℝ) (x : ℝ × (Fin k → ℝ)) : ℝ := u * x.1 + ∑ i, v i * x.2 i

lemma bx_L_ev (u : ℝ) (v : Fin k → ℝ) (m : ℕ) : (fun x => bx_L u v x ^ m) = bx_ev ((MvPolynomial.C u * MvPolynomial.X none + ∑ i, MvPolynomial.C (v i) * MvPolynomial.X (some i)) ^ m) := by
  ext x; unfold bx_ev bx_L; simp

lemma bx_L_cont (u : ℝ) (v : Fin k → ℝ) : Continuous (bx_L u v) := by unfold bx_L; fun_prop

lemma bx_L_le (u : ℝ) (v : Fin k → ℝ) (x : ℝ × (Fin k → ℝ)) : |bx_L u v x| ≤ (|u| + ∑ i, |v i|) * ‖x‖ := by
  unfold bx_L
  rw [add_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)) (abs_nonneg _)

section
variable [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]

/-- `ℝ × ℝ^k` with the Euclidean norm on the second factor. -/
noncomputable def bx_toE (k : ℕ) (x : ℝ × (Fin k → ℝ)) : ℝ × EuclideanSpace ℝ (Fin k) := (x.1, WithLp.toLp 2 x.2)

lemma bx_toE_cont : Continuous (bx_toE k) := by unfold bx_toE; fun_prop

noncomputable def bx_lawE (m : Measure (ℝ × (Fin k → ℝ))) [IsProbabilityMeasure m] : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin k)) :=
  ⟨m.map (bx_toE k), (Measure.isProbabilityMeasure_map_iff bx_toE_cont.measurable.aemeasurable).2 inferInstance⟩

lemma bx_lawE_int (m : Measure (ℝ × (Fin k → ℝ))) [IsProbabilityMeasure m] {f : ℝ × EuclideanSpace ℝ (Fin k) → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(bx_lawE m : Measure (ℝ × EuclideanSpace ℝ (Fin k))) = ∫ x, f (bx_toE k x) ∂m := by
  change ∫ x, f x ∂m.map (bx_toE k) = _
  exact integral_map bx_toE_cont.measurable.aemeasurable hf.aestronglyMeasurable

/-- Bounded continuous functions. -/
lemma bx_weak (h : ∀ (m e : ℕ) (i : Fin m → Fin k), bx_Cv μ ν fun x => x.1 ^ e * ∏ j, x.2 (i j)) (hE : ∀ c : ℝ, Integrable (fun x => Real.exp (c * ‖x‖)) ν)
    {F : ℝ × (Fin k → ℝ) → ℝ} (cF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) : bx_Cv μ ν F := by
  have ii : ∀ m : Measure (ℝ × (Fin k → ℝ)), IsProbabilityMeasure m → Integrable F m := fun m _ => Integrable.of_bound (C := C) cF.aestronglyMeasurable (ae_of_all _ hC)
  refine ⟨fun n => ii _ inferInstance, ii _ inferInstance, ?_⟩
  have tr : ∀ (u : ℝ) (v : Fin k → ℝ), (bx_Cv μ ν fun x => Real.cos (bx_L u v x)) ∧ bx_Cv μ ν fun x => Real.sin (bx_L u v x) := fun u v => by
    refine bx_Cv_trig (bx_L_cont u v).measurable (fun j => by rw [bx_L_ev]; exact bx_Cv_poly h _) ?_
    refine (hE (2 * (|u| + ∑ i, |v i|))).mono' (by have := bx_L_cont u v; fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (bx_L_le u v x) two_pos.le)
  have ch : ∀ t : FlatTriviality.VH k, Tendsto (fun n => charFun (FlatTriviality.toH (bx_lawE (μ n)) : Measure (FlatTriviality.VH k)) t) atTop (𝓝 (charFun (FlatTriviality.toH (bx_lawE ν) : Measure (FlatTriviality.VH k)) t)) := fun t => by
    have c : ∀ (m : Measure (ℝ × (Fin k → ℝ))) [IsProbabilityMeasure m], charFun (FlatTriviality.toH (bx_lawE m) : Measure (FlatTriviality.VH k)) t =
        ((∫ x, Real.cos (bx_L t.fst (fun i => t.snd i) x) ∂m : ℝ) : ℂ) + ((∫ x, Real.sin (bx_L t.fst (fun i => t.snd i) x) ∂m : ℝ) : ℂ) * Complex.I := fun m _ => by
      rw [FlatTriviality.toH_char, bx_lawE_int m (by fun_prop), bx_lawE_int m (by fun_prop)]; rfl
    simp only [c]
    obtain ⟨a, b⟩ := tr t.fst fun i => t.snd i
    exact ((Complex.continuous_ofReal.tendsto _).comp a.l).add (((Complex.continuous_ofReal.tendsto _).comp b.l).mul_const _)
  have cG : Continuous fun y : ℝ × EuclideanSpace ℝ (Fin k) => F (y.1, WithLp.ofLp y.2) := by fun_prop
  have := FlatTriviality.vec_levy ch (BoundedContinuousFunction.ofNormedAddCommGroup _ cG C fun y => hC _)
  have e : ∀ (m : Measure (ℝ × (Fin k → ℝ))) [IsProbabilityMeasure m],
      ∫ x, (BoundedContinuousFunction.ofNormedAddCommGroup _ cG C fun y => hC _) x ∂(bx_lawE m : Measure (ℝ × EuclideanSpace ℝ (Fin k))) = ∫ x, F x ∂m := fun m _ => by
    rw [bx_lawE_int m (BoundedContinuousFunction.continuous _)]; rfl
  simpa only [e] using this

/-- **The method of moments.** -/
theorem bx_mom_method (h : ∀ (m e : ℕ) (i : Fin m → Fin k), bx_Cv μ ν fun x => x.1 ^ e * ∏ j, x.2 (i j)) (hE : ∀ c : ℝ, Integrable (fun x => Real.exp (c * ‖x‖)) ν)
    {F : ℝ × (Fin k → ℝ) → ℝ} (cF : Continuous F) {A : ℝ} {m : ℕ} (hF : ∀ x, |F x| ≤ A * (1 + ‖x‖) ^ m) : bx_Cv μ ν F := by
  have A0 : 0 ≤ A := by have := (abs_nonneg _).trans (hF 0); simpa using this
  have cQ : ∀ j : ℕ, bx_Cv μ ν fun x => bx_Q x ^ j := fun j => by rw [bx_Q_ev]; exact bx_Cv_poly h _
  have pQ : ∀ (x : ℝ × (Fin k → ℝ)) (j : ℕ), (1 + ‖x‖) ^ j ≤ bx_Q x ^ j := fun x j => pow_le_pow_left₀ (by positivity) (bx_norm_Q x) j
  have dom : ∀ x, ‖F x‖ ≤ A * bx_Q x ^ m := fun x => (hF x).trans (mul_le_mul_of_nonneg_left (pQ x m) A0)
  refine bx_Cv_approx (fun n => (((cQ m).smul A).i n).mono' cF.aestronglyMeasurable (ae_of_all _ dom)) (((cQ m).smul A).j.mono' cF.aestronglyMeasurable (ae_of_all _ dom)) fun ε e0 => ?_
  set I := ∫ x, bx_Q x ^ (m + 1) ∂ν with hI
  have I0 : 0 ≤ I := integral_nonneg fun x => (by positivity : (0 : ℝ) ≤ (1 + ‖x‖) ^ (m + 1)).trans (pQ x _)
  set R : ℝ := A * I / ε with hR
  have R0 : 0 ≤ R := by positivity
  set χ : ℝ × (Fin k → ℝ) → ℝ := fun x => max 0 (min 1 (R + 1 - ‖x‖)) with hχ
  have χc : Continuous χ := by simp only [hχ]; fun_prop
  have χ0 : ∀ x, 0 ≤ χ x := fun x => le_max_left _ _
  have χ1 : ∀ x, χ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  refine ⟨fun x => F x * χ x, fun x => A / (1 + R) * bx_Q x ^ (m + 1), bx_weak h hE (cF.mul χc) (C := A * (2 + R) ^ m) fun x => ?_, (cQ _).smul _, fun x => ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (χ0 x)]
    rcases le_total ‖x‖ (R + 1) with hx | hx
    · refine (mul_le_of_le_one_right (abs_nonneg _) (χ1 x)).trans ((hF x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m) A0))
    · have : χ x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [this, mul_zero]; positivity
  · have e : F x - F x * χ x = F x * (1 - χ x) := by ring
    rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 (χ1 x))]
    have q : A / (1 + R) * (1 + ‖x‖) ^ (m + 1) ≤ A / (1 + R) * bx_Q x ^ (m + 1) := mul_le_mul_of_nonneg_left (pQ x _) (by positivity)
    rcases le_total ‖x‖ R with hx | hx
    · have : χ x = 1 := by simp only [hχ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [this, sub_self, mul_zero]
      exact le_trans (by positivity) q
    · refine le_trans ?_ q
      have : |F x| * (1 - χ x) ≤ A * (1 + ‖x‖) ^ m := (mul_le_of_le_one_right (abs_nonneg _) (by linarith [χ0 x])).trans (hF x)
      refine this.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [integral_const_mul, ← hI, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : R * ε = A * I := div_mul_cancel₀ _ e0.ne'
    nlinarith

end
end Rg
