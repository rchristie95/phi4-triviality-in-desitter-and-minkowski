import FixedCoupling.RgBxDef
import FixedCoupling.RgBxMm2

/-!
# F9 of `final.md`: from moments to laws

`bx_jlim_of_mom` : if the mixed moments of every order are close to those of a sequence that converges in the sense of `bx_JLim`, the limits are the same.
-/

open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality

namespace Rg

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- All moments are finite. -/
def bx_Am (P : Measure Ω) (f : Ω → ℝ) : Prop := Measurable f ∧ ∀ m : ℕ, Integrable (fun o => |f o| ^ m) P

lemma bx_Am.int {f : Ω → ℝ} (h : bx_Am P f) : Integrable f P := by
  refine (h.2 1).mono' h.1.aestronglyMeasurable (ae_of_all _ fun o => ?_)
  rw [Real.norm_eq_abs, pow_one]

lemma bx_Am.mul {f g : Ω → ℝ} (hf : bx_Am P f) (hg : bx_Am P g) : bx_Am P fun o => f o * g o := by
  refine ⟨hf.1.mul hg.1, fun m => ?_⟩
  refine ((hf.2 (2 * m)).add (hg.2 (2 * m))).mono' (((hf.1.mul hg.1).abs.pow_const m).aestronglyMeasurable) (ae_of_all _ fun o => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, mul_pow, Pi.add_apply, mul_comm 2 m, pow_mul, pow_mul]
  nlinarith [sq_nonneg (|f o| ^ m - |g o| ^ m), sq_nonneg (|f o| ^ m), sq_nonneg (|g o| ^ m)]

lemma bx_Am.const (c : ℝ) : bx_Am P fun _ => c := ⟨measurable_const, fun m => integrable_const _⟩

lemma bx_Am.npow {f : Ω → ℝ} (hf : bx_Am P f) (e : ℕ) : bx_Am P fun o => f o ^ e := by
  induction e with
  | zero => simpa using bx_Am.const (P := P) 1
  | succ e ih => simpa only [pow_succ] using ih.mul hf

lemma bx_Am.prod {α : Type*} (s : Finset α) {f : α → Ω → ℝ} (h : ∀ a, bx_Am P (f a)) : bx_Am P fun o => ∏ a ∈ s, f a o := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bx_Am.const (P := P) 1
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih
end

/-- A law on `ℝ^k` is determined by the laws of the linear functions (Cramér and Wold). -/
lemma bx_wold {k : ℕ} {ν ν' : ProbabilityMeasure (Fin k → ℝ)} (h : ∀ e : Fin k → ℝ, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, e i * x i) = (ν' : Measure (Fin k → ℝ)).map fun x => ∑ i, e i * x i) :
    ν = ν' := by
  have key : (ν : Measure (Fin k → ℝ)) = (ν' : Measure (Fin k → ℝ)) := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    have e : (L : (Fin k → ℝ) → ℝ) = fun x => ∑ i, L (Pi.single i 1) * x i := funext fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, smul_eq_mul, mul_comm]
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
    have := h fun i => L (Pi.single i 1)
    rw [← e] at this
    change charFun ((ν : Measure (Fin k → ℝ)).map L) 1 = charFun ((ν' : Measure (Fin k → ℝ)).map L) 1
    rw [this]
  exact Subtype.ext key

/-- The limit law has all exponential moments. -/
lemma bx_lim_exp {k : ℕ} {π : Measure ℝ} [IsProbabilityMeasure π] (eπ : ∀ u : ℝ, Integrable (fun y => Real.exp (u * y)) π) {ν : ProbabilityMeasure (Fin k → ℝ)} {σ : (Fin k → ℝ) → NNReal}
    (hν : ∀ e : Fin k → ℝ, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, e i * x i) = gaussianReal 0 (σ e)) (c : ℝ) :
    Integrable (fun x : ℝ × (Fin k → ℝ) => Real.exp (c * ‖x‖)) (π.prod (ν : Measure (Fin k → ℝ))) := by
  have g : ∀ (u : ℝ) (i : Fin k), Integrable (fun y : Fin k → ℝ => Real.exp (u * y i)) (ν : Measure (Fin k → ℝ)) := fun u i => by
    have h := hν (Pi.single i 1)
    have e : (fun x : Fin k → ℝ => ∑ j, (Pi.single i 1 : Fin k → ℝ) j * x j) = fun x => x i := by
      ext x; simp [Pi.single_apply]
    rw [e] at h
    have a := integrable_exp_mul_gaussianReal (μ := 0) (v := σ (Pi.single i 1)) u
    rw [← h] at a
    exact (integrable_map_measure (Continuous.aestronglyMeasurable (f := fun y : ℝ => Real.exp (u * y)) (by fun_prop)) (measurable_pi_apply i).aemeasurable).1 a
  set d := |c| with hd
  have d0 : 0 ≤ d := abs_nonneg c
  have ab : ∀ r : ℝ, Real.exp (d * |r|) ≤ Real.exp (d * r) + Real.exp (-d * r) := fun r => by
    rcases abs_cases r with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith [Real.exp_pos (-d * r)]
    · rw [show d * -r = -d * r by ring]; linarith [Real.exp_pos (d * r)]
  have i1 : Integrable (fun x : ℝ × (Fin k → ℝ) => Real.exp (d * x.1) + Real.exp (-d * x.1)) (π.prod (ν : Measure (Fin k → ℝ))) := ((eπ d).add (eπ (-d))).comp_fst _
  have i2 : Integrable (fun x : ℝ × (Fin k → ℝ) => 1 + ∑ i, (Real.exp (d * x.2 i) + Real.exp (-d * x.2 i))) (π.prod (ν : Measure (Fin k → ℝ))) := by
    have : Integrable (fun y : Fin k → ℝ => 1 + ∑ i, (Real.exp (d * y i) + Real.exp (-d * y i))) (ν : Measure (Fin k → ℝ)) :=
      (integrable_const _).add (integrable_finsetSum (f := fun i (y : Fin k → ℝ) => Real.exp (d * y i) + Real.exp (-d * y i)) Finset.univ fun i _ => (g d i).add (g (-d) i))
    exact this.comp_snd _
  refine (i1.add i2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have s0 : ∀ i, 0 ≤ Real.exp (d * x.2 i) + Real.exp (-d * x.2 i) := fun i => by positivity
  have S0 : 0 ≤ ∑ i, (Real.exp (d * x.2 i) + Real.exp (-d * x.2 i)) := Finset.sum_nonneg fun i _ => s0 i
  have e1 : Real.exp (c * ‖x‖) ≤ Real.exp (d * ‖x‖) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg x))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  refine e1.trans ?_
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    have p1 := Real.exp_pos (d * x.1); have p2 := Real.exp_pos (-d * x.1)
    have : Real.exp (d * ‖x.2‖) ≤ 1 + ∑ i, (Real.exp (d * x.2 i) + Real.exp (-d * x.2 i)) := by
      rcases isEmpty_or_nonempty (Fin k) with E | E
      · have : ‖x.2‖ = 0 := by rw [Subsingleton.elim x.2 0, norm_zero]
        rw [this, mul_zero, Real.exp_zero]; linarith
      · obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x.2 i‖
        have hi : ‖x.2‖ ≤ ‖x.2 i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
        refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hi d0)).trans ?_
        rw [Real.norm_eq_abs]
        have := Finset.single_le_sum (fun i _ => s0 i) (Finset.mem_univ i)
        linarith [ab (x.2 i)]
    linarith
  · rw [max_eq_left h, Real.norm_eq_abs]
    linarith [ab x.1]

lemma bx_mono_cont {k m : ℕ} (e : ℕ) (i : Fin m → Fin k) : Continuous fun x : ℝ × (Fin k → ℝ) => x.1 ^ e * ∏ j, x.2 (i j) := by fun_prop

lemma bx_mono_le {k m : ℕ} (e : ℕ) (i : Fin m → Fin k) (x : ℝ × (Fin k → ℝ)) : |x.1 ^ e * ∏ j, x.2 (i j)| ≤ 1 * (1 + ‖x‖) ^ (e + m) := by
  rw [one_mul, abs_mul, abs_pow, Finset.abs_prod, pow_add]
  have a1 : |x.1| ≤ 1 + ‖x‖ := (norm_fst_le x).trans (by linarith)
  have a2 : ∀ j, |x.2 (i j)| ≤ 1 + ‖x‖ := fun j => ((norm_le_pi_norm x.2 (i j)).trans (norm_snd_le x)).trans (by linarith)
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) a1 e) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  calc _ ≤ ∏ _j : Fin m, (1 + ‖x‖) := by gcongr with j; exact a2 j
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Convergence of all mixed moments gives `bx_JLim`. -/
lemma bx_jlim_core {s : ℕ → bx_Sys} {d : ℕ → ℝ} {π : Measure ℝ} {r M2 : ℝ} {k : ℕ} {h : Fin k → C(S4, ℝ)} (hπ : IsProbabilityMeasure π) (eπ : ∀ u : ℝ, Integrable (fun y => Real.exp (u * y)) π)
    (Ps : ∀ n, IsProbabilityMeasure (s n).P) (mf : ∀ n g, Measurable ((s n).fld g)) (im : ∀ n (g : C(S4, ℝ)) (m : ℕ), Integrable (fun o => |(s n).fld g o| ^ m) (s n).P)
    (ν : ProbabilityMeasure (Fin k → ℝ)) (hν : ∀ e : Fin k → ℝ, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, e i * x i) = gaussianReal 0 (r * bx_sobo M2 fun p => ∑ i, e i * h i p).toNNReal)
    (cl : ∀ (m : ℕ) (e : ℕ) (i : Fin m → Fin k), Tendsto (fun n => ∫ o, (d n * (s n).fld 1 o) ^ e * ∏ j, (s n).fld (h (i j)) o ∂(s n).P) atTop
      (𝓝 (∫ x, x.1 ^ e * ∏ j, x.2 (i j) ∂π.prod (ν : Measure (Fin k → ℝ))))) : bx_JLim s d π r M2 h := by
  set Φ : ∀ n, (s n).Ω → ℝ × (Fin k → ℝ) := fun n o => (d n * (s n).fld 1 o, fun i => (s n).fld (h i) o) with hΦ
  have mΦ : ∀ n, Measurable (Φ n) := fun n => ((mf n 1).const_mul _).prodMk (Measurable.of_eval fun i => mf n (h i))
  have pΦ : ∀ n, IsProbabilityMeasure ((s n).P.map (Φ n)) := fun n => (Measure.isProbabilityMeasure_map_iff (mΦ n).aemeasurable).2 inferInstance
  have hE := bx_lim_exp eπ hν
  have am : ∀ n g, bx_Am (s n).P ((s n).fld g) := fun n g => ⟨mf n g, im n g⟩
  have mono : ∀ (m e : ℕ) (i : Fin m → Fin k), bx_Cv (fun n => (s n).P.map (Φ n)) (π.prod (ν : Measure (Fin k → ℝ))) fun x => x.1 ^ e * ∏ j, x.2 (i j) := fun m e i => by
    have c := bx_mono_cont e i
    refine ⟨fun n => ?_, ?_, ?_⟩
    · refine (integrable_map_measure c.aestronglyMeasurable (mΦ n).aemeasurable).2 ?_
      exact ((((bx_Am.const (d n)).mul (am n 1)).npow e).mul (bx_Am.prod Finset.univ fun j => am n (h (i j)))).int
    · refine ((hE 1).const_mul (((e + m).factorial : ℝ) * Real.exp 1)).mono' c.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      have p := Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) (e + m)
      rw [div_le_iff₀ (by positivity), Real.exp_add] at p
      have := bx_mono_le e i x
      rw [Real.norm_eq_abs, one_mul]
      linarith
    · refine (cl m e i).congr fun n => ?_
      rw [integral_map (mΦ n).aemeasurable c.aestronglyMeasurable]
  refine ⟨ν, hν, fun F cF ⟨A, m, hF⟩ => ?_⟩
  have key := bx_mom_method (μ := fun n => (s n).P.map (Φ n)) mono hE cF hF
  refine ⟨Eventually.of_forall fun n => (integrable_map_measure cF.aestronglyMeasurable (mΦ n).aemeasurable).1 (key.i n), key.l.congr fun n => ?_⟩
  rw [integral_map (mΦ n).aemeasurable cF.aestronglyMeasurable]

/-- **From moments to laws.**  If the mixed moments of every order are close to those of a sequence that converges, the limits are the same.
The comparison sequence `s' m` may depend on the order `m`. -/
theorem bx_jlim_of_mom {s : ℕ → bx_Sys} {s' : ℕ → ℕ → bx_Sys} {d : ℕ → ℝ} {π : Measure ℝ} {r M2 : ℝ} {k : ℕ} {h : Fin k → C(S4, ℝ)} (hπ : IsProbabilityMeasure π) (eπ : ∀ u : ℝ, Integrable (fun y => Real.exp (u * y)) π)
    (Ps : ∀ n, IsProbabilityMeasure (s n).P) (mf : ∀ n g, Measurable ((s n).fld g)) (im : ∀ n (g : C(S4, ℝ)) (m : ℕ), Integrable (fun o => |(s n).fld g o| ^ m) (s n).P)
    (L : ∀ m, bx_JLim (s' m) d π r M2 h)
    (cl : ∀ (m : ℕ) (e : ℕ) (i : Fin m → Fin k), Tendsto (fun n => ∫ o, (d n * (s n).fld 1 o) ^ e * ∏ j, (s n).fld (h (i j)) o ∂(s n).P
      - ∫ o, (d n * (s' (m + e) n).fld 1 o) ^ e * ∏ j, (s' (m + e) n).fld (h (i j)) o ∂(s' (m + e) n).P) atTop (𝓝 0)) : bx_JLim s d π r M2 h := by
  choose N hN lN using L
  have eN : ∀ m, N m = N 0 := fun m => bx_wold fun e => by rw [hN, hN]
  refine bx_jlim_core hπ eπ Ps mf im (N 0) (hN 0) fun m e i => ?_
  have t := (cl m e i).add ((lN (m + e) _ (bx_mono_cont e i) ⟨1, e + m, bx_mono_le e i⟩).2)
  rw [zero_add, eN (m + e)] at t
  exact t.congr fun n => sub_add_cancel _ _

/-- The scale of the first component may be changed by a factor that tends to `1`. -/
theorem bx_jlim_scale {s : ℕ → bx_Sys} {d d' : ℕ → ℝ} {π : Measure ℝ} {r M2 : ℝ} {k : ℕ} {h : Fin k → C(S4, ℝ)} (hπ : IsProbabilityMeasure π) (eπ : ∀ u : ℝ, Integrable (fun y => Real.exp (u * y)) π)
    (Ps : ∀ n, IsProbabilityMeasure (s n).P) (mf : ∀ n g, Measurable ((s n).fld g)) (im : ∀ n (g : C(S4, ℝ)) (m : ℕ), Integrable (fun o => |(s n).fld g o| ^ m) (s n).P)
    (L : bx_JLim s d π r M2 h) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 1)) (hd : ∀ᶠ n in atTop, d' n = q n * d n) : bx_JLim s d' π r M2 h := by
  obtain ⟨ν, hν, l⟩ := L
  refine bx_jlim_core hπ eπ Ps mf im ν hν fun m e i => ?_
  have t := (hq.pow e).mul ((l _ (bx_mono_cont e i) ⟨1, e + m, bx_mono_le e i⟩).2)
  rw [one_pow, one_mul] at t
  refine t.congr' ?_
  filter_upwards [hd] with n hn
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun o => ?_)
  dsimp only
  rw [hn, mul_pow, mul_pow, mul_pow]; ring

/-! ### The laws `π` that occur have exponential moments -/

lemma bx_exp_quart (κ u : ℝ) : Integrable (fun y => Real.exp (u * y)) (quartP κ) := by
  have h : Integrable (fun y : ℝ => Real.exp (|u| * |y|)) (quartP κ) := muL_exp κ |u|
  refine h.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← abs_mul]
  exact Real.exp_le_exp.2 (le_abs_self _)

lemma bx_exp_gauss (u : ℝ) : Integrable (fun y => Real.exp (u * y)) (gaussianReal 0 1) := integrable_exp_mul_gaussianReal u

lemma bx_exp_dirac (u : ℝ) : Integrable (fun y => Real.exp (u * y)) (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)

end Rg
