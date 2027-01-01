import RealTime.WickGram

/-!
# Convergence of moments

If the characteristic functions of random variables `X_n(f)`, linear in `f`, converge to those of a Gaussian field, and if `⟨exp |X_n(f)|⟩` is bounded in `n` for every `f`, then all moments
`⟨X_n(f₁) ⋯ X_n(f_k)⟩` converge to the sums over pairings (`moments`).  The connected functions converge as well (`connected_lim`).
-/

open Filter Topology MeasureTheory DSTriviality DSTriviality.Mink
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Wick

/-- Derivatives converge if the functions converge and have uniformly small remainders. -/
lemma deriv_lim {g : ℕ → ℝ → ℂ} {g' : ℕ → ℂ} {G : ℝ → ℂ} {G' : ℂ} {B : ℝ} (lim : ∀ s, Tendsto (fun n => g n s) atTop (𝓝 (G s))) (hG : HasDerivAt G G' 0) (rem : ∀ n s, ‖g n s - g n 0 - s * g' n‖ ≤ s ^ 2 * B) :
    Tendsto g' atTop (𝓝 G') := by
  have B0 : 0 ≤ B := by have := (norm_nonneg _).trans (rem 0 1); simpa using this
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  have sl := (hasDerivAt_iff_tendsto_slope_zero.1 hG)
  have sm : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| * B < ε / 3 := by
    have c : Continuous fun s : ℝ => |s| * B := by fun_prop
    have := c.tendsto 0
    rw [abs_zero, zero_mul] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  obtain ⟨s, h1, h2, s0⟩ := ((Metric.tendsto_nhds.1 sl (ε / 3) (by positivity)).and (sm.and self_mem_nhdsWithin)).exists
  have s0 : s ≠ 0 := s0
  have c0 : (s : ℂ) ≠ 0 := by exact_mod_cast s0
  have q : Tendsto (fun n => s⁻¹ • (g n s - g n 0)) atTop (𝓝 (s⁻¹ • (G (0 + s) - G 0))) := by
    rw [zero_add]; exact ((lim s).sub (lim 0)).const_smul _
  filter_upwards [Metric.tendsto_nhds.1 q (ε / 3) (by positivity)] with n hn
  rw [dist_eq_norm] at h1 hn ⊢
  have r : ‖g' n - s⁻¹ • (g n s - g n 0)‖ ≤ |s| * B := by
    have e : g' n - s⁻¹ • (g n s - g n 0) = -((s : ℂ)⁻¹ * (g n s - g n 0 - s * g' n)) := by
      rw [Complex.real_smul, Complex.ofReal_inv]; field_simp; ring
    rw [e, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 s0), ← mul_assoc, ← sq, sq_abs]
    exact rem n s
  have t : g' n - G' = (g' n - s⁻¹ • (g n s - g n 0)) + (s⁻¹ • (g n s - g n 0) - s⁻¹ • (G (0 + s) - G 0)) + (s⁻¹ • (G (0 + s) - G 0) - G') := by abel
  rw [t]
  exact (norm_add₃_le).trans_lt (by linarith)

/-- Taylor's formula for `exp(ix)`. -/
lemma exp_rem (x : ℝ) : ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ 2 * x ^ 2 := by
  have n : ‖Complex.I * (x : ℂ)‖ = |x| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : |x| ≤ 1
  · have := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * x) (by rw [n]; exact h)
    rw [n, sq_abs] at this
    nlinarith [sq_nonneg x]
  · push Not at h
    have a : ‖Complex.exp (Complex.I * x) - 1‖ ≤ |x| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x); rwa [Real.norm_eq_abs] at this
    have b := norm_sub_le (Complex.exp (Complex.I * x) - 1) (Complex.I * x)
    rw [n] at b
    have c : |x| ≤ x ^ 2 := by rw [← sq_abs, sq]; nlinarith
    linarith

section mom
variable {V : Type} [AddCommGroup V] [Module ℝ V] {C : V → V → ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω} {X : ℕ → V → Ω → ℝ}

/-- The sum of the absolute values. -/
def absS (x : V → ℝ) (l : List V) : ℝ := (l.map fun f => |x f|).sum

omit [AddCommGroup V] [Module ℝ V] in
lemma prod_le_exp (x : V → ℝ) (l : List V) : |(l.map x).prod| ≤ Real.exp (absS x l) := by
  induction l with
  | nil => simp [absS]
  | cons a l ih =>
    have e : absS x (a :: l) = |x a| + absS x l := by simp [absS]
    rw [List.map_cons, List.prod_cons, abs_mul, e, Real.exp_add]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) ih (abs_nonneg _) (Real.exp_pos _).le

variable (ms : ∀ n f, AEStronglyMeasurable (X n f) (μ n)) (lin : ∀ n h (s : ℝ) a ω, X n (h + s • a) ω = X n h ω + s * X n a ω)
  (bd : ∀ f, ∃ B : ℝ, ∀ n, Integrable (fun ω => Real.exp |X n f ω|) (μ n) ∧ ∫ ω, Real.exp |X n f ω| ∂μ n ≤ B)
include ms lin bd

lemma exp_bd [∀ n, IsProbabilityMeasure (μ n)] (l : List V) : ∃ B : ℝ, ∀ n, Integrable (fun ω => Real.exp (absS (fun f => X n f ω) l)) (μ n) ∧ ∫ ω, Real.exp (absS (fun f => X n f ω) l) ∂μ n ≤ B := by
  have x0 : ∀ n ω, X n 0 ω = 0 := fun n ω => by have := lin n 0 1 0 ω; simpa using this
  have x2 : ∀ n f ω, X n ((2 : ℝ) • f) ω = 2 * X n f ω := fun n f ω => by have := lin n 0 2 f ω; rwa [zero_add, x0, zero_add] at this
  have mS : ∀ n (l : List V), AEStronglyMeasurable (fun ω => Real.exp (absS (fun f => X n f ω) l)) (μ n) := fun n l => by
    refine Real.continuous_exp.comp_aestronglyMeasurable ?_
    induction l with
    | nil => simp only [absS, List.map_nil, List.sum_nil]; exact aestronglyMeasurable_const
    | cons a l ih => simp only [absS, List.map_cons, List.sum_cons]; exact ((ms n a).norm).add ih
  induction hm : l.length generalizing l with
  | zero => obtain rfl := List.length_eq_zero_iff.1 hm; exact ⟨1, fun n => by simp [absS]⟩
  | succ m ih =>
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hm
    obtain ⟨B1, h1⟩ := bd ((2 : ℝ) • a)
    obtain ⟨B2, h2⟩ := ih (l.map fun f => (2 : ℝ) • f) (by rw [List.length_map]; simpa using hm)
    have le : ∀ n ω, Real.exp (absS (fun f => X n f ω) (a :: l)) ≤ Real.exp |X n ((2 : ℝ) • a) ω| + Real.exp (absS (fun f => X n f ω) (l.map fun f => (2 : ℝ) • f)) := fun n ω => by
      have e1 : absS (fun f => X n f ω) (a :: l) = |X n a ω| + absS (fun f => X n f ω) l := by simp [absS]
      have e2 : absS (fun f => X n f ω) (l.map fun f => (2 : ℝ) • f) = 2 * absS (fun f => X n f ω) l := by
        simp only [absS, List.map_map, Function.comp_def, x2, abs_mul, abs_two, List.sum_map_mul_left]
      rw [e1, e2, x2, abs_mul, abs_two]
      rcases le_total |X n a ω| (absS (fun f => X n f ω) l) with k | k
      · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    refine ⟨B1 + B2, fun n => ?_⟩
    have i := (h1 n).1.add (h2 n).1
    have i' : Integrable (fun ω => Real.exp (absS (fun f => X n f ω) (a :: l))) (μ n) := i.mono' (mS n _) (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact le n ω)
    refine ⟨i', (integral_mono i' i (le n)).trans ?_⟩
    change ∫ ω, (Real.exp |X n ((2 : ℝ) • a) ω| + Real.exp (absS (fun f => X n f ω) (l.map fun f => (2 : ℝ) • f))) ∂μ n ≤ _
    rw [integral_add (h1 n).1 (h2 n).1]
    exact add_le_add (h1 n).2 (h2 n).2

/-- **Convergence of moments**, with one exponential. -/
theorem mixed [∀ n, IsProbabilityMeasure (μ n)] {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H} (F : Fock e) {ψ : V → K}
    (ip : ∀ f g, inner ℂ (ψ f) (ψ g) = (C f g : ℂ)) (ad : ∀ f g, ψ (f + g) = ψ f + ψ g) (sm : ∀ (c : ℝ) f, ψ (c • f) = (c : ℂ) • ψ f)
    (ch : ∀ f, Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * X n f ω) ∂μ n) atTop (𝓝 (Real.exp (-(C f f) / 2)))) (l : List V) (h : V) :
    Tendsto (fun n => ∫ ω, (((l.map fun f => X n f ω).prod : ℝ) : ℂ) * Complex.exp (Complex.I * X n h ω) ∂μ n) atTop (𝓝 (GF F ψ l h)) := by
  have mp : ∀ n (l : List V), AEStronglyMeasurable (fun ω => (l.map fun f => X n f ω).prod) (μ n) := fun n l => by
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil]; exact aestronglyMeasurable_const
    | cons a l ih => simp only [List.map_cons, List.prod_cons]; exact (ms n a).mul ih
  have me : ∀ n h, AEStronglyMeasurable (fun ω => Complex.exp (Complex.I * X n h ω)) (μ n) := fun n h =>
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * x)).comp_aestronglyMeasurable (ms n h)
  have ne : ∀ x : ℝ, ‖Complex.exp (Complex.I * x)‖ = 1 := Complex.norm_exp_I_mul_ofReal
  have int : ∀ n (l : List V) h, Integrable (fun ω => (((l.map fun f => X n f ω).prod : ℝ) : ℂ) * Complex.exp (Complex.I * X n h ω)) (μ n) := fun n l h => by
    obtain ⟨B, hB⟩ := exp_bd ms lin bd l
    refine (hB n).1.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable (mp n l)).mul (me n h)) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, ne, mul_one, Complex.norm_real]
    exact prod_le_exp (fun f => X n f ω) l
  induction l generalizing h with
  | nil => simpa only [List.map_nil, List.prod_nil, Complex.ofReal_one, one_mul, GF_nil F ψ ip] using ch h
  | cons a l ih =>
    obtain ⟨B, hB⟩ := exp_bd ms lin bd (a :: a :: l)
    have k := deriv_lim (g := fun n s => ∫ ω, (((l.map fun f => X n f ω).prod : ℝ) : ℂ) * Complex.exp (Complex.I * X n (h + s • a) ω) ∂μ n)
      (g' := fun n => Complex.I * ∫ ω, ((((a :: l).map fun f => X n f ω).prod : ℝ) : ℂ) * Complex.exp (Complex.I * X n h ω) ∂μ n) (B := 2 * B) (fun s => ih (h + s • a)) (GF_deriv F ψ ip ad sm l h a) fun n s => by
        simp only [zero_smul, add_zero]
        have i12 : Integrable (fun ω => (((l.map fun f => X n f ω).prod : ℝ) : ℂ) * Complex.exp (Complex.I * X n (h + s • a) ω) - (((l.map fun f => X n f ω).prod : ℝ) : ℂ) * Complex.exp (Complex.I * X n h ω)) (μ n) :=
          (int n l _).sub (int n l _)
        rw [← mul_assoc, ← integral_const_mul, ← integral_sub (int n l _) (int n l _), ← integral_sub i12 ((int n (a :: l) h).const_mul _)]
        have i := ((hB n).1.const_mul 2).const_mul (s ^ 2)
        refine (norm_integral_le_of_norm_le i (ae_of_all _ fun ω => ?_)).trans ?_
        · have r : (((l.map fun f => X n f ω).prod : ℝ) : ℂ) * Complex.exp (Complex.I * X n (h + s • a) ω) - (((l.map fun f => X n f ω).prod : ℝ) : ℂ) * Complex.exp (Complex.I * X n h ω)
              - s * Complex.I * ((((a :: l).map fun f => X n f ω).prod : ℝ) * Complex.exp (Complex.I * X n h ω))
              = (((l.map fun f => X n f ω).prod : ℝ) : ℂ) * Complex.exp (Complex.I * X n h ω) * (Complex.exp (Complex.I * ((s * X n a ω : ℝ) : ℂ)) - 1 - Complex.I * ((s * X n a ω : ℝ) : ℂ)) := by
            rw [lin, List.map_cons, List.prod_cons, Complex.ofReal_add, mul_add, Complex.exp_add]; push_cast; ring
          rw [r, norm_mul, norm_mul, ne, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have p := prod_le_exp (fun f => X n f ω) (a :: a :: l)
          rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, abs_mul, abs_mul, ← mul_assoc, ← sq, sq_abs] at p
          calc _ ≤ |(l.map fun f => X n f ω).prod| * (2 * (s * X n a ω) ^ 2) := mul_le_mul_of_nonneg_left (exp_rem _) (abs_nonneg _)
            _ = s ^ 2 * (2 * (X n a ω ^ 2 * |(l.map fun f => X n f ω).prod|)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p zero_le_two) (sq_nonneg s)
        · rw [integral_const_mul, integral_const_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB n).2 zero_le_two) (sq_nonneg s)
    have k' := k.const_mul (-Complex.I)
    simpa only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] using k'

/-- **Convergence of all moments** to the sums over pairings. -/
theorem moments [∀ n, IsProbabilityMeasure (μ n)] (hC : Form C) (ch : ∀ f, Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * X n f ω) ∂μ n) atTop (𝓝 (Real.exp (-(C f f) / 2)))) {ι : Type*} [LinearOrder ι] (f : ι → V) (s : Finset ι) :
    (∀ n, Integrable (fun ω => ∏ i ∈ s, X n (f i) ω) (μ n)) ∧ Tendsto (fun n => ((∫ ω, ∏ i ∈ s, X n (f i) ω ∂μ n : ℝ) : ℂ)) atTop (𝓝 (pairSum (fun i j => (C (f i) (f j) : ℂ)) s)) := by
  have pr : ∀ n ω, ∏ i ∈ s, X n (f i) ω = ((s.sort.map f).map fun f => X n f ω).prod := fun n ω => by
    rw [List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  simp only [pr]
  constructor
  · intro n
    have mp : ∀ (l : List V), AEStronglyMeasurable (fun ω => (l.map fun f => X n f ω).prod) (μ n) := fun l => by
      induction l with
      | nil => simp only [List.map_nil, List.prod_nil]; exact aestronglyMeasurable_const
      | cons a l ih => simp only [List.map_cons, List.prod_cons]; exact (ms n a).mul ih
    obtain ⟨B, hB⟩ := exp_bd ms lin bd (s.sort.map f)
    exact (hB n).1.mono' (mp _) (ae_of_all _ fun ω => prod_le_exp (fun f => X n f ω) _)
  · obtain ⟨K, i1, i2, ψ, ip, ad, sm⟩ := exists_vec hC
    obtain ⟨H, j1, j2, j3, e, F⟩ := exists_fock K
    have := mixed ms lin bd F ip ad sm ch (s.sort.map f) 0
    rw [GF_zero F ψ ip sm f] at this
    refine this.congr fun n => ?_
    have x0 : ∀ ω, X n 0 ω = 0 := fun ω => by have := lin n 0 1 0 ω; simpa using this
    simp only [x0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact integral_ofReal

end mom

/-- The connected functions depend continuously on the functions. -/
theorem connected_lim {ι : Type*} [DecidableEq ι] {W T : ℕ → Finset ι → ℂ} {W' T' : Finset ι → ℂ} (h : ∀ n, Connected (W n) (T n)) (h' : Connected W' T') (lim : ∀ s, Tendsto (fun n => W n s) atTop (𝓝 (W' s)))
    (s : Finset ι) (hs : s.Nonempty) : Tendsto (fun n => T n s) atTop (𝓝 (T' s)) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ N ih =>
    subst hn
    let top : Finpartition s := Finpartition.indiscrete hs.ne_empty
    have tp : top.parts = {s} := rfl
    have sp : ∀ W T : Finset ι → ℂ, Connected W T → T s = W s - ∑ π ∈ Finset.univ.erase top, ∏ b ∈ π.parts, T b := fun W T c => by
      rw [c s, ← Finset.add_sum_erase _ _ (Finset.mem_univ top), tp, Finset.prod_singleton]; ring
    rw [sp _ _ h']
    simp only [fun n => sp _ _ (h n)]
    refine (lim s).sub (tendsto_finsetSum _ fun π hπ => tendsto_finsetProd _ fun b hb => ?_)
    have bs : b ⊂ s := by
      refine (π.subset hb).ssubset_of_ne ?_
      rintro rfl
      refine Finset.ne_of_mem_erase hπ (Finpartition.ext ?_)
      rw [tp]
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hb, fun d hd => ?_⟩
      obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hd
      exact π.eq_of_mem_parts hd hb hx (π.subset hd hx)
    exact ih _ (Finset.card_lt_card bs) b (π.nonempty_of_mem_parts hb) rfl

end RealTime.Wick
