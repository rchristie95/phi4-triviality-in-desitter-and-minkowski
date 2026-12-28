import FixedCoupling.RgShCl
import DSTriviality.BridgeMass
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg

/-- the critical site mass is the threshold of finite susceptibility in the site mass -/
theorem au1_thr {l b : ℝ} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) : ∀ b', Subcrit (phiSpin (l / 4) b') 1 ↔ b < b' := by
  obtain ⟨c, _, u, h⟩ := crit_mass (l := l / 4) (J := 1) (by positivity) one_pos
  rw [u b hb]; exact h

/-- the neighbours of a site -/
lemma au1_nb (x y : Site) : nbr x y ↔ ∃ i, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := by
  constructor
  · intro h
    unfold nbr at h
    rw [Fin.sum_univ_four] at h
    have key : ∀ i : Fin 4, (∀ j, j ≠ i → x j = y j) → (x i - y i).natAbs = 1 → ∃ i, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := by
      intro i hj hi
      refine ⟨i, ?_⟩
      have : y i = x i + 1 ∨ y i = x i - 1 := by omega
      rcases this with e | e
      · left; funext j; by_cases c : j = i
        · subst c; simp [e]
        · simp [c, (hj j c).symm]
      · right; funext j; by_cases c : j = i
        · subst c; simp [e]
        · simp [c, (hj j c).symm]
    by_cases c0 : (x 0 - y 0).natAbs = 1
    · exact key 0 (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | (simp only [Fin.reduceFinMk]; omega)) c0
    by_cases c1 : (x 1 - y 1).natAbs = 1
    · exact key 1 (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | (simp only [Fin.reduceFinMk, Fin.zero_eta]; omega)) c1
    by_cases c2 : (x 2 - y 2).natAbs = 1
    · exact key 2 (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | (simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]; omega)) c2
    · exact key 3 (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | (simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]; omega)) (by omega)
  · rintro ⟨i, rfl | rfl⟩ <;> unfold nbr <;> rw [Fin.sum_univ_four] <;> fin_cases i <;> simp [Pi.single_apply]

open Classical in
lemma au1_sum (x : Site) (V : Finset Site) (φ : Site → ℝ) (h0 : ∀ y, y ∉ V → φ y = 0) :
    ∑ y ∈ V, (if nbr x y then φ y else 0) = ∑ i, (φ (x + Pi.single i 1) + φ (x - Pi.single i 1)) := by
  have inj1 : Function.Injective fun i : Fin 4 => x + Pi.single i (1:ℤ) := fun i j h => by
    by_contra c; have := congrFun h i; simp [Pi.single_apply, c] at this
  have inj2 : Function.Injective fun i : Fin 4 => x - Pi.single i (1:ℤ) := fun i j h => by
    by_contra c; have := congrFun h i; simp [Pi.single_apply, c] at this
  set A := Finset.univ.image fun i : Fin 4 => x + Pi.single i (1:ℤ)
  set B := Finset.univ.image fun i : Fin 4 => x - Pi.single i (1:ℤ)
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]; intro y ha hb
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hb
    have := congrFun (hi.trans hj.symm) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_apply] at this
    split_ifs at this <;> omega
  have m : ∀ y, y ∈ A ∪ B ↔ nbr x y := fun y => by
    rw [au1_nb, Finset.mem_union]
    simp only [A, B, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, h⟩ | ⟨i, h⟩); exacts [⟨i, .inl h.symm⟩, ⟨i, .inr h.symm⟩]
    · rintro ⟨i, h | h⟩; exacts [.inl ⟨i, h.symm⟩, .inr ⟨i, h.symm⟩]
  have e : ∑ y ∈ V, (if nbr x y then φ y else 0) = ∑ y ∈ A ∪ B, φ y := by
    rw [← Finset.sum_filter]
    refine Finset.sum_subset (fun y hy => (m y).2 (Finset.mem_filter.1 hy).2) fun y hy hn => h0 y fun hV => hn (Finset.mem_filter.2 ⟨hV, (m y).1 hy⟩)
  rw [e, Finset.sum_union dis, Finset.sum_image fun i _ j _ h => inj1 h, Finset.sum_image fun i _ j _ h => inj2 h, Finset.sum_add_distrib]

/-- **The Gibbs weight in `gibbsK` with `phiSpin (l/4) b` and `siteK 1 a (2-t)` is `exp(-H)`**, `H` the action (model) of the text with `φ = 0` outside `V`,
`ν(x) = (2b-8) - t a² Ω(ax)²`. -/
theorem au1_weight (l b a t : ℝ) (V : Finset Site) (φ : Site → ℝ) (h0 : ∀ y, y ∉ V → φ y = 0) :
    (1 / 2) * ∑ x : V, ∑ y : V, siteK 1 a (2 - t) x y * φ x * φ y + ∑ x : V, (-(l / 4 * φ x ^ 4) - b * φ x ^ 2)
      = -∑ x ∈ V, (1 / 2 * (φ x * ∑ i, (2 * φ x - φ (x + Pi.single i 1) - φ (x - Pi.single i 1))) + 1 / 2 * ((2 * b - 8) - t * a ^ 2 * cf a x ^ 2) * φ x ^ 2 + l / 4 * φ x ^ 4) := by
  classical
  rw [Finset.sum_coe_sort V fun x : Site => ∑ y : V, siteK 1 a (2 - t) x y * φ x * φ y, Finset.sum_coe_sort V fun x : Site => (-(l / 4 * φ x ^ 4) - b * φ x ^ 2),
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_coe_sort V fun y : Site => siteK 1 a (2 - t) x y * φ x * φ y]
  have nx : ¬ nbr x x := by simp [nbr]
  have e : ∀ y, siteK 1 a (2 - t) x y * φ x * φ y = φ x * (if nbr x y then φ y else 0) + (if x = y then t * a ^ 2 * cf a x ^ 2 * φ x * φ y else 0) := fun y => by
    unfold siteK
    by_cases c : nbr x y
    · have : x ≠ y := fun h => nx (by rw [← h] at c; exact c)
      simp [c, this]
    · rw [if_neg c, if_neg c]; by_cases d : x = y
      · subst d; simp only [if_true]; ring
      · simp [d]
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, au1_sum x V φ h0, Finset.sum_ite_eq, if_pos hx]
  simp only [Fin.sum_univ_four]; ring

/-- Case 1 gives the second moments, with the covariance `r (-∇²+M²)⁻¹`. -/
theorem au1_c1 {r M2 : ℝ} (r0 : 0 ≤ r) {s : ℕ → bx_Sys} (H : bx_Case1 r M2 s) {h : C(S4, ℝ)} (hh : bx_Smooth h) (n0 : 0 ≤ bx_sobo M2 fun p => h p) :
    Tendsto (fun n => ∫ o, (s n).fld h o ^ 2 ∂(s n).P) atTop (𝓝 (r * bx_sobo M2 fun p => h p)) := by
  obtain ⟨ν, g, c⟩ := H.2 1 (fun _ => h) fun _ => hh
  have := (c (fun x => x.2 0 ^ 2) (by fun_prop) ⟨1, 2, fun x => by
    have h1 : |x.2 0| ≤ ‖x‖ := (norm_le_pi_norm x.2 0).trans (norm_snd_le x)
    rw [abs_pow, one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2⟩).2
  refine this.congr' (.of_forall fun n => rfl) |>.trans (le_of_eq (congrArg 𝓝 ?_))
  have g1 := g fun _ => 1
  simp only [Fin.sum_univ_one, one_mul] at g1
  rw [Measure.dirac_prod, integral_map (by fun_prop) (by fun_prop)]
  have : ∫ x : Fin 1 → ℝ, x 0 ^ 2 ∂(ν : Measure (Fin 1 → ℝ)) = ∫ y, y ^ 2 ∂((ν : Measure (Fin 1 → ℝ)).map fun x => x 0) :=
    (integral_map (μ := (ν : Measure (Fin 1 → ℝ))) (φ := fun x : Fin 1 → ℝ => x 0) (f := fun y : ℝ => y ^ 2) (measurable_pi_apply (0 : Fin 1)).aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
  simp only [this, g1]
  have v := variance_id_gaussianReal (μ := 0) (v := (r * bx_sobo M2 fun p => h p).toNNReal)
  rw [variance_eq_integral measurable_id.aemeasurable] at v
  simpa [integral_id_gaussianReal, Real.coe_toNNReal _ (mul_nonneg r0 n0)] using v
end Rg
open FlatTriviality Rg in
/-- the covariance is `(h, G)` for the solution `G` of `(-∇²+M²) G = h`, and it is not negative -/
example {M2 : ℝ} (hM : 0 ≤ M2) {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) : bx_sobo M2 (fun p => -sphLap F p + M2 * F p) = ∫ p : S4, F p * (-sphLap F p + M2 * F p) ∂area := bx_sobo_eq hM hF
