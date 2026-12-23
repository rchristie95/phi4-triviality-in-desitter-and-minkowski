import DSTriviality.SphereFinal
import DSTriviality.Griffiths4
import DSTriviality.Wells

/-!
# Ising correlations as ratios of current sums

`cr_ising`: `⟨σ_A⟩` for Ising spins with couplings `J_xy` is the ratio `cr K A` of the random-current sums, `K s(x, y) = J_xy`.
-/

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Current

open PhiFour (pair)

variable {S : Type*} [Fintype S] [DecidableEq S]

section
local instance : MeasurableSpace (ZMod 2) := ⊤
local instance : DiscreteMeasurableSpace (ZMod 2) := ⟨fun _ => trivial⟩

lemma ising_map : Spin.ising 1 = (Measure.count : Measure (ZMod 2)).map sg := by
  have h : (Measure.count : Measure (ZMod 2)) = Measure.dirac 0 + Measure.dirac 1 := by
    refine Measure.ext_of_singleton fun a => ?_
    have : a = 0 ∨ a = 1 := by revert a; decide
    rcases this with rfl | rfl <;> simp
  have m : Measurable sg := measurable_from_top
  rw [h, Measure.map_add _ _ m, Measure.map_dirac' m, Measure.map_dirac' m]
  simp [Spin.ising, sg]

/-- The product measure is a sum over configurations. -/
lemma free_ising {f : (S → ℝ) → ℝ} (hf : Measurable f) : ∫ φ, f φ ∂Spin.free S (Spin.ising 1) = ∑ s : S → ZMod 2, f fun x => sg (s x) := by
  have m : Measurable sg := measurable_from_top
  have e : Spin.free S (Spin.ising 1) = (Measure.count : Measure (S → ZMod 2)).map fun s x => sg (s x) := by
    have c : (Measure.count : Measure (S → ZMod 2)) = Measure.pi fun _ : S => (Measure.count : Measure (ZMod 2)) := by
      refine Measure.ext_of_singleton fun s => ?_
      rw [Measure.count_singleton, Measure.pi_singleton]
      simp
    have : IsFiniteMeasure ((Measure.count : Measure (ZMod 2)).map sg) := by rw [← ising_map]; exact (Spin.ising_law 1).fin
    rw [c, Measure.pi_map_pi fun _ => m.aemeasurable, ← ising_map]
  have m' : Measurable fun (s : S → ZMod 2) x => sg (s x) := Measurable.of_eval fun x => m.comp (measurable_pi_apply x)
  rw [e, integral_map m'.aemeasurable hf.aestronglyMeasurable, integral_count]

end

lemma chi_dl (x : S) (s : S → ZMod 2) : chi (dl x) s = sg (s x) := by
  unfold chi; congr 1
  rw [sum_eq_single x (fun y _ h => by simp [Pi.single_eq_of_ne h]) fun h => absurd (mem_univ x) h]
  simp

/-- Sums over ordered pairs and over edges, for functions that vanish on the diagonal. -/
lemma sum_sym (f : Sym2 S → ℝ) (h : ∀ x, f s(x, x) = 0) : ∑ x, ∑ y, f s(x, y) = 2 * ∑ e, f e := by
  classical
  have fib : ∀ e : Sym2 S, ∑ q : S × S with s(q.1, q.2) = e, f s(q.1, q.2) = 2 * f e := fun e => by
    induction e using Sym2.ind with
    | _ x y =>
      by_cases k : x = y
      · subst k
        rw [h, mul_zero]
        exact sum_eq_zero fun q hq => by rw [(mem_filter.1 hq).2, h]
      · have : (univ.filter fun q : S × S => s(q.1, q.2) = s(x, y)) = {(x, y), (y, x)} := by
          ext ⟨a, b⟩
          simp
        rw [this, sum_pair (fun e => k (Prod.ext_iff.1 e).1)]
        dsimp only
        rw [Sym2.eq_swap (a := y)]; ring
  rw [← Fintype.sum_prod_type' (f := fun x y => f s(x, y)), ← sum_fiberwise univ fun q : S × S => s(q.1, q.2), mul_sum]
  exact sum_congr rfl fun e _ => fib e

/-- The weight of a configuration. -/
lemma pair_edges (K : Sym2 S → ℝ≥0) (h : ∀ x, K s(x, x) = 0) (s : S → ZMod 2) :
    Real.exp (pair (fun x y => (K s(x, y) : ℝ)) fun x => sg (s x)) = ∏ e, Real.exp (K e * chi (inc e) s) := by
  rw [← Real.exp_sum]
  congr 1
  have := sum_sym (fun e => (K e : ℝ) * chi (inc e) s) fun x => by rw [h]; simp
  have e : ∑ x, ∑ y, (K s(x, y) : ℝ) * sg (s x) * sg (s y) = ∑ x, ∑ y, (K s(x, y) : ℝ) * chi (inc s(x, y)) s :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [inc_mk, chi_add, chi_dl, chi_dl, mul_assoc]
  unfold pair
  rw [e, this]; ring

/-- **Ising correlations from currents.** -/
theorem cr_ising (K : Sym2 S → ℝ≥0) (h : ∀ x, K s(x, x) = 0) (A : S → ZMod 2) {f : (S → ℝ) → ℝ} (hf : Measurable f)
    (hA : ∀ s : S → ZMod 2, f (fun x => sg (s x)) = chi A s) :
    cr K A = ENNReal.ofReal (Spin.ev (Spin.ising 1) (fun x y => (K s(x, y) : ℝ)) f) := by
  have i : ∀ (B : S → ZMod 2) (g : (S → ℝ) → ℝ), Measurable g → (∀ s : S → ZMod 2, g (fun x => sg (s x)) = chi B s) →
      ∫ φ, g φ * Real.exp (pair (fun x y => (K s(x, y) : ℝ)) φ) ∂Spin.free S (Spin.ising 1) = isum inc K ∅ B := fun B g hg hB => by
    refine (free_ising (f := fun φ => g φ * Real.exp (pair (fun x y => (K s(x, y) : ℝ)) φ)) (hg.mul (PhiFour.measurable_pair _).exp)).trans ?_
    unfold isum
    rw [compl_empty]
    exact sum_congr rfl fun s _ => by rw [hB, pair_edges K h]
  have i0 := i 0 (fun _ => 1) measurable_const fun s => by simp [chi, sg]
  simp only [one_mul] at i0
  have p := Spin.Z_pos (ι := S) (Spin.ising_law 1) fun x y => (K s(x, y) : ℝ)
  rw [i0] at p
  unfold cr Spin.ev
  rw [i A f hf hA, i0, (ising_eq inc K ∅ A).2, (ising_eq inc K ∅ 0).2, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

lemma cr_le_one (K : Sym2 S → ℝ≥0) (A : S → ZMod 2) : cr K A ≤ 1 := by
  have h : isum inc K ∅ A ≤ isum inc K ∅ 0 := by
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun e _ => (Real.exp_pos _).le)
    have : chi (0 : S → ZMod 2) s = 1 := by simp [chi, sg]
    rw [this]; unfold chi sg; split_ifs <;> norm_num
  unfold cr
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, (ising_eq inc K ∅ A).2, (ising_eq inc K ∅ 0).2]
  exact ENNReal.ofReal_le_ofReal (by gcongr)

end DSTriviality.Current
