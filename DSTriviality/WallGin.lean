module

public import DSTriviality.StatementWallIsing
public import DSTriviality.WallPhi
public import DSTriviality.ReflCur
public import DSTriviality.Backbone

/-!
# The mirror point is closer

`gin`: on a graph `S ⊕ S` whose couplings on the lower half `inr` are at least the mirror images of those on the upper half `inl`, with wall bonds between mirror points only, `⟨σ_w σ_θy⟩ ≥ ⟨σ_w σ_y⟩` for `w`, `θy` in the lower half.
In the sums and differences of the spins at mirror points all coefficients are non-negative.
-/

@[expose] public section

open MeasureTheory Finset Real
open scoped NNReal ENNReal
open DSTriviality DSTriviality.GS DSTriviality.Current

namespace FlatTriviality.IsingWall

open PhiFour (Pos nsq pair pair_bound measurable_pair nsq_nonneg sq_le_nsq)
open Spin (free Tm sd pair_sd nsq_int ising ising_law moments_exp_nonneg)

lemma pos_prod {κ α : Type*} (t : Finset α) {f : α → (κ → ℝ) → ℝ} (hf : ∀ a, Pos (f a)) : Pos (fun x => ∏ a ∈ t, f a x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Pos.const (κ := κ) zero_le_one
  | insert a t ha ih => simp only [prod_insert ha]; exact (hf a).mul ih

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Positivity for two replicas with couplings `J' ≤ J`. -/
lemma two_rep {J J' : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J' x y) (hJ : ∀ x y, J' x y ≤ J x y) {q : (ι × Fin 2 → ℝ) → ℝ} (hq : Pos q) :
    0 ≤ ∫ e, q (fun k => sd k e) * exp (pair J e.1 + pair J' e.2) ∂(free ι (ising 1)).prod (free ι (ising 1)) := by
  have hρ := ising_law 1
  have := hρ.fin
  set m : Measure ((ι → ℝ) × (ι → ℝ)) := (free ι (ising 1)).prod (free ι (ising 1))
  set N : (ι → ℝ) × (ι → ℝ) → ℝ := fun e => nsq e.1 + nsq e.2
  have hN : ∀ e, 0 ≤ N e := fun e => add_nonneg (nsq_nonneg _) (nsq_nonneg _)
  have hm : ∀ c : ℝ, Integrable (fun e => exp (c * N e)) m := fun c =>
    ((nsq_int hρ c).mul_prod (nsq_int hρ c)).congr (ae_of_all _ fun e => by simp only [N, mul_add, exp_add])
  have t1 : ∀ x, Tm N (fun e => e.1 x) := fun x => .of_sq (by fun_prop) fun e => (sq_le_nsq e.1 x).trans (le_add_of_nonneg_right (nsq_nonneg _))
  have t2 : ∀ x, Tm N (fun e => e.2 x) := fun x => .of_sq (by fun_prop) fun e => (sq_le_nsq e.2 x).trans (le_add_of_nonneg_left (nsq_nonneg _))
  have hX : ∀ k, Tm N (sd (ι := ι) k) := by
    rintro ⟨x, i⟩
    unfold sd
    split_ifs
    · exact Tm.add hN (t1 x) (t2 x)
    · simpa [sub_eq_add_neg] using Tm.add hN (t1 x) ((Tm.const (-1)).mul (t2 x))
  have mom : ∀ a : ι × Fin 2 → ℕ, 0 ≤ ∫ e, ∏ k, sd k e ^ a k ∂m := fun a => by
    have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => ising 1) (fun _ => ising 1)
    rw [← mp.integral_comp' (f := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι)]
    have e1 : ∀ g : ι → ℝ × ℝ, ∏ k, sd k (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι g) ^ a k
        = ∏ i, (((g i).1 + (g i).2) ^ a (i, 0) * ((g i).1 - (g i).2) ^ a (i, 1)) := fun g => by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_two]
      rfl
    simp only [e1]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := fun i (e : ℝ × ℝ) => (e.1 + e.2) ^ a (i, 0) * (e.1 - e.2) ^ a (i, 1))]
    exact Finset.prod_nonneg fun i _ => Spin.same_moments hρ _ _
  set p : (ι × Fin 2 → ℝ) → ℝ := fun X => 1 / 8 * ∑ x, ∑ y, ((J x y + J' x y) * (X (x, 0) * X (y, 0) + X (x, 1) * X (y, 1))
      + (J x y - J' x y) * (X (x, 0) * X (y, 1) + X (x, 1) * X (y, 0)))
  have hp : Pos p := (Pos.const (by norm_num)).mul (.sum _ fun x => .sum _ fun y =>
    ((Pos.const (add_nonneg ((h0 x y).trans (hJ x y)) (h0 x y))).mul (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))).add
      ((Pos.const (sub_nonneg.2 (hJ x y))).mul (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))))
  have pe : ∀ e : (ι → ℝ) × (ι → ℝ), p (fun k => sd k e) = pair J e.1 + pair J' e.2 := fun e => (pair_sd J J' e).symm
  set A := ∑ i, ∑ j, |J i j|
  set A' := ∑ i, ∑ j, |J' i j|
  have A0 : 0 ≤ A := by positivity
  have A0' : 0 ≤ A' := by positivity
  have key := moments_exp_nonneg hN hm hX mom hq hp (add_nonneg A0 A0') fun e => by
    rw [pe]
    refine (abs_add_le _ _).trans ((add_le_add (pair_bound J e.1) (pair_bound J' e.2)).trans ?_)
    nlinarith [mul_nonneg A0 (nsq_nonneg e.2), mul_nonneg A0' (nsq_nonneg e.1)]
  simpa only [pe] using key

end

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The product over the wall bonds, as a polynomial in the sums and differences. -/
noncomputable def wp (W : S → ℝ) (X : S × Fin 2 → ℝ) : ℝ := ∏ u, 1 / 4 * (exp (W u) * (X (u, 0) * X (u, 0)) + exp (-W u) * (X (u, 1) * X (u, 1)))

/-- **The mirror point is closer**, for matrices of couplings. -/
lemma gin_mat {M : Matrix (S ⊕ S) (S ⊕ S) ℝ} (sy : ∀ a b, M a b = M b a) (h0 : ∀ u v, 0 ≤ M (.inl u) (.inl v)) (h : ∀ u v, M (.inl u) (.inl v) ≤ M (.inr u) (.inr v))
    (off : ∀ u v, u ≠ v → M (.inl u) (.inr v) = 0) (w y : S) :
    0 ≤ ∑ s : S ⊕ S → ZMod 2, sg (s (.inr w)) * (sg (s (.inr y)) - sg (s (.inl y))) * exp (pair M fun a => sg (s a)) := by
  set J : Matrix S S ℝ := fun u v => M (.inr u) (.inr v)
  set J' : Matrix S S ℝ := fun u v => M (.inl u) (.inl v)
  set W : S → ℝ := fun u => M (.inl u) (.inr u)
  have fl := (ising_law 1).fin
  have pM : ∀ φ : S ⊕ S → ℝ, pair M φ = pair J (fun u => φ (.inr u)) + pair J' (fun u => φ (.inl u)) + ∑ u, W u * (φ (.inr u) * φ (.inl u)) := fun φ => by
    have a : ∀ u, ∑ v, M (.inl u) (.inr v) * φ (.inl u) * φ (.inr v) = W u * (φ (.inr u) * φ (.inl u)) := fun u => by
      rw [sum_eq_single u (fun v _ hv => by rw [off u v hv.symm]; ring) (by simp)]; ring
    have b : ∀ u, ∑ v, M (.inr u) (.inl v) * φ (.inr u) * φ (.inl v) = W u * (φ (.inr u) * φ (.inl u)) := fun u => by
      rw [sum_eq_single u (fun v _ hv => by rw [sy, off v u hv]; ring) (by simp), sy]; ring
    unfold pair
    simp only [Fintype.sum_sum_type, sum_add_distrib, a, b]
    ring
  have q : Pos fun X : S × Fin 2 → ℝ => 1 / 2 * (X (w, 0) + X (w, 1)) * X (y, 1) * wp W X :=
    (((Pos.const (by norm_num)).mul ((Pos.coord _).add (.coord _))).mul (.coord _)).mul (pos_prod _ fun u => (Pos.const (by norm_num)).mul
      (((Pos.const (exp_pos _).le).mul ((Pos.coord _).mul (.coord _))).add ((Pos.const (exp_pos _).le).mul ((Pos.coord _).mul (.coord _)))))
  have key := two_rep h0 h q
  rw [← integral_prod_swap, ← (measurePreserving_sumPiEquivProdPi (X := fun _ : S ⊕ S => ℝ) fun _ => ising 1).integral_comp (MeasurableEquiv.measurableEmbedding _)] at key
  let F : (S ⊕ S → ℝ) → ℝ := fun φ => 1 / 2 * (sd (w, 0) (fun u => φ (.inr u), fun u => φ (.inl u)) + sd (w, 1) (fun u => φ (.inr u), fun u => φ (.inl u))) * sd (y, 1) (fun u => φ (.inr u), fun u => φ (.inl u))
    * wp W (fun k => sd k (fun u => φ (.inr u), fun u => φ (.inl u))) * exp (pair J (fun u => φ (.inr u)) + pair J' (fun u => φ (.inl u)))
  have mF : Measurable F := by
    have c : Continuous F := by
      simp only [F, wp, sd, pair, ite_true, one_ne_zero, ite_false]
      fun_prop
    exact c.measurable
  have k2 : 0 ≤ ∫ φ, F φ ∂free (S ⊕ S) (ising 1) := key
  rw [free_ising mF] at k2
  refine k2.trans_eq (sum_congr rfl fun s _ => ?_)
  have one : ∀ a : ZMod 2, sg a = 1 ∨ sg a = -1 := fun a => by unfold sg; split_ifs <;> simp
  have W1 : wp W (fun k => sd k (fun u => sg (s (.inr u)), fun u => sg (s (.inl u)))) = exp (∑ u, W u * (sg (s (.inr u)) * sg (s (.inl u)))) := by
    rw [exp_sum]
    refine prod_congr rfl fun u _ => ?_
    simp only [sd, ite_true, one_ne_zero, ite_false]
    rcases one (s (.inr u)) with a | a <;> rcases one (s (.inl u)) with b | b <;> rw [a, b] <;> norm_num <;> ring
  simp only [F]
  rw [W1, pM, exp_add _ (∑ u, _)]
  simp only [sd, ite_true, one_ne_zero, ite_false]
  ring

end FlatTriviality.IsingWall
