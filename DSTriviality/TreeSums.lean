import DSTriviality.FewAnnuli

/-!
# The sums over the four points in the proof of `thm:tree`

`SS` is the sum over the four spins with the weights, of the expectation in the law of the four currents.

* `hit_av`: the event that `u` is met and all sites of `R` are missed, after coarse switching at `u` and removal of the sources.
* `plain`: the plain tree bound at one site.
* `end_one`: a point of the tree at one of the four points.
* `coin`: coinciding points.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) {J : ℝ≥0} (nb : V → V → Prop) [DecidableRel nb]

/-- `∑_{u' ~ u} S(u')`. -/
noncomputable def RN (wt : V → ℝ≥0) (u : V) : ℝ≥0∞ := ∑ u', if nb u u' then hh K Q univ wt u' else 0

lemma hh_sum (wt : V → ℝ≥0) (u : V) :
    hh K Q univ wt u = ∑ i : Fin b, ∑ X : V × Fin b, (Q : ℝ≥0∞) ^ 2 * wt X.1 * cr K (dl X + dl (u, i)) := by
  unfold hh GG
  simp only [Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset (Fin b)))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [add_comm (dl (u, i))]; ring

/-- The factor of one leg after the switching. -/
noncomputable def leg (J : ℝ≥0) (wt : V → ℝ≥0) (u : V) (a Y : V × Fin b) : ℝ≥0∞ :=
  (if nb u a.1 then 4 * (J : ℝ≥0∞) * Q ^ 2 else 0) * (wt Y.1 * cr K (dl a + dl Y))

lemma leg_sum (wt : V → ℝ≥0) (u : V) : ∑ a : V × Fin b, ∑ Y : V × Fin b, leg K Q nb J wt u a Y = 4 * J * RN K Q nb wt u := by
  unfold RN leg
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u' _ => ?_
  split_ifs with h
  · rw [hh_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun Y _ => ?_
    rw [add_comm (dl (u', i))]; ring
  · simp

lemma fub {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] (f : I → I → ℝ≥0∞) (g : A → B → ℝ≥0∞) :
    ∑ Y, ∑ T, ∑ i, ∑ a, ∑ i', ∑ c, f i i' * (g a Y * g c T) = (∑ i, ∑ i', f i i') * ((∑ a, ∑ Y, g a Y) * ∑ a, ∑ Y, g a Y) := by
  have h : ∀ Y T, ∑ i, ∑ a, ∑ i', ∑ c, f i i' * (g a Y * g c T) = (∑ i, ∑ i', f i i') * ((∑ a, g a Y) * ∑ c, g c T) := fun Y T => by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun i' _ => ?_
    rw [sum_mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_sum]
  simp only [h]
  rw [sum_comm (γ := A), sum_mul_sum, mul_sum]
  exact sum_congr rfl fun Y _ => by rw [mul_sum]

/-- The sum over the four spins. -/
noncomputable def SS (w₁ w₂ w₃ : V → ℝ≥0)
    (Φ : V × Fin b → V × Fin b → V × Fin b → V × Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ X, ∑ Z', ∑ Y, ∑ T, (Q : ℝ≥0∞) ^ 4 * w₁ X.1 * w₂ Z'.1 * w₃ Y.1 * w₃ T.1
    * ep K (dl X + dl Y) 0 fun n n₃ => ep K (dl Z' + dl T) 0 fun n₂ n₄ => Φ X Z' Y T (n + n₃) (n₂ + n₄)

section
variable {w₁ w₂ w₃ : V → ℝ≥0}
  {Φ Φ' : V × Fin b → V × Fin b → V × Fin b → V × Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞}

lemma SS_mono (h : ∀ X Z' Y T m m', con (pos univ m) X Y → con (pos univ m') Z' T → Φ X Z' Y T m m' ≤ Φ' X Z' Y T m m') :
    SS K Q w₁ w₂ w₃ Φ ≤ SS K Q w₁ w₂ w₃ Φ' :=
  sum_le_sum fun X _ => sum_le_sum fun Z' _ => sum_le_sum fun Y _ => sum_le_sum fun T _ =>
    mul_le_mul_right (ep_mono K fun _ _ h1 _ => ep_mono K fun _ _ h2 _ => h X Z' Y T _ _ (src_con h1) (src_con h2)) _

lemma SS_add : SS K Q w₁ w₂ w₃ (fun X Z' Y T m m' => Φ X Z' Y T m m' + Φ' X Z' Y T m m') = SS K Q w₁ w₂ w₃ Φ + SS K Q w₁ w₂ w₃ Φ' := by
  unfold SS
  simp only [ep_add, mul_add, sum_add_distrib]

lemma SS_mulc (c : ℝ≥0∞) : SS K Q w₁ w₂ w₃ (fun X Z' Y T m m' => c * Φ X Z' Y T m m') = c * SS K Q w₁ w₂ w₃ Φ := by
  unfold SS
  simp only [ep_mulc, mul_sum]
  exact sum_congr rfl fun X _ => sum_congr rfl fun Z' _ => sum_congr rfl fun Y _ => sum_congr rfl fun T _ => by ring

lemma SS_sum {α : Type*} (s : Finset α) (Ψ : α → V × Fin b → V × Fin b → V × Fin b → V × Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    SS K Q w₁ w₂ w₃ (fun X Z' Y T m m' => ∑ k ∈ s, Ψ k X Z' Y T m m') = ∑ k ∈ s, SS K Q w₁ w₂ w₃ (Ψ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := SS_mulc K Q (w₁ := w₁) (w₂ := w₂) (w₃ := w₃) (Φ := fun _ _ _ _ _ _ => 0) 0
    simpa using this
  | insert a s ha ih => simp only [sum_insert ha, SS_add, ih]

lemma SS_fst (w₀ : V → ℝ≥0) : SS K Q (fun x => w₀ x + w₁ x) w₂ w₃ Φ = SS K Q w₀ w₂ w₃ Φ + SS K Q w₁ w₂ w₃ Φ := by
  unfold SS
  simp only [ENNReal.coe_add, mul_add, add_mul, sum_add_distrib]

lemma SS_snd (w₀ : V → ℝ≥0) : SS K Q w₁ (fun x => w₀ x + w₂ x) w₃ Φ = SS K Q w₁ w₀ w₃ Φ + SS K Q w₁ w₂ w₃ Φ := by
  unfold SS
  simp only [ENNReal.coe_add, mul_add, add_mul, sum_add_distrib]

end

variable {K Q nb}

open Classical in
/-- `u` is met by both clusters, and differs from the ends `Y`, `T`. -/
noncomputable def Meet (u : V) (X Z' Y T : V × Fin b) (m m' : Sym2 (V × Fin b) → ℕ) : ℝ≥0∞ :=
  if Y.1 ≠ u ∧ T.1 ≠ u ∧ (∃ j, con (pos univ m) X (u, j)) ∧ ∃ j, con (pos univ m') Z' (u, j) then 1 else 0

open Classical in
/-- The averaged law after the switching. -/
noncomputable def AA (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (w₁ w₂ : V → ℝ≥0) (u : V) (R : Finset V) : ℝ≥0∞ :=
  ∑ i : Fin b, ∑ i' : Fin b, ∑ X : V × Fin b, ∑ Z' : V × Fin b, (Q : ℝ≥0∞) ^ 4 * w₁ X.1 * w₂ Z'.1
    * ep K (dl X + dl (u, i)) 0 fun n n' => ep K (dl Z' + dl (u, i')) 0 fun k k' => if Av R (u, i) (u, i') (n + n') (k + k') then 1 else 0

lemma AA_le (w₁ w₂ : V → ℝ≥0) (u : V) (R : Finset V) : AA K Q w₁ w₂ u R ≤ hh K Q univ w₁ u * hh K Q univ w₂ u := by
  classical
  rw [hh_sum, hh_sum, sum_mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun i' _ => ?_
  rw [sum_mul_sum]
  refine sum_le_sum fun X _ => sum_le_sum fun Z' _ => ?_
  have h : ep K (dl X + dl (u, i)) 0 (fun n n' => ep K (dl Z' + dl (u, i')) 0 fun k k' => if Av R (u, i) (u, i') (n + n') (k + k') then 1 else 0)
      ≤ cr K (dl Z' + dl (u, i')) * cr K (dl X + dl (u, i)) := by
    refine (ep_mono' K (Ψ' := fun _ _ => cr K (dl Z' + dl (u, i')) * 1) fun n n' => ?_).trans_eq ?_
    · refine (ep_mono' K (Ψ' := fun _ _ => 1) fun k k' => ite_one_le _).trans_eq ?_
      rw [ep_one, cr_zero]
    · rw [ep_mulc, ep_one, cr_zero, mul_one]
  exact (mul_le_mul_right h _).trans_eq (by ring)

open Classical in
/-- **Coarse switching for both pairs, and removal of the sources of `n₃`, `n₄`.** -/
theorem hit_av (hK : Near K Q nb J) (w₁ w₂ w : V → ℝ≥0) (u : V) (R : Finset V) :
    SS K Q w₁ w₂ w (fun X Z' Y T m m' => Meet u X Z' Y T m m' * if Av R X Z' m m' then 1 else 0)
      ≤ 16 * (J : ℝ≥0∞) ^ 2 * RN K Q nb w u ^ 2 * AA K Q w₁ w₂ u R := by
  set I : V × Fin b → V × Fin b → Fin b → Fin b → ℝ≥0∞ := fun X Z' i i' => ep K (dl X + dl (u, i)) 0 fun n n' =>
    ep K (dl Z' + dl (u, i')) 0 fun k k' => if Av R (u, i) (u, i') (n + n') (k + k') then 1 else 0 with hI
  set κ : V × Fin b → ℝ≥0∞ := fun a => if nb u a.1 then 4 * (J : ℝ≥0∞) * Q ^ 2 else 0 with hκ
  -- for given spins
  have pt : ∀ X Z' Y T : V × Fin b, ep K (dl X + dl Y) 0 (fun n n₃ => ep K (dl Z' + dl T) 0 fun n₂ n₄ =>
        Meet u X Z' Y T (n + n₃) (n₂ + n₄) * if Av R X Z' (n + n₃) (n₂ + n₄) then 1 else 0)
      ≤ ∑ i, ∑ a', ∑ i', ∑ c', κ a' * κ c' * (cr K (dl a' + dl Y) * cr K (dl c' + dl T) * I X Z' i i') := fun X Z' Y T => by
    by_cases kY : Y.1 = u
    · refine le_trans (le_of_eq ?_) zero_le
      have : (fun n n₃ : Sym2 (V × Fin b) → ℕ => ep K (dl Z' + dl T) 0 fun n₂ n₄ =>
          Meet u X Z' Y T (n + n₃) (n₂ + n₄) * if Av R X Z' (n + n₃) (n₂ + n₄) then 1 else 0) = fun _ _ => 0 * 1 := by
        funext n n₃
        have : (fun n₂ n₄ : Sym2 (V × Fin b) → ℕ => Meet u X Z' Y T (n + n₃) (n₂ + n₄) * if Av R X Z' (n + n₃) (n₂ + n₄) then (1:ℝ≥0∞) else 0)
            = fun _ _ => 0 * 1 := by funext n₂ n₄; simp [Meet, kY]
        rw [this, ep_mulc, zero_mul, zero_mul]
      rw [this, ep_mulc, zero_mul]
    by_cases kT : T.1 = u
    · refine le_trans (le_of_eq ?_) zero_le
      have : (fun n n₃ : Sym2 (V × Fin b) → ℕ => ep K (dl Z' + dl T) 0 fun n₂ n₄ =>
          Meet u X Z' Y T (n + n₃) (n₂ + n₄) * if Av R X Z' (n + n₃) (n₂ + n₄) then 1 else 0) = fun _ _ => 0 * 1 := by
        funext n n₃
        have : (fun n₂ n₄ : Sym2 (V × Fin b) → ℕ => Meet u X Z' Y T (n + n₃) (n₂ + n₄) * if Av R X Z' (n + n₃) (n₂ + n₄) then (1:ℝ≥0∞) else 0)
            = fun _ _ => 0 * 1 := by funext n₂ n₄; simp [Meet, kT]
        rw [this, ep_mulc, zero_mul, zero_mul]
      rw [this, ep_mulc, zero_mul]
    set E : (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞ := fun m m' => if Av R X Z' m m' then 1 else 0 with hE
    -- the first pair
    have s1 : ep K (dl X + dl Y) 0 (fun n n₃ => ep K (dl Z' + dl T) 0 fun n₂ n₄ => Meet u X Z' Y T (n + n₃) (n₂ + n₄) * E (n + n₃) (n₂ + n₄))
        ≤ ep K (dl X + dl Y) 0 fun n n₃ => (if ∃ j, con (pos univ (n + n₃)) X (u, j) then 1 else 0)
          * ep K (dl Z' + dl T) 0 fun n₂ n₄ => (if ∃ j, con (pos univ (n₂ + n₄)) Z' (u, j) then 1 else 0) * E (n + n₃) (n₂ + n₄) := by
      refine ep_mono' K fun n n₃ => ?_
      rw [← ep_mulc]
      refine ep_mono' K fun n₂ n₄ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      unfold Meet
      by_cases q1 : ∃ j, con (pos univ (n + n₃)) X (u, j)
      · by_cases q2 : ∃ j, con (pos univ (n₂ + n₄)) Z' (u, j)
        · rw [ite_eq_left q1, ite_eq_left q2, one_mul]; exact ite_one_le _
        · rw [ite_eq_right fun h => q2 h.2.2.2]; exact zero_le
      · rw [ite_eq_right fun h => q1 h.2.2.1]; exact zero_le
    refine s1.trans ((csw K hK X Y kY fun m => ep K (dl Z' + dl T) 0 fun n₂ n₄ =>
      (if ∃ j, con (pos univ (n₂ + n₄)) Z' (u, j) then 1 else 0) * E m (n₂ + n₄)).trans ?_)
    refine sum_le_sum fun i _ => sum_le_sum fun a' _ => ?_
    -- the second pair
    have s2 : ∀ m, ep K (dl Z' + dl T) 0 (fun n₂ n₄ => (if ∃ j, con (pos univ (n₂ + n₄)) Z' (u, j) then 1 else 0) * E m (n₂ + n₄))
        ≤ ∑ i', ∑ c', κ c' * ep K (dl Z' + dl (u, i')) (dl c' + dl T) fun k k' => E m (k + k' + un s((u, i'), c')) := fun m => csw K hK Z' T kT (E m)
    refine (mul_le_mul_right (ep_mono' K fun n n' => s2 _) _).trans ?_
    rw [ep_sum, mul_sum]
    refine sum_le_sum fun i' _ => ?_
    rw [ep_sum, mul_sum]
    refine sum_le_sum fun c' _ => ?_
    rw [ep_mulc, ← mul_assoc]
    exact mul_le_mul_right (drop_two K R X (u, i) a' Y Z' (u, i') c' T) _
  calc _ ≤ ∑ X, ∑ Z', ∑ Y, ∑ T, (Q : ℝ≥0∞) ^ 4 * w₁ X.1 * w₂ Z'.1 * w Y.1 * w T.1
          * ∑ i, ∑ a', ∑ i', ∑ c', κ a' * κ c' * (cr K (dl a' + dl Y) * cr K (dl c' + dl T) * I X Z' i i') :=
        sum_le_sum fun X _ => sum_le_sum fun Z' _ => sum_le_sum fun Y _ => sum_le_sum fun T _ => mul_le_mul_right (pt X Z' Y T) _
    _ = ∑ X : V × Fin b, ∑ Z' : V × Fin b, (∑ i, ∑ i', (Q : ℝ≥0∞) ^ 4 * w₁ X.1 * w₂ Z'.1 * I X Z' i i') * ((4 * J * RN K Q nb w u) * (4 * J * RN K Q nb w u)) := by
        refine sum_congr rfl fun X _ => sum_congr rfl fun Z' _ => ?_
        rw [← leg_sum, ← fub]
        refine sum_congr rfl fun Y _ => sum_congr rfl fun T _ => ?_
        simp only [mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun a' _ => sum_congr rfl fun i' _ => sum_congr rfl fun c' _ => ?_
        unfold leg
        change _ = _ * (κ a' * _ * (κ c' * _))
        ring
    _ = (∑ X : V × Fin b, ∑ Z' : V × Fin b, ∑ i, ∑ i', (Q : ℝ≥0∞) ^ 4 * w₁ X.1 * w₂ Z'.1 * I X Z' i i') * ((4 * J * RN K Q nb w u) * (4 * J * RN K Q nb w u)) := by
        simp only [← sum_mul]
    _ = AA K Q w₁ w₂ u R * ((4 * J * RN K Q nb w u) * (4 * J * RN K Q nb w u)) := by
        congr 1
        unfold AA
        have e1 : ∀ X : V × Fin b, ∑ Z' : V × Fin b, ∑ i, ∑ i', (Q : ℝ≥0∞) ^ 4 * w₁ X.1 * w₂ Z'.1 * I X Z' i i'
            = ∑ i, ∑ i', ∑ Z' : V × Fin b, (Q : ℝ≥0∞) ^ 4 * w₁ X.1 * w₂ Z'.1 * I X Z' i i' := fun X => by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
        simp only [e1]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by ring

/-- **The plain tree bound at one site.** -/
lemma plain (hK : Near K Q nb J) (w₁ w₂ w : V → ℝ≥0) (u : V) :
    SS K Q w₁ w₂ w (Meet u) ≤ 16 * (J : ℝ≥0∞) ^ 2 * RN K Q nb w u ^ 2 * (hh K Q univ w₁ u * hh K Q univ w₂ u) := by
  classical
  refine le_trans (SS_mono K Q fun X Z' Y T m m' _ _ => ?_) ((hit_av hK w₁ w₂ w u ∅).trans (mul_le_mul_right (AA_le w₁ w₂ u ∅) _))
  have : Av ∅ X Z' m m' := fun v hv => absurd hv (notMem_empty v)
  rw [ite_eq_left this, mul_one]

set_option maxHeartbeats 1000000 in
open Classical in
/-- Coarse switching for one pair. -/
lemma one_pair (hK : Near K Q nb J) (w : V → ℝ≥0) (u : V) :
    ∑ X : V × Fin b, ∑ Y : V × Fin b, (Q : ℝ≥0∞) ^ 2 * w X.1 * w Y.1 * ep K (dl X + dl Y) 0 (fun n n' =>
        if Y.1 ≠ u ∧ ∃ j, con (pos univ (n + n')) X (u, j) then 1 else 0)
      ≤ 4 * J * (hh K Q univ w u * RN K Q nb w u) := by
  have pt : ∀ X Y : V × Fin b, ep K (dl X + dl Y) 0 (fun n n' => if Y.1 ≠ u ∧ ∃ j, con (pos univ (n + n')) X (u, j) then 1 else 0)
      ≤ ∑ i : Fin b, ∑ a', (if nb u a'.1 then 4 * (J : ℝ≥0∞) * Q ^ 2 else 0) * (cr K (dl X + dl (u, i)) * cr K (dl a' + dl Y)) := fun X Y => by
    by_cases kY : Y.1 = u
    · refine le_trans (le_of_eq ?_) zero_le
      have : (fun n n' : Sym2 (V × Fin b) → ℕ => if Y.1 ≠ u ∧ ∃ j, con (pos univ (n + n')) X (u, j) then (1:ℝ≥0∞) else 0) = fun _ _ => 0 * 1 := by
        funext n n'; simp [kY]
      rw [this, ep_mulc, zero_mul]
    · have c := csw K hK X Y kY fun _ => 1
      simp only [ep_one, mul_one] at c
      refine le_trans (ep_mono' K fun n n' => ?_) c
      by_cases q : ∃ j, con (pos univ (n + n')) X (u, j)
      · rw [ite_eq_left q]; exact ite_one_le _
      · rw [ite_eq_right fun h => q h.2]; exact zero_le
  calc _ ≤ ∑ X : V × Fin b, ∑ Y : V × Fin b, (Q : ℝ≥0∞) ^ 2 * w X.1 * w Y.1
          * ∑ i : Fin b, ∑ a', (if nb u a'.1 then 4 * (J : ℝ≥0∞) * Q ^ 2 else 0) * (cr K (dl X + dl (u, i)) * cr K (dl a' + dl Y)) :=
        sum_le_sum fun X _ => sum_le_sum fun Y _ => mul_le_mul_right (pt X Y) _
    _ = ∑ X : V × Fin b, (∑ i : Fin b, (Q : ℝ≥0∞) ^ 2 * w X.1 * cr K (dl X + dl (u, i))) * ∑ a', ∑ Y, leg K Q nb J w u a' Y := by
        refine sum_congr rfl fun X _ => ?_
        rw [sum_comm (s := (univ : Finset (V × Fin b))) (t := (univ : Finset (V × Fin b))) (f := fun a' Y => leg K Q nb J w u a' Y), mul_sum]
        refine sum_congr rfl fun Y _ => ?_
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun a' _ => by unfold leg; ring
    _ = _ := by
        rw [← sum_mul, leg_sum, sum_comm, ← hh_sum]; ring

/-- Row sums of one pair. -/
noncomputable def rr (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (w : V → ℝ≥0) (X : V × Fin b) : ℝ≥0∞ :=
  ∑ Y : V × Fin b, (Q : ℝ≥0∞) ^ 2 * w Y.1 * cr K (dl X + dl Y)

lemma rr_sum (w : V → ℝ≥0) (u : V) : ∑ i : Fin b, rr K Q w (u, i) = hh K Q univ w u := by
  rw [hh_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun Y _ => by rw [add_comm]

/-- A weight `F` at the site of one of the four points. -/
lemma row_F (w : V → ℝ≥0) (F : V → ℝ≥0∞) : ∑ X : V × Fin b, (w X.1 : ℝ≥0∞) * F X.1 * rr K Q w X = ∑ x, w x * F x * hh K Q univ w x := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← rr_sum, mul_sum]

open Classical in
/-- **Coinciding points.** -/
lemma coin (w : V → ℝ≥0) : ∑ X : V × Fin b, ∑ Z' : V × Fin b, ∑ Y : V × Fin b, ∑ T : V × Fin b,
      (Q : ℝ≥0∞) ^ 4 * w X.1 * w Z'.1 * w Y.1 * w T.1 * ((if X.1 = Z'.1 then 1 else 0) * (cr K (dl X + dl Y) * cr K (dl Z' + dl T)))
    = ∑ x, (w x : ℝ≥0∞) ^ 2 * hh K Q univ w x ^ 2 := by
  have h : ∀ X Z' : V × Fin b, ∑ Y : V × Fin b, ∑ T : V × Fin b,
      (Q : ℝ≥0∞) ^ 4 * w X.1 * w Z'.1 * w Y.1 * w T.1 * ((if X.1 = Z'.1 then 1 else 0) * (cr K (dl X + dl Y) * cr K (dl Z' + dl T)))
      = if X.1 = Z'.1 then (w X.1 * rr K Q w X) * (w Z'.1 * rr K Q w Z') else 0 := fun X Z' => by
    split_ifs with k
    · unfold rr
      rw [mul_sum, mul_sum, sum_mul_sum]
      exact sum_congr rfl fun Y _ => sum_congr rfl fun T _ => by ring
    · simp
  simp only [h]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have e : ∀ i : Fin b, ∑ z, ∑ j : Fin b, (if x = z then ((w x : ℝ≥0∞) * rr K Q w (x, i)) * (w z * rr K Q w (z, j)) else 0)
      = ∑ j : Fin b, ((w x : ℝ≥0∞) * rr K Q w (x, i)) * (w x * rr K Q w (x, j)) := fun i => by
    rw [sum_eq_single x]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  simp only [e]
  rw [← sum_mul_sum, ← mul_sum, rr_sum]; ring

end DSTriviality.Current
