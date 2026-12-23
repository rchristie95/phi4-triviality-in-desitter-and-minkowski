import DSTriviality.TreeSums

/-!
# The cases in the proof of `thm:tree`

* `coin_all`: the six ways in which two of the four points coincide.
* `ends`: the tree passes through one of the four points.
* `few_far`, `few_all`: few annuli around `u`.
* `cases_le`: one of the cases occurs.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} {K : Sym2 (V × Fin b) → ℝ≥0} {Q : ℝ≥0} {J : ℝ≥0} {nb : V → V → Prop} [DecidableRel nb]

/-! ## Coinciding points -/

section
variable {A : Type*} [Fintype A] (f : A → A → A → A → ℝ≥0∞)

lemma s12 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := sum_comm
lemma s23 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := sum_congr rfl fun _ _ => sum_comm
lemma s34 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

end

/-- The weight of four spins. -/
noncomputable def wq (Q : ℝ≥0) (w : V → ℝ≥0) (X Z' Y T : V × Fin b) : ℝ≥0∞ := (Q : ℝ≥0∞) ^ 4 * w X.1 * w Z'.1 * w Y.1 * w T.1

/-- `[x = y]`. -/
def eqv (X Y : V × Fin b) : ℝ≥0∞ := if X.1 = Y.1 then 1 else 0

lemma eqv_comm (X Y : V × Fin b) : eqv X Y = eqv Y X := by unfold eqv; simp only [eq_comm]

variable (K Q) in
/-- The terms for coinciding points. -/
noncomputable def cq (X Z' Y T : V × Fin b) : ℝ≥0∞ :=
  (eqv X Z' + eqv X T + eqv Y Z' + eqv Y T) * (cr K (dl X + dl Y) * cr K (dl Z' + dl T))
    + (eqv X Y + eqv Z' T) * (cr K (dl X + dl Z') * cr K (dl Y + dl T))

lemma coin_all (w : V → ℝ≥0) : ∑ X : V × Fin b, ∑ Z' : V × Fin b, ∑ Y : V × Fin b, ∑ T : V × Fin b, wq Q w X Z' Y T * cq K X Z' Y T
    = 6 * ∑ x, (w x : ℝ≥0∞) ^ 2 * hh K Q univ w x ^ 2 := by
  have c := coin (K := K) (Q := Q) w
  set C := ∑ x, (w x : ℝ≥0∞) ^ 2 * hh K Q univ w x ^ 2
  have c' : ∑ X : V × Fin b, ∑ Z' : V × Fin b, ∑ Y : V × Fin b, ∑ T : V × Fin b,
      wq Q w X Z' Y T * (eqv X Z' * (cr K (dl X + dl Y) * cr K (dl Z' + dl T))) = C := by
    rw [← c]
    refine sum_congr rfl fun X _ => sum_congr rfl fun Z' _ => sum_congr rfl fun Y _ => sum_congr rfl fun T _ => ?_
    unfold wq eqv
    congr
  have c2 : ∑ X : V × Fin b, ∑ Z' : V × Fin b, ∑ Y : V × Fin b, ∑ T : V × Fin b,
      wq Q w X Z' Y T * (eqv X T * (cr K (dl X + dl Y) * cr K (dl Z' + dl T))) = C := by
    rw [s23, s34, s23, ← c']
    refine sum_congr rfl fun X _ => sum_congr rfl fun Z' _ => sum_congr rfl fun Y _ => sum_congr rfl fun T _ => ?_
    rw [add_comm (dl T)]; unfold wq; ring
  have c3 : ∑ X : V × Fin b, ∑ Z' : V × Fin b, ∑ Y : V × Fin b, ∑ T : V × Fin b,
      wq Q w X Z' Y T * (eqv Y Z' * (cr K (dl X + dl Y) * cr K (dl Z' + dl T))) = C := by
    rw [s12, s23, s12, ← c']
    refine sum_congr rfl fun X _ => sum_congr rfl fun Z' _ => sum_congr rfl fun Y _ => sum_congr rfl fun T _ => ?_
    rw [add_comm (dl Y)]; unfold wq; ring
  have c4 : ∑ X : V × Fin b, ∑ Z' : V × Fin b, ∑ Y : V × Fin b, ∑ T : V × Fin b,
      wq Q w X Z' Y T * (eqv Y T * (cr K (dl X + dl Y) * cr K (dl Z' + dl T))) = C := by
    rw [s23, s34, s12, s23, ← c']
    refine sum_congr rfl fun X _ => sum_congr rfl fun Z' _ => sum_congr rfl fun Y _ => sum_congr rfl fun T _ => ?_
    rw [add_comm (dl Y), add_comm (dl T)]; unfold wq; ring
  have c5 : ∑ X : V × Fin b, ∑ Z' : V × Fin b, ∑ Y : V × Fin b, ∑ T : V × Fin b,
      wq Q w X Z' Y T * (eqv X Y * (cr K (dl X + dl Z') * cr K (dl Y + dl T))) = C := by
    rw [s23, ← c']
    refine sum_congr rfl fun X _ => sum_congr rfl fun Z' _ => sum_congr rfl fun Y _ => sum_congr rfl fun T _ => ?_
    unfold wq; ring
  have c6 : ∑ X : V × Fin b, ∑ Z' : V × Fin b, ∑ Y : V × Fin b, ∑ T : V × Fin b,
      wq Q w X Z' Y T * (eqv Z' T * (cr K (dl X + dl Z') * cr K (dl Y + dl T))) = C := by
    rw [s12, s34, s23, ← c']
    refine sum_congr rfl fun X _ => sum_congr rfl fun Z' _ => sum_congr rfl fun Y _ => sum_congr rfl fun T _ => ?_
    rw [add_comm (dl Y), add_comm (dl T)]; unfold wq; ring
  have e : ∀ X Z' Y T : V × Fin b, wq Q w X Z' Y T * cq K X Z' Y T
      = wq Q w X Z' Y T * (eqv X Z' * (cr K (dl X + dl Y) * cr K (dl Z' + dl T)))
        + wq Q w X Z' Y T * (eqv X T * (cr K (dl X + dl Y) * cr K (dl Z' + dl T)))
        + wq Q w X Z' Y T * (eqv Y Z' * (cr K (dl X + dl Y) * cr K (dl Z' + dl T)))
        + wq Q w X Z' Y T * (eqv Y T * (cr K (dl X + dl Y) * cr K (dl Z' + dl T)))
        + wq Q w X Z' Y T * (eqv X Y * (cr K (dl X + dl Z') * cr K (dl Y + dl T)))
        + wq Q w X Z' Y T * (eqv Z' T * (cr K (dl X + dl Z') * cr K (dl Y + dl T))) := fun X Z' Y T => by unfold cq; ring
  simp only [e, sum_add_distrib, c', c2, c3, c4, c5, c6]
  ring

/-! ## The tree passes through one of the four points -/

open Classical in
/-- The cluster of `X` meets the block of `u ≠ y`. -/
noncomputable def Pas (u : V) (X Y : V × Fin b) (m : Sym2 (V × Fin b) → ℕ) : ℝ≥0∞ := if Y.1 ≠ u ∧ ∃ j, con (pos univ m) X (u, j) then 1 else 0

section
variable (w : V → ℝ≥0) (f : V × Fin b → V × Fin b → V × Fin b → V × Fin b → V)

lemma SS_snd_only (g : V × Fin b → V × Fin b → V) :
    SS K Q w w w (fun X Z' Y T _ m' => Pas (g X Y) Z' T m')
      = ∑ X, ∑ Y, (Q : ℝ≥0∞) ^ 2 * w X.1 * w Y.1 * cr K (dl X + dl Y)
        * ∑ Z' : V × Fin b, ∑ T : V × Fin b, (Q : ℝ≥0∞) ^ 2 * w Z'.1 * w T.1 * ep K (dl Z' + dl T) 0 fun n n' => Pas (g X Y) Z' T (n + n') := by
  unfold SS
  refine sum_congr rfl fun X _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun Z' _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  have : ep K (dl X + dl Y) 0 (fun _ _ => ep K (dl Z' + dl T) 0 fun n₂ n₄ => Pas (g X Y) Z' T (n₂ + n₄))
      = (ep K (dl Z' + dl T) 0 fun n₂ n₄ => Pas (g X Y) Z' T (n₂ + n₄)) * cr K (dl X + dl Y) := by
    have h := ep_mulc K (dl X + dl Y) 0 (ep K (dl Z' + dl T) 0 fun n₂ n₄ => Pas (g X Y) Z' T (n₂ + n₄)) fun _ _ => 1
    rw [ep_one, cr_zero, mul_one] at h
    simpa only [mul_one] using h
  rw [this]; ring

lemma SS_fst_only (g : V × Fin b → V × Fin b → V) :
    SS K Q w w w (fun X Z' Y T m _ => Pas (g Z' T) X Y m) = SS K Q w w w fun X Z' Y T _ m' => Pas (g X Y) Z' T m' := by
  have : SS K Q w w w (fun X Z' Y T m _ => Pas (g Z' T) X Y m)
      = ∑ X, ∑ Z' : V × Fin b, ∑ Y, ∑ T : V × Fin b, (Q : ℝ≥0∞) ^ 4 * w X.1 * w Z'.1 * w Y.1 * w T.1
          * ep K (dl Z' + dl T) 0 fun _ _ => ep K (dl X + dl Y) 0 fun n n₃ => Pas (g Z' T) X Y (n + n₃) := by
    unfold SS
    exact sum_congr rfl fun X _ => sum_congr rfl fun Z' _ => sum_congr rfl fun Y _ => sum_congr rfl fun T _ => by rw [ep_swap]
  rw [this, s12, s34]
  unfold SS
  exact sum_congr rfl fun X _ => sum_congr rfl fun Z' _ => sum_congr rfl fun Y _ => sum_congr rfl fun T _ => by ring

lemma end_x (hK : Near K Q nb J) :
    SS K Q w w w (fun X Z' _ T _ m' => Pas X.1 Z' T m') ≤ 4 * J * ∑ x, w x * hh K Q univ w x ^ 2 * RN K Q nb w x := by
  rw [SS_snd_only w fun X _ => X.1]
  have h := row_F (K := K) (Q := Q) w fun x => 4 * J * (hh K Q univ w x * RN K Q nb w x)
  calc _ ≤ ∑ X : V × Fin b, ∑ Y : V × Fin b, (Q : ℝ≥0∞) ^ 2 * w X.1 * w Y.1 * cr K (dl X + dl Y) * (4 * J * (hh K Q univ w X.1 * RN K Q nb w X.1)) :=
        sum_le_sum fun X _ => sum_le_sum fun Y _ => mul_le_mul_right (one_pair hK w X.1) _
    _ = ∑ X : V × Fin b, (w X.1 : ℝ≥0∞) * (4 * J * (hh K Q univ w X.1 * RN K Q nb w X.1)) * rr K Q w X := by
        refine sum_congr rfl fun X _ => ?_
        unfold rr
        rw [mul_sum]
        exact sum_congr rfl fun Y _ => by ring
    _ = _ := by
        rw [h, mul_sum]
        exact sum_congr rfl fun x _ => by ring

lemma end_y (hK : Near K Q nb J) :
    SS K Q w w w (fun _ Z' Y T _ m' => Pas Y.1 Z' T m') ≤ 4 * J * ∑ x, w x * hh K Q univ w x ^ 2 * RN K Q nb w x := by
  refine le_trans (le_of_eq ?_) (end_x w hK)
  rw [SS_snd_only w fun _ Y => Y.1, SS_snd_only w fun X _ => X.1, sum_comm]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  rw [add_comm (dl X)]; ring

/-- **The tree passes through one of the four points.** -/
lemma ends (hK : Near K Q nb J) :
    SS K Q w w w (fun X Z' Y T m m' => Pas X.1 Z' T m' + Pas Y.1 Z' T m' + Pas Z'.1 X Y m + Pas T.1 X Y m)
      ≤ 16 * J * ∑ x, w x * hh K Q univ w x ^ 2 * RN K Q nb w x := by
  rw [SS_add, SS_add, SS_add, SS_fst_only w fun Z' _ => Z'.1, SS_fst_only w fun _ T => T.1]
  refine (add_le_add (add_le_add (add_le_add (end_x w hK) (end_y w hK)) (end_x w hK)) (end_y w hK)).trans_eq (by ring)

end

/-! ## Few annuli -/

/-- The sites in the annuli around `u` with index in `s`. -/
def Rs (p : V → Z4) (ℓ : ℕ → ℕ) (u : V) (s : Finset ℕ) : Finset V := {v | ∃ k ∈ s, ℓ k ≤ nrm (p v - p u) ∧ nrm (p v - p u) ≤ ℓ (k + 1)}

lemma av_all {p : V → Z4} {ℓ : ℕ → ℕ} {u : V} {s : Finset ℕ} {X Z' : V × Fin b} {m m' : Sym2 (V × Fin b) → ℕ} :
    (∀ k ∈ s, Av (Rs p ℓ u {k}) X Z' m m') ↔ Av (Rs p ℓ u s) X Z' m m' := by
  simp only [Av, Rs, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left]
  exact ⟨fun h v ⟨k, hk, a⟩ => h k hk v a, fun h k hk v a => h v ⟨k, hk, a⟩⟩

lemma nn_sub {v w : Z4} (u : Z4) (h : nn (v - u) (w - u)) : nn v w := by
  obtain ⟨i, e, he⟩ := h
  refine ⟨i, e, ?_⟩
  funext j
  have := congrFun he j
  by_cases k : j = i
  · subst k; simp only [Function.update_self, Pi.sub_apply] at this ⊢; linarith
  · simp only [Function.update_of_ne k, Pi.sub_apply] at this ⊢; linarith

lemma nn_sub' {v w : Z4} (u : Z4) (h : nn v w) : nn (v - u) (w - u) := nn_sub (-u) (by simpa using h)

section
variable {p : V → Z4} {G₀ : Z4 → ℝ} {L : ℕ} {η C₁ c₂ P c₀ c₅ c₆ : ℝ}

open Classical in
/-- The averaged law misses all annuli in `s` with small probability. -/
theorem AA_far (hE : Exch K) (hN : Near K Q (fun v w => nn (p v) (p w)) J) (hp : Function.Injective p) (R : Crit G₀ J P c₀ c₅ c₆)
    {u : V} (hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v - p u = z) (A : Prop4 (fun v => p v - p u) K Q J G₀ L η C₁ c₂)
    {Δ : ℝ} (hΔ : 2 * (1 + 32 * c₆) * (1 + 16 * c₆) ≤ Δ) {ℓ : ℕ → ℕ} {T : ℕ} (S : Scales G₀ Δ L ℓ T) (hΔ1 : 1 < Δ)
    (h1 : 1 ≤ T → 2 ≤ ℓ 1) (gr : ∀ k, 1 ≤ k → k < T → ℓ k ^ (768 * 128 + 1) ≤ ℓ (k + 1))
    (big : ∀ k, 2 ≤ k → k < T → 47775744 * 66 * C₁ ^ 2 ≤ cInt c₆ * 2 * ℓ k)
    (err : ∀ k, 2 ≤ k → k < T → cThm C₁ c₂ P c₀ c₅ 2 4 * (1 / √(Real.log (ℓ k - 1 : ℕ)) + √η) ≤ cInt c₆ * (1 - cInt c₆) ^ k)
    {wf : V → ℝ≥0} (hw : ∀ y, wf y ≠ 0 → L < nrm (p y - p u))
    (H2 : ∀ x v, 2 * nrm (p x - p u) ≤ L → 2 * nrm (p v - p u) ≤ L → |(hh K Q univ wf x).toReal / (hh K Q univ wf v).toReal - 1| ≤ η)
    {s : Finset ℕ} (hs : s ⊆ evs T) :
    AA K Q wf wf u (Rs p ℓ u s) ≤ hh K Q univ wf u ^ 2 * ENNReal.ofReal ((1 - cInt c₆) ^ s.card) := by
  by_cases h0 : hh K Q univ wf u = 0
  · refine (AA_le wf wf u _).trans ?_
    rw [h0]; simp
  · have e := EJ_nest K wf u h0 fun i i' m m' => if Av (Rs p ℓ u s) (u, i) (u, i') m m' then 1 else 0
    unfold AA
    rw [e]
    refine mul_le_mul_right ?_ _
    have hN' : Near K Q (fun v w => nn (p v - p u) (p w - p u)) J := fun x y i j hxy =>
      ⟨fun h => (hN x y i j hxy).1 (nn_sub _ h), fun h => (hN x y i j hxy).2 fun k => h (nn_sub' _ k)⟩
    have m := miss_le' (p := fun v => p v - p u) hE hN' (fun x y (h : p x - p u = p y - p u) => hp (sub_left_injective h)) hV A R hΔ S hΔ1 h1 gr big err
      (wt := fun _ => wf) (fun _ y => hw y) (fun _ => H2) (x := fun _ => u) (fun _ => sub_self _) s fun k hk => by
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 (hs hk)
        exact ⟨h2, h3, mem_range.1 h1⟩
    refine le_trans (EJ_mono K Q _ _ fun a n _ => ?_) m
    by_cases k : Av (Rs p ℓ u s) (u, a 0) (u, a 1) (n (Sum.inl 0) + n (Sum.inr 0)) (n (Sum.inl 1) + n (Sum.inr 1))
    · rw [ite_eq_left k, ite_eq_left]
      rintro j hj ⟨v, v1, v2, v3⟩
      exact k v (mem_filter.2 ⟨mem_univ _, j, hj, v1, v2⟩) ⟨v3 0, v3 1⟩
    · rw [ite_eq_right k]; exact zero_le

open Classical in
/-- Few of the annuli around `u` are met. -/
noncomputable def Few (p : V → Z4) (ℓ : ℕ → ℕ) (T : ℕ) (δ : ℝ) (u : V) (X Z' : V × Fin b) (m m' : Sym2 (V × Fin b) → ℕ) : ℝ≥0∞ :=
  if (((evs T).filter fun k => ¬ Av (Rs p ℓ u {k}) X Z' m m').card : ℝ) < δ * T then 1 else 0

open Classical in
/-- **Few annuli, far sources.** -/
theorem few_far [DecidableRel fun v w : V => nn (p v) (p w)]
    (hN : Near K Q (fun v w => nn (p v) (p w)) J) (h6 : 0 ≤ c₆) {u : V} {ℓ : ℕ → ℕ} {T : ℕ} {wf w : V → ℝ≥0}
    (h : ∀ s ⊆ evs T, AA K Q wf wf u (Rs p ℓ u s) ≤ hh K Q univ wf u ^ 2 * ENNReal.ofReal ((1 - cInt c₆) ^ s.card)) :
    SS K Q wf wf w (fun X Z' Y T' m m' => Meet u X Z' Y T' m m' * Few p ℓ T (dCl (cInt c₆)) u X Z' m m')
      ≤ 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * hh K Q univ wf u ^ 2
        * ENNReal.ofReal (2 * 2 ^ (-(dCl (cInt c₆) * T))) := by
  have f := few_ev (Ω := (V × Fin b) × (V × Fin b) × (Sym2 (V × Fin b) → ℕ) × (Sym2 (V × Fin b) → ℕ))
    (fun f => SS K Q wf wf w fun X Z' Y T' m m' => Meet u X Z' Y T' m m' * f (X, Z', m, m'))
    (fun f g hfg => SS_mono K Q fun X Z' Y T' m m' _ _ => mul_le_mul_right (hfg _) _)
    (fun t r f => le_of_eq (by
      simp only [mul_sum]
      rw [SS_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [← SS_mulc]
      congr 1
      funext X Z' Y T' m m'
      ring))
    (fun k ω => Av (Rs p ℓ u {k}) ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) (cInt_pos h6) (cInt_le h6) T
    (κ := 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * hh K Q univ wf u ^ 2) fun s hs => by
      simp only [av_all]
      refine (hit_av hN wf wf w u (Rs p ℓ u s)).trans ?_
      rw [mul_assoc _ (hh K Q univ wf u ^ 2)]
      exact mul_le_mul_right (h s hs) _
  exact f

end

/-! ## One of the cases occurs -/

open Classical in
theorem cases_le {p : V → Z4} {ℓ : ℕ → ℕ} {T : ℕ} {δ : ℝ} (U : Finset V)
    (g : U.Nonempty → (2 ≤ T → 0 < ℓ 1) ∧ (∀ j k, j ≤ k → k ≤ T → ℓ j ≤ ℓ k) ∧ ∀ k, 2 ≤ k → k < T → 2 ^ k * ℓ (k - 1) ≤ ℓ k)
    {X Z' Y T' : V × Fin b} (d : X.1 ≠ T'.1 ∧ Y.1 ≠ T'.1 ∧ Y.1 ≠ Z'.1) (m m' : Sym2 (V × Fin b) → ℕ) :
    (if Disjoint (cl X m) (cl Z' m') then (0 : ℝ≥0∞) else 1)
      ≤ (Pas X.1 Z' T' m' + Pas Y.1 Z' T' m' + Pas Z'.1 X Y m + Pas T'.1 X Y m) + ∑ u ∈ Uᶜ, Meet u X Z' Y T' m m'
        + ENNReal.ofReal (2 ^ (-(δ * T))) * ∑ u ∈ U, Meet u X Z' Y T' m m'
        + ∑ u ∈ U, Meet u X Z' Y T' m m' * Few p ℓ T δ u X Z' m m' := by
  split_ifs with k
  · exact zero_le
  set a : V → Prop := fun u => ∃ j, con (pos univ m) X (u, j)
  set c : V → Prop := fun u => ∃ j, con (pos univ m') Z' (u, j)
  obtain ⟨z, z1, z2⟩ := not_disjoint_iff.1 k
  have z1' : a z.1 := ⟨z.2, mem_cl.1 z1⟩
  have z2' : c z.1 := ⟨z.2, mem_cl.1 z2⟩
  by_cases e : c X.1 ∨ c Y.1 ∨ a Z'.1 ∨ a T'.1
  · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ zero_le) zero_le) zero_le
    rcases e with e | e | e | e
    · have : Pas X.1 Z' T' m' = 1 := ite_eq_left ⟨Ne.symm d.1, e⟩
      rw [this, add_assoc, add_assoc]; exact le_self_add
    · have : Pas Y.1 Z' T' m' = 1 := ite_eq_left ⟨Ne.symm d.2.1, e⟩
      rw [this, add_assoc, add_comm _ (1 : ℝ≥0∞), add_assoc]; exact le_self_add
    · have : Pas Z'.1 X Y m = 1 := ite_eq_left ⟨d.2.2, e⟩
      rw [this, add_right_comm]; exact le_add_self
    · have : Pas T'.1 X Y m = 1 := ite_eq_left ⟨d.2.1, e⟩
      rw [this]; exact le_add_self
  push Not at e
  have one : ∀ u, a u → c u → Meet u X Z' Y T' m m' = 1 := fun u h1 h2 =>
    ite_eq_left ⟨fun h => e.2.1 (h ▸ h2), fun h => e.2.2.2 (h ▸ h1), h1, h2⟩
  set 𝒯 : Finset V := {u | a u ∧ c u} with h𝒯
  have m𝒯 : ∀ u, u ∈ 𝒯 ↔ a u ∧ c u := fun u => by simp [h𝒯]
  by_cases k1 : ∃ u ∈ 𝒯, u ∉ U
  · obtain ⟨u, h1, h2⟩ := k1
    have h1 := (m𝒯 u).1 h1
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le zero_le ?_) zero_le) zero_le
    rw [← one u h1.1 h1.2]
    exact single_le_sum (f := fun u => Meet u X Z' Y T' m m') (fun _ _ => zero_le) (mem_compl.2 h2)
  push Not at k1
  by_cases k2 : ∃ u ∈ 𝒯, (((evs T).filter fun k => ¬ Av (Rs p ℓ u {k}) X Z' m m').card : ℝ) < δ * T
  · obtain ⟨u, h1, h2⟩ := k2
    refine le_add_of_nonneg_of_le zero_le ?_
    have h1' := (m𝒯 u).1 h1
    have : Meet u X Z' Y T' m m' * Few p ℓ T δ u X Z' m m' = 1 := by
      rw [one u h1'.1 h1'.2, one_mul]; exact ite_eq_left h2
    rw [← this]
    exact single_le_sum (f := fun u => Meet u X Z' Y T' m m' * Few p ℓ T δ u X Z' m m') (fun _ _ => zero_le) (k1 u h1)
  push Not at k2
  have zT : z.1 ∈ 𝒯 := (m𝒯 _).2 ⟨z1', z2'⟩
  obtain ⟨g1, g2, g3⟩ := g ⟨z.1, k1 _ zT⟩
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le zero_le ?_) zero_le
  have cv := cover (d := fun u v => nrm (p v - p u)) (fun x => by simp [nrm_zero]) (fun x y => nrm_sub_comm _ _)
    (fun x y z => by
      have : p z - p x = (p y - p x) - (p y - p z) := by abel
      rw [this, nrm_sub_comm (p z) (p y)]; exact nrm_sub_le _ _) g1 g2 g3 (𝒯 := 𝒯) ⟨z.1, zT⟩ (m := δ * T) fun u hu => by
      refine (k2 u hu).trans (by
        refine Nat.cast_le.2 (card_le_card fun k hk => ?_)
        obtain ⟨h1, h2⟩ := mem_filter.1 hk
        refine mem_filter.2 ⟨h1, ?_⟩
        unfold Av at h2
        push Not at h2
        obtain ⟨v, v1, v2, v3⟩ := h2
        obtain ⟨k', hk', v4⟩ := (mem_filter.1 v1).2
        rw [mem_singleton] at hk'
        exact ⟨v, (m𝒯 v).2 ⟨v2, v3⟩, hk' ▸ v4⟩)
  have s : (𝒯.card : ℝ≥0∞) ≤ ∑ u ∈ U, Meet u X Z' Y T' m m' := by
    calc (𝒯.card : ℝ≥0∞) = ∑ u ∈ 𝒯, Meet u X Z' Y T' m m' := by
          rw [sum_congr rfl fun u hu => one u ((m𝒯 u).1 hu).1 ((m𝒯 u).1 hu).2]; simp
      _ ≤ _ := sum_le_sum_of_subset fun u hu => k1 u hu
  refine le_trans ?_ (mul_le_mul_right s _)
  have : (𝒯.card : ℝ≥0∞) = ENNReal.ofReal 𝒯.card := by rw [ENNReal.ofReal_natCast]
  rw [this, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = 2 ^ (-(δ * T)) * 2 ^ (δ * T) := by rw [← Real.rpow_add (by norm_num)]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left cv (by positivity)

end DSTriviality.Current
