import DSTriviality.CoarseSwitch
import DSTriviality.Cover

/-!
# Few annuli: the last part of the proof of `thm:tree`

After coarse switching at `u` the far sources are averaged, the sources of the currents `n₃`, `n₄` are removed (`drop_two`), and
`miss_le'` applies.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

/-! ## Nested expectations -/

section
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0)

lemma ep_swap (A C B D : S → ZMod 2) (Φ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    ep K A C (fun n n' => ep K B D fun k k' => Φ n n' k k') = ep K B D fun k k' => ep K A C fun n n' => Φ n n' k k' := by
  classical
  unfold ep pr
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [_root_.tsum_comm]
  exact tsum_congr fun q => tsum_congr fun r => by ring

lemma ep_mono' {A C : S → ZMod 2} {Ψ Ψ' : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞} (h : ∀ n n', Ψ n n' ≤ Ψ' n n') :
    ep K A C Ψ ≤ ep K A C Ψ' := ep_mono K fun n n' _ _ => h n n'

lemma M_nest (A : Fin 2 ⊕ Fin 2 → S → ZMod 2) (f : (Sym2 S → ℕ) → (Sym2 S → ℕ) → (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    M K A (fun n => f (n (Sum.inl 0)) (n (Sum.inr 0)) (n (Sum.inl 1)) (n (Sum.inr 1))) * (Z inc K ∅ 0 ^ 4)⁻¹
      = ep K (A (Sum.inl 0)) (A (Sum.inr 0)) fun n n' => ep K (A (Sum.inl 1)) (A (Sum.inr 1)) fun k k' => f n n' k k' := by
  classical
  have z : (Z inc K ∅ 0 ^ 4)⁻¹ = (Z inc K ∅ 0 * Z inc K ∅ 0)⁻¹ * (Z inc K ∅ 0 * Z inc K ∅ 0)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (z_ne K)) (Or.inl (z_top K))]; congr 1; ring
  rw [M_split, z]
  unfold ep pr M2
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [← _root_.tsum_prod (f := fun (q r : (Sym2 S → ℕ) × (Sym2 S → ℕ)) => _)]
  let σ : ((Sym2 S → ℕ) × (Sym2 S → ℕ)) × ((Sym2 S → ℕ) × (Sym2 S → ℕ)) ≃ (Fin 2 → Sym2 S → ℕ) × (Fin 2 → Sym2 S → ℕ) :=
    (Equiv.prodProdProdComm _ _ _ _).trans ((finTwoArrowEquiv _).symm.prodCongr (finTwoArrowEquiv _).symm)
  rw [← σ.tsum_eq]
  refine tsum_congr fun q => ?_
  have e1 : (σ q).1 0 = q.1.1 := rfl
  have e2 : (σ q).1 1 = q.2.1 := rfl
  have e3 : (σ q).2 0 = q.1.2 := rfl
  have e4 : (σ q).2 1 = q.2.2 := rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two, Fin.forall_fin_two, e1, e2, e3, e4]
  by_cases k1 : src inc q.1.1 = A (Sum.inl 0) <;> by_cases k2 : src inc q.2.1 = A (Sum.inl 1) <;>
    by_cases k3 : src inc q.1.2 = A (Sum.inr 0) <;> by_cases k4 : src inc q.2.2 = A (Sum.inr 1) <;> simp [k1, k2, k3, k4]
  ring

end

lemma sum_two {α : Type*} [Fintype α] [DecidableEq α] (F : α → α → ℝ≥0∞) : ∑ a : Fin 2 → α, F (a 0) (a 1) = ∑ a, ∑ a', F a a' := by
  rw [← Fintype.sum_prod_type' F]
  exact Fintype.sum_equiv (finTwoArrowEquiv α) _ _ fun a => rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} (K : Sym2 (V × Fin b) → ℝ≥0) {Q J : ℝ≥0}

/-- The averaged law of the two pairs, without normalisation. -/
lemma EJ_nest (wt : V → ℝ≥0) (u : V) (h0 : hh K Q univ wt u ≠ 0)
    (f : Fin b → Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    ∑ i : Fin b, ∑ i' : Fin b, ∑ X : V × Fin b, ∑ Z' : V × Fin b, (Q : ℝ≥0∞) ^ 4 * wt X.1 * wt Z'.1
        * ep K (dl X + dl (u, i)) 0 (fun n n' => ep K (dl Z' + dl (u, i')) 0 fun k k' => f i i' (n + n') (k + k'))
      = hh K Q univ wt u ^ 2 * EJ K Q (fun _ : Fin 2 => wt) (κ := Fin 2) (fun _ => u)
          (fun a n _ => f (a 0) (a 1) (n (Sum.inl 0) + n (Sum.inr 0)) (n (Sum.inl 1) + n (Sum.inr 1))) := by
  have ht : hh K Q univ wt u ≠ ∞ := hi_ne_top K Q (fun _ : Unit => wt) () u
  set H := hh K Q univ wt u with hH
  have c := ENNReal.mul_inv_cancel h0 ht
  unfold EJ
  rw [mul_sum]
  rw [← sum_two fun i i' => ∑ X : V × Fin b, ∑ Z' : V × Fin b, (Q : ℝ≥0∞) ^ 4 * wt X.1 * wt Z'.1
        * ep K (dl X + dl (u, i)) 0 (fun n n' => ep K (dl Z' + dl (u, i')) 0 fun k k' => f i i' (n + n') (k + k'))]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, ← sum_two fun X Z' : V × Fin b => (Q : ℝ≥0∞) ^ 4 * wt X.1 * wt Z'.1
        * ep K (dl X + dl (u, a 0)) 0 (fun n n' => ep K (dl Z' + dl (u, a 1)) 0 fun k k' => f (a 0) (a 1) (n + n') (k + k'))]
  refine sum_congr rfl fun Y _ => ?_
  set A := srcs (Fin 2) (sp (fun _ : Fin 2 => u) a) Y with hA
  have a1 : A (Sum.inl 0) = dl (Y 0) + dl (u, a 0) := add_comm _ _
  have a2 : A (Sum.inl 1) = dl (Y 1) + dl (u, a 1) := add_comm _ _
  have a3 : A (Sum.inr 0) = 0 := rfl
  have a4 : A (Sum.inr 1) = 0 := rfl
  have n1 := M_nest K A fun n n' k k' => f (a 0) (a 1) (n + n') (k + k')
  have n2 := cr_P1 K A fun n => f (a 0) (a 1) (n (Sum.inl 0) + n (Sum.inr 0)) (n (Sum.inl 1) + n (Sum.inr 1))
  have cd : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := rfl
  rw [cd, n1, Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two, a1, a2, a3, a4, cr_zero, mul_one, mul_one] at n2
  rw [← n2, PJ_fst K A fun n => f (a 0) (a 1) (n (Sum.inl 0) + n (Sum.inr 0)) (n (Sum.inl 1) + n (Sum.inr 1)), Fin.prod_univ_two]
  unfold g2
  rw [add_comm (dl (u, a 0)), add_comm (dl (u, a 1))]
  change _ = H ^ 2 * (_ / H * (_ / H) * _)
  simp only [div_eq_mul_inv]
  set c0 := cr K (dl (Y 0) + dl (u, a 0))
  set c1 := cr K (dl (Y 1) + dl (u, a 1))
  set P := P1 K A _
  calc (Q : ℝ≥0∞) ^ 4 * wt (Y 0).1 * wt (Y 1).1 * (c0 * c1 * P) = (Q : ℝ≥0∞) ^ 4 * wt (Y 0).1 * wt (Y 1).1 * (c0 * c1 * P) * (H * H⁻¹) * (H * H⁻¹) := by
        rw [c, mul_one, mul_one]
    _ = _ := by ring

/-! ## Removal of sources -/

open Classical in
/-- One pair: `X` is replaced by `a`, and the sources `a'`, `Y` are removed. -/
lemma drop_one (G : V → Prop) (X a a' Y : V × Fin b) :
    ep K (dl X + dl a) (dl a' + dl Y) (fun n n' => if ∀ v, G v → ¬ ∃ j, con (pos univ (n + n' + un s(a, a'))) X (v, j) then 1 else 0)
      ≤ cr K (dl a' + dl Y) * ep K (dl X + dl a) 0 (fun n n' => if ∀ v, G v → ¬ ∃ j, con (pos univ (n + n')) a (v, j) then 1 else 0) := by
  set W : Finset (V × Fin b) := {z | G z.1} with hW
  refine (ep_mono K fun n n' h1 _ => ?_).trans ((drop_sources K W X a a' Y).trans (mul_le_mul_right (ep_mono' K fun n n' => ?_) _))
  · by_cases k : ∀ v, G v → ¬ ∃ j, con (pos univ (n + n' + un s(a, a'))) X (v, j)
    · rw [ite_eq_left k, ite_eq_left]
      have up : ∀ {x y}, con (pos univ (n + n')) x y → con (pos univ (n + n' + un s(a, a'))) x y := fun c => con_mono (fun e he => by
        have := (mem_filter.1 he).2
        refine mem_filter.2 ⟨mem_univ _, fun q => this ?_⟩
        rw [Pi.add_apply] at q; omega) c
      have xa : con (pos univ (n + n' + un s(a, a'))) X a := up (src_con h1)
      have aa : con (pos univ (n + n' + un s(a, a'))) a a' :=
        Relation.ReflTransGen.single (mem_filter.2 ⟨mem_univ _, by simp⟩)
      constructor
      · intro h
        obtain ⟨z, hz, c⟩ := mem_cls.1 h
        exact k z.1 (mem_filter.1 hz).2 ⟨z.2, xa.trans (con_symm (up c))⟩
      · intro h
        obtain ⟨z, hz, c⟩ := mem_cls.1 h
        exact k z.1 (mem_filter.1 hz).2 ⟨z.2, (xa.trans aa).trans (con_symm (up c))⟩
    · rw [ite_eq_right k]; exact zero_le
  · by_cases k : a ∉ cls W (n + n')
    · rw [ite_eq_left k, ite_eq_left]
      rintro v hv ⟨j, c⟩
      exact k (mem_cls.2 ⟨(v, j), mem_filter.2 ⟨mem_univ _, hv⟩, con_symm c⟩)
    · rw [ite_eq_right k]; exact zero_le

/-- No site of `R` is met by the cluster of `X` in `m` and by that of `Z` in `m'`. -/
def Av (R : Finset V) (X Z' : V × Fin b) (m m' : Sym2 (V × Fin b) → ℕ) : Prop :=
  ∀ v ∈ R, ¬ ((∃ j, con (pos univ m) X (v, j)) ∧ ∃ j, con (pos univ m') Z' (v, j))

open Classical in
/-- **Removing the sources of `n₃`, `n₄`.** -/
theorem drop_two (R : Finset V) (X a a' Y Z' c c' T : V × Fin b) :
    ep K (dl X + dl a) (dl a' + dl Y) (fun n n' => ep K (dl Z' + dl c) (dl c' + dl T) fun k k' =>
        if Av R X Z' (n + n' + un s(a, a')) (k + k' + un s(c, c')) then 1 else 0)
      ≤ cr K (dl a' + dl Y) * cr K (dl c' + dl T) * ep K (dl X + dl a) 0 (fun n n' => ep K (dl Z' + dl c) 0 fun k k' =>
        if Av R a c (n + n') (k + k') then 1 else 0) := by
  have r1 : ∀ (x z : V × Fin b) (m m' : Sym2 (V × Fin b) → ℕ), Av R x z m m' ↔ ∀ v, (v ∈ R ∧ ∃ j, con (pos univ m') z (v, j)) → ¬ ∃ j, con (pos univ m) x (v, j) :=
    fun x z m m' => ⟨fun h v hv hx => h v hv.1 ⟨hx, hv.2⟩, fun h v hv hx => h v ⟨hv, hx.2⟩ hx.1⟩
  have r2 : ∀ (x z : V × Fin b) (m m' : Sym2 (V × Fin b) → ℕ), Av R x z m m' ↔ ∀ v, (v ∈ R ∧ ∃ j, con (pos univ m) x (v, j)) → ¬ ∃ j, con (pos univ m') z (v, j) :=
    fun x z m m' => ⟨fun h v hv hx => h v hv.1 ⟨hv.2, hx⟩, fun h v hv hx => h v ⟨hv, hx.1⟩ hx.2⟩
  rw [ep_swap]
  calc _ ≤ ep K (dl Z' + dl c) (dl c' + dl T) (fun k k' => cr K (dl a' + dl Y) * ep K (dl X + dl a) 0 fun n n' =>
        if Av R a Z' (n + n') (k + k' + un s(c, c')) then 1 else 0) := by
        refine ep_mono' K fun k k' => ?_
        simp only [r1]
        have h := drop_one K (fun v => v ∈ R ∧ ∃ j, con (pos univ (k + k' + un s(c, c'))) Z' (v, j)) X a a' Y
        convert h
    _ = cr K (dl a' + dl Y) * ep K (dl X + dl a) 0 (fun n n' => ep K (dl Z' + dl c) (dl c' + dl T) fun k k' =>
        if Av R a Z' (n + n') (k + k' + un s(c, c')) then 1 else 0) := by rw [ep_mulc, ep_swap]
    _ ≤ cr K (dl a' + dl Y) * ep K (dl X + dl a) 0 (fun n n' => cr K (dl c' + dl T) * ep K (dl Z' + dl c) 0 fun k k' =>
        if Av R a c (n + n') (k + k') then 1 else 0) := by
        refine mul_le_mul_right (ep_mono' K fun n n' => ?_) _
        simp only [r2]
        have h := drop_one K (fun v => v ∈ R ∧ ∃ j, con (pos univ (n + n')) a (v, j)) Z' c c' T
        convert h
    _ = _ := by rw [ep_mulc, mul_assoc]

end DSTriviality.Current
