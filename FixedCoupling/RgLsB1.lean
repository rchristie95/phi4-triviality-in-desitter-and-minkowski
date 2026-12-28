import FixedCoupling.RgMom2
import FixedCoupling.RgCov7
/-!
Package S4b (second half), part 1: translation invariant operators on the torus as an action `lsB_Op` of the commutative algebra `cov_Alg`,
their norm on bounded functions (`lsB_Bd`), from `ℓ¹` to `ℓ^∞` (`lsB_Sm`), their range (`lsB_Lo`); box averages `lsB_b` and `lsB_A = ∏ b_μ^p`.
-/
open Finset
namespace Rg
variable {M : ℕ} [NeZero M]

/-- The action on functions: `s_a` is the translation by `a`. -/
noncomputable def lsB_Op : cov_Alg (norm_Site 4 M) →ₐ[ℝ] Module.End ℝ (norm_Site 4 M → ℝ) :=
  AddMonoidAlgebra.lift ℝ (Module.End ℝ (norm_Site 4 M → ℝ)) (norm_Site 4 M)
    { toFun := fun a => { toFun := fun f x => f (x + a.toAdd), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_one' := by ext f x; simp
      map_mul' := fun a b => by
        refine LinearMap.ext fun f => funext fun x => ?_
        change f (x + (a.toAdd + b.toAdd)) = f (x + a.toAdd + b.toAdd)
        rw [add_assoc] }

lemma lsB_Op_s (a : norm_Site 4 M) (f : norm_Site 4 M → ℝ) (x) : lsB_Op (cov_s a) f x = f (x + a) := by
  simp [lsB_Op, cov_s]

/-- `‖T f‖_∞ ≤ N ‖f‖_∞`. -/
def lsB_Bd (a : cov_Alg (norm_Site 4 M)) (N : ℝ) : Prop := 0 ≤ N ∧ ∀ (f : norm_Site 4 M → ℝ) (c : ℝ), 0 ≤ c → (∀ x, |f x| ≤ c) → ∀ x, |lsB_Op a f x| ≤ N * c
/-- `‖T f‖_∞ ≤ N ‖f‖_1`. -/
def lsB_Sm (a : cov_Alg (norm_Site 4 M)) (N : ℝ) : Prop := 0 ≤ N ∧ ∀ (f : norm_Site 4 M → ℝ) x, |lsB_Op a f x| ≤ N * ∑ y, |f y|
/-- `T f (x)` depends on `f` at distance `≤ R` from `x` only. -/
def lsB_Lo (a : cov_Alg (norm_Site 4 M)) (R : ℝ) : Prop := 0 ≤ R ∧ ∀ (f : norm_Site 4 M → ℝ) x, (∀ y, (cov_len (y - x) : ℝ) ≤ R → f y = 0) → lsB_Op a f x = 0

variable {a b : cov_Alg (norm_Site 4 M)} {N N' R R' : ℝ}
lemma lsB_op_mul (a b : cov_Alg (norm_Site 4 M)) (f) : lsB_Op (a * b) f = lsB_Op a (lsB_Op b f) := by rw [map_mul]; rfl

lemma lsB_Bd.mono (h : lsB_Bd a N) (hN : N ≤ N') : lsB_Bd a N' :=
  ⟨h.1.trans hN, fun f c hc hf x => (h.2 f c hc hf x).trans (mul_le_mul_of_nonneg_right hN hc)⟩
lemma lsB_Bd.add (h : lsB_Bd a N) (h' : lsB_Bd b N') : lsB_Bd (a + b) (N + N') :=
  ⟨add_nonneg h.1 h'.1, fun f c hc hf x => by
    rw [map_add, add_mul]; exact (abs_add_le _ _).trans (add_le_add (h.2 f c hc hf x) (h'.2 f c hc hf x))⟩
lemma lsB_Bd.smul (h : lsB_Bd a N) (r : ℝ) : lsB_Bd (r • a) (|r| * N) :=
  ⟨mul_nonneg (abs_nonneg _) h.1, fun f c hc hf x => by
    rw [map_smul]; change |r * lsB_Op a f x| ≤ _
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.2 f c hc hf x) (abs_nonneg _)⟩
lemma lsB_Bd.neg (h : lsB_Bd a N) : lsB_Bd (-a) N := by have := h.smul (-1); simpa using this
lemma lsB_Bd.sub (h : lsB_Bd a N) (h' : lsB_Bd b N') : lsB_Bd (a - b) (N + N') := by rw [sub_eq_add_neg]; exact h.add h'.neg
lemma lsB_Bd.mul (h : lsB_Bd a N) (h' : lsB_Bd b N') : lsB_Bd (a * b) (N * N') :=
  ⟨mul_nonneg h.1 h'.1, fun f c hc hf x => by
    rw [lsB_op_mul, mul_assoc]; exact h.2 _ _ (mul_nonneg h'.1 hc) (h'.2 f c hc hf) x⟩
lemma lsB_Bd_one : lsB_Bd (1 : cov_Alg (norm_Site 4 M)) 1 := ⟨zero_le_one, fun f c _ hf x => by rw [map_one, one_mul]; exact hf x⟩
lemma lsB_Bd_zero : lsB_Bd (0 : cov_Alg (norm_Site 4 M)) 0 := ⟨le_rfl, fun f c _ _ x => by rw [map_zero]; simp⟩
lemma lsB_Bd_s (v : norm_Site 4 M) : lsB_Bd (cov_s v) 1 := ⟨zero_le_one, fun f c _ hf x => by rw [lsB_Op_s, one_mul]; exact hf _⟩
lemma lsB_Bd.pow (h : lsB_Bd a N) (n : ℕ) : lsB_Bd (a ^ n) (N ^ n) := by
  induction n with
  | zero => simpa using lsB_Bd_one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
lemma lsB_Bd_sum {ι : Type*} (s : Finset ι) {a : ι → cov_Alg (norm_Site 4 M)} {N : ι → ℝ} (h : ∀ i ∈ s, lsB_Bd (a i) (N i)) :
    lsB_Bd (∑ i ∈ s, a i) (∑ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lsB_Bd_zero
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
lemma lsB_Bd_prod {ι : Type*} (s : Finset ι) {a : ι → cov_Alg (norm_Site 4 M)} {N : ι → ℝ} (h : ∀ i ∈ s, lsB_Bd (a i) (N i)) :
    lsB_Bd (∏ i ∈ s, a i) (∏ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lsB_Bd_one
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi]; exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma lsB_Sm.mono (h : lsB_Sm a N) (hN : N ≤ N') : lsB_Sm a N' :=
  ⟨h.1.trans hN, fun f x => (h.2 f x).trans (mul_le_mul_of_nonneg_right hN (sum_nonneg fun _ _ => abs_nonneg _))⟩
lemma lsB_Sm.add (h : lsB_Sm a N) (h' : lsB_Sm b N') : lsB_Sm (a + b) (N + N') :=
  ⟨add_nonneg h.1 h'.1, fun f x => by rw [map_add, add_mul]; exact (abs_add_le _ _).trans (add_le_add (h.2 f x) (h'.2 f x))⟩
lemma lsB_Sm.neg (h : lsB_Sm a N) : lsB_Sm (-a) N := ⟨h.1, fun f x => by rw [map_neg]; change |-(lsB_Op a f x)| ≤ _; rw [abs_neg]; exact h.2 f x⟩
lemma lsB_Sm.sub (h : lsB_Sm a N) (h' : lsB_Sm b N') : lsB_Sm (a - b) (N + N') := by rw [sub_eq_add_neg]; exact h.add h'.neg
/-- A bounded operator after a smoothing one. -/
lemma lsB_Bd.mulSm (h : lsB_Bd a N) (h' : lsB_Sm b N') : lsB_Sm (a * b) (N * N') :=
  ⟨mul_nonneg h.1 h'.1, fun f x => by
    rw [lsB_op_mul, mul_assoc]; exact h.2 _ _ (mul_nonneg h'.1 (sum_nonneg fun _ _ => abs_nonneg _)) (h'.2 f) x⟩
lemma lsB_Sm_zero : lsB_Sm (0 : cov_Alg (norm_Site 4 M)) 0 := ⟨le_rfl, fun f x => by rw [map_zero]; simp⟩
lemma lsB_Sm_sum {ι : Type*} (s : Finset ι) {a : ι → cov_Alg (norm_Site 4 M)} {N : ι → ℝ} (h : ∀ i ∈ s, lsB_Sm (a i) (N i)) :
    lsB_Sm (∑ i ∈ s, a i) (∑ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lsB_Sm_zero
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma lsB_Lo.mono (h : lsB_Lo a R) (hR : R ≤ R') : lsB_Lo a R' := ⟨h.1.trans hR, fun f x hf => h.2 f x fun y hy => hf y (hy.trans hR)⟩
lemma lsB_Lo.add (h : lsB_Lo a R) (h' : lsB_Lo b R) : lsB_Lo (a + b) R := ⟨h.1, fun f x hf => by
  rw [map_add]; change lsB_Op a f x + lsB_Op b f x = 0; rw [h.2 f x hf, h'.2 f x hf, add_zero]⟩
lemma lsB_Lo.smul (h : lsB_Lo a R) (r : ℝ) : lsB_Lo (r • a) R := ⟨h.1, fun f x hf => by
  rw [map_smul]; change r * lsB_Op a f x = 0; rw [h.2 f x hf, mul_zero]⟩
lemma lsB_Lo.neg (h : lsB_Lo a R) : lsB_Lo (-a) R := by have := h.smul (-1); simpa using this
lemma lsB_Lo.sub (h : lsB_Lo a R) (h' : lsB_Lo b R) : lsB_Lo (a - b) R := by rw [sub_eq_add_neg]; exact h.add h'.neg
lemma lsB_len_tri (x y z : norm_Site 4 M) : (cov_len (x - z) : ℝ) ≤ cov_len (x - y) + cov_len (y - z) := by exact_mod_cast cov_len_ok.tri x y z
lemma lsB_len_symm (x y : norm_Site 4 M) : cov_len (x - y) = cov_len (y - x) := cov_len_ok.symm x y
lemma lsB_Lo.mul (h : lsB_Lo a R) (h' : lsB_Lo b R') : lsB_Lo (a * b) (R + R') := ⟨add_nonneg h.1 h'.1, fun f x hf => by
  rw [lsB_op_mul]
  exact h.2 _ x fun y hy => h'.2 f y fun z hz => hf z (by have := lsB_len_tri z y x; linarith)⟩
lemma lsB_Lo_one : lsB_Lo (1 : cov_Alg (norm_Site 4 M)) 0 := ⟨le_rfl, fun f x hf => by
  rw [map_one]; exact hf x (by rw [cov_len_ok.self]; simp)⟩
lemma lsB_Lo_zero (hR : 0 ≤ R) : lsB_Lo (0 : cov_Alg (norm_Site 4 M)) R := ⟨hR, fun f x _ => by rw [map_zero]; rfl⟩
lemma lsB_Lo_s {v : norm_Site 4 M} (hv : (cov_len v : ℝ) ≤ R) : lsB_Lo (cov_s v) R := ⟨(Nat.cast_nonneg _).trans hv, fun f x hf => by
  rw [lsB_Op_s]; exact hf _ (by rwa [add_sub_cancel_left])⟩
lemma lsB_Lo_sum {ι : Type*} (s : Finset ι) (hR : 0 ≤ R) {a : ι → cov_Alg (norm_Site 4 M)} (h : ∀ i ∈ s, lsB_Lo (a i) R) :
    lsB_Lo (∑ i ∈ s, a i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lsB_Lo_zero hR
  | insert i s hi ih => rw [sum_insert hi]; exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
lemma lsB_Lo_prod {ι : Type*} (s : Finset ι) {a : ι → cov_Alg (norm_Site 4 M)} {R : ι → ℝ} (h : ∀ i ∈ s, lsB_Lo (a i) (R i)) :
    lsB_Lo (∏ i ∈ s, a i) (∑ i ∈ s, R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lsB_Lo_one
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi]; exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
lemma lsB_Lo.pow (h : lsB_Lo a R) (n : ℕ) : lsB_Lo (a ^ n) (n * R) := by
  have := lsB_Lo_prod (range n) (a := fun _ => a) (R := fun _ => R) fun _ _ => h
  simpa using this

/-! ### Differences -/
/-- The element of a difference. -/
noncomputable def lsB_d (e : Fin 4 × Bool) : cov_Alg (norm_Site 4 M) := cov_s (Pi.single e.1 (if e.2 then 1 else -1)) - 1
lemma lsB_d_op (e : Fin 4 × Bool) (f : norm_Site 4 M → ℝ) : lsB_Op (lsB_d e) f = norm_diff e f := by
  funext x; rw [lsB_d, map_sub, map_one]; change lsB_Op (cov_s _) f x - f x = _; rw [lsB_Op_s]; rfl
/-- The element of a word. -/
noncomputable def lsB_dl (l : List (Fin 4 × Bool)) : cov_Alg (norm_Site 4 M) := (l.map lsB_d).prod
lemma lsB_dl_op (l : List (Fin 4 × Bool)) (f : norm_Site 4 M → ℝ) : lsB_Op (lsB_dl l) f = mom_D l f := by
  induction l with
  | nil => simp [lsB_dl]
  | cons e l ih =>
    have : lsB_dl (M := M) (e :: l) = lsB_d e * lsB_dl l := by simp [lsB_dl]
    rw [this, map_mul, mom_D_cons, ← ih, ← lsB_d_op]; rfl
end Rg
