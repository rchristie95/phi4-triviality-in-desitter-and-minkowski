import Mathlib
/-!
# Families of random variables with Newman's n-point inequality

`nw_New P X`: all products of the `X s` are integrable, their means are not negative, and
`E[X_x ∏_i X_{p i}] ≤ ∑_i E[X_x X_{p i}] E[∏_{j ≠ i} X_{p j}]` for all sites, also repeated ones.
`nw_Wick P X`: the same with equality and no sign (centred Gaussian families).

* `nw_New.fin`: the inequality for products over a finite set of any type.
* `nw_New.lin`: the property passes to finite linear combinations with non-negative weights, different for every field.
* `nw_Wick.lin`: the same for equality and weights of any sign.
* `nw_New.lim`: limits of all moments.
-/
open Finset MeasureTheory Filter Topology
namespace Rg

variable {Ω S T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : S → Ω → ℝ}

/-- All products are integrable. -/
def nw_Int (P : Measure Ω) (X : S → Ω → ℝ) : Prop := ∀ (n : ℕ) (p : Fin n → S), Integrable (fun ω => ∏ i, X (p i) ω) P

/-- Newman's n-point inequality for the family `X`. -/
structure nw_New (P : Measure Ω) (X : S → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  int : nw_Int P X
  pos : ∀ (n : ℕ) (p : Fin n → S), 0 ≤ ∫ ω, ∏ i, X (p i) ω ∂P
  le : ∀ (n : ℕ) (x : S) (p : Fin n → S), ∫ ω, X x ω * ∏ i, X (p i) ω ∂P ≤
    ∑ i, (∫ ω, X x ω * X (p i) ω ∂P) * ∫ ω, ∏ j ∈ univ.erase i, X (p j) ω ∂P

/-- Wick's rule. -/
structure nw_Wick (P : Measure Ω) (X : S → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  int : nw_Int P X
  eq : ∀ (n : ℕ) (x : S) (p : Fin n → S), ∫ ω, X x ω * ∏ i, X (p i) ω ∂P =
    ∑ i, (∫ ω, X x ω * X (p i) ω ∂P) * ∫ ω, ∏ j ∈ univ.erase i, X (p j) ω ∂P

/-! ### Products over finite sets -/
section fin
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma nw_re (I : Finset ι) (f : ι → ℝ) : ∏ i ∈ I, f i = ∏ k : Fin I.card, f (I.equivFin.symm k) := by
  rw [← prod_coe_sort]
  exact (Equiv.prod_comp I.equivFin.symm fun i : I => f i).symm

lemma nw_re_erase (I : Finset ι) (f : ι → ℝ) (k : Fin I.card) :
    ∏ j ∈ I.erase (I.equivFin.symm k), f j = ∏ l ∈ univ.erase k, f (I.equivFin.symm l) := by
  symm
  refine prod_bij (fun l _ => (I.equivFin.symm l : ι)) (fun l hl => ?_) (fun a _ b _ h => I.equivFin.symm.injective (Subtype.ext h)) (fun j hj => ?_) fun _ _ => rfl
  · rw [mem_erase]
    exact ⟨fun h => (mem_erase.1 hl).1 (I.equivFin.symm.injective (Subtype.ext h)), (I.equivFin.symm l).2⟩
  · obtain ⟨h1, h2⟩ := mem_erase.1 hj
    refine ⟨I.equivFin ⟨j, h2⟩, mem_erase.2 ⟨fun h => h1 ?_, mem_univ _⟩, by simp⟩
    rw [← h]; simp

omit [DecidableEq ι] in
lemma nw_Int.fin (h : nw_Int P X) (I : Finset ι) (p : ι → S) : Integrable (fun ω => ∏ i ∈ I, X (p i) ω) P := by
  simp only [nw_re I]
  exact h _ fun k => p (I.equivFin.symm k)

omit [DecidableEq ι] in
lemma nw_Int.cons (h : nw_Int P X) (x : S) (I : Finset ι) (p : ι → S) : Integrable (fun ω => X x ω * ∏ i ∈ I, X (p i) ω) P := by
  refine (h (I.card + 1) (Fin.cons x fun k => p (I.equivFin.symm k))).congr (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [Fin.prod_univ_succ, nw_re I]
  simp

lemma nw_Int.two (h : nw_Int P X) (x y : S) : Integrable (fun ω => X x ω * X y ω) P := by
  refine (h.cons x {0} fun _ : ℕ => y).congr (ae_of_all _ fun ω => ?_)
  simp

lemma nw_Int.one (h : nw_Int P X) (x : S) : Integrable (X x) P := by
  refine (h.cons x (∅ : Finset ℕ) fun _ => x).congr (ae_of_all _ fun ω => ?_)
  simp

omit [DecidableEq ι] in
lemma nw_New.pos' (h : nw_New P X) (I : Finset ι) (p : ι → S) : 0 ≤ ∫ ω, ∏ i ∈ I, X (p i) ω ∂P := by
  simp only [nw_re I]
  exact h.pos _ fun k => p (I.equivFin.symm k)

lemma nw_New.two (h : nw_New P X) (x y : S) : 0 ≤ ∫ ω, X x ω * X y ω ∂P := by
  refine (h.pos 2 ![x, y]).trans_eq ?_
  simp [Fin.prod_univ_two]

/-- **Newman's inequality for products over a finite set.** -/
theorem nw_New.fin (h : nw_New P X) (x : S) (I : Finset ι) (p : ι → S) :
    ∫ ω, X x ω * ∏ i ∈ I, X (p i) ω ∂P ≤ ∑ i ∈ I, (∫ ω, X x ω * X (p i) ω ∂P) * ∫ ω, ∏ j ∈ I.erase i, X (p j) ω ∂P := by
  have k := h.le _ x fun k => p (I.equivFin.symm k)
  simp only [nw_re I]
  refine k.trans_eq ?_
  rw [← sum_coe_sort I, ← Equiv.sum_comp I.equivFin.symm]
  refine sum_congr rfl fun k _ => ?_
  congr 2; ext ω
  exact (nw_re_erase I (fun i => X (p i) ω) k).symm

theorem nw_Wick.fin (h : nw_Wick P X) (x : S) (I : Finset ι) (p : ι → S) :
    ∫ ω, X x ω * ∏ i ∈ I, X (p i) ω ∂P = ∑ i ∈ I, (∫ ω, X x ω * X (p i) ω ∂P) * ∫ ω, ∏ j ∈ I.erase i, X (p j) ω ∂P := by
  have k := h.eq _ x fun k => p (I.equivFin.symm k)
  simp only [nw_re I]
  refine k.trans ?_
  rw [← sum_coe_sort I, ← Equiv.sum_comp I.equivFin.symm]
  refine sum_congr rfl fun k _ => ?_
  congr 2; ext ω
  exact (nw_re_erase I (fun i => X (p i) ω) k).symm

end fin

/-! ### Linear combinations -/
section lin
variable {n : ℕ}

/-- Linear combinations. -/
def nw_Y (X : S → Ω → ℝ) (s : T → Finset S) (w : T → S → ℝ) (t : T) (ω : Ω) : ℝ := ∑ x ∈ s t, w t x * X x ω

lemma nw_pt0 (s : Fin n → Finset S) (w : Fin n → S → ℝ) (b : S → ℝ) :
    ∏ j, ∑ x ∈ s j, w j x * b x = ∑ q ∈ Fintype.piFinset s, (∏ j, w j (q j)) * ∏ j, b (q j) := by
  rw [prod_univ_sum]
  exact sum_congr rfl fun q _ => prod_mul_distrib

lemma nw_pt (s : Fin n → Finset S) (w : Fin n → S → ℝ) (a b : S → ℝ) (i : Fin n) :
    (∑ x ∈ s i, w i x * a x) * ∏ j ∈ univ.erase i, ∑ x ∈ s j, w j x * b x
      = ∑ q ∈ Fintype.piFinset s, (∏ j, w j (q j)) * (a (q i) * ∏ j ∈ univ.erase i, b (q j)) := by
  have h := prod_univ_sum s fun j x => w j x * (if j = i then a x else b x)
  rw [← mul_prod_erase univ _ (mem_univ i)] at h
  simp only [ite_true] at h
  rw [prod_congr rfl fun j hj => sum_congr rfl fun x _ => by rw [ite_eq_right (mem_erase.1 hj).1]] at h
  rw [h]
  refine sum_congr rfl fun q _ => ?_
  rw [prod_mul_distrib, ← mul_prod_erase univ (fun j => if j = i then a (q j) else b (q j)) (mem_univ i)]
  simp only [ite_true]
  congr 2
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.1 hj).1]

variable (s : T → Finset S) (w : T → S → ℝ)

lemma nw_Int.lin (h : nw_Int P X) : nw_Int P (nw_Y X s w) := fun n p => by
  unfold nw_Y
  simp only [nw_pt0 (fun j => s (p j)) fun j => w (p j)]
  exact integrable_finsetSum _ fun q _ => (h n q).const_mul _

lemma nw_lin0 (h : nw_Int P X) (p : Fin n → T) :
    ∫ ω, ∏ i, nw_Y X s w (p i) ω ∂P = ∑ q ∈ Fintype.piFinset fun j => s (p j), (∏ j, w (p j) (q j)) * ∫ ω, ∏ i, X (q i) ω ∂P := by
  unfold nw_Y
  simp only [nw_pt0 (fun j => s (p j)) fun j => w (p j)]
  rw [integral_finsetSum _ fun q _ => (h n q).const_mul _]
  exact sum_congr rfl fun q _ => integral_const_mul _ _

/-- The left side for linear combinations. -/
lemma nw_linL (h : nw_Int P X) (t : T) (p : Fin n → T) :
    ∫ ω, nw_Y X s w t ω * ∏ i, nw_Y X s w (p i) ω ∂P
      = ∑ x ∈ s t, ∑ q ∈ Fintype.piFinset fun j => s (p j), (w t x * ∏ j, w (p j) (q j)) * ∫ ω, X x ω * ∏ i, X (q i) ω ∂P := by
  unfold nw_Y
  simp only [nw_pt0 (fun j => s (p j)) fun j => w (p j), sum_mul_sum]
  have e : ∀ x (q : Fin n → S) ω, w t x * X x ω * ((∏ j, w (p j) (q j)) * ∏ j, X (q j) ω) = (w t x * ∏ j, w (p j) (q j)) * (X x ω * ∏ i, X (q i) ω) := fun x q ω => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun q _ => (h.cons x univ q).const_mul _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun q _ => (h.cons x univ q).const_mul _]
  exact sum_congr rfl fun q _ => integral_const_mul _ _

/-- One term of the right side, with two independent copies. -/
lemma nw_linR (h : nw_Int P X) (t : T) (p : Fin n → T) (i : Fin n) :
    (∫ ω, nw_Y X s w t ω * nw_Y X s w (p i) ω ∂P) * ∫ ω, ∏ j ∈ univ.erase i, nw_Y X s w (p j) ω ∂P
      = ∑ x ∈ s t, ∑ q ∈ Fintype.piFinset fun j => s (p j), (w t x * ∏ j, w (p j) (q j)) *
        ((∫ ω, X x ω * X (q i) ω ∂P) * ∫ ω, ∏ j ∈ univ.erase i, X (q j) ω ∂P) := by
  have hY := h.lin s w
  -- first integrate over the second copy
  have h1 : ∀ ω, nw_Y X s w (p i) ω * ∫ ω', ∏ j ∈ univ.erase i, nw_Y X s w (p j) ω' ∂P
      = ∑ q ∈ Fintype.piFinset fun j => s (p j), (∏ j, w (p j) (q j)) * (X (q i) ω * ∫ ω', ∏ j ∈ univ.erase i, X (q j) ω' ∂P) := fun ω => by
    rw [← integral_const_mul]
    unfold nw_Y
    simp only [nw_pt (fun j => s (p j)) (fun j => w (p j)) (fun x => X x ω)]
    rw [integral_finsetSum _ fun q _ => ((h.fin (univ.erase i) q).const_mul _).const_mul _]
    exact sum_congr rfl fun q _ => by rw [integral_const_mul, integral_const_mul]
  rw [← integral_mul_const]
  simp only [mul_assoc, h1]
  have e : ∀ ω, nw_Y X s w t ω * ∑ q ∈ Fintype.piFinset fun j => s (p j), (∏ j, w (p j) (q j)) * (X (q i) ω * ∫ ω', ∏ j ∈ univ.erase i, X (q j) ω' ∂P)
      = ∑ x ∈ s t, ∑ q ∈ Fintype.piFinset fun j => s (p j), (w t x * ((∏ j, w (p j) (q j)) * ∫ ω', ∏ j ∈ univ.erase i, X (q j) ω' ∂P)) * (X x ω * X (q i) ω) := fun ω => by
    unfold nw_Y
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun q _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun q _ => (h.two x (q i)).const_mul _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun q _ => (h.two x (q i)).const_mul _]
  exact sum_congr rfl fun q _ => by rw [integral_const_mul]; ring

variable {s w}

/-- **Newman's inequality for linear functionals with non-negative weights.** -/
theorem nw_New.lin (h : nw_New P X) (hw : ∀ t, ∀ x ∈ s t, 0 ≤ w t x) : nw_New P (nw_Y X s w) where
  prob := h.prob
  int := h.int.lin s w
  pos n p := by
    rw [nw_lin0 s w h.int]
    exact sum_nonneg fun q hq => mul_nonneg (prod_nonneg fun j _ => hw _ _ (Fintype.mem_piFinset.1 hq j)) (h.pos _ _)
  le n t p := by
    rw [nw_linL s w h.int]
    simp only [nw_linR s w h.int]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun q hq => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.le n x q) (mul_nonneg (hw _ _ hx) (prod_nonneg fun j _ => hw _ _ (Fintype.mem_piFinset.1 hq j)))

/-- **Wick's rule for linear combinations.** -/
theorem nw_Wick.lin (h : nw_Wick P X) : nw_Wick P (nw_Y X s w) where
  prob := h.prob
  int := h.int.lin s w
  eq n t p := by
    rw [nw_linL s w h.int]
    simp only [nw_linR s w h.int]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, h.eq n x q]

end lin

/-! ### Limits, and change of the space -/

/-- The property passes to limits of all moments. -/
theorem nw_New.lim {κ : Type*} {F : Filter κ} [F.NeBot] {Ω' : κ → Type*} [∀ k, MeasurableSpace (Ω' k)] {Q : ∀ k, Measure (Ω' k)} {Y : ∀ k, S → Ω' k → ℝ}
    (h : ∀ᶠ k in F, nw_New (Q k) (Y k)) (hP : IsProbabilityMeasure P) (hi : nw_Int P X)
    (hl : ∀ (n : ℕ) (p : Fin n → S), Tendsto (fun k => ∫ ω, ∏ i, Y k (p i) ω ∂Q k) F (𝓝 (∫ ω, ∏ i, X (p i) ω ∂P))) : nw_New P X := by
  have l2 : ∀ x y, Tendsto (fun k => ∫ ω, Y k x ω * Y k y ω ∂Q k) F (𝓝 (∫ ω, X x ω * X y ω ∂P)) := fun x y => by
    simpa [Fin.prod_univ_two] using hl 2 ![x, y]
  have lf : ∀ {n : ℕ} (I : Finset (Fin n)) (p : Fin n → S), Tendsto (fun k => ∫ ω, ∏ i ∈ I, Y k (p i) ω ∂Q k) F (𝓝 (∫ ω, ∏ i ∈ I, X (p i) ω ∂P)) := fun I p => by
    simp only [nw_re I]; exact hl _ fun k => p (I.equivFin.symm k)
  have lc : ∀ {n : ℕ} (x : S) (p : Fin n → S), Tendsto (fun k => ∫ ω, Y k x ω * ∏ i, Y k (p i) ω ∂Q k) F (𝓝 (∫ ω, X x ω * ∏ i, X (p i) ω ∂P)) := fun {n} x p => by
    have := hl (n + 1) (Fin.cons x p)
    simpa [Fin.prod_univ_succ] using this
  exact ⟨hP, hi, fun n p => ge_of_tendsto (hl n p) (h.mono fun k hk => hk.pos n p), fun n x p =>
    le_of_tendsto_of_tendsto (lc x p) (tendsto_finsetSum _ fun i _ => (l2 x (p i)).mul (lf _ p)) (h.mono fun k hk => hk.le n x p)⟩

/-- Sub-families. -/
lemma nw_New.sub (h : nw_New P X) (f : T → S) : nw_New P fun t => X (f t) :=
  ⟨h.prob, fun n p => h.int n fun i => f (p i), fun n p => h.pos n fun i => f (p i), fun n x p => h.le n (f x) fun i => f (p i)⟩

/-- Image measures. -/
lemma nw_New.of_map {Ω' : Type*} [MeasurableSpace Ω'] {g : Ω → Ω'} (hg : Measurable g) {Y : S → Ω' → ℝ} (hY : ∀ x, Measurable (Y x)) :
    nw_New (P.map g) Y ↔ nw_New P fun x ω => Y x (g ω) := by
  have E : ∀ {F : Ω' → ℝ}, Measurable F → ∫ ω, F ω ∂P.map g = ∫ ω, F (g ω) ∂P := fun hF => integral_map hg.aemeasurable hF.aestronglyMeasurable
  have m : ∀ {n : ℕ} (I : Finset (Fin n)) (p : Fin n → S), Measurable fun ω => ∏ i ∈ I, Y (p i) ω := fun I p => by fun_prop
  have e1 := fun {n : ℕ} (I : Finset (Fin n)) (p : Fin n → S) => E (m I p)
  have e2 : ∀ x y, ∫ ω, Y x ω * Y y ω ∂P.map g = ∫ ω, Y x (g ω) * Y y (g ω) ∂P := fun x y => E ((hY x).mul (hY y))
  have e3 : ∀ {n : ℕ} x (p : Fin n → S), ∫ ω, Y x ω * ∏ i, Y (p i) ω ∂P.map g = ∫ ω, Y x (g ω) * ∏ i, Y (p i) (g ω) ∂P := fun x p => E ((hY x).mul (m univ p))
  have ii : nw_Int (P.map g) Y ↔ nw_Int P fun x ω => Y x (g ω) := forall_congr' fun n => forall_congr' fun p =>
    integrable_map_measure (m univ p).aestronglyMeasurable hg.aemeasurable
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).1 a, ii.1 b, fun n p => (c n p).trans_eq (e1 _ p), fun n x p => by
      have := d n x p; rwa [e3 x p, sum_congr rfl fun i _ => by rw [e2, e1]] at this⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 a, ii.2 b, fun n p => (c n p).trans_eq (e1 _ p).symm, fun n x p => by
      rw [e3 x p, sum_congr rfl fun i _ => by rw [e2, e1]]; exact d n x p⟩

end Rg
